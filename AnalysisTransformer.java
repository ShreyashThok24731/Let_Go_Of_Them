import java.util.*;
import soot.*;
import soot.jimple.*;;
import soot.toolkits.graph.*;

public class AnalysisTransformer extends BodyTransformer {

    private static TreeMap<String, List<String>> methodOutputs = new TreeMap<>();
    private static int totalCount = -1;
    private static int processedCount = 0;

    @Override
    protected void internalTransform(Body body, String phaseName, Map<String, String> options){
        SootMethod m = body.getMethod();
        SootClass c = m.getDeclaringClass();

        if(c.isJavaLibraryClass()) return;
        if(totalCount == -1){
            totalCount = 0;
            for(SootClass sc : Scene.v().getApplicationClasses()){
                if(!sc.isJavaLibraryClass()){
                    for(SootMethod sm : sc.getMethods()){
                        if(sm.isConcrete()) totalCount++;
                    }
                }
            }
        }

        UnitGraph graph = new BriefUnitGraph(body);
        Map<Unit, ObjectNode> allocs = getAllocSites(body);
        Map<Unit, DataState> unitToState = new HashMap<>();

        DataState entryState = new DataState();
        List<Unit> workList = new ArrayList<>();
        workList.addAll(graph.getHeads());
        for(Unit u : body.getUnits()) {
            if(!workList.contains(u)) workList.add(u);
        }

        while(!workList.isEmpty()){
            Unit currUnit = workList.remove(0);

            DataState in = new DataState();
            List<Unit> predecessors = graph.getPredsOf(currUnit);
            
            if(predecessors.isEmpty()){
                in.copy(entryState);
            }else{
                boolean isFirst = true;
                for(Unit pred : predecessors) {
                    if(unitToState.containsKey(pred)){
                        DataState predOut = unitToState.get(pred);
                        if(isFirst){
                            in.copy(predOut);
                            isFirst = false;
                        }else{
                            in.union(predOut);
                        }
                    }
                }
            }

            DataState out = new DataState();
            out.copy(in);
            processStmt(currUnit, out, allocs);

            DataState oldOut = unitToState.get(currUnit);
            if(oldOut == null || !oldOut.equals(out)){
                unitToState.put(currUnit, out);
                for(Unit succ : graph.getSuccsOf(currUnit)){
                    if(!workList.contains(succ)){
                        workList.add(succ);
                    }
                }
            }
        }
        List<String> results = new ArrayList<>();
        for(Unit currUnit : body.getUnits()){
            DataState in = new DataState();
            List<Unit> predecessors = graph.getPredsOf(currUnit);

            if(predecessors.isEmpty()){
                in.copy(entryState);
            }else{
                boolean isFirst = true;
                for(Unit pred : predecessors) {
                    if(unitToState.containsKey(pred)) {
                        DataState predOut = unitToState.get(pred);
                        if(isFirst){
                            in.copy(predOut);
                            isFirst = false;
                        }else{
                            in.union(predOut);
                        }
                    }
                }
            }

            Local redVar = checkIfRedundant(currUnit, in);
            if(redVar != null){
                String stmtStr = "";
                if(currUnit instanceof AssignStmt){
                    stmtStr = ((AssignStmt) currUnit).getRightOp().toString();
                }
                int lineNo = currUnit.getJavaSourceStartLineNumber();
                results.add(lineNo + ":" + stmtStr + " " + redVar.getName());
            }
        }
        if(!results.isEmpty()){
            String key = c.getName() + ":" + m.getName();
            methodOutputs.put(key, results);
        }
        processedCount++;
        if(processedCount == totalCount){
            printFinalOutput();
        }
    }

    public static void printFinalOutput() {
        for(Map.Entry<String, List<String>> entry : methodOutputs.entrySet()) {
            System.out.println(entry.getKey());
            for(String s: entry.getValue()){
                System.out.println(s);
            }
        }
    }




    private Map<Unit, ObjectNode> getAllocSites(Body body){
        Map<Unit, ObjectNode> res = new HashMap<>();
        int id = 0;
        for(Unit u : body.getUnits()) {
            if (u instanceof AssignStmt){
                Value right = ((AssignStmt) u).getRightOp();
                if(right instanceof NewExpr) {
                    res.put(u, new ObjectNode(++id,true));
                }
            }
        }
        return res;
    }

    private void processStmt(Unit u, DataState state, Map<Unit, ObjectNode> allocs) {
        boolean funcCall = false;
        boolean isCons = false;
        if(u instanceof InvokeStmt){
            funcCall = true;
            if(((InvokeStmt) u).getInvokeExpr().getMethod().getName().equals("<init>")) isCons = true;
        }
        if(u instanceof AssignStmt && ((AssignStmt) u).containsInvokeExpr()) {
            funcCall = true;
            if(((AssignStmt) u).getInvokeExpr().getMethod().getName().equals("<init>")) isCons = true;
        }
        if(funcCall && !isCons){
            state.fieldToVarMap.clear();
        }
        if(u instanceof IdentityStmt){
            IdentityStmt idStmt = (IdentityStmt) u;
            Value left = idStmt.getLeftOp();
            Value right = idStmt.getRightOp();

            if(left instanceof Local){
                Local l = (Local) left;
                state.removeVar(l);

                if(right instanceof ThisRef){
                    ObjectNode thisObj = new ObjectNode(-1, false);
                    state.pointsToMap.put(l, new HashSet<>(Collections.singletonList(thisObj)));
                }else if (right instanceof ParameterRef){
                    ParameterRef p = (ParameterRef) right;
                    ObjectNode paramObj = new ObjectNode(-100 - p.getIndex(), false);
                    state.pointsToMap.put(l, new HashSet<>(Collections.singletonList(paramObj)));
                }
            }
            return;
        }
        if(u instanceof AssignStmt){
            AssignStmt stmt = (AssignStmt) u;
            Value leftOp = stmt.getLeftOp();
            Value rightOp = stmt.getRightOp();

            Set<ObjectNode> rhsTargets = null;
            if(rightOp instanceof InstanceFieldRef) {
                Local base = (Local) ((InstanceFieldRef) rightOp).getBase();
                if(state.pointsToMap.containsKey(base)) {
                    rhsTargets = new HashSet<>(state.pointsToMap.get(base));
                }
            }

            Local rhsAlias = null;
            Set<ObjectNode> rhsPointsTo = null;
            if(rightOp instanceof Local){
                Local r = (Local) rightOp;
                rhsAlias = state.getRealVar(r);
                if(state.pointsToMap.containsKey(r)) {
                    rhsPointsTo = new HashSet<>(state.pointsToMap.get(r));
                }
            }
            if(leftOp instanceof Local) state.removeVar((Local) leftOp);
            
            if(leftOp instanceof Local){
                Local l = (Local) leftOp;

                //Case A: (x = new T)
                if(rightOp instanceof NewExpr && allocs.containsKey(u)) {
                    state.pointsToMap.put(l, new HashSet<>(Collections.singletonList(allocs.get(u))));
                }
                //Case B: (x = y)
                else if(rightOp instanceof Local) {
                    if(rhsPointsTo != null) state.pointsToMap.put(l, rhsPointsTo);
                    if(rhsAlias != null) state.copyMap.put(l, rhsAlias); 
                }
                //Case C: (x = y.f)
                else if(rightOp instanceof Constant){
                    ObjectNode constNode = new ObjectNode(rightOp.hashCode(), false);
                    state.pointsToMap.put(l, new HashSet<>(Collections.singletonList(constNode)));
                }
                else if(rightOp instanceof InstanceFieldRef) {
                    InstanceFieldRef ref = (InstanceFieldRef) rightOp;
                    SootField f = ref.getField();

                    if(rhsTargets != null && rhsTargets.size() ==1) {
                        ObjectNode obj = rhsTargets.iterator().next();

                        if(!state.fieldToVarMap.computeIfAbsent(obj, k->new HashMap<>()).containsKey(f)) {
                            state.fieldToVarMap.get(obj).put(f, l);
                        }else{
                            Local existing = state.fieldToVarMap.get(obj).get(f);
                            Local resolved = state.getRealVar(existing);
                            state.copyMap.put(l, resolved);
                            if(state.pointsToMap.containsKey(resolved)){
                                state.pointsToMap.put(l, new HashSet<>(state.pointsToMap.get(resolved)));
                            }
                        }
                    }
                }
            }
            //Field Store (x.f = y)
            else if(leftOp instanceof InstanceFieldRef && rightOp instanceof Local){
                InstanceFieldRef ref = (InstanceFieldRef) leftOp;
                Local base = (Local) ref.getBase();
                SootField f = ref.getField();
                Local val = (Local) rightOp;
                Set<ObjectNode> targets = state.pointsToMap.get(base);

                if(targets!=null){
                    if(targets.size()==1){
                        ObjectNode obj = targets.iterator().next();
                        if(obj.isLocalObj){
                            state.fieldToVarMap.computeIfAbsent(obj, k->new HashMap<>()).put(f, state.getRealVar(val));
                        }else {
                            if(state.fieldToVarMap.containsKey(obj)){
                                state.fieldToVarMap.get(obj).remove(f);
                            }
                        }
                    } else{
                        for(ObjectNode obj : targets){
                            if(state.fieldToVarMap.containsKey(obj)) {
                                state.fieldToVarMap.get(obj).remove(f);
                            }
                        }
                    }
                }
            }
        }
    }

    private Local checkIfRedundant(Unit u, DataState in){
        if(u instanceof AssignStmt){
            AssignStmt stmt = (AssignStmt) u;
            Value left = stmt.getLeftOp();
            Value right = stmt.getRightOp();
            if(left instanceof Local && right instanceof InstanceFieldRef){
                InstanceFieldRef ref = (InstanceFieldRef) right;
                Local base = (Local) ref.getBase();
                SootField f = ref.getField();
                Set<ObjectNode> targets = in.pointsToMap.get(base);

                if(targets != null && targets.size() == 1){
                    ObjectNode obj = targets.iterator().next();
                    if(in.fieldToVarMap.containsKey(obj) && in.fieldToVarMap.get(obj).containsKey(f)) {
                        Local candidate = in.fieldToVarMap.get(obj).get(f);
                        if(!candidate.getName().startsWith("$")){
                            return candidate;
                        }
                        for(Map.Entry<Local, Local> entry : in.copyMap.entrySet()){
                            Local alias = entry.getKey();
                            Local real = in.getRealVar(alias);

                            if(real.equals(candidate) && !alias.getName().startsWith("$")) {
                                return alias;

                            }
                        }


                        return null;
                    }
                }
            }
        }
        return null;
    }

    public static class ObjectNode{
        int id;
        boolean isLocalObj;

        public ObjectNode(int id, boolean isLocal){ 
            this.id = id;
            this.isLocalObj = isLocal; 
        }

        @Override public String toString() { return "Obj_" + id; }

        @Override public boolean equals(Object o){
            if(this == o) return true;
            if(o == null || getClass()!= o.getClass()) return false;
            ObjectNode on = (ObjectNode) o;
            return id == on.id;  
        }

        @Override public int hashCode() { return Objects.hash(id); }
    }

    public static class DataState{
        public HashMap<Local, Set<ObjectNode>> pointsToMap = new HashMap<>();
        public HashMap<ObjectNode, HashMap<SootField, Local>> fieldToVarMap = new HashMap<>();
        public HashMap<Local, Local> copyMap = new HashMap<>();

        public DataState() {}
        public DataState(DataState other) { copy(other); }

        public void copy(DataState other){
            this.pointsToMap.clear();
            for(Map.Entry<Local, Set<ObjectNode>> e : other.pointsToMap.entrySet())
                this.pointsToMap.put(e.getKey(), new HashSet<>(e.getValue()));
            this.fieldToVarMap.clear();
            for(Map.Entry<ObjectNode, HashMap<SootField, Local>> e : other.fieldToVarMap.entrySet())
                this.fieldToVarMap.put(e.getKey(), new HashMap<>(e.getValue()));
            this.copyMap.clear();
            this.copyMap.putAll(other.copyMap);
        }

        public void union(DataState other){
            for(Local l : other.pointsToMap.keySet()){
                this.pointsToMap.computeIfAbsent(l, k -> new HashSet<>()).addAll(other.pointsToMap.get(l));
            }
            Set<ObjectNode> commonObjs = new HashSet<>(this.fieldToVarMap.keySet());
            commonObjs.retainAll(other.fieldToVarMap.keySet());
            this.fieldToVarMap.keySet().retainAll(commonObjs);
            for(ObjectNode obj : commonObjs){
                Map<SootField, Local> m1 = this.fieldToVarMap.get(obj);
                Map<SootField, Local> m2 = other.fieldToVarMap.get(obj);
                m1.keySet().retainAll(m2.keySet());
                m1.entrySet().removeIf(e -> !e.getValue().equals(m2.get(e.getKey())));
            }
            Set<Local> commonVars = new HashSet<>(this.copyMap.keySet());
            commonVars.retainAll(other.copyMap.keySet());
            this.copyMap.keySet().retainAll(commonVars);
            this.copyMap.entrySet().removeIf(e -> !e.getValue().equals(getRealVar(other.copyMap, e.getKey())));
        }

        public void removeVar(Local l){
            copyMap.remove(l);
            copyMap.values().removeIf(v -> v.equals(l));
            pointsToMap.remove(l);
            for(HashMap<SootField, Local> fMap : fieldToVarMap.values()){
                fMap.values().removeIf(val -> val.equals(l));
            }
        }

        public Local getRealVar(Local l) { return getRealVar(this.copyMap, l); }
        private Local getRealVar(Map<Local, Local> map, Local l){
            Local curr = l;
            Set<Local> visited = new HashSet<>();
            while(map.containsKey(curr)) {
                if(visited.contains(curr)) break;
                visited.add(curr);
                curr = map.get(curr);
            }
            return curr;
        }

        @Override public boolean equals(Object o){
            if(!(o instanceof DataState)) return false;
            DataState ds = (DataState) o;
            return pointsToMap.equals(ds.pointsToMap) && fieldToVarMap.equals(ds.fieldToVarMap) && copyMap.equals(ds.copyMap);
        }
    }
}
