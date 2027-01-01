import Middle.Inline.Hyd.Fast.Borrow
import Middle.Inline.Hyd.Fast.Round
import Middle.Inline.Hyd.Fast.Token
import PureVeir.Compiler.EmitFast

/-!
# The gate and the emitter with tables

The checks of pure-veir look up a declaration, a function or a type by a search in a list, and they compute the program, the reached names and the
table of the functions again at each use. Here are the same functions with hash tables, and with each of these computed once.

* `progC_csimp`, `progR_csimp`: a program with a table.
* `reachD_csimp`, `keep_csimp`, `bsOf_csimp`, `closedB_csimp`, `srcB_csimp`: the reached names.
* `fnTyB_csimp`, `typedRC_csimp`: the types of the emitted functions; `inlOK_csimp`: the check of the inline paths.
* `tableR_csimp`, `rcOutR_csimp`, `tagOutB_csimp`: the table of the emitted functions.
* `cntOf_csimp`, `emitR_csimp`: the counting passes, for which `PureVeir/Compiler/EmitFast.lean` has fast forms.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcMain.Live.Reu PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop PureVeir.Proof.RcTag

namespace Middle.Inline.Hyd.Fast

/-- `PureVeir.Compiler.sym`; the checker of the optimiser has another `sym`. -/
local notation "symB" => PureVeir.Compiler.sym

/-! ## Programs -/

/-- `progC` with a table. -/
def progCF (ds : List (Decl .impure)) : IProg :=
  let T := declTab ds
  { decl? := fun n => T[n]?, prim? := fun f => if f ∈ natPrimsC then impurePrims false f else none }

@[csimp] theorem progC_csimp : @progC = @progCF := by
  funext ds; simp only [progCF, declTab_get]; rfl

/-- `progR` with a table. -/
def progRF (dr : List (Decl .impure)) (ss : List Sk) : IProg :=
  let T := declTab (dr ++ ss.map semDecl)
  { decl? := fun n => T[n]?
    prim? := fun f => if f ∈ natPrimsC then impurePrims false f else (ss.find? fun s => semName s == f).map fun s => (skArity s, semF s) }

@[csimp] theorem progR_csimp : @progR = @progRF := by
  funext dr ss; simp only [progRF, declTab_get]; rfl

/-- `nodupS` with a set. -/
def nodupSF (l : List String) : Bool := nodupF l {}

@[csimp] theorem nodupS_csimp : @nodupS = @nodupSF := by
  funext l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [nodupS, ih, nodupSF, nodupSF, Bool.eq_iff_iff]
    simp [nodupF_iff]

/-! ## The reached names -/

/-- The references of the declaration of a name in a program. -/
def refsP (P : IProg) (f : Name) : List Name :=
  match P.decl? f with
  | some d => refsD d
  | none => []

/-- `reachL` with a set of the names in `don`. -/
def reachLF (P : IProg) : Nat → List Name → List Name → Std.HashSet Name → List Name
  | 0, _, don, _ => don
  | _ + 1, [], don, _ => don
  | n + 1, f :: fs, don, s => if s.contains f then reachLF P n fs don s else reachLF P n (refsP P f ++ fs) (f :: don) (s.insert f)

theorem reachLF_eq (ds : List (Decl .impure)) : ∀ (n : Nat) (fs don : List Name) (s : Std.HashSet Name),
    (∀ x, s.contains x = don.contains x) → reachLF (progC ds) n fs don s = reachL ds n fs don
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | n + 1, f :: fs, don, s, h => by
    rw [reachLF, reachL, h, reachLF_eq ds n fs don s h, reachLF_eq ds n _ (f :: don) (s.insert f) fun x => by
      rw [Std.HashSet.contains_insert, h, List.contains_cons, Bool.beq_comm]]
    rfl

/-- `reachD` with the program computed once. -/
def reachDF (root : Name) (ds : List (Decl .impure)) : List Name :=
  reachLF (progC ds) ((ds.map fun d => (refsD d).length).sum + 2) (List.cons root List.nil) List.nil {}

@[csimp] theorem reachD_csimp : @reachD = @reachDF := by
  funext root ds
  exact (reachLF_eq ds _ _ _ _ (by simp)).symm

/-- `keep` with a set. -/
def keepF (R : List Name) (ds : List (Decl .impure)) : List (Decl .impure) :=
  let S := Std.HashSet.ofList R
  ds.filter fun d => S.contains d.name

@[csimp] theorem keep_csimp : @keep = @keepF := by
  funext R ds; simp only [keepF, keep, Std.HashSet.contains_ofList]

/-- `bsOf` with the program computed once. -/
def bsOfF (R : List Name) (ds : List (Decl .impure)) : List Name :=
  let P := progC ds
  R.filter fun f => (P.decl? f).isNone

@[csimp] theorem bsOf_csimp : @bsOf = @bsOfF := rfl

def csOfF : List Name → List (Decl .impure) → List Name := unfolded% csOf []
@[csimp] theorem csOf_csimp : @csOf = @csOfF := rfl

def dsOfF : FVarId → List Name → List (Decl .impure) → List (Decl .impure) := unfolded% dsOf []
@[csimp] theorem dsOf_csimp : @dsOf = @dsOfF := rfl

/-- `closedB` with the program and the set computed once. -/
def closedBF (root : Name) (R : List Name) (ds : List (Decl .impure)) : Bool :=
  let P := progC ds
  let S := Std.HashSet.ofList R
  S.contains root && R.all fun f => (refsP P f).all fun g => S.contains g

@[csimp] theorem closedB_csimp : @closedB = @closedBF := by
  funext root R ds; simp only [closedBF, closedB, Std.HashSet.contains_ofList]; rfl

def srcBF : FVarId → Name → List (Decl .impure) → Bool := unfolded% srcB []
@[csimp] theorem srcB_csimp : @srcB = @srcBF := rfl

/-! ## The types of the emitted functions -/

/-- The type of a jump, with a function that finds the block of a label. -/
def jumpTyF (G : String → Option MTy) (B : String → Option MBlock) (l : String) (args : List MArg) : Bool :=
  match B l with
  | some b => argsTyB G args (b.args.map (·.2))
  | none => true

/-- `termTyB` with a function that finds the block of a label. -/
def termTyF (G : String → Option MTy) (B : String → Option MBlock) (rt : MTy) : MTerm → Bool
  | .ret (v, _) => decide (G v = some rt)
  | .br l args => jumpTyF G B l args
  | .condBr _ t ta e ea => jumpTyF G B t ta && jumpTyF G B e ea
  | .switch _ _ d cs => jumpTyF G B d List.nil && cs.all fun c => jumpTyF G B c.2 List.nil
  | .unreachable => true

theorem termTyF_eq (G : String → Option MTy) (bs : List MBlock) (rt : MTy) (t : MTerm) : termTyF G (blockOf bs) rt t = termTyB G bs rt t := by
  cases t <;> rfl

theorem blockOf_lookup (bs : List MBlock) (l : String) : (bs.map fun b => (b.label, b)).lookup l = blockOf bs l := by
  rw [← find?_map_lookup, List.find?_map, Option.map_map]
  show (blockOf bs l).map (fun b => b) = _
  cases blockOf bs l <;> rfl

/-- `fnTyB` with the types and the blocks in tables. -/
def fnTyBF (sg : Sigs) (fn : MFunc) : Bool :=
  let T := assocTab (gam fn)
  let L := assocTab (fn.blocks.map fun b => (b.label, b))
  let G := fun s => T[s]?
  (fn.blocks.all fun b => argsTyB G b.args (b.args.map (·.2)) && b.ops.toList.all (opTyB sg G) && termTyF G (fun l => L[l]?) fn.ret b.term) &&
    match fn.blocks with
    | b :: _ => decide (b.args.map (·.2) = fn.params)
    | [] => true

@[csimp] theorem fnTyB_csimp : @fnTyB = @fnTyBF := by
  funext sg fn
  have h : (fun l => (fn.blocks.map fun b => (b.label, b)).lookup l) = blockOf fn.blocks := funext (blockOf_lookup _)
  simp only [fnTyBF, fnTyB, assocTab_get, h, termTyF_eq]
  rfl

/-- The signatures of the externals. -/
def extTab : Std.HashMap ByteArray (List MTy × MTy) := assocTab (rtExterns.map fun e => (symB e.name, (e.params, e.ret)))

/-- `sgRC` for a table of the signatures of the functions. -/
def sgRCF (T : Std.HashMap ByteArray (List MTy × MTy)) (s : ByteArray) : Option (List MTy × MTy) :=
  match sgRt s with
  | some x => some x
  | none =>
    match T[s]? with
    | some x => some x
    | none => if s = symB "pg_unsupported" then some (List.nil, .ptr) else extTab[s]?

theorem sgRCF_eq (fns : List (ByteArray × Nat × MFunc)) :
    sgRCF (assocTab (fns.map fun q => (q.1, (q.2.2.params, q.2.2.ret)))) = sgRC fns := by
  funext s
  unfold sgRCF sgRC extTab
  simp only [assocTab_get, find?_lookup]
  cases sgRt s with
  | some x => rfl
  | none => cases fns.find? (fun q => q.1 == s) <;> rfl

/-- `typedRC` with the signatures in a table. -/
def typedRCF (fns : List (ByteArray × Nat × MFunc)) : Bool :=
  let T := assocTab (fns.map fun q => (q.1, (q.2.2.params, q.2.2.ret)))
  fns.all fun q => fnTyB (if q.2.2.name ∈ rtBodies then ⟨sgRt, true, ptrN fns⟩ else ⟨sgRCF T, false, fun _ => false⟩) q.2.2 &&
    decide (symB q.2.2.name = q.1) && (decide (q.2.2.params.length ≠ 1) || (decide (q.2.2.params = [.ptr]) && decide (q.2.2.ret = .ptr)))

@[csimp] theorem typedRC_csimp : @typedRC = @typedRCF := by
  funext fns; simp only [typedRCF, sgRCF_eq]; rfl

/-! ## The inline paths -/

/-- `inlOK` with sets. -/
def inlOKF (f : MFunc) : Bool :=
  let R := Std.HashSet.ofList (fnDecRes f)
  f.name != "pg_dec" && ((fnReads f).all fun s => !freshB s && !R.contains s) && ((fnTargets f).all fun s => !freshB s) &&
    (f.blocks.all fun b => !freshB b.label) && nodupF ((inlineDec f).blocks.map (·.label)) {}

@[csimp] theorem inlOK_csimp : @inlOK = @inlOKF := by
  funext f; simp only [inlOK, inlOKF, Std.HashSet.contains_ofList, nodupF_eq]

/-! ## The table of the emitted functions -/

/-- `tableR` with the program computed once. -/
def tableRF (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) : List (ByteArray × MFunc) :=
  let P := progR dr ss
  dr.map (fun d => (symB (mangle (nameStr d.name)), (match PureVeir.Compiler.compileDecl P {} d false with
    | .ok (fn, _) => some fn
    | .error _ => none).getD default)) ++
  (Cs.map (fun g => (symB (mangle (nameStr g) ++ "._clo"), cloLitN (mangle (nameStr g)) ((P.arity? g).getD 0))) ++
  ((symB "pg_apply_1", applyRCLit) ::
  (Bs.map (fun f => (symB (mangle (nameStr f)), (primLit f).getD default)) ++
  ss.map (fun s => (symB (mangle (nameStr (skName s))), skFn s)))))

@[csimp] theorem tableR_csimp : @tableR = @tableRF := rfl

def CsF : Cnt → Name → List Name := unfolded% Cnt.Cs [Cnt.R]
@[csimp] theorem Cs_csimp : @Cnt.Cs = @CsF := rfl
def BsF : Cnt → Name → List Name := unfolded% Cnt.Bs [Cnt.R]
@[csimp] theorem Bs_csimp : @Cnt.Bs = @BsF := rfl

def tableGRF : Name → Cnt → List (ByteArray × MFunc) := unfolded% tableGR []
@[csimp] theorem tableGR_csimp : @tableGR = @tableGRF := rfl

/-- `rcOutR` for the table `T` of the functions and the table `I` after `inlineDec`. -/
def rcOutT (T I : List (ByteArray × MFunc)) : Bool :=
  (T.all fun q => inlOK q.2) && typedRC (fueled 0 I) && I.all fun q => !q.2.blocks.isEmpty

/-- `rcOutR` with the table computed once. -/
def rcOutRF (root : Name) (X : Cnt) : Bool :=
  let T := tableGR root X
  rcOutT T (T.map fun q => (q.1, inlineDec q.2))

@[csimp] theorem rcOutR_csimp : @rcOutR = @rcOutRF := rfl

/-- `tagOutB` for the table `I` of the functions after `inlineDec`. -/
def tagOutT (on lp : Bool) (I : List (ByteArray × MFunc)) : Bool :=
  let L := loopT lp I
  let G := tagT on L
  loopOKT lp I && tagOKT on L && typedRC (fueled 0 G) && G.all fun q => !q.2.blocks.isEmpty

/-- `tagOutB` with the table computed once. -/
def tagOutBF (on lp : Bool) (X : Cnt) : Bool :=
  tagOutT on lp ((tableGR LcnfProof.PassB.mainName X).map fun q => (q.1, inlineDec q.2))

@[csimp] theorem tagOutB_csimp : @Middle.Inline.Tag.tagOutB = @tagOutBF := rfl

/-! ## The counting passes -/

open RC (memoP memoP_eq)

/-- The programs of the counting passes. -/
structure Passes where
  /-- the declarations that are reached -/
  Ds : List (Decl .impure)
  /-- after the reuse of memory, and the reset and reuse functions -/
  r1 : IProg × List (Nat × Option Nat)
  /-- the borrow signature, in a table -/
  S : FTab
  /-- after the insertion of the counts and the masks, with the self tail calls marked (`tailProg`), and the masked resets -/
  r3 : IProg × List (Nat × Nat)

/-- The passes that `cntOf` and `emitR` have in common, each once. -/
def passesF (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) : Passes :=
  let Ds := dsOf e (reachD root ds) ds
  let r1 := RCB.rrProg (progC Ds) (List.cons root List.nil) false K.rrd
  let roots := List.cons root List.nil ++ r1.2.map shNm
  let fs := RCB.reach r1.1 roots
  let S := inferT r1.1 roots fs K.projB
  let P2 := memoP (rcProgBT r1.1 S true K.projB) fs
  let r3 := if K.mask && !K.rrd.d then RCB.rmProg P2 fs else (P2, List.nil)
  { Ds, r1, S, r3 := (memoP (RCB.tailProg r3.1) fs, r3.2) }

/-- `cntOf` from the passes. -/
def cntP (K : Kd) (q : Passes) : Cnt :=
  let P1 := q.r1.1
  let r3 := q.r3
  let T := q.S
  let dr := q.Ds.filterMap fun d => r3.1.decl? d.name
  let used := dr.flatMap refsD
  let U := Std.HashSet.ofList used
  let sk := skL K.rrd q.r1.2 r3.2
  let ss := sk.filter fun s => U.contains (skName s)
  let rd := ss.filterMap fun s => r3.1.decl? (skName s)
  { dr, rd, ss, sk
    mok := r3.2.all fun q => q.2 != 0
    no := (used.filter fun f => (r3.1.decl? f).isNone).eraseDups
    fl := (q.Ds.filterMap fun d => (P1.decl? d.name).map fun d1 => (d.name,
        let g := T[d.name]?
        d1.params.toList.zipIdx.map fun (p, i) => RCB.isObjParam p && ownedF g i)) ++
      ss.filterMap fun | .reuseD t n => some (RCB.reuseName t n, List.replicate (n + 1) true) | _ => none
    ys := q.Ds.filterMap fun d => (P1.decl? d.name).map fun d1 =>
        (d.name, match d1.value with | .code b => RCB.borVars K.projB (T[d.name]?.toList.map fun l => (d.name, l)) d.name d1 b | _ => List.nil) }

/-- `borVars` reads only the flags of the function. -/
theorem borVars_congr {S S' : RCB.Sig} {f : Name} (h : S.flags f = S'.flags f) (b : Bool) (d : Decl .impure) (c : Code .impure) :
    RCB.borVars b S f d c = RCB.borVars b S' f d c := by
  have h' : ∀ i, S.owned f i = S'.owned f i := fun i => by unfold RCB.Sig.owned; rw [h]
  unfold RCB.borVars; simp only [h']

theorem cntOf_passes (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) : cntOf e root ds K = cntP K (passesF e root ds K) := by
  have h1 : ∀ (P : IProg) (S : RCB.Sig) (f : Name), ((P.decl? f).map fun d1 => (f, d1.params.toList.zipIdx.map fun (p, i) => RCB.isObjParam p && ownedF (S.flags f) i)) =
      (P.decl? f).map fun _ => (f, (RCB.paramFlagsB P S f).getD List.nil) := by
    intro P S f
    unfold RCB.paramFlagsB
    cases P.decl? f <;> rfl
  have h2 : ∀ (b : Bool) (S : RCB.Sig) (f : Name) (d : Decl .impure) (c : Code .impure),
      RCB.borVars b ((S.flags f).toList.map fun l => (f, l)) f d c = RCB.borVars b S f d c := by
    intro b S f d c
    refine borVars_congr ?_ b d c
    cases h : S.flags f with
    | none => rfl
    | some l => simp [RCB.Sig.flags]
  have h3 : ∀ (P : IProg) (r : List Name) (b : Bool) (f : Name), (inferT P r (RCB.reach P r) b)[f]? = (RCB.inferBorrow P r b).flags f :=
    fun P r b => congrFun (inferT_get P r b)
  simp only [cntP, passesF, memoP_eq, rcProgBT_eq _ _ _ (inferT_get _ _ _), h3, h1, h2, Std.HashSet.contains_ofList]
  rfl

/-- `emitR` from the passes. -/
def emitP (root : Name) (K : Kd) (q : Passes) : Except CompileError Compiled := do
  let P1 := q.r1.1
  let C ← compileProg q.r3.1 (List.cons root List.nil) false
  let apply ← applyFnRC P1
  let mut mine : List MFunc := List.nil
  for sh in q.r1.2 do
    match sh with
    | (n, none) => mine := (← resetFn P1 n) :: mine
    | (n, some t) => mine := (← if K.rrd.d then reuseFnD P1 t n else reuseFn P1 t n false) :: mine
  for (n, M) in q.r3.2 do
    mine := (← resetMFn P1 n M) :: mine
  let funcs := C.module.funcs.map fun f =>
    if f.name == "pg_apply_1" then apply
    else match mine.find? (·.name == f.name) with
      | some g => g
      | none => f
  let funcs := funcs ++ List.cons (← incFn P1) (List.cons (← decFnN P1) (List.cons freeExtern (List.cons freeBigExtern List.nil)))
  return { C with module := { funcs := funcs.map inlineDec } }

theorem emitR_passes (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) : emitR e root ds K = emitP root K (passesF e root ds K) := by
  have h : (shNm : Nat × Option Nat → Name) = fun | (n, none) => RCB.resetName n | (n, some t) => RCB.reuseName t n := by
    funext ⟨n, t⟩; cases t <;> rfl
  obtain ⟨mask, ⟨rrd, jp⟩, projB⟩ := K
  simp only [emitR, compileProgRCBR, emitP, passesF, memoP_eq, rcProgBT_eq _ _ _ (inferT_get _ _ _), h]
  cases rrd <;> cases mask <;>
    simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, ite_true, ite_false, Bool.false_eq_true, List.append_nil]
  all_goals
    generalize RCB.rrProg _ _ _ _ = r
    rfl

def cntOfF (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) : Cnt := cntP K (passesF e root ds K)
@[csimp] theorem cntOf_csimp : @cntOf = @cntOfF := by funext e root ds K; exact cntOf_passes e root ds K

def emitRF (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) : Except CompileError Compiled := emitP root K (passesF e root ds K)
@[csimp] theorem emitR_csimp : @emitR = @emitRF := by funext e root ds K; exact emitR_passes e root ds K

end Middle.Inline.Hyd.Fast
