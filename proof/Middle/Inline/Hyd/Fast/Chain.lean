import Middle.ComposeK.Iface15.Runs
import Middle.Inline.Hyd.Fast.Const
import Middle.Inline.Hyd.Fast.Scope
import Middle.Inline.Hyd.Fast.Tab
import Middle.Inline.Hyd.Fast.UncEnv

/-!
# The λpure passes P1–P5 and their checks in almost linear time

`chainChecksB ds` computes the programs `d1 ds`, …, `d4 ds` again for each of its five parts, and `m4Ds ds` computes them once more. Some of the parts
are quadratic or cubic by themselves:

* `arityGDs` selects the constants again for each declaration: `arityGDs_csimp`; the selection runs the interpreter on each: `selK_csimp` in `Const.lean`;
* `deadOK` looks up the type of each variable in a list, twice: `deadOK_csimp`;
* `eIter` always runs a round for each declaration: `eIter_csimp` stops at the first round that changes nothing;
* a declaration is looked up in the list of all declarations: `knownDs_csimp`, `noSelfCallDs3_csimp`, `deadDs_csimp`, `deadOKDs_csimp`, and `progP_csimp` in
  `Tab.lean`.

`chainRun ds` is the result of the check and the passes with each program computed once: `chainRun_eq`.
-/

open Lean Lean.Compiler.LCNF
open Middle.M4 Middle.Known.Wf Middle.Uncurry.Wf Middle.Dead.Wf Middle.Glob.Wf
open PureVeir.Proof PureVeir.Compiler E2E.NatW

namespace Middle.Inline.Hyd.Fast

/-! ## Association lists -/

/-- An association list as a table; the first pair of a key counts. -/
def assocTab {α β : Type} [BEq α] [Hashable α] (l : List (α × β)) : Std.HashMap α β :=
  l.foldl (fun T q => T.insertIfNew q.1 q.2) {}

theorem foldl_assocTab {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (x : α) :
    ∀ (l : List (α × β)) (T : Std.HashMap α β),
      (l.foldl (fun T q => T.insertIfNew q.1 q.2) T)[x]? = T[x]?.or (l.lookup x)
  | [], T => by simp
  | (k, v) :: l, T => by
    rw [List.foldl_cons, foldl_assocTab x l, Std.HashMap.getElem?_insertIfNew, List.lookup_cons]
    by_cases h : k = x
    · subst h
      cases hT : T[k]? with
      | none => simp_all
      | some w =>
        have : k ∈ T := by rw [Std.HashMap.mem_iff_isSome_getElem?, hT]; rfl
        simp [this]
    · have h' : (x == k) = false := by simpa using fun e => h e.symm
      simp [h, h']

theorem assocTab_get {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (l : List (α × β)) (x : α) :
    (assocTab l)[x]? = l.lookup x := by
  simp [assocTab, foldl_assocTab]

/-! ## P1: known calls -/

/-- `knownDs` with a table. -/
def knownDsF (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let P := progPF (fun _ => none) ds
  ds.map (Middle.Known.knownDecl fun f => P.arity? f)

@[csimp] theorem knownDs_csimp : @Middle.Known.knownDs = @knownDsF := by
  funext ds; simp only [knownDsF, progPF_eq]; rfl

/-- `noSelfCallDs3` with a table. -/
def noSelfCallDs3F (ds : Array (Decl .impure)) : Bool :=
  let P := progPF (fun _ => none) ds
  ds.toList.all (selfOK3 fun f => P.arity? f)

@[csimp] theorem noSelfCallDs3_csimp : @noSelfCallDs3 = @noSelfCallDs3F := by
  funext ds; simp only [noSelfCallDs3F, progPF_eq]; rfl

/-! ## P4: dead lets -/

/-- `dropOf` for a table `T` of the declarations. -/
def dropT (T : Std.HashMap Name (Decl .impure)) : LetValue .impure → Bool :=
  Middle.Dead.dropV fun f => match T[f]? with
    | none => true
    | some d => match d.value with
      | .code b => Middle.Dead.flatC (fun f => (T[f]?).isSome) b
      | .extern _ => true

theorem dropT_eq (ds : Array (Decl .impure)) : dropT (declTab ds.toList) = Middle.Dead.dropOf ds := by
  unfold dropT Middle.Dead.dropOf
  congr 1
  funext f
  simp only [declTab_get, Array.find?_toList]
  rfl

/-- `deadDs` with a table. -/
def deadDsF (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let T := declTab ds.toList
  ds.map (Middle.Dead.deadDecl (dropT T))

@[csimp] theorem deadDs_csimp : @Middle.Dead.deadDs = @deadDsF := by
  funext ds; simp only [deadDsF, dropT_eq]; rfl

/-- `deadOK` with the types of the variables in tables. -/
def deadOKF (dr : LetValue .impure → Bool) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b =>
    let b0 := wrapC b
    let b1 := wrapC (Middle.Dead.deadC dr b)
    (hasSelfTail d.name b1 == hasSelfTail d.name b0) &&
      (match d.params.toList.mapM (fun p => rtyOf p.type) with
       | .ok tys =>
         let ps := d.params.toList.map (·.fvarId)
         let T1 := assocTab (ps.zip tys ++ ctxList b1)
         let T0 := assocTab (ps.zip tys ++ ctxList b0)
         (ps ++ varsC b1).all fun y => decide (T1[y]? = T0[y]?)
       | .error _ => true)
  | .extern _ => true

@[csimp] theorem deadOK_csimp : @deadOK = @deadOKF := by
  funext dr d
  simp only [deadOK, deadOKF, declCtxP, assocTab_get]
  rfl

/-- `deadOKDs` with a table. -/
def deadOKDsF (ds : Array (Decl .impure)) : Bool :=
  let T := declTab ds.toList
  ds.toList.all (deadOK (dropT T))

@[csimp] theorem deadOKDs_csimp : @deadOKDs = @deadOKDsF := by
  funext ds; simp only [deadOKDsF, dropT_eq]; rfl

/-! ## P3: specialization -/

/-- `p3CondB` with the program and the table of the specializations computed once. -/
def p3CondBF (ds : Array (Decl .impure)) : Bool :=
  let P := progPF PB ds
  let S := Uncurry.stabOfP PB true ds
  namesP2 (wrapDs ds ++ S.map fun e => nmDecl (Middle.Uncurry.specName e.1)) &&
    ds.toList.all (Uncurry.WfC.selfOKS P S) &&
    (Middle.Uncurry.specDecls P S).all (Uncurry.WfC.selfOKS2 P S) &&
    S.all fun e => match P.decl? e.1 with
      | some d => Uncurry.WfC.loopOKD (wrapDecl d)
      | none => true

@[csimp] theorem p3CondB_csimp : @p3CondB = @p3CondBF := by
  funext ds
  simp only [p3CondBF, progPF_eq, decl?_PU]
  rfl

/-! ## P5: constants as shared values -/

/-- `kOfP` with a table. -/
def kOfPF (pr : Prims) (ds : Array (Decl .impure)) : List Name :=
  let P := progPF pr ds
  Middle.Glob.selK P (ds.toList.map (·.name))

@[csimp] theorem kOfP_csimp : @Glob.kOfP = @kOfPF := by
  funext pr ds; simp only [kOfPF, progPF_eq]; rfl

/-- `arityGDs` with the constants selected once. -/
def arityGDsF (ds : Array (Decl .impure)) : Bool :=
  let k := (Glob.kOfP PB ds).length
  ds.toList.all fun d => decide (d.params.size + k < 2 ^ 16)

@[csimp] theorem arityGDs_csimp : @arityGDs = @arityGDsF := rfl

/-- `n` rounds of `eStep` from `E`, or fewer if a round changes nothing. -/
def eGo (ds : Array (Decl .impure)) (K : List Name) : Nat → List Name → List Name
  | 0, E => E
  | n + 1, E => let E' := Middle.Glob.eStep ds K E; if E' == E then E else eGo ds K n E'

theorem eGo_eq (ds : Array (Decl .impure)) (K : List Name) : ∀ (n : Nat) (E : List Name),
    eGo ds K n E = (Middle.Glob.eStep ds K)^[n] E
  | 0, _ => rfl
  | n + 1, E => by
    simp only [eGo, Function.iterate_succ_apply]
    split
    · next h =>
      have h := eq_of_beq h
      rw [h, Function.iterate_fixed h]
    · exact eGo_eq ds K n _

theorem eIter_iterate (ds : Array (Decl .impure)) (K : List Name) : ∀ n : Nat,
    Middle.Glob.eIter ds K n = (Middle.Glob.eStep ds K)^[n] []
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', ← eIter_iterate ds K n]; rfl

/-- `eIter` that stops at the first round that changes nothing. -/
def eIterF (ds : Array (Decl .impure)) (K : List Name) (n : Nat) : List Name := eGo ds K n List.nil

@[csimp] theorem eIter_csimp : @Middle.Glob.eIter = @eIterF := by
  funext ds K n; rw [eIterF, eGo_eq, eIter_iterate]

/-- `globDsP` with the constants and the declarations that read them computed once. -/
def globDsPF (pr : Prims) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  if Middle.Glob.okB ds then
    let K := Glob.kOfP pr ds
    let E := Middle.Glob.eIter ds K (ds.size + 1)
    let E := if Middle.Glob.eClosed ds K E then E else ds.toList.map (·.name)
    ds.map (Middle.Glob.gDecl K E)
  else ds

@[csimp] theorem globDsP_csimp : @Glob.globDsP = @globDsPF := rfl

/-! ## The checks and the passes together -/

/-- `uncurryDsP` as Lean compiles it here, with the table of the program. -/
def uncurryDsPF (pr : Prims) (spec : Bool) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let P := progPF pr ds
  let S := if spec then (Middle.Uncurry.closeCands P ds.size (ds.toList.filterMap Middle.Uncurry.candOf)).filter (Middle.Uncurry.validEntry P) else []
  ds.map (Middle.Uncurry.trDecl P S) ++ ((Middle.Uncurry.specDecls P S).map (Middle.Uncurry.trDecl P S)).toArray

@[csimp] theorem uncurryDsP_csimp : @Uncurry.uncurryDsP = @uncurryDsPF := by
  funext pr spec ds; simp only [uncurryDsPF, progPF_eq]; rfl

/-- `stabOfP` as Lean compiles it here. -/
def stabOfPF (pr : Prims) (spec : Bool) (ds : Array (Decl .impure)) : Middle.Uncurry.STab :=
  if spec then
    let P := progPF pr ds
    (Middle.Uncurry.closeCands P ds.size (ds.toList.filterMap Middle.Uncurry.candOf)).filter (Middle.Uncurry.validEntry P)
  else []

@[csimp] theorem stabOfP_csimp : @Uncurry.stabOfP = @stabOfPF := by
  funext pr spec ds; simp only [stabOfPF, progPF_eq]; rfl

/-- `noBadCallDs3` with a table. -/
def noBadCallDs3F (ds : Array (Decl .impure)) : Bool :=
  let P := progPF PB ds
  ds.toList.all (selfOKU3 P)

@[csimp] theorem noBadCallDs3_csimp : @noBadCallDs3 = @noBadCallDs3F := by
  funext ds; simp only [noBadCallDs3F, progPF_eq]; rfl

/-- **The check before P1–P5 and the passes**, with each intermediate program computed once; none if the check fails. -/
def chainRun (ds : Array (Decl .impure)) : Option (Array (Decl .impure)) :=
  if noSelfCallDs3 ds then
    let a1 := Middle.Known.knownDs ds
    if noBadCallDs3 a1 then
      let a2 := Uncurry.uncurryDsP PB false a1
      if p3CondBF a2 then
        let a3 := Uncurry.uncurryDsP PB true a2
        if deadOKDs a3 then
          let a4 := Middle.Dead.deadDs a3
          if arityGDs a4 then some (Glob.globDsP PB a4) else none
        else none
      else none
    else none
  else none

theorem chainRun_eq (ds : Array (Decl .impure)) :
    chainRun ds = if Middle.ComposeK.chainChecksB ds then some (m4Ds ds) else none := by
  rw [chainRun, ← p3CondB_csimp]
  show (if noSelfCallDs3 ds then if noBadCallDs3 (d1 ds) then if p3CondB (d2 ds) then if deadOKDs (d3 ds) then
    if arityGDs (d4 ds) then some (m4Ds ds) else none else none else none else none else none) = _
  rw [Middle.ComposeK.chainChecksB]
  cases noSelfCallDs3 ds <;> cases noBadCallDs3 (d1 ds) <;> cases p3CondB (d2 ds) <;> cases deadOKDs (d3 ds) <;>
    cases arityGDs (d4 ds) <;> rfl

/-- `chainChecksB` with each program computed once. -/
def chainChecksBF (ds : Array (Decl .impure)) : Bool := (chainRun ds).isSome

@[csimp] theorem chainChecksB_csimp : @Middle.ComposeK.chainChecksB = @chainChecksBF := by
  funext ds
  rw [chainChecksBF, chainRun_eq]
  cases Middle.ComposeK.chainChecksB ds <;> rfl

/-- `m4Ds` as Lean compiles it here. -/
def m4DsF (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  Glob.globDsP PB (Middle.Dead.deadDs (Uncurry.uncurryDsP PB true (Uncurry.uncurryDsP PB false (Middle.Known.knownDs ds))))

@[csimp] theorem m4Ds_csimp : @m4Ds = @m4DsF := rfl

end Middle.Inline.Hyd.Fast
