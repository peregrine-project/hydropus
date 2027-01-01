import PureVeir.Proof.ArrFront.USz

/-!
# Array functions with list code, replaced by the builtins

The front's λpure program has the array functions as declarations with their code on lists: there an array is the object of the constructor
`Array.mk` with one field, the list of its elements. pure-veir's source program has builtins for the same functions, on the same objects with
other constructor names (`arrI`). This file relates the two programs.

* `Ren`: a renaming of functions (`fn`, an array function to its builtin) and of constructors (`ct`).
* `Ren.val`: **the relation between the values**. It is a function: it renames the constructors of objects, the functions of closures and the
  code of join points. So "array value = list of values" is an equation, `Ren.arr` (`Rel.lean`), and no types are needed.
* `Sim`: the premises on the two programs. A declaration is kept, with its code renamed, or it is an *entry*: then the renamed function must
  compute, on related values, whatever the declaration computes.
* `sim_call`: a run of the first program is a run of the second one, on related values.

The proof follows `PureVeir.Proof.ArrFront.USz.sim_aux`.
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

namespace Middle.Inline.Arr

/-- A renaming of functions and of constructors. -/
structure Ren where
  /-- The new name of a function. -/
  fn : Name → Name
  /-- The new name of a constructor. -/
  ct : Name → Name

namespace Ren

variable (r : Ren)

/-- The constructor with its new name: the tag and the sizes stay. -/
def info (i : CtorInfo) : CtorInfo := { i with name := r.ct i.name }

/-! ## The renamed program -/

def letV : LetValue .impure → LetValue .impure
  | .ctor i args h => .ctor (r.info i) args h
  | .fap f args h => .fap (r.fn f) args h
  | .pap f args h => .pap (r.fn f) args h
  | v => v

def fd (d : FunDecl .impure) (c : Code .impure) : FunDecl .impure := .mk d.fvarId d.binderName d.params d.type c

/-- The renaming on code. -/
def code : Code .impure → Code .impure
  | .let d k => .let { d with value := r.letV d.value } (code k)
  | .jp d k => .jp (fd d (code d.value)) (code k)
  | .cases cs => .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => RC.altWith a (code a.getCode)))
  | .uset x i y k h => .uset x i y (code k) h
  | .sset x i off y ty k h => .sset x i off y ty (code k) h
  | .inc x n c p k h => .inc x n c p (code k) h
  | .dec x n c p o k h => .dec x n c p o (code k) h
  | c => c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

def decl (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with | .code b => .code (r.code b) | v => v }

/-! ## The values -/

mutual
  /-- **The value in the second program.** -/
  def val : IVal → IVal
    | .erased => .erased
    | .num n => .num n
    | .str s => .str s
    | .ctor i os sc => .ctor (r.info i) (vals os) sc
    | .pap g us => .pap (r.fn g) (vals us)
    | .jp env ps b => .jp (valE env) ps (r.code b)
  def vals : List IVal → List IVal
    | [] => []
    | v :: vs => val v :: vals vs
  def valE : List (FVarId × IVal) → List (FVarId × IVal)
    | [] => []
    | p :: ρ => valQ p :: valE ρ
  def valQ : FVarId × IVal → FVarId × IVal
    | (x, v) => (x, val v)
end

theorem vals_eq (vs : List IVal) : r.vals vs = vs.map r.val := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [vals, ih]

abbrev env (ρ : IEnv) : IEnv := ρ.map fun p => (p.1, r.val p.2)

theorem valE_eq (ρ : IEnv) : r.valE ρ = r.env ρ := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih => obtain ⟨x, v⟩ := p; simp [valE, valQ, ih]

@[simp] theorem val_num (n : Nat) : r.val (.num n) = .num n := by simp [val]
@[simp] theorem val_str (s : String) : r.val (.str s) = .str s := by simp [val]
@[simp] theorem val_erased : r.val .erased = .erased := by simp [val]
@[simp] theorem val_ctor (i : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) :
    r.val (.ctor i os sc) = .ctor (r.info i) (os.map r.val) sc := by simp [val, vals_eq]
@[simp] theorem val_pap (g : Name) (us : List IVal) : r.val (.pap g us) = .pap (r.fn g) (us.map r.val) := by
  simp [val, vals_eq]
@[simp] theorem val_jp (ρ : IEnv) (ps : List FVarId) (b : Code .impure) :
    r.val (.jp ρ ps b) = .jp (r.env ρ) ps (r.code b) := by simp [val, valE_eq]

theorem find_env (ρ : IEnv) (x : FVarId) : IEnv.find? (r.env ρ) x = (IEnv.find? ρ x).map r.val := by
  unfold IEnv.find?
  rw [List.find?_map, Option.map_map, Option.map_map]
  rfl

theorem bind_env (ρ : IEnv) (ps : List FVarId) (vs : List IVal) :
    r.env (bindParams ρ ps vs) = bindParams (r.env ρ) ps (vs.map r.val) := by
  simp only [env, bindParams, List.map_append, List.map_reverse]
  congr 2
  induction ps generalizing vs with
  | nil => rfl
  | cons p ps ih => cases vs with
    | nil => rfl
    | cons v vs => simp [ih]

theorem argVals_env {ρ : IEnv} {args : Array (Arg .impure)} {vs : List IVal} (h : argVals ρ args = .ok vs) :
    argVals (r.env ρ) args = .ok (vs.map r.val) := by
  unfold argVals at h ⊢
  generalize args.toList = l at h
  induction l generalizing vs with
  | nil => rw [List.mapM_nil] at h ⊢; cases h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h ⊢
    obtain ⟨v, h1, h⟩ := RCPass.Res.bind_eq_ok' h
    obtain ⟨ws, h2, h⟩ := RCPass.Res.bind_eq_ok' h
    cases h
    have key : argVal (r.env ρ) a = .ok (r.val v) := by
      cases a with
      | fvar x => simp only [argVal, find_env]; rw [ofOption_ok h1]; rfl
      | erased => cases h1; simp [argVal]
      | type t => cases h1; simp [argVal]
    rw [key, Res.bind_ok, ih h2, Res.bind_ok]; rfl

theorem tagOf_val (v : IVal) : tagOf (r.val v) = tagOf v := by cases v <;> simp [tagOf, info]

theorem scalarAt_val {v : Option IVal} {k : Nat} {w : IVal} (h : scalarAt v k = .ok w) :
    scalarAt (v.map r.val) k = .ok (r.val w) := by
  unfold scalarAt at h
  split at h
  · have := ofOption_ok h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 this
    simp only [Option.map_some, val_ctor, scalarAt, hp, val_num]; rfl
  · cases h

theorem setScalar_val {ρ ρ' : IEnv} {x y : FVarId} {k : Nat} (h : setScalar ρ x y k = .ok ρ') :
    setScalar (r.env ρ) x y k = .ok (r.env ρ') := by
  unfold setScalar at h
  split at h
  · rename_i i objs sc m hx hy
    cases h
    simp [setScalar, find_env, hx, hy]
  · cases h

theorem altForTag_ren (alts : List (Alt .impure)) (t : Nat) :
    altForTag (alts.map fun a => RC.altWith a (r.code a.getCode)) t = (altForTag alts t).map r.code := by
  unfold altForTag
  refine RCPass.orElse_findSome_map _ _ _ _ _ ?_ ?_
  · intro a; cases a with
    | ctorAlt i c h => simp only [RC.altWith, Alt.getCode]; split <;> rfl
    | _ => rfl
  · intro a; cases a <;> rfl

theorem fd_value (d : FunDecl .impure) (c : Code .impure) : (fd d c).value = c := by cases d; rfl
theorem fd_id (d : FunDecl .impure) (c : Code .impure) : (fd d c).fvarId = d.fvarId := by cases d; rfl
theorem fd_params (d : FunDecl .impure) (c : Code .impure) : jpParams (fd d c) = jpParams d := by cases d; rfl
theorem decl_params (d : Decl .impure) : declParams (r.decl d) = declParams d := rfl
theorem decl_size (d : Decl .impure) : (r.decl d).params.size = d.params.size := rfl

end Ren

/-! ## The simulation -/

/-- `g` computes in `Q'`, within `C` steps, whatever `f` computes in `Q`, on related values. -/
def Computes (r : Ren) (Q Q' : IProg) (C : Nat) (f g : Name) : Prop :=
  ∀ n vs w, callDecl Q n f vs = .ok w → callDecl Q' C g (vs.map r.val) = .ok (r.val w)

/-- **The premises on the two programs.** `C` bounds the steps of a builtin. -/
structure Sim (r : Ren) (Q Q' : IProg) (C : Nat) : Prop where
  /-- The numbers of parameters agree. -/
  arity : ∀ f ar, Q.arity? f = some ar → Q'.arity? (r.fn f) = some ar
  /-- A declaration is kept, or it is an entry. -/
  decl : ∀ f d, Q.decl? f = some d → (r.fn f = f ∧ Q'.decl? f = some (r.decl d)) ∨ Computes r Q Q' C f (r.fn f)
  /-- A builtin is one of the second program. -/
  prim : ∀ f, Q.decl? f = none → Computes r Q Q' C f (r.fn f)

variable {r : Ren} {Q Q' : IProg} {C : Nat}

theorem sim_aux (hS : Sim r Q Q' C) : ∀ n,
    (∀ ρ c v, evalCode Q n ρ c = .ok v → evalCode Q' (C + n) (r.env ρ) (r.code c) = .ok (r.val v)) ∧
    (∀ ρ l v, evalLet Q n ρ l = .ok v → evalLet Q' (C + n) (r.env ρ) (r.letV l) = .ok (r.val v)) ∧
    (∀ f vs v, callDecl Q n f vs = .ok v → callDecl Q' (C + n) (r.fn f) (vs.map r.val) = .ok (r.val v)) ∧
    (∀ u vs v, applyVal Q n u vs = .ok v → applyVal Q' (C + n) (r.val u) (vs.map r.val) = .ok (r.val v)) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c v h
      show evalCode Q' (C + n + 1) (r.env ρ) (r.code c) = _
      cases c with
      | «let» d k =>
        rw [evalCode_let] at h
        obtain ⟨a, ha, hk⟩ := RCPass.Res.bind_eq_ok' h
        rw [Ren.code, evalCode_let, ihL _ _ _ ha, Res.bind_ok]
        exact ihC _ _ _ hk
      | jp d k =>
        rw [evalCode_jp] at h
        rw [Ren.code, evalCode_jp, Ren.fd_value, Ren.fd_id, Ren.fd_params, ← Ren.val_jp]
        exact ihC _ _ _ h
      | jmp j args =>
        rw [evalCode_jmp] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [show r.code (.jmp j args) = .jmp j args by rw [Ren.code] <;> simp, evalCode_jmp, r.argVals_env hvs, Res.bind_ok,
          Ren.find_env]
        revert hb
        cases hj : IEnv.find? ρ j with
        | none => intro hb; cases hb
        | some w =>
          cases w with
          | jp ρ' ps body =>
            intro hb
            simp only [Option.map_some, Ren.val_jp, List.length_map] at hb ⊢
            split at hb
            · rw [ite_eq_left ‹_›, ← Ren.bind_env]; exact ihC _ _ _ hb
            · cases hb
          | _ => intro hb; cases hb
      | cases cs =>
        rw [evalCode_cases] at h
        have e1 : (cs.alts.attach.map fun (x : {a // a ∈ cs.alts}) => RC.altWith x.1 (r.code x.1.getCode)).toList =
            cs.alts.toList.map fun a => RC.altWith a (r.code a.getCode) := by simp
        rw [Ren.code, evalCode_cases, RCPass.updateAlts_discr, RCPass.updateAlts_alts, e1, Ren.find_env]
        have e2 : ((IEnv.find? ρ cs.discr).map r.val).bind tagOf = (IEnv.find? ρ cs.discr).bind tagOf := by
          cases IEnv.find? ρ cs.discr with
          | none => rfl
          | some w => exact r.tagOf_val w
        rw [e2]
        revert h
        cases (IEnv.find? ρ cs.discr).bind tagOf with
        | none => intro h; cases h
        | some t =>
          simp only [Ren.altForTag_ren]
          cases altForTag cs.alts.toList t with
          | none => intro h; cases h
          | some code => exact ihC _ _ _
      | «return» x =>
        rw [evalCode_return] at h
        rw [show r.code (.return x) = .return x by rw [Ren.code] <;> simp, evalCode_return, Ren.find_env, ofOption_ok h]; rfl
      | uset x i y k =>
        rw [evalCode_uset] at h
        obtain ⟨ρ', h1, h2⟩ := RCPass.Res.bind_eq_ok' h
        rw [Ren.code, evalCode_uset, r.setScalar_val h1, Res.bind_ok]
        exact ihC _ _ _ h2
      | sset x i off y ty k =>
        rw [evalCode_sset] at h
        obtain ⟨ρ', h1, h2⟩ := RCPass.Res.bind_eq_ok' h
        rw [Ren.code, evalCode_sset, r.setScalar_val h1, Res.bind_ok]
        exact ihC _ _ _ h2
      | inc x m c p k => rw [evalCode_inc] at h; rw [Ren.code, evalCode_inc]; exact ihC _ _ _ h
      | dec x m c p o k => rw [evalCode_dec] at h; rw [Ren.code, evalCode_dec]; exact ihC _ _ _ h
      | _ => simp [evalCode] at h
    · intro ρ l v h
      show evalLet Q' (C + n + 1) (r.env ρ) (r.letV l) = _
      cases l with
      | lit l =>
        rw [Impure.evalLet_lit] at h; cases h
        cases l <;> simp [Ren.letV, Impure.evalLet_lit, litVal]
      | erased => rw [Impure.evalLet_erased] at h; cases h; rw [Ren.letV, Impure.evalLet_erased] <;> simp
      | ctor i args =>
        rw [Impure.evalLet_ctor] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [show r.letV (.ctor i args) = .ctor (r.info i) args from rfl, Impure.evalLet_ctor, r.argVals_env hvs, Res.bind_ok,
          List.length_map]
        split at hb
        · cases hb
          rw [Ren.val_ctor]
          exact ite_eq_left (by assumption)
        · cases hb
      | oproj i x =>
        rw [Impure.evalLet_oproj] at h
        rw [show r.letV (.oproj i x) = .oproj i x from rfl, Impure.evalLet_oproj, Ren.find_env]
        revert h
        cases IEnv.find? ρ x with
        | none => intro h; cases h
        | some w =>
          cases w with
          | ctor ci os sc =>
            intro h
            simp only [Option.map_some, Ren.val_ctor, List.getElem?_map, ofOption_ok h]; rfl
          | _ => intro h; cases h
      | uproj i x =>
        rw [Impure.evalLet_uproj] at h
        rw [show r.letV (.uproj i x) = .uproj i x from rfl, Impure.evalLet_uproj, Ren.find_env]; exact r.scalarAt_val h
      | sproj m off x =>
        rw [Impure.evalLet_sproj] at h
        rw [show r.letV (.sproj m off x) = .sproj m off x from rfl, Impure.evalLet_sproj, Ren.find_env]; exact r.scalarAt_val h
      | fap f args =>
        rw [Impure.evalLet_fap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [show r.letV (.fap f args) = .fap (r.fn f) args from rfl, Impure.evalLet_fap, r.argVals_env hvs, Res.bind_ok]
        exact ihD _ _ _ hb
      | pap f args =>
        rw [Impure.evalLet_pap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [show r.letV (.pap f args) = .pap (r.fn f) args from rfl, Impure.evalLet_pap, r.argVals_env hvs, Res.bind_ok]
        revert hb
        cases ha : Q.arity? f with
        | none => intro hb; cases hb
        | some ar =>
          intro hb
          simp only [hS.arity _ _ ha, List.length_map] at hb ⊢
          split at hb
          · cases hb; rw [ite_eq_left ‹_›, Ren.val_pap]
          · cases hb
      | fvar f args =>
        rw [Impure.evalLet_fvar] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [show r.letV (.fvar f args) = .fvar f args from rfl, Impure.evalLet_fvar, r.argVals_env hvs, Res.bind_ok, Ren.find_env]
        revert hb
        cases IEnv.find? ρ f with
        | none => intro hb; cases hb
        | some u => exact ihA _ _ _
      | _ => simp [evalLet] at h
    · intro f vs v h
      have done : Computes r Q Q' C f (r.fn f) → callDecl Q' (C + (n + 1)) (r.fn f) (vs.map r.val) = .ok (r.val v) :=
        fun hc => callDecl_mono _ (hc _ _ _ h) (by simp) (Nat.le_add_right _ _)
      cases hd : Q.decl? f with
      | none => exact done (hS.prim f hd)
      | some d =>
        rcases hS.decl f d hd with ⟨h1, h2⟩ | hc
        · show callDecl Q' (C + n + 1) _ _ = _
          rw [callDecl_succ, hd] at h
          rw [h1, callDecl_succ, h2]
          cases hv : d.value with
          | code body =>
            have hv' : (r.decl d).value = .code (r.code body) := by simp [Ren.decl, hv]
            simp only [hv, hv', Ren.decl_size, Ren.decl_params, List.length_map] at h ⊢
            split at h
            · rw [ite_eq_left ‹_›]
              have := ihC _ _ _ h
              rwa [Ren.bind_env] at this
            · cases h
          | extern e => simp only [hv] at h; cases h
        · exact done hc
    · intro u vs v h
      show applyVal Q' (C + n + 1) _ _ = _
      cases vs with
      | nil => rw [applyVal_nil] at h; cases h; exact applyVal_nil _ _ _
      | cons w ws =>
        cases u with
        | pap f us =>
          rw [applyVal_cons] at h
          rw [Ren.val_pap, List.map_cons, applyVal_cons, ← List.map_cons, ← List.map_append]
          revert h
          cases ha : Q.arity? f with
          | none => intro h; cases h
          | some ar =>
            intro h
            simp only [hS.arity _ _ ha, List.length_map] at h ⊢
            split at h
            · cases h; rw [ite_eq_left ‹_›, Ren.val_pap]
            · rw [ite_eq_right ‹_›]
              obtain ⟨x, hr, hk⟩ := RCPass.Res.bind_eq_ok' h
              have h1 := ihD _ _ _ hr
              rw [List.map_take] at h1
              rw [h1, Res.bind_ok, ← List.map_drop]
              exact ihA _ _ _ hk
        | _ => simp [applyVal] at h

/-- **A run of the program with list code is a run of the program with builtins**, on related values. -/
theorem sim_call (hS : Sim r Q Q' C) {n : Nat} {f : Name} {vs : List IVal} {v : IVal} (h : callDecl Q n f vs = .ok v) :
    callDecl Q' (C + n) (r.fn f) (vs.map r.val) = .ok (r.val v) :=
  (sim_aux hS n).2.2.1 f vs v h

/-- `sim_call` for the main function with a number as its result. -/
theorem sim_main (hS : Sim r Q Q' C) {n k : Nat} {root : Name} (hr : r.fn root = root) (h : callDecl Q n root [] = .ok (.num k)) :
    callDecl Q' (C + n) root [] = .ok (.num k) := by
  have := sim_call hS h
  rwa [hr, Ren.val_num] at this

end Middle.Inline.Arr
