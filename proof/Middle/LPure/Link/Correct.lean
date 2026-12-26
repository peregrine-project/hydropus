import Middle.Inline.Hyd.Route
import Middle.LPure.Link.Sim

/-!
# A λpure program that is read and compiled computes its value in VeIR

* `toHyd_value` (S2): if `toHyd p .value = .ok ds` and the root of `p` has the value `v`, then `passB.main` in `ds` has a value
  `w` with `Same v w`: equality, except in the code of join points. `toHyd_num`: the number `n` gives the number `n`.
* `toHyd_unary` (S3): the unary number `n` gives the number `n`.
* `toHyd_apply`: the value of the function `pg_main_apply` at `n`.
* `Computes p r n`: what the source computes. `compileText`: the reader, `toHyd`, the check `wcheck` and `Route.text`.
  **`compileText_correct`**: the composite with the back half of Hydropus.

No hypothesis on the program is left: each condition is a check of `compileText`. The premises are that the program has the value,
and `BudgetR`, the bound on the references of the run, which is a premise of the theorem of the route.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.LPure.Link

open LcnfProof.Impure
open LcnfProof.PassB (mainName)
open LcnfProof.PassB.N (natPrimsB)
open Middle.M4 (progP ofOption_eq_ok)

/-! ## The relation of the values -/

/-- **Equal values**, except that a join point may have translated code and a related environment. A join point is a value only in
the definition of the interpreter. On the values without join points `Same` is equality
(`Same.eq`). -/
def Same (v w : IVal) : Prop := ∃ S, VS S v w

mutual
/-- No join point in a value. -/
def noJp : IVal → Bool
  | .erased => true
  | .num _ => true
  | .str _ => true
  | .ctor _ os _ => noJps os
  | .pap _ as => noJps as
  | .jp _ _ _ => false

def noJps : List IVal → Bool
  | [] => true
  | v :: vs => noJp v && noJps vs
end

mutual
theorem V.eq_of_noJp {S : List Name} : ∀ {v w : IVal}, noJp v = true → VS S v w → w = v
  | .erased, _, _, .erased => rfl
  | .num _, _, _, .num _ => rfl
  | .str _, _, _, .str _ => rfl
  | .ctor _ os _, _, h, .ctor hl => by rw [VL.eq_of_noJps (vs := os) (by simpa [noJp] using h) hl]
  | .pap _ as, _, h, .pap hl ⟨_, e⟩ => by rw [e, VL.eq_of_noJps (vs := as) (by simpa [noJp] using h) hl]
  | .jp _ _ _, _, h, _ => by simp [noJp] at h

theorem VL.eq_of_noJps {S : List Name} : ∀ {vs ws : List IVal}, noJps vs = true → VSL S vs ws → ws = vs
  | [], _, _, .nil => rfl
  | v :: vs, _, h, .cons h1 h2 => by
    simp only [noJps, Bool.and_eq_true] at h
    rw [V.eq_of_noJp h.1 h1, VL.eq_of_noJps h.2 h2]
end

/-- `Same` is equality on the values without join points. -/
theorem Same.eq {v w : IVal} (h : Same v w) (hv : noJp v = true) : w = v := by
  obtain ⟨S, h⟩ := h
  exact V.eq_of_noJp hv h

/-! ## What `toHyd` checks -/

variable {p : Prog} {r : Res} {ds : Array (Decl .impure)}

theorem namesOk_ok {ds : Array (Decl .impure)} (h : namesOk ds = .ok ()) :
    ∀ d ∈ ds, natPrimsB d.name = none ∧ d.name ≠ mainName ∧ d.name ≠ toNatName := by
  unfold namesOk at h
  split at h
  · cases h
  · rename_i e
    intro d hd
    have := Array.find?_eq_none.mp e d hd
    simpa [and_assoc] using this

/-- The conditions that hold when `toHyd` succeeds. -/
theorem toHyd_ok (h : toHyd p r = .ok ds) :
    ∃ S, ds = hydDecls p r S ∧ p.root r ∈ S ∧ closedB p.decls S = true ∧ namesOk p.decls = .ok () ∧
      ∃ d, p.decls.find? (·.name == p.root r) = some d ∧ d.params.size = r.args := by
  unfold toHyd at h
  cases hn : namesOk p.decls with
  | error e => rw [hn] at h; cases h
  | «ok» u =>
    rw [hn] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i d hd
      split at h
      · rename_i ha
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true] at hc
          exact ⟨_, rfl, by simpa using hc.1, hc.2, rfl, d, hd, ha⟩
        · cases h
      · cases h

theorem mainOf_name {root : Name} {d : Decl .impure} (h : d ∈ mainOf root r) : d.name = mainName ∨ d.name = toNatName := by
  cases r <;> simp only [mainOf, List.mem_cons, List.not_mem_nil, or_false] at h
  · exact .inl (by rw [h]; rfl)
  · rcases h with h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (by rw [h]; rfl)
  · exact .inl (by rw [h]; rfl)

/-- A name that is not a declaration of the source is looked up in the entry. -/
theorem find_hydDecls_none {S : List Name} {f : Name} (hf : ∀ d ∈ p.decls, d.name ≠ f) :
    (hydDecls p r S).find? (·.name == f) = (mainOf (p.root r) r).find? (·.name == f) := by
  unfold hydDecls
  rw [Array.find?_append, Array.find?_map]
  have : (p.decls.filter fun d => S.contains d.name).find? ((fun d => d.name == f) ∘ boxDecl) = none := by
    rw [Array.find?_eq_none]
    intro d hd
    simpa [boxDecl] using hf d (Array.mem_filter.mp hd).1
  rw [this]
  simp

theorem kept_hydDecls {S : List Name} (hc : closedB p.decls S = true) (hn : namesOk p.decls = .ok ()) :
    Kept p.decls (hydDecls p r S) S where
  decl f hf d hd := by
    unfold hydDecls
    rw [Array.find?_append, Array.find?_map]
    have : (p.decls.filter fun d => S.contains d.name).find? ((fun d => d.name == f) ∘ boxDecl) = Option.some d := by
      rw [Array.find?_filter, ← hd]
      congr 1
      funext e
      by_cases he : e.name = f
      · subst he; simp [boxDecl, hf]
      · simp [boxDecl, he]
    rw [this]
    rfl
  prim f hf := by
    have h1 : ∀ d ∈ p.decls, d.name ≠ f := fun d hd e => by
      have := (namesOk_ok hn d hd).1
      rw [e] at this; rw [this] at hf; cases hf
    refine ⟨Array.find?_eq_none.mpr fun d hd => by simpa using h1 d hd, ?_⟩
    rw [find_hydDecls_none h1, List.find?_eq_none]
    intro d hd e
    have e : d.name = f := by simpa using e
    rcases mainOf_name hd with h | h <;> rw [h] at e <;> subst e <;> revert hf <;> decide
  closed f hf d hd g hg := by
    have hm : d ∈ p.decls := Array.mem_of_find?_eq_some hd
    have he : d.name = f := by simpa using Array.find?_some hd
    have := Array.all_eq_true_iff_forall_mem.mp hc d hm
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact absurd (he ▸ hf) h
    · exact h g hg

/-- The two orders of lookup agree when no declaration has the name of a builtin. -/
theorem builtinsFirst_eq {ds : Array (Decl .impure)} (hn : namesOk ds = .ok ()) : builtinsFirst ds = progP natPrimsB ds := by
  grind +lax only [builtinsFirst, namesOk, progP, = Array.find?_eq_none]

/-! ## The entry -/

/-- The value of a declaration without parameters is the value of its call. -/
theorem callDecl_of_evalDecl {P : IProg} {f : Name} {d : Decl .impure} {k : Nat} {v : IVal} (hd : P.decl? f = some d)
    (ha : d.params.size = 0) (h : evalDecl P k f = .ok v) : callDecl P (k + 1) f ([]) = .ok v := by
  unfold evalDecl at h
  rw [hd] at h
  simp only [callDecl, hd]
  cases hv : d.value with
  | extern _ => simp only [hv] at h; cases h
  | code b =>
    simp only [hv] at h
    have hp : d.params = #[] := Array.size_eq_zero_iff.mp ha
    simpa [hp, declParams, bindParams] using h

/-- The run of a call of the root in the source, and the same call in the target. -/
theorem root_sim (h : toHyd p r = .ok ds) {k : Nat} {ns : List Nat} {v : IVal}
    (hv : callDecl (builtinsFirst p.decls) k (p.root r) (ns.map .num) = .ok v) :
    ∃ S k' w, callDecl (LcnfProof.PassB.N.progOfDecls ds) k' (p.root r) (ns.map .num) = .ok w ∧ VS S v w := by
  obtain ⟨S, rfl, hS, hc, hn, -⟩ := toHyd_ok h
  rw [builtinsFirst_eq hn] at hv
  have hns : VSL S (ns.map IVal.num) (ns.map IVal.num) := by
    clear hv
    induction ns with
    | nil => exact .nil
    | cons n ns ih => exact .cons (.num n) ih
  obtain ⟨m, w, e, hw⟩ := (stmt_all (kept_hydDecls hc hn) k).2.2.1 _ _ _ _ hS hns hv
  exact ⟨S, m, w, e, hw⟩

/-- The declaration of `passB.main`. -/
theorem find_main {S : List Name} (hn : namesOk p.decls = .ok ()) :
    (LcnfProof.PassB.N.progOfDecls (hydDecls p r S)).decl? mainName =
      (mainOf (p.root r) r).find? (·.name == mainName) :=
  find_hydDecls_none fun d hd => (namesOk_ok hn d hd).2.1

/-- **S2.** If `toHyd` accepts the program and its root has the value `v`, then `passB.main` has the same value. There is no
hypothesis on the program. -/
theorem toHyd_value (h : toHyd p .value = .ok ds) {k : Nat} {v : IVal}
    (hv : evalDecl (builtinsFirst p.decls) k (p.root .value) = .ok v) :
    ∃ k' w, evalDecl (LcnfProof.PassB.N.progOfDecls ds) k' mainName = .ok w ∧ Same v w := by
  obtain ⟨S, rfl, hS, hc, hn, d, hd, ha⟩ := toHyd_ok h
  have hd' : (builtinsFirst p.decls).decl? (p.root .value) = some d := by rw [builtinsFirst_eq hn]; exact hd
  obtain ⟨S', k', w, e, hw⟩ := root_sim h (ns := []) (callDecl_of_evalDecl hd' ha hv)
  refine ⟨k' + 3, w, ?_, S', hw⟩
  unfold evalDecl
  rw [find_main hn]
  have e' : callDecl (LcnfProof.PassB.N.progOfDecls (hydDecls p .value S)) (k' + 1) (p.root .value) ([]) = .ok w :=
    callDecl_mono e (Nat.le_succ k')
  simp [mainOf, mkDecl, letO, mkLet, evalCode, evalLet, argVals, e', Middle.Known.find?_cons_eq, bind, LcnfProof.Res.bind, pure,
    LcnfProof.Res.ofOption]

/-- S2 at a number. -/
theorem toHyd_num (h : toHyd p .value = .ok ds) {k n : Nat}
    (hv : evalDecl (builtinsFirst p.decls) k (p.root .value) = .ok (.num n)) : Pipeline.Spec.PureN.Eval ds n := by
  obtain ⟨k', w, e, hw⟩ := toHyd_value h hv
  rw [hw.eq rfl] at e
  exact ⟨k', e⟩

/-- The value of the function `pg_main_apply` at a number. -/
theorem toHyd_apply {m : Nat} (h : toHyd p (.apply m) = .ok ds) {k n : Nat}
    (hv : callDecl (builtinsFirst p.decls) k applyName ([.num m]) = .ok (.num n)) : Pipeline.Spec.PureN.Eval ds n := by
  obtain ⟨S, rfl, hS, hc, hn, -⟩ := toHyd_ok h
  obtain ⟨S', k', w, e, hw⟩ := root_sim h (ns := [m]) hv
  cases hw
  refine ⟨k' + 4, ?_⟩
  unfold evalDecl
  rw [find_main hn]
  have e' : callDecl (LcnfProof.PassB.N.progOfDecls (hydDecls p (.apply m) S)) (k' + 1) (p.root (.apply m)) ([.num m]) =
    .ok (.num n) := callDecl_mono e (Nat.le_succ k')
  simp [mainOf, mkDecl, letO, mkLet, evalCode, evalLet, argVals, argVal, e', Middle.Known.find?_cons_eq, bind,
    LcnfProof.Res.bind, pure, LcnfProof.Res.ofOption, litVal]

/-! ## Unary numbers -/

/-- **`v` is the unary number `n`**: an object with the tag 0 and no fields is zero, and one with the tag 1 and one field is the
successor of the field. This is how `lean-ir` writes Rocq's `nat` (`O`, `S`). The names of the constructors are free, and the
compiler does not check that the program returns such a value: for another value the theorems say nothing. -/
inductive Unary : IVal → Nat → Prop
  | zero {i : CtorInfo} : i.cidx = 0 → Unary (.ctor i .nil .nil) 0
  | succ {i : CtorInfo} {v : IVal} {n : Nat} : i.cidx = 1 → Unary v n → Unary (.ctor i ([v]) .nil) (n + 1)

theorem Unary.rel {S : List Name} {v : IVal} {n : Nat} (h : Unary v n) : ∀ {w : IVal}, VS S v w → Unary w n := by
  induction h with
  | zero hi => intro w hw; cases hw with | ctor hl => cases hl; exact .zero hi
  | succ hi _ ih =>
    intro w hw
    cases hw with
    | ctor hl => cases hl with | cons h1 h2 => cases h2; exact .succ hi (ih h1)

/-- `LP.toNat` computes the number. -/
theorem toNat_eval {P : IProg} (hP : P.decl? toNatName = some toNatDecl) (hadd : P.decl? ``Nat.add = none)
    (hprim : P.prim? = natPrimsB) {v : IVal} {n : Nat} (h : Unary v n) :
    ∃ k, callDecl P k toNatName ([v]) =.ok (.num n) := by
  have ha : ∀ a b k, callDecl P (k + 1) ``Nat.add ([.num a, .num b]) = .ok (.num (a + b)) := by
    intro a b k
    simp only [callDecl, hadd, hprim]
    rfl
  have ne : ∀ {a b : Nat}, a ≠ b → vId a ≠ vId b := by
    intro a b hab e; simp [vId] at e; exact hab e
  have n01 := ne (show 0 ≠ 1 by decide); have n10 := ne (show 1 ≠ 0 by decide)
  have n32 := ne (show 3 ≠ 2 by decide)
  induction h with
  | @zero i hi =>
    refine ⟨4, ?_⟩
    simp [callDecl, hP, toNatDecl, mkDecl, toNatBody, declParams, mkParam, bindParams, evalCode, evalLet, letO, mkLet, tagAlt,
      Cases.discr, Cases.alts, Middle.Known.find?_cons_eq, tagOf, hi, altForTag, litVal, bind, LcnfProof.Res.bind, pure, LcnfProof.Res.ofOption]
  | @succ i v n hi _ ih =>
    obtain ⟨k, e⟩ := ih
    have e' := callDecl_mono e (show k ≤ k + 3 by omega)
    refine ⟨k + 8, ?_⟩
    simp only [callDecl, hP]
    simp [toNatDecl, mkDecl, toNatBody, declParams, mkParam, bindParams, evalCode, evalLet, letO, mkLet, tagAlt,
      Cases.discr, Cases.alts, Middle.Known.find?_cons_eq, Middle.Known.find?_cons_ne, v0, v1, v2, v3, v4, n01, n10, n32, tagOf, hi, altForTag, litVal,
      argVals, argVal, e', ha, bind, LcnfProof.Res.bind, pure, LcnfProof.Res.ofOption]

/-- **S3.** If `toHyd` accepts the program for a unary result and its root has the unary number `n` as its value, then
`passB.main` has the number `n`. -/
theorem toHyd_unary (h : toHyd p .unary = .ok ds) {k n : Nat} {v : IVal}
    (hv : evalDecl (builtinsFirst p.decls) k (p.root .unary) = .ok v) (hu : Unary v n) : Pipeline.Spec.PureN.Eval ds n := by
  obtain ⟨S, rfl, hS, hc, hn, d, hd, ha⟩ := toHyd_ok h
  have hd' : (builtinsFirst p.decls).decl? (p.root .unary) = some d := by rw [builtinsFirst_eq hn]; exact hd
  obtain ⟨S', k', w, e, hw⟩ := root_sim h (ns := []) (callDecl_of_evalDecl hd' ha hv)
  have hK := kept_hydDecls (r := .unary) hc hn
  have h1 : (LcnfProof.PassB.N.progOfDecls (hydDecls p .unary S)).decl? toNatName = some toNatDecl := by
    refine (find_hydDecls_none fun d hd => (namesOk_ok hn d hd).2.2).trans ?_
    simp [mainOf, mkDecl, toNatDecl, show (mainName == toNatName) = false by decide]
  obtain ⟨j, ej⟩ := toNat_eval h1 (hK.prim _ (by decide)).2 rfl (hu.rel hw)
  refine ⟨k' + j + 4, ?_⟩
  unfold evalDecl
  rw [find_main hn]
  have e1 : callDecl (LcnfProof.PassB.N.progOfDecls (hydDecls p .unary S)) (k' + j + 2) (p.root .unary) ([]) = .ok w :=
    callDecl_mono e (show k' ≤ k' + j + 2 by omega)
  have e2 := callDecl_mono ej (show j ≤ k' + j + 1 by omega)
  simp [mainOf, mkDecl, letO, mkLet, evalCode, evalLet, argVals, argVal, e1, e2, Middle.Known.find?_cons_eq, bind,
    LcnfProof.Res.bind, pure, LcnfProof.Res.ofOption]

/-! ## The composite with the back half of Hydropus -/

/-- **What the program computes**: the number `n`, read from the value of its root as `r` says, in the semantics with Peregrine's
order of lookup. `.apply m` is for functions on machine numbers: the argument is `.num m`, not a unary number. -/
def Computes (p : Prog) : Res → Nat → Prop
  | .value, n => ∃ k, evalDecl (builtinsFirst p.decls) k (p.root .value) = .ok (.num n)
  | .unary, n => ∃ k v, evalDecl (builtinsFirst p.decls) k (p.root .unary) = .ok v ∧ Unary v n
  | .apply m, n => ∃ k, callDecl (builtinsFirst p.decls) k applyName ([.num m]) = .ok (.num n)

/-- S2, S3 and the function at a number, in one statement. -/
theorem toHyd_correct (h : toHyd p r = .ok ds) {n : Nat} (hv : Computes p r n) : Pipeline.Spec.PureN.Eval ds n := by
  cases r with
  | value => obtain ⟨k, hv⟩ := hv; exact toHyd_num h hv
  | unary => obtain ⟨k, v, hv, hu⟩ := hv; exact toHyd_unary h hv hu
  | apply m => obtain ⟨k, hv⟩ := hv; exact toHyd_apply h hv

/-- **The compiler from a text in Peregrine's format**: the reader, `toHyd`, the check of the builtins, and the route. It gives the λpure
program of Hydropus and the text for VeIR. -/
def compileText (R : Middle.Inline.Hyd.Route) (r : Res) (s : String) : E (Array (Decl .impure) × String) := do
  let p ← readProg s
  let ds ← toHyd p r
  if E2E.NatW.wcheck ds then
    let t ← R.text ds
    return (ds, t)
  else .error "a builtin for which the compiler has no code, or a reserved name"

theorem compileText_ok {R : Middle.Inline.Hyd.Route} {s t : String} (h : compileText R r s = .ok (ds, t)) :
    ∃ p, readProg s = .ok p ∧ toHyd p r = .ok ds ∧ E2E.NatW.wcheck ds = true ∧ R.text ds = .ok t := by
  unfold compileText at h
  cases h1 : readProg s with
  | error e => rw [h1] at h; cases h
  | «ok» p =>
    cases h2 : toHyd p r with
    | error e => simp only [h1, h2, bind, Except.bind] at h; cases h
    | «ok» ds' =>
      simp only [h1, h2, bind, Except.bind] at h
      split at h
      · rename_i hw
        cases h3 : R.text ds' with
        | error e => rw [h3] at h; cases h
        | «ok» t' => rw [h3] at h; cases h; exact ⟨p, rfl, h2, hw, h3⟩
      · cases h

/-- **From λpure to VeIR.** If the compiler accepts the text `s` and writes `t`, and the program of `s` computes `n`, then `t` is the
text of a module that is correct for `n` (`Route.Correct`): its run in VeIR returns `n`, or the model of the run-time system fails at
every fuel and level. Two premises are not computed: `BudgetR`, and that the program computes a number. A written text does not
show the second: the compiler also writes one for a program that is stuck or returns an object, and the theorem is silent there. -/
theorem compileText_correct {R : Middle.Inline.Hyd.Route} {s t : String} (h : compileText R r s = .ok (ds, t))
    (hcost : Middle.RouteRR.RcR.BudgetR (R.ds ds)) :
    ∃ p, readProg s = .ok p ∧ ∀ n, Computes p r n →
      ∃ q : Middle.RouteRR.RcM.VBuilt, t = q.C.module.print ∧ R.Correct ds q n := by
  obtain ⟨p, h1, h2, hw, h3⟩ := compileText_ok h
  exact ⟨p, h1, fun n hn => Middle.Inline.Hyd.Route.text_correct (toHyd_correct h2 hn) hw h3 hcost⟩

end Middle.LPure.Link
