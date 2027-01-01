import Middle.ComposeK.NestErase.Check
import LcnfProof.Init.FrontS
import LM.Init.Numeral
import Middle.AllProg.Statement

/-!
# The comparison of two λ□ programs in unary arithmetic

The compiler front evaluates with `LBEval`. `nestB` speaks of `LBEvalS (RU true)`, which does not apply a `λ` that is the encoding of a number. The
two agree on a program without a binder `limbs`, the mark of an encoding (`evalS_of_unary`, `unary_of_evalS`).

**`unary_of_check`**: from `unaryB`, a unary number that the translation computes is computed by the source.
-/

open Lean EraseProof AsmNat LcnfProof.PassB.N
open LcnfProof.Init (isLimbs noLimbs noLimbsB noLimbsD noLimbsL noLimbs_mkApps noLimbs_csubst noLimbs_substl noLimbsB_get noLimbs_iotaRed noLimbs_cunfoldFix
  encLit?_of_not_limbs)
open Middle.AllProg (natIndP')

namespace Middle.NestErase

variable {L : GlobalDeclarations}

/-- No body of the environment has a binder `limbs`. -/
def envLimbsB (L : GlobalDeclarations) : Bool := L.all fun d => match d.2 with
  | .constantDecl ⟨some b⟩ => noLimbs b
  | _ => true

theorem envLimbs_of_B (h : envLimbsB L = true) {c : Kername} {d : ConstantBody} {b : LBTerm} (hl : lookupConst L c = some d) (hb : d.cst_body = some b) :
    noLimbs b = true := by
  have := List.all_eq_true.1 h _ (lookupConst_mem hl)
  obtain ⟨ob⟩ := d
  simp only at hb
  subst hb
  exact this

/-- **An evaluation without a binder `limbs`** applies no encoding, and the value has none. -/
theorem evalS_of_D (hL : envLimbsB L = true) {t v : LBTerm} (h : LBEvalD (fun _ => none) defaultFlags L t v) (ht : noLimbs t = true) :
    LBEvalS (RU true) defaultFlags L t v ∧ noLimbs v = true := by
  induction h with
  | box _ _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    exact ⟨.box (ih1 ht.1).1 (ih2 ht.2).1, rfl⟩
  | beta _ _ _ ih1 ih2 ih3 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_true'] at n1
    obtain ⟨e3, n3⟩ := ih3 (noLimbs_csubst n2 n1.2)
    exact ⟨.beta e1 (encLit?_of_not_limbs n1.1) e2 e3, n3⟩
  | zeta _ _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 (noLimbs_csubst n1 ht.2)
    exact ⟨.zeta e1 e2, n2⟩
  | iota a _ c d e f _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 (noLimbs_iotaRed (noLimbs_mkApps.1 n1).2 (noLimbsB_get ht.2 d))
    exact ⟨.iota a e1 c d e f e2, n2⟩
  | iotaSing a _ c d _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    subst d
    obtain ⟨e2, n2⟩ := ih2 (noLimbs_substl (fun t h => by rw [(List.mem_replicate.1 h).2]; rfl) (noLimbsB_get (c := 0) ht.2 rfl))
    exact ⟨.iotaSing a (ih1 ht.1).1 c rfl e2, n2⟩
  | fix a _ _ d _ ih1 ih2 ih3 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    obtain ⟨n0, na⟩ := noLimbs_mkApps.1 n1
    obtain ⟨e3, n3⟩ := ih3 (by simp only [noLimbs, Bool.and_eq_true]; exact ⟨noLimbs_mkApps.2 ⟨noLimbs_cunfoldFix n0 d, na⟩, n2⟩)
    exact ⟨.fix a e1 e2 d e3, n3⟩
  | fixValue a _ _ d e ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    exact ⟨.fixValue a e1 e2 d e, by simp only [noLimbs, Bool.and_eq_true]; exact ⟨n1, n2⟩⟩
  | fix' a => cases a
  | delta a b _ ih =>
    obtain ⟨e1, n1⟩ := ih (envLimbs_of_B hL a b)
    exact ⟨.delta a b e1, n1⟩
  | proj a _ c d e _ ih1 ih2 =>
    obtain ⟨e1, n1⟩ := ih1 ht
    obtain ⟨e2, n2⟩ := ih2 ((noLimbs_mkApps.1 n1).2 _ (List.mem_of_getElem? e))
    exact ⟨.proj a e1 c d e e2, n2⟩
  | projProp a _ c ih => exact ⟨.projProp a (ih ht).1 c, rfl⟩
  | construct a b _ d _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    exact ⟨.construct a b e1 d e2, by simp only [noLimbs, Bool.and_eq_true]; exact ⟨n1, n2⟩⟩
  | appCong _ b _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    exact ⟨.appCong e1 b e2, by simp only [noLimbs, Bool.and_eq_true]; exact ⟨n1, n2⟩⟩
  | prim => exact ⟨.prim, rfl⟩
  | atom a => exact ⟨.atom a, ht⟩
  | axConst _ b _ => cases b
  | axPartial _ _ c _ _ _ _ => cases c
  | axFull _ _ c _ _ _ _ _ => cases c

theorem evalS_of_unary (hL : envLimbsB L = true) {t v : LBTerm} (ht : noLimbs t = true) (h : LBEval defaultFlags L t v) : Ev true L t v :=
  (evalS_of_D hL ((LBEvalD.iff_LBEval rfl).2 h) ht).1

theorem unary_of_evalS {t v : LBTerm} (h : Ev true L t v) : LBEval defaultFlags L t v := (LBEvalD.iff_LBEval rfl).1 h.toD

/-! ## Numerals -/

/-- **A unary number corresponds to itself only**, if `Nat` is no copy. -/
theorem NRel.inv_num {S : NSpec} (hM : ∀ m, S.map m → MapHead S m) (hi : S.ind natIndP' = natIndP') (hb : S.nb natIndP' = 0)
    (hb' : S.nb' natIndP' = 0) : ∀ {n : Nat} {v : LBTerm}, NRel S v (LM.Init.numL natIndP' n) → v = LM.Init.numL natIndP' n
  | 0, v, h => by
    obtain ⟨ps, vs, rfl, hp, -, -, hF⟩ := NRel.inv_ctorSpine hM (i := natIndP') (c := 0) List.nil h
    rw [hb, List.length_eq_zero_iff] at hp
    subst hp
    rw [hb'] at hF
    cases hF
    rw [hi]; rfl
  | n + 1, v, h => by
    obtain ⟨ps, vs, rfl, hp, -, -, hF⟩ := NRel.inv_ctorSpine hM (i := natIndP') (c := 1) (List.cons (LM.Init.numL natIndP' n) List.nil) h
    rw [hb, List.length_eq_zero_iff] at hp
    subst hp
    rw [hb'] at hF
    cases hF with
    | cons h0 hr =>
      cases hr
      rw [NRel.inv_num hM hi hb hb' h0, hi]; rfl

/-! ## The check -/

/-- **The check of two programs of the compiler front.** -/
def unaryB (D : NData) (k : Nat) (q q' : GlobalDeclarations × LBTerm) : Bool :=
  let e := D.entry natIndP'
  D.una && nestB D k q q' && envLimbsB q'.1 && noLimbs q'.2 && Middle.FrontProg.indEqB e.src natIndP' && e.nb == 0 && e.nb' == 0

/-- **A unary number that the translation computes the source computes**, from the check. -/
theorem unary_of_check {D : NData} {k : Nat} {q q' : GlobalDeclarations × LBTerm} (h : unaryB D k q q' = true) {n : Nat}
    (hn : LBEval defaultFlags q'.1 q'.2 (LM.Init.numL natIndP' n)) : LBEval defaultFlags q.1 q.2 (LM.Init.numL natIndP' n) := by
  simp only [unaryB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hu, hN⟩, hL⟩, ht⟩, hi⟩, hb⟩, hb'⟩ := h
  have hE : NEnv (D.spec q.1 q'.1) q.1 q'.1 := by
    simp only [nestB, Bool.and_eq_true] at hN
    exact nestEnv_of_check hN.1.1.1
  obtain ⟨v, hv, hr⟩ := nest_run_of_check hN (w := LM.Init.numL natIndP' n) (by rw [hu]; exact evalS_of_unary hL ht hn)
  rw [NRel.inv_num hE.mapHead (Middle.FrontProg.indEqB_eq hi) hb hb' hr, hu] at hv
  exact unary_of_evalS hv

end Middle.NestErase
