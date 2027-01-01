import NaturalModel.EraseSim2.Closed
import EraseProof.TargetLift
import EraseProof.Partial.EvalClosed6
import EraseProof.Test.LBEval
import LM.Init.Numeral
import LcnfProof.Sim.Basic

/-!
# Compact terms in place of large numerals

A λ□ program with the unary numeral of a literal `k` is too large to compute for a large `k`. `LitR C i t t'`: `t'` is `t` with closed terms in
place of some numerals of the inductive type `i`; each of these terms evaluates to its numeral in the environment `C`. `LitR.eval`: when `t` has a
value in `F`, then `t'` has a related value in `C`, where `C` has related constant bodies and the same inductive types (`EnvLit`). So a program
with compact terms computes the same number (`LitR.eval_nat`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2

namespace LcnfGen.Lit

local notation "[]" => List.nil

mutual
/-- `t'` is `t` with closed terms that evaluate to a numeral in place of some numerals. -/
inductive LitR (C : GlobalDeclarations) (i : InductiveId) : LBTerm → LBTerm → Prop
  | lit {t s : LBTerm} {k : Nat} : t = LM.Init.numL i k → closedn 0 s = true → (∀ y, hasFVar y s = false) →
      LBEval defaultFlags C s (LM.Init.numL i k) → LitR C i t s
  | box : LitR C i .box .box
  | bvar (n : Nat) : LitR C i (.bvar n) (.bvar n)
  | fvar (x : FVarId) : LitR C i (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : LitR C i b b' → LitR C i (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {b b' c c' : LBTerm} : LitR C i b b' → LitR C i c c' → LitR C i (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : LitR C i f f' → LitR C i a a' → LitR C i (.app f a) (.app f' a')
  | const (kn : Kername) : LitR C i (.const kn) (.const kn)
  | construct {ind : InductiveId} {c : Nat} {as as' : List LBTerm} : LitL C i as as' →
      LitR C i (.construct ind c as) (.construct ind c as')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} : LitR C i d d' → LitB C i bs bs' →
      LitR C i (.case ip d bs) (.case ip d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : LitR C i d d' → LitR C i (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {j : Nat} : LitD C i ds ds' → LitR C i (.fix ds j) (.fix ds' j)
  | prim (p : PrimVal) : LitR C i (.prim p) (.prim p)
/-- `LitR` on argument lists. -/
inductive LitL (C : GlobalDeclarations) (i : InductiveId) : List LBTerm → List LBTerm → Prop
  | nil : LitL C i [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : LitR C i a a' → LitL C i as as' → LitL C i (a :: as) (a' :: as')
/-- `LitR` on case branches. -/
inductive LitB (C : GlobalDeclarations) (i : InductiveId) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : LitB C i [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} : LitR C i b b' → LitB C i bs bs' →
      LitB C i ((ns, b) :: bs) ((ns, b') :: bs')
/-- `LitR` on the bodies of a fixpoint. -/
inductive LitD (C : GlobalDeclarations) (i : InductiveId) : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : LitD C i [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} : LitR C i b b' → LitD C i ds ds' →
      LitD C i (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

variable {F C : GlobalDeclarations} {i : InductiveId}

/-! ## Lists -/

theorem LitL.length : ∀ {as as' : List LBTerm}, LitL C i as as' → as.length = as'.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [LitL.length h]

theorem LitD.length : ∀ {ds ds' : List (@FixDef LBTerm)}, LitD C i ds ds' → ds.length = ds'.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [LitD.length h]

theorem LitL.get : ∀ {as as' : List LBTerm}, LitL C i as as' → ∀ {j : Nat} {a : LBTerm}, as[j]? = some a →
    ∃ a', as'[j]? = some a' ∧ LitR C i a a'
  | [], [], .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _ :: _, _ :: _, .cons _ hs, j + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact LitL.get hs h

theorem LitB.get : ∀ {bs bs' : List (List BinderName × LBTerm)}, LitB C i bs bs' → ∀ {j : Nat} {br : List BinderName × LBTerm},
    bs[j]? = some br → ∃ b', bs'[j]? = some (br.1, b') ∧ LitR C i br.2 b'
  | [], [], .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _ :: _, _ :: _, .cons _ hs, j + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact LitB.get hs h

theorem LitD.get : ∀ {ds ds' : List (@FixDef LBTerm)}, LitD C i ds ds' → ∀ {j : Nat} {d : @FixDef LBTerm},
    ds[j]? = some d → ∃ b', ds'[j]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ LitR C i d.body b'
  | [], [], .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _ :: _, _ :: _, .cons _ hs, j + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact LitD.get hs h

theorem LitL.append : ∀ {as as' bs bs' : List LBTerm}, LitL C i as as' → LitL C i bs bs' → LitL C i (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons ha hs, h => .cons ha (LitL.append hs h)

theorem LitL.drop : ∀ {as as' : List LBTerm}, LitL C i as as' → ∀ n : Nat, LitL C i (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp only [List.drop_nil]; exact .nil
  | _ :: _, _ :: _, .cons ha h, 0 => .cons ha h
  | _ :: _, _ :: _, .cons _ h, n + 1 => LitL.drop h n

theorem LitL.reverse : ∀ {as as' : List LBTerm}, LitL C i as as' → LitL C i as.reverse as'.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ha h => by
    simp only [List.reverse_cons]; exact (LitL.reverse h).append (.cons ha .nil)

theorem LitR.mkApps : ∀ {as as' : List LBTerm}, LitL C i as as' → ∀ {f f' : LBTerm}, LitR C i f f' →
    LitR C i (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | [], [], .nil, _, _, hf => hf
  | _ :: _, _ :: _, .cons ha h, _, _, hf => LitR.mkApps h (.app hf ha)

/-! ## Closed terms and substitution -/

theorem numL_closed (i : InductiveId) (d : Nat) : ∀ k, closedn d (LM.Init.numL i k) = true
  | 0 => rfl
  | k + 1 => by simp [LM.Init.numL, closedn, closednL, numL_closed i d k]

mutual
theorem LitR.closedn {t t' : LBTerm} : LitR C i t t' → ∀ k, closedn k t = true → EraseProof.closedn k t' = true
  | .lit _ hs _ _, k, _ => closedn_mono _ 0 k hs (Nat.zero_le _)
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .const _, _, h => h
  | .prim _, _, h => h
  | .lambda hb, k, h => by simp only [EraseProof.closedn] at h ⊢; exact LitR.closedn hb _ h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢; exact ⟨LitR.closedn hb _ h.1, LitR.closedn hc _ h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢; exact ⟨LitR.closedn hf _ h.1, LitR.closedn ha _ h.2⟩
  | .construct has, k, h => by simp only [EraseProof.closedn] at h ⊢; exact LitL.closedn has _ h
  | .case hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢; exact ⟨LitR.closedn hd _ h.1, LitB.closedn hbs _ h.2⟩
  | .proj hd, k, h => by simp only [EraseProof.closedn] at h ⊢; exact LitR.closedn hd _ h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢; rw [← LitD.length hds]; exact LitD.closedn hds _ h
theorem LitL.closedn {as as' : List LBTerm} : LitL C i as as' → ∀ k, closednL k as = true → closednL k as' = true
  | .nil, _, h => h
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢; exact ⟨LitR.closedn ha _ h.1, LitL.closedn has _ h.2⟩
theorem LitB.closedn {bs bs' : List (List BinderName × LBTerm)} : LitB C i bs bs' → ∀ k, closednB k bs = true →
    closednB k bs' = true
  | .nil, _, h => h
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢; exact ⟨LitR.closedn hb _ h.1, LitB.closedn hbs _ h.2⟩
theorem LitD.closedn {ds ds' : List (@FixDef LBTerm)} : LitD C i ds ds' → ∀ k, closednD k ds = true → closednD k ds' = true
  | .nil, _, h => h
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢; exact ⟨LitR.closedn hb _ h.1, LitD.closedn hds _ h.2⟩
end

mutual
/-- `LitR` is closed under the closed substitution of related terms. -/
theorem LitR.csubst {u u' : LBTerm} (huu : LitR C i u u') {t t' : LBTerm} : LitR C i t t' → ∀ k,
    LitR C i (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
  | .lit (k := n) e hs hf hv, k => by
    rw [e, csubst_closedn u _ 0 k (numL_closed i 0 n) (Nat.zero_le _), csubst_closedn u' _ 0 k hs (Nat.zero_le _)]
    exact .lit rfl hs hf hv
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split
      · exact .bvar _
      · exact .bvar _
  | .fvar x, _ => .fvar x
  | .const kn, _ => .const kn
  | .prim p, _ => .prim p
  | .lambda hb, k => .lambda (LitR.csubst huu hb (k + 1))
  | .letIn hb hc, k => .letIn (LitR.csubst huu hb k) (LitR.csubst huu hc (k + 1))
  | .app hf ha, k => .app (LitR.csubst huu hf k) (LitR.csubst huu ha k)
  | .construct has, k => .construct (LitL.csubst huu has k)
  | .case hd hbs, k => .case (LitR.csubst huu hd k) (LitB.csubst huu hbs k)
  | .proj hd, k => .proj (LitR.csubst huu hd k)
  | .fix hds, k => by simp only [EraseProof.csubst]; rw [← LitD.length hds]; exact .fix (LitD.csubst huu hds _)
theorem LitL.csubst {u u' : LBTerm} (huu : LitR C i u u') {as as' : List LBTerm} : LitL C i as as' → ∀ k,
    LitL C i (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (LitR.csubst huu ha k) (LitL.csubst huu has k)
theorem LitB.csubst {u u' : LBTerm} (huu : LitR C i u u') {bs bs' : List (List BinderName × LBTerm)} : LitB C i bs bs' → ∀ k,
    LitB C i (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (LitR.csubst huu hb _) (LitB.csubst huu hbs k)
theorem LitD.csubst {u u' : LBTerm} (huu : LitR C i u u') {ds ds' : List (@FixDef LBTerm)} : LitD C i ds ds' → ∀ k,
    LitD C i (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (LitR.csubst huu hb k) (LitD.csubst huu hds k)
end

theorem LitR.substl : ∀ {us us' : List LBTerm}, LitL C i us us' → ∀ {t t' : LBTerm}, LitR C i t t' →
    LitR C i (EraseProof.substl us t) (EraseProof.substl us' t')
  | [], [], .nil, _, _, h => h
  | _ :: _, _ :: _, .cons hu hus, _, _, h => LitR.substl hus (LitR.csubst hu h 0)

theorem LitL.boxes : ∀ n : Nat, LitL C i (List.replicate n .box) (List.replicate n .box)
  | 0 => .nil
  | n + 1 => .cons .box (LitL.boxes n)

theorem LitL.fixes {ds ds' : List (@FixDef LBTerm)} (hd : LitD C i ds ds') : ∀ l : List Nat,
    LitL C i (l.map fun j => LBTerm.fix ds j) (l.map fun j => LBTerm.fix ds' j)
  | [] => .nil
  | _ :: l => .cons (.fix hd) (LitL.fixes hd l)

theorem LitD.cunfoldFix {ds ds' : List (@FixDef LBTerm)} {j n : Nat} {fn : LBTerm} (hd : LitD C i ds ds')
    (h : cunfoldFix ds j = some (n, fn)) : ∃ fn', EraseProof.cunfoldFix ds' j = some (n, fn') ∧ LitR C i fn fn' := by
  simp only [EraseProof.cunfoldFix, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨d, hdj, rfl, rfl⟩ := h
  obtain ⟨b', hb', hs⟩ := hd.get hdj
  refine ⟨EraseProof.substl (fixSubst ds') b', by simp [EraseProof.cunfoldFix, hb'], LitR.substl ?_ hs⟩
  simp only [fixSubst, ← LitD.length hd]
  exact LitL.fixes hd _

/-! ## Values -/

/-- The relation on values: no numeral at the head is replaced. -/
inductive LitV (C : GlobalDeclarations) (i : InductiveId) : LBTerm → LBTerm → Prop
  | box : LitV C i .box .box
  | lambda {na : BinderName} {b b' : LBTerm} : LitR C i b b' → LitV C i (.lambda na b) (.lambda na b')
  | fix {ds ds' : List (@FixDef LBTerm)} {j : Nat} : LitD C i ds ds' → LitV C i (.fix ds j) (.fix ds' j)
  | ctor (ind : InductiveId) (c : Nat) : LitV C i (.construct ind c []) (.construct ind c [])
  | prim (p : PrimVal) : LitV C i (.prim p) (.prim p)
  | app {f f' a a' : LBTerm} : LitV C i f f' → LitV C i a a' → LitV C i (.app f a) (.app f' a')

theorem LitV.toR {v v' : LBTerm} (h : LitV C i v v') : LitR C i v v' := by
  induction h with
  | box => exact .box
  | lambda h => exact .lambda h
  | fix h => exact .fix h
  | ctor ind c => exact .construct .nil
  | prim p => exact .prim p
  | app _ _ ihf iha => exact .app ihf iha

theorem LitV.numL : ∀ k, LitV C i (LM.Init.numL i k) (LM.Init.numL i k)
  | 0 => .ctor _ _
  | k + 1 => .app (.ctor _ _) (LitV.numL k)

/-- A value related to a numeral is this numeral. -/
theorem LitV.numL_inv : ∀ {k : Nat} {v : LBTerm}, LitV C i (LM.Init.numL i k) v → v = LM.Init.numL i k
  | 0, _, h => by cases h; rfl
  | k + 1, _, h => by
    cases h with
    | app hf ha => cases hf; rw [LitV.numL_inv ha]; rfl

theorem LitV.spine {h : LBTerm} : ∀ (as : List LBTerm) {v : LBTerm}, LitV C i (mkApps h as) v →
    ∃ h' as', v = mkApps h' as' ∧ LitV C i h h' ∧ LitL C i as as' ∧ ∀ a' ∈ as', ∃ a ∈ as, LitV C i a a' := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro v hv; exact ⟨v, [], rfl, hv, .nil, by simp⟩
  | append_singleton init a ih =>
    intro v hv
    rw [LcnfProof.Sim.mkApps_append] at hv
    cases hv with
    | app hf ha =>
      obtain ⟨h', as', rfl, h1, h2, h3⟩ := ih hf
      refine ⟨h', as' ++ [_], by rw [LcnfProof.Sim.mkApps_append]; rfl, h1, h2.append (.cons ha.toR .nil), ?_⟩
      intro a' ha'
      simp only [List.mem_append, List.mem_singleton] at ha'
      rcases ha' with ha' | rfl
      · obtain ⟨b, hb, h4⟩ := h3 a' ha'
        exact ⟨b, by simp [hb], h4⟩
      · exact ⟨a, by simp, ha⟩

theorem LitV.ctorSpine {ind : InductiveId} {c : Nat} {as : List LBTerm} {v : LBTerm}
    (h : LitV C i (mkApps (.construct ind c []) as) v) : ∃ as', v = mkApps (.construct ind c []) as' ∧ LitL C i as as' := by
  obtain ⟨h', as', rfl, h1, h2, -⟩ := LitV.spine as h
  cases h1
  exact ⟨as', rfl, h2⟩

theorem LitV.fixSpine {ds : List (@FixDef LBTerm)} {j : Nat} {as : List LBTerm} {v : LBTerm}
    (h : LitV C i (mkApps (.fix ds j) as) v) : ∃ ds' as', v = mkApps (.fix ds' j) as' ∧ LitD C i ds ds' ∧ LitL C i as as' := by
  obtain ⟨h', as', rfl, h1, h2, -⟩ := LitV.spine as h
  cases h1 with | fix hd => exact ⟨_, as', rfl, hd, h2⟩

/-- The tests on the head of a value give the same result. -/
theorem LitV.heads {v v' : LBTerm} (h : LitV C i v v') :
    isFixT (headOf v') = isFixT (headOf v) ∧ isConstructApp v' = isConstructApp v ∧ isPrimApp v' = isPrimApp v := by
  induction h with
  | app _ _ ihf _ => simpa only [isConstructApp, isPrimApp, headOf] using ihf
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem LitV.lam {v v' : LBTerm} (h : LitV C i v v') : isLambdaT v' = isLambdaT v ∧ isBoxT v' = isBoxT v := by
  cases h <;> exact ⟨rfl, rfl⟩

/-! ## The simulation -/

/-- Related constant bodies, no body where there is none, the same inductive types, and the constructors of `Nat`. -/
structure EnvLit (F C : GlobalDeclarations) (i : InductiveId) : Prop where
  const : ∀ c cb b, lookupConst F c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst C c = some cb' ∧ cb'.cst_body = some b' ∧ LitR C i b b'
  ind : ∀ j, lookupInd C j = lookupInd F j
  num : ∀ k, LBEval defaultFlags F (LM.Init.numL i k) (LM.Init.numL i k)

theorem EnvLit.ctor (hE : EnvLit F C i) (j : InductiveId) (c : Nat) : lookupCtor C j c = lookupCtor F j c := by
  simp only [lookupCtor, hE.ind j]

theorem EnvLit.pars (hE : EnvLit F C i) (j : InductiveId) (c : Nat) : ctorIsPropParsDecl C j c = ctorIsPropParsDecl F j c := by
  simp only [ctorIsPropParsDecl, hE.ctor j c]

theorem EnvLit.isProp (hE : EnvLit F C i) (j : InductiveId) : indIsPropAndPars C j = indIsPropAndPars F j := by
  simp only [indIsPropAndPars, hE.ind j]

theorem EnvLit.atLit (hE : EnvLit F C i) {t v s : LBTerm} {k : Nat} (h : LBEval defaultFlags F t v) (e : t = LM.Init.numL i k)
    (hs : LBEval defaultFlags C s (LM.Init.numL i k)) : ∃ v', LBEval defaultFlags C s v' ∧ LitV C i v v' := by
  subst e
  rw [Test.LBEval.deterministic h (hE.num k)]
  exact ⟨_, hs, .numL k⟩

/-- **A program with compact terms in place of numerals has a related value.** -/
theorem LitR.eval (hE : EnvLit F C i) {t v : LBTerm} (h : LBEval defaultFlags F t v) :
    ∀ {t' : LBTerm}, LitR C i t t' → ∃ v', LBEval defaultFlags C t' v' ∧ LitV C i v v' := by
  induction h using LBEval.ind with
  | box h₁ h₂ ih₁ ih₂ =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.box h₁ h₂) e hv
    | app hf ha =>
      obtain ⟨f', ef, sf⟩ := ih₁ hf
      obtain ⟨a', ea, -⟩ := ih₂ ha
      cases sf
      exact ⟨.box, .box ef ea, .box⟩
  | beta h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.beta h₁ h₂ h₃) e hv
    | app hf ha =>
      obtain ⟨f', ef, sf⟩ := ih₁ hf
      obtain ⟨a', ea, sa⟩ := ih₂ ha
      cases sf with
      | lambda hb =>
        obtain ⟨r, er, sr⟩ := ih₃ (LitR.csubst sa.toR hb 0)
        exact ⟨r, .beta ef ea er, sr⟩
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.zeta h₁ h₂) e hv
    | letIn hb hc =>
      obtain ⟨b', eb, sb⟩ := ih₁ hb
      obtain ⟨r, er, sr⟩ := ih₂ (LitR.csubst sb.toR hc 0)
      exact ⟨r, .zeta eb er, sr⟩
  | iota h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.iota h₁ h₂ h₃ h₄ h₅ h₆ h₇) e hv
    | case hd hbs =>
      obtain ⟨v', ev, sv⟩ := ih₁ hd
      obtain ⟨as', rfl, sas⟩ := sv.ctorSpine
      obtain ⟨b', hb', sb⟩ := hbs.get h₄
      obtain ⟨r, er, sr⟩ := ih₂ (LitR.substl (sas.drop _).reverse sb)
      exact ⟨r, .iota h₁ ev (by rw [hE.pars]; exact h₃) hb' (by rw [← sas.length]; exact h₅)
        (by rw [← (sas.drop _).length]; exact h₆) er, sr⟩
  | iotaBlock h₁ => cases h₁
  | iotaSing h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.iotaSing h₁ h₂ h₃ h₄ h₅) e hv
    | case hd hbs =>
      subst h₄
      obtain ⟨v', ev, sv⟩ := ih₁ hd
      cases sv
      cases hbs with
      | cons hb hn =>
        cases hn
        obtain ⟨r, er, sr⟩ := ih₂ (LitR.substl (LitL.boxes _) hb)
        exact ⟨r, .iotaSing h₁ ev (by rw [hE.isProp]; exact h₃) rfl er, sr⟩
  | fix h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.fix h₁ h₂ h₃ h₄ h₅) e hv
    | app hf ha =>
      obtain ⟨f', ef, sf⟩ := ih₁ hf
      obtain ⟨ds', as', rfl, sd, sas⟩ := sf.fixSpine
      obtain ⟨a', ea, sa⟩ := ih₂ ha
      obtain ⟨fn', hfn, sfn⟩ := sd.cunfoldFix h₄
      obtain ⟨r, er, sr⟩ := ih₃ (.app (LitR.mkApps sas sfn) sa.toR)
      rw [sas.length] at hfn
      exact ⟨r, .fix h₁ ef ea hfn er, sr⟩
  | fixValue h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.fixValue h₁ h₂ h₃ h₄ h₅) e hv
    | app hf ha =>
      obtain ⟨f', ef, sf⟩ := ih₁ hf
      obtain ⟨a', ea, sa⟩ := ih₂ ha
      have sf' := sf
      obtain ⟨ds', as', rfl, sd, sas⟩ := sf.fixSpine
      obtain ⟨fn', hfn, -⟩ := sd.cunfoldFix h₄
      exact ⟨_, .fixValue h₁ ef ea hfn (by rw [← sas.length]; exact h₅), .app sf' sa⟩
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.delta h₁ h₂ h₃) e hv
    | const =>
      obtain ⟨cb', b', hl, hb, sb⟩ := hE.const _ _ _ h₁ h₂
      obtain ⟨r, er, sr⟩ := ih sb
      exact ⟨r, .delta hl hb er, sr⟩
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.proj h₁ h₂ h₃ h₄ h₅ h₆) e hv
    | proj hd =>
      obtain ⟨v', ev, sv⟩ := ih₁ hd
      obtain ⟨as', rfl, sas⟩ := sv.ctorSpine
      obtain ⟨a', ha', sa⟩ := sas.get h₅
      obtain ⟨r, er, sr⟩ := ih₂ sa
      exact ⟨r, .proj h₁ ev (by rw [hE.pars]; exact h₃) (by rw [← sas.length]; exact h₄) ha' er, sr⟩
  | projBlock h₁ => cases h₁
  | projProp h₁ h₂ h₃ ih₁ =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.projProp h₁ h₂ h₃) e hv
    | proj hd =>
      obtain ⟨v', ev, sv⟩ := ih₁ hd
      cases sv
      exact ⟨.box, .projProp h₁ ev (by rw [hE.isProp]; exact h₃), .box⟩
  | construct h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.construct h₁ h₂ h₃ h₄ h₅) e hv
    | app hf ha =>
      obtain ⟨f', ef, sf⟩ := ih₁ hf
      obtain ⟨a', ea, sa⟩ := ih₂ ha
      have sf' := sf
      obtain ⟨as', rfl, sas⟩ := sf.ctorSpine
      exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← sas.length]; exact h₄) ea, .app sf' sa⟩
  | constructBlock h₁ => cases h₁
  | appCong h₁ h₂ h₃ ih₁ ih₂ =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.appCong h₁ h₂ h₃) e hv
    | app hf ha =>
      obtain ⟨f', ef, sf⟩ := ih₁ hf
      obtain ⟨a', ea, sa⟩ := ih₂ ha
      refine ⟨_, .appCong ef ?_ ea, .app sf sa⟩
      simp only [isFixApp, sf.heads.1, sf.heads.2.1, sf.heads.2.2, sf.lam.1, sf.lam.2, defaultFlags, ite_true] at h₂ ⊢
      exact h₂
  | prim =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit .prim e hv
    | prim => exact ⟨_, .prim, .prim _⟩
  | atom ha =>
    intro t' hs
    cases hs with
    | lit e _ _ hv => exact hE.atLit (.atom ha) e hv
    | box => exact ⟨_, .atom rfl, .box⟩
    | lambda hb => exact ⟨_, .atom rfl, .lambda hb⟩
    | fix hd => exact ⟨_, .atom rfl, .fix hd⟩
    | construct has =>
      cases has with
      | nil => exact ⟨_, .atom (by simp only [lbAtom, hE.ctor] at ha ⊢; exact ha), .ctor _ _⟩
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha

/-- **A program with compact terms in place of numerals computes the same number.** -/
theorem LitR.eval_nat (hE : EnvLit F C i) {t t' : LBTerm} {n : Nat} (h : LitR C i t t')
    (hv : LBEval defaultFlags F t (LM.Init.numL i n)) : LBEval defaultFlags C t' (LM.Init.numL i n) := by
  obtain ⟨v', ev, sv⟩ := LitR.eval hE hv h
  rw [sv.numL_inv] at ev
  exact ev

end LcnfGen.Lit
