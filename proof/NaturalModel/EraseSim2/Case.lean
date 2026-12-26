import NaturalModel.EraseSim2.Fix

/-!
# `case`

`or_case`: a left `case` against a right `case` on the same inductive. The branches are related at
every instance (`hbr`: for related closed values of the fields, the instantiated branches are
`CR`-related), and the left discriminant evaluates to `□` only for a propositional inductive
(`hdisc`). The latter is the typing fact of the erasure simulation's §1 (a non-propositional discriminant is not
erased to `□`); it is a hypothesis here: the step-indexed relation is untyped, and `VRel` relates a
left `□` to any right value.
-/

namespace NaturalModel.EraseSim2

open EraseProof NaturalModel.EraseSim NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- Closing substitution of case branches. -/
def substlB (σ : List LBTerm) (brs : List (List BinderName × LBTerm)) :
    List (List BinderName × LBTerm) := σ.foldl (fun brs t => csubstB t 0 brs) brs

theorem substl_case : ∀ (σ : List LBTerm) (ip : InductiveId × Nat) (d : LBTerm)
    (brs : List (List BinderName × LBTerm)),
    substl σ (.case ip d brs) = .case ip (substl σ d) (substlB σ brs)
  | [], _, _, _ => rfl
  | _ :: σ, ip, _, _ => substl_case σ ip _ _

theorem ctor_ind_prop {ind : InductiveId} {c : Nat} {b : Bool} {p : Nat} {cd : ConstructorBody}
    (h : ctorIsPropParsDecl lenv ind c = some (b, p, cd)) : indIsPropAndPars lenv ind = some (b, p) := by
  unfold ctorIsPropParsDecl lookupCtor at h
  unfold indIsPropAndPars
  cases hl : lookupInd lenv ind with
  | none => simp [hl] at h
  | some q =>
    obtain ⟨mib, oib⟩ := q
    cases hc : oib.ctors[c]? with
    | none => simp [hl, hc] at h
    | some cb => simp_all

theorem forall₂_drop {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      List.Forall₂ R (l₁.drop n) (l₂.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ h => forall₂_drop n h

theorem forall₂_reverse {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ R l₁.reverse l₂.reverse := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    simp only [List.reverse_cons]
    exact List.rel_append ih (.cons hr .nil)

theorem forall₂_replicate_box {j : Nat} : ∀ (n : Nat),
    List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧
      LBEval fl lenv b b ∧ VRel fl lenv j a b) (List.replicate n .box) (List.replicate n .box)
  | 0 => .nil
  | n + 1 => .cons ⟨rfl, rfl, lbeval_box_self, lbeval_box_self, vrel_box _ _⟩ (forall₂_replicate_box n)

theorem ctor_npars {ind : InductiveId} {c : Nat} {b : Bool} {p : Nat} {cd : ConstructorBody}
    (h : ctorIsPropParsDecl lenv ind c = some (b, p, cd)) :
    ∀ md id cd', lookupCtor lenv ind c = some (md, id, cd') → md.npars = p := by
  intro md id cd' hl
  simp only [ctorIsPropParsDecl, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2.1

/-- The fields of related constructor spines (the positions from the parameter count on). -/
theorem forall₂_fields {k j : Nat} {ind : InductiveId} {c pars : Nat} {argsl args : List LBTerm}
    (hargs : List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧
      LBEval fl lenv b b) argsl args)
    (hpos : ∀ (i : Nat) a b, argsl[i]? = some a → args[i]? = some b →
      VRel fl lenv k a b ∨ (b = .box ∧ ParamIdx lenv ind c i))
    (hnp : ∀ md id cd, lookupCtor lenv ind c = some (md, id, cd) → md.npars = pars) (hj : j ≤ k) :
    List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧
      LBEval fl lenv b b ∧ VRel fl lenv j a b) (argsl.drop pars) (args.drop pars) := by
  have hl := hargs.length_eq
  refine forall₂_of_getElem? (by simp [hl]) fun i a b ha hb => ?_
  rw [List.getElem?_drop] at ha hb
  have hi : pars + i < argsl.length := (List.getElem?_eq_some_iff.mp ha).1
  have hb' := (List.forall₂_iff_get.mp hargs).2 (pars + i) hi (by omega)
  have e₁ : argsl[pars + i] = a := by rw [List.getElem?_eq_getElem hi] at ha; exact Option.some.inj ha
  have e₂ : args[pars + i] = b := by
    rw [List.getElem?_eq_getElem (by omega)] at hb; exact Option.some.inj hb
  simp only [List.get_eq_getElem, e₁, e₂] at hb'
  refine ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2, ?_⟩
  rcases hpos (pars + i) a b ha hb with h | ⟨-, md, id, cd, hlk, hlt⟩
  · exact vrel_mono h hj
  · rw [hnp md id cd hlk] at hlt; omega

variable {S : Nat → List LBTerm → List LBTerm → Prop}

/-- **`case`.** -/
theorem or_case (hfl : fl.with_constructor_as_block = false)
    {ind : InductiveId} {pars : Nat} {d d' : LBTerm} {brs brs' : List (List BinderName × LBTerm)}
    (hd : OR fl lenv S d d')
    (hbr : ∀ {k σl σr}, S k σl σr → (substlB σl brs).length = (substlB σr brs').length ∧
      ∀ (c : Nat) (brl brr : List BinderName × LBTerm), (substlB σl brs)[c]? = some brl → (substlB σr brs')[c]? = some brr →
        brl.1.length = brr.1.length ∧ ∀ j, j ≤ k → ∀ xs ys,
          List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧ LBEval fl lenv a a ∧
            LBEval fl lenv b b ∧ VRel fl lenv j a b) xs ys → xs.length = brl.1.length →
          CR fl lenv j (substl xs.reverse brl.2) (substl ys.reverse brr.2))
    (hdisc : ∀ {k σl σr}, S k σl σr → LBEval fl lenv (substl σl d) .box →
      ∃ p, indIsPropAndPars lenv ind = some (true, p)) :
    OR fl lenv S (.case (ind, pars) d brs) (.case (ind, pars) d' brs') := by
  intro k σl σr hσ i hi w hw
  rw [substl_case] at hw ⊢
  obtain ⟨hlenb, hbrs⟩ := hbr hσ
  cases hw with
  | @iota _ _ c args n₁ _ cdecl _ br _ n₂ _ h₁ hpp hbr' hlen1 hlen2 h₂ =>
    obtain ⟨vd, hvd, hrd⟩ := hd k σl σr hσ n₁ (by omega) _ h₁
    rcases vrel_inv_ctorApp hrd with rfl | ⟨argsl, rfl, hargs, hpos⟩
    · exfalso
      obtain ⟨p, hp⟩ := hdisc hσ hvd
      have := ctor_ind_prop hpp
      rw [hp] at this
      cases this
    · have hcl : c < (substlB σl brs).length := by
        rw [hlenb]; exact (List.getElem?_eq_some_iff.mp hbr').1
      obtain ⟨brl, hbrl⟩ : ∃ brl, (substlB σl brs)[c]? = some brl :=
        ⟨_, List.getElem?_eq_getElem hcl⟩
      obtain ⟨hbl, H⟩ := hbrs c brl br hbrl hbr'
      have hl := hargs.length_eq
      have hdl : (argsl.drop pars).length = brl.1.length := by
        rw [List.length_drop, hl, ← List.length_drop, hlen2, hbl]
      obtain ⟨v, hv, hr⟩ := H (k - n₁ - 1) (by omega) (argsl.drop pars) (args.drop pars)
        (forall₂_fields hargs hpos (ctor_npars hpp) (by omega))
        hdl n₂ (by omega) w h₂
      exact ⟨v, .iota hfl hvd hpp hbrl (by rw [hl]; exact hlen1) hdl hv, vrel_mono hr (by omega)⟩
  | @iotaSing _ n₁ _ _ _ nm f _ n₂ hpc h₁ hip hb1 h₂ =>
    obtain ⟨vd, hvd, hrd⟩ := hd k σl σr hσ n₁ (by omega) _ h₁
    have hvb : vd = .box := by
      rcases vrel_cases hrd with h | ⟨_, _, _, _, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · cases h
      · simp [isConstructApp, headOf] at h
      · simp [isFixApp, headOf, isFixT] at h
    subst hvb
    rw [hb1] at hlenb hbrs
    obtain ⟨brl, hbrl⟩ : ∃ brl, substlB σl brs = [brl] := by
      match h : substlB σl brs, hlenb with
      | [x], _ => exact ⟨x, rfl⟩
    rw [hbrl] at hbrs
    obtain ⟨hbl, H⟩ := hbrs 0 brl (nm, f) rfl rfl
    obtain ⟨v, hv, hr⟩ := H (k - n₁ - 1) (by omega) (List.replicate brl.1.length .box)
      (List.replicate nm.length .box) (by rw [hbl]; exact forall₂_replicate_box _) (by simp)
      n₂ (by omega) w (by simpa using h₂)
    refine ⟨v, .iotaSing hpc hvd hip (by rw [hbrl]) (by simpa using hv), vrel_mono hr (by omega)⟩
  | atom h => simp [lbAtom] at h

end NaturalModel.EraseSim2

namespace NaturalModel.EraseSim2

open EraseProof NaturalModel.EraseSim NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {S : Nat → List LBTerm → List LBTerm → Prop}

theorem substl_proj : ∀ (σ : List LBTerm) (p : ProjectionInfo) (d : LBTerm),
    substl σ (.proj p d) = .proj p (substl σ d)
  | [], _, _ => rfl
  | _ :: σ, p, _ => substl_proj σ p _

/-- **Projections.** -/
theorem or_proj (hfl : fl.with_constructor_as_block = false) {p : ProjectionInfo} {d d' : LBTerm}
    (hd : OR fl lenv S d d')
    (hdisc : ∀ {k σl σr}, S k σl σr → LBEval fl lenv (substl σl d) .box →
      indIsPropAndPars lenv p.indType = some (true, p.paramCount)) :
    OR fl lenv S (.proj p d) (.proj p d') := by
  intro k σl σr hσ i hi w hw
  rw [substl_proj] at hw ⊢
  cases hw with
  | proj _ h₁ hpp hlen hget h₂ =>
    obtain ⟨vd, hvd, hrd⟩ := hd k σl σr hσ _ (by omega) _ h₁
    rcases vrel_inv_ctorApp hrd with rfl | ⟨argsl, rfl, hargs, hpos⟩
    · exfalso
      have := ctor_ind_prop hpp
      rw [hdisc hσ hvd] at this
      cases this
    · have hl := hargs.length_eq
      have hi' : p.paramCount + p.fieldIdx < argsl.length := by
        rw [hl]; exact (List.getElem?_eq_some_iff.mp hget).1
      obtain ⟨al, hal⟩ : ∃ al, argsl[p.paramCount + p.fieldIdx]? = some al :=
        ⟨_, List.getElem?_eq_getElem hi'⟩
      have hrel := (List.forall₂_iff_get.mp hargs).2 (p.paramCount + p.fieldIdx) hi' (by omega)
      have e₁ : argsl[p.paramCount + p.fieldIdx] = al := by
        rw [List.getElem?_eq_getElem hi'] at hal; exact Option.some.inj hal
      obtain hra | ⟨-, md, id, cd, hlk, hlt⟩ := hpos _ al _ hal hget
      swap
      · rw [ctor_npars hpp md id cd hlk] at hlt; omega
      rw [List.getElem?_eq_getElem (by omega)] at hget
      cases hget
      simp only [List.get_eq_getElem, e₁] at hrel
      obtain ⟨-, -, hval, hvar⟩ := hrel
      obtain rfl := Test.LBEval.deterministic h₂.toEval hvar
      exact ⟨al, .proj hfl hvd hpp (by rw [hl]; exact hlen) hal hval, vrel_mono hra (by omega)⟩
  | projProp hpc h₁ hip =>
    obtain ⟨vd, hvd, hrd⟩ := hd k σl σr hσ _ (by omega) _ h₁
    have hvb : vd = .box := by
      rcases vrel_cases hrd with h | ⟨_, _, _, _, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · cases h
      · simp [isConstructApp, headOf] at h
      · simp [isFixApp, headOf, isFixT] at h
    subst hvb
    exact ⟨.box, .projProp hpc hvd hip, vrel_box _ _⟩
  | atom h => simp [lbAtom] at h

end NaturalModel.EraseSim2
