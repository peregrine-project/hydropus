import NaturalModel.EraseSim2.Strict
import NaturalModel.EraseSim2.Wk

/-!
# The pipeline's `recLets` against the nested β-form of the recursor encoding

`visitRec` emits `let m₁ := a₁ in … let m_N := a_N in mkApps F (is' ++ [t'])` (`recLets`). The
concrete encoding `recEnc` (`RecEnc.lean`) erases Metalean's `recr` node to the nested
β-redexes `(λ m₁. … (λ m_N. mkApps F' [m']) e_N …) e₁` (`recApps`), with the same fixpoint. Both
sides evaluate the minors in order and then the body under the minors' values; `or_recLets`
relates them by iterating `or_letBeta` over `SExt S d`, the extension of the substitution relation
`S` by `d` pairs of `VRel`-related closed values.
-/

namespace NaturalModel.EraseSim3

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real

/-! ## Lifts cancelled by substitution -/

mutual
theorem csubst_liftS (u : LBTerm) (n : Nat) : ∀ (t : LBTerm) (k : Nat),
    csubst u k (lbLift (n + 1) k t) = lbLift n k t
  | .box, _ => rfl
  | .bvar i, k => by
    by_cases h : k ≤ i
    · simp only [lbLift, ite_eq_left h, csubst]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
    · simp only [lbLift, ite_eq_right h, csubst]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | .fvar _, _ => rfl
  | .lambda na b, k => by simp only [lbLift, csubst, csubst_liftS u n b (k + 1)]
  | .letIn na b b', k => by
    simp only [lbLift, csubst, csubst_liftS u n b k, csubst_liftS u n b' (k + 1)]
  | .app f a, k => by simp only [lbLift, csubst, csubst_liftS u n f k, csubst_liftS u n a k]
  | .const _, _ => rfl
  | .construct i c args, k => by simp only [lbLift, csubst, csubst_liftSL u n args k]
  | .case ip c brs, k => by
    simp only [lbLift, csubst, csubst_liftS u n c k, csubst_liftSB u n brs k]
  | .proj p c, k => by simp only [lbLift, csubst, csubst_liftS u n c k]
  | .fix defs i, k => by
    simp only [lbLift, csubst, TargetLift.length_lbLiftD, csubst_liftSD u n defs (k + defs.length)]
  | .prim _, _ => rfl
theorem csubst_liftSL (u : LBTerm) (n : Nat) : ∀ (as : List LBTerm) (k : Nat),
    csubstL u k (lbLiftL (n + 1) k as) = lbLiftL n k as
  | [], _ => rfl
  | a :: as, k => by
    simp only [lbLiftL, csubstL, csubst_liftS u n a k, csubst_liftSL u n as k]
theorem csubst_liftSB (u : LBTerm) (n : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    csubstB u k (lbLiftB (n + 1) k bs) = lbLiftB n k bs
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [lbLiftB, csubstB, csubst_liftS u n b (k + ns.length), csubst_liftSB u n bs k]
theorem csubst_liftSD (u : LBTerm) (n : Nat) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    csubstD u k (lbLiftD (n + 1) k ds) = lbLiftD n k ds
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by
    simp only [lbLiftD, csubstD, csubst_liftS u n b k, csubst_liftSD u n ds k]
end

mutual
theorem lbLift_zero : ∀ (t : LBTerm) (k : Nat), lbLift 0 k t = t
  | .box, _ => rfl
  | .bvar i, k => by by_cases h : k ≤ i <;> simp [lbLift, h]
  | .fvar _, _ => rfl
  | .lambda na b, k => by simp only [lbLift, lbLift_zero b (k + 1)]
  | .letIn na b b', k => by simp only [lbLift, lbLift_zero b k, lbLift_zero b' (k + 1)]
  | .app f a, k => by simp only [lbLift, lbLift_zero f k, lbLift_zero a k]
  | .const _, _ => rfl
  | .construct i c args, k => by simp only [lbLift, lbLiftL_zero args k]
  | .case ip c brs, k => by simp only [lbLift, lbLift_zero c k, lbLiftB_zero brs k]
  | .proj p c, k => by simp only [lbLift, lbLift_zero c k]
  | .fix defs i, k => by simp only [lbLift, lbLiftD_zero defs (k + defs.length)]
  | .prim _, _ => rfl
theorem lbLiftL_zero : ∀ (as : List LBTerm) (k : Nat), lbLiftL 0 k as = as
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, lbLift_zero a k, lbLiftL_zero as k]
theorem lbLiftB_zero : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), lbLiftB 0 k bs = bs
  | [], _ => rfl
  | (ns, b) :: bs, k => by simp only [lbLiftB, lbLift_zero b (k + ns.length), lbLiftB_zero bs k]
theorem lbLiftD_zero : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), lbLiftD 0 k ds = ds
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by simp only [lbLiftD, lbLift_zero b k, lbLiftD_zero ds k]
end

theorem substl_lift_self : ∀ (vs : List LBTerm) (t : LBTerm),
    substl vs (lbLift vs.length 0 t) = t
  | [], t => by simp [substl, lbLift_zero]
  | v :: vs, t => by
    show substl vs (csubst v 0 (lbLift (vs.length + 1) 0 t)) = t
    rw [csubst_liftS]; exact substl_lift_self vs t

theorem substl_append (vs σ : List LBTerm) (t : LBTerm) :
    substl (vs ++ σ) t = substl σ (substl vs t) := by
  simp [substl, List.foldl_append]

theorem substl_append_lift (vs σ : List LBTerm) (t : LBTerm) :
    substl (vs ++ σ) (lbLift vs.length 0 t) = substl σ t := by
  rw [substl_append, substl_lift_self]

/-! ## The nested β-form -/

/-- The nested β-redexes `(λ. … (λ. b) e_N↑ …) e₁`, the bound term at position `d` lifted by `d`
(the mirror of `recLets`). -/
def recApps : Nat → List LBTerm → LBTerm → LBTerm
  | _, [], b => b
  | d, e :: es, b => .app (.lambda .anon (recApps (d + 1) es b)) (lbLift d 0 e)

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

variable (fl lenv) in
/-- The substitution relation `S` extended by `d` pairs of `VRel k`-related closed values. -/
def SExt (S : Nat → List LBTerm → List LBTerm → Prop) (d k : Nat) (σl σr : List LBTerm) : Prop :=
  ∃ vs ws σl₀ σr₀, σl = vs ++ σl₀ ∧ σr = ws ++ σr₀ ∧ vs.length = d ∧ ws.length = d ∧
    S k σl₀ σr₀ ∧ List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧
      LBEval fl lenv a a ∧ LBEval fl lenv b b ∧ VRel fl lenv k a b) vs ws

theorem SExt.ok {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat}
    (hS : SubOK fl lenv S nl nr) (d : Nat) : SubOK fl lenv (SExt fl lenv S d) (d + nl) (d + nr) where
  mono := by
    rintro k k' σl σr ⟨vs, ws, σl₀, σr₀, rfl, rfl, h₁, h₂, h₃, h₄⟩ hk
    exact ⟨vs, ws, σl₀, σr₀, rfl, rfl, h₁, h₂, hS.mono h₃ hk,
      h₄.imp fun _ _ ⟨x₁, x₂, x₃, x₄, x₅⟩ => ⟨x₁, x₂, x₃, x₄, vrel_mono x₅ hk⟩⟩
  left := by
    rintro k σl σr ⟨vs, ws, σl₀, σr₀, rfl, rfl, h₁, h₂, h₃, h₄⟩
    refine ⟨by simp [h₁, (hS.left h₃).1], fun t ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨b, hb⟩ := forall₂_mem_left h₄ t ht
      exact ⟨hb.1, hb.2.2.1⟩
    · exact (hS.left h₃).2 t ht
  right := by
    rintro k σl σr ⟨vs, ws, σl₀, σr₀, rfl, rfl, h₁, h₂, h₃, h₄⟩
    refine ⟨by simp [h₂, (hS.right h₃).1], fun t ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨b, hb⟩ := forall₂_mem_left h₄.flip t ht
      exact hb.2.1
    · exact (hS.right h₃).2 t ht

theorem SExt.zero {S : Nat → List LBTerm → List LBTerm → Prop} {k : Nat} {σl σr : List LBTerm} :
    SExt fl lenv S 0 k σl σr ↔ S k σl σr := by
  constructor
  · rintro ⟨vs, ws, σl₀, σr₀, rfl, rfl, h₁, h₂, h₃, -⟩
    rw [List.length_eq_zero_iff] at h₁ h₂; subst h₁ h₂; exact h₃
  · intro h; exact ⟨[], [], σl, σr, rfl, rfl, rfl, rfl, h, .nil⟩

theorem or_sext_zero {S : Nat → List LBTerm → List LBTerm → Prop} {a b : LBTerm} :
    OR fl lenv (SExt fl lenv S 0) a b ↔ OR fl lenv S a b := by
  constructor
  · intro h k σl σr hσ; exact h k σl σr (SExt.zero.mpr hσ)
  · intro h k σl σr hσ; exact h k σl σr (SExt.zero.mp hσ)

/-- Lifted terms are related under the extension as the terms are under `S`. -/
theorem or_sext_lift {S : Nat → List LBTerm → List LBTerm → Prop} {d : Nat} {a e : LBTerm}
    (h : OR fl lenv S a e) : OR fl lenv (SExt fl lenv S d) (lbLift d 0 a) (lbLift d 0 e) := by
  rintro k σl σr ⟨vs, ws, σl₀, σr₀, rfl, rfl, h₁, h₂, h₃, -⟩
  have e₁ := substl_append_lift vs σl₀ a
  have e₂ := substl_append_lift ws σr₀ e
  rw [h₁] at e₁; rw [h₂] at e₂
  rw [e₁, e₂]; exact h k σl₀ σr₀ h₃

/-- **The let-spine of `visitRec` against the nested β-form**: minors related under `S`, bodies
related under the extension by the minors' values. -/
theorem or_recLets (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat} (hS : SubOK fl lenv S nl nr) :
    ∀ (L : List (LBTerm × Erasure.RecMinor)) (es : List LBTerm) (d : Nat) (b b' : LBTerm),
      L.length = es.length →
      (∀ (i : Nat) (a : LBTerm) (mi : Erasure.RecMinor) (e : LBTerm), L[i]? = some (a, mi) → es[i]? = some e →
        closedn nl a = true ∧ closedn nr e = true ∧ OR fl lenv S a e) →
      OR fl lenv (SExt fl lenv S (d + L.length)) b b' →
      OR fl lenv (SExt fl lenv S d) (recLets d L b) (recApps d es b')
  | [], es, d, b, b', hlen, _, hb => by
    cases es with
    | nil => simpa [recLets, recApps] using hb
    | cons => simp at hlen
  | (a, mi) :: L, es, d, b, b', hlen, hm, hb => by
    cases es with
    | nil => simp at hlen
    | cons e es =>
      simp only [recLets, recApps]
      obtain ⟨hca, hce, hae⟩ := hm 0 a mi e rfl rfl
      have ih := or_recLets hcl hfl hS L es (d + 1) b b' (by simpa using hlen)
        (fun i a' mi' e' h₁ h₂ => hm (i + 1) a' mi' e' (by simpa using h₁) (by simpa using h₂))
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)
      refine or_letBeta hcl hfl (SExt.ok hS d) (S' := SExt fl lenv S (d + 1))
        (by have := TargetLift.closedn_lbLift d a nl 0 hca (Nat.zero_le _); rwa [Nat.add_comm] at this)
        (by have := TargetLift.closedn_lbLift d e nr 0 hce (Nat.zero_le _); rwa [Nat.add_comm] at this)
        ?_ (or_sext_lift hae) ih
      rintro k j σl σr va wa ⟨vs, ws, σl₀, σr₀, rfl, rfl, h₁, h₂, h₃, h₄⟩ hj hva hwa hva' hwa' hr
      refine ⟨va :: vs, wa :: ws, σl₀, σr₀, rfl, rfl, by simp [h₁], by simp [h₂],
        hS.mono h₃ hj, .cons ⟨hva, hwa, hva', hwa', hr⟩ ?_⟩
      exact h₄.imp fun _ _ ⟨x₁, x₂, x₃, x₄, x₅⟩ => ⟨x₁, x₂, x₃, x₄, vrel_mono x₅ hj⟩

variable (fl lenv) in
/-- `VRel k`-related closed values, pointwise. -/
def VRels (k : Nat) (vs ws : List LBTerm) : Prop :=
  List.Forall₂ (fun a b => closedn 0 a = true ∧ closedn 0 b = true ∧
    LBEval fl lenv a a ∧ LBEval fl lenv b b ∧ VRel fl lenv k a b) vs ws

variable (fl lenv) in
/-- **The fixpoint condition of the recursor encoding**: the pipeline's fixpoint `F` and the
encoding's `F'` (both closed under the `N` minors), at `VRel`-related minor values, applied to
`CR`-related closed majors whose left values satisfy `P`, are `CR`-related. `P` is the typed
condition (the left major is not `□` where the right one is a constructor of a non-propositional
inductive, hereditarily at the recursive fields). -/
def FixRel (N : Nat) (P : LBTerm → Prop) (F F' : LBTerm) : Prop :=
  ∀ k vs ws, vs.length = N → ws.length = N → VRels fl lenv k vs ws →
    ∀ a a', closedn 0 a = true → closedn 0 a' = true → CR fl lenv k a a' →
      (∀ v, LBEval fl lenv a v → P v) →
      CR fl lenv k (.app (substl vs F) a) (.app (substl ws F') a')

/-- **The body of the recursor spine**: the fixpoint applied to the lifted major. -/
theorem or_recBody {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr N : Nat}
    (hS : SubOK fl lenv S nl nr) {F F' maj m : LBTerm} {P : LBTerm → Prop}
    (hF : closedn N F = true) (hF' : closedn N F' = true)
    (hcm : closedn nl maj = true) (hcm' : closedn nr m = true) (hmaj : OR fl lenv S maj m)
    (hP : ∀ k σl σr, S k σl σr → ∀ v, LBEval fl lenv (substl σl maj) v → P v)
    (hfix : FixRel fl lenv N P F F') :
    OR fl lenv (SExt fl lenv S N) (.app F (lbLift N 0 maj)) (.app F' (lbLift N 0 m)) := by
  rintro k σl σr ⟨vs, ws, σl₀, σr₀, rfl, rfl, h₁, h₂, h₃, h₄⟩
  have cv : ∀ t ∈ vs, closedn 0 t = true := fun t ht => (forall₂_mem_left h₄ t ht).choose_spec.1
  have cw : ∀ t ∈ ws, closedn 0 t = true := fun t ht =>
    (forall₂_mem_left h₄.flip t ht).choose_spec.2.1
  have e₁ := substl_append_lift vs σl₀ maj
  have e₂ := substl_append_lift ws σr₀ m
  rw [h₁] at e₁; rw [h₂] at e₂
  rw [substl_app, substl_app, e₁, e₂, substl_append, substl_append,
    substl_closed _ _ (inst_closed cv h₁ hF), substl_closed _ _ (inst_closed cw h₂ hF')]
  exact hfix k vs ws h₁ h₂ h₄ _ _ (inst_closed (hS.closedL h₃) (hS.left h₃).1 hcm)
    (inst_closed (hS.closedR h₃) (hS.right h₃).1 hcm') (hmaj k σl₀ σr₀ h₃) (hP k σl₀ σr₀ h₃)

/-- **The recursor spine** (without indices): the let-bound minors around the
fixpoint applied to the major, against the encoding's nested β-form with the same structure. -/
theorem or_recSpine (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {S : Nat → List LBTerm → List LBTerm → Prop} {nl nr : Nat} (hS : SubOK fl lenv S nl nr)
    (L : List (LBTerm × Erasure.RecMinor)) (es : List LBTerm) (hlen : L.length = es.length)
    (hm : ∀ (i : Nat) (a : LBTerm) (mi : Erasure.RecMinor) (e : LBTerm), L[i]? = some (a, mi) →
      es[i]? = some e → closedn nl a = true ∧ closedn nr e = true ∧ OR fl lenv S a e)
    {F F' maj m : LBTerm} {P : LBTerm → Prop}
    (hF : closedn L.length F = true) (hF' : closedn L.length F' = true)
    (hcm : closedn nl maj = true) (hcm' : closedn nr m = true) (hmaj : OR fl lenv S maj m)
    (hP : ∀ k σl σr, S k σl σr → ∀ v, LBEval fl lenv (substl σl maj) v → P v)
    (hfix : FixRel fl lenv L.length P F F') :
    OR fl lenv S (recLets 0 L (.app F (lbLift L.length 0 maj)))
      (recApps 0 es (.app F' (lbLift L.length 0 m))) :=
  or_sext_zero.mp (or_recLets hcl hfl hS L es 0 _ _ hlen hm
    (by rw [Nat.zero_add]; exact or_recBody hS hF hF' hcm hcm' hmaj hP hfix))

end NaturalModel.EraseSim3
