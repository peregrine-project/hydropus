import LcnfProof.Sim.AdequacyGlobals
import LcnfProof.Sim.AdequacySubst

/-!
# The members of recursive components (`FixMember`)

`addFix` translates the members `names` of a recursive component with the fresh variables `ids`
as the heads of the members (`Γfix`), abstracts `ids` in each body (`brBody`), and binds each
member's constant to `fix defs i`. `FixShape` records this. `fixMember_of`: from `FixShape`, the
substitution of the fixpoints for `ids` (`TrCode.substHeads`) gives `FixMember`, the clause of
`GlobalsEnv.code` for recursive declarations.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

/-- The variables of `freshFVarId`. -/
def isPure : FVarId → Bool
  | ⟨.num (.str .anonymous "_pure") _⟩ => true
  | _ => false

theorem freshList_pure (k n : Nat) : ∀ x ∈ freshList k n, isPure x = true := by
  intro x hx
  simp only [freshList, List.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  rfl

theorem freshList_nodup (k n : Nat) : (freshList k n).Nodup := by
  unfold freshList
  refine List.Pairwise.map _ (fun a b hab h => hab ?_) List.nodup_range
  simp only [FVarId.mk.injEq, Name.num.injEq, true_and] at h
  omega

theorem freshList_length (k n : Nat) : (freshList k n).length = n := by simp [freshList]

theorem updMany_not_mem (g : FVarId → LBTerm) {x : FVarId} :
    ∀ (ps : List FVarId) (ts : List LBTerm), x ∉ ps → updMany g ps ts x = g x
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, t :: ts, hx => by
    simp only [updMany]
    rw [updMany_not_mem _ ps ts (fun h => hx (.tail _ h))]
    simp only [upd]
    have : (p == x) = false := by
      cases h : (p == x)
      · rfl
      · exact absurd (.head _ |> ((fvarId_beq_iff _ _).mp h ▸ ·)) hx
    rw [this]; rfl

theorem updMany_get (g : FVarId → LBTerm) : ∀ (ps : List FVarId) (ts : List LBTerm),
    ps.Nodup → ∀ (k : Nat) (x : FVarId) (t : LBTerm), ps[k]? = some x → ts[k]? = some t →
      updMany g ps ts x = t
  | [], _, _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, _, _, h => by cases h
  | p :: ps, t :: ts, hnd, 0, x, t', hx, ht => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx ht
    subst hx ht
    simp only [updMany]
    rw [updMany_not_mem _ ps ts (List.nodup_cons.mp hnd).1]
    simp [upd]
  | p :: ps, t :: ts, hnd, k + 1, x, t', hx, ht => by
    simp only [List.getElem?_cons_succ] at hx ht
    simp only [updMany]
    exact updMany_get _ ps ts (List.nodup_cons.mp hnd).2 k x t' hx ht

/-! ## The shape of a recursive component -/

/-- The context of the translation of a recursive component's bodies: the members `names` have
the variables `ids` as heads, the other constants of `allNames` their constants. -/
def Γfix (Γ : Ctx) (allNames names : List Name) (ids : List FVarId) : Ctx :=
  { Γ with H := fun n h => (n ∈ allNames ∧ h = .const (toKername n)) ∨
      ∃ (k : Nat) (x : FVarId), names[k]? = some n ∧ ids[k]? = some x ∧ h = .fvar x }

/-- What `addFix` produces for the members `names`: distinct fresh variables `ids`, and for each
member `k` the definition `brBody ids (lambdas ps tb)` with `tb` a translation of its code in
`Γfix`, closed, with free variables among its parameters and `ids`. -/
def FixDataX (Γ : Ctx) (Xc : Name → Prop) (allNames names : List Name) (ids : List FVarId)
    (defs : List (@FixDef LBTerm)) : Prop :=
  ids.Nodup ∧ (∀ x ∈ ids, isPure x = true) ∧ ids.length = names.length ∧
  defs.length = names.length ∧
  ∀ (k : Nat) (n : Name), names[k]? = some n → n ∈ allNames ∧ ∃ d body tb nm, Γ.D n = some d ∧
    d.value = .code body ∧
    defs[k]? = some (⟨nm, brBody ids (lambdas d.params tb), 0⟩ : @FixDef LBTerm) ∧
    TrCodeX (Γfix Γ allNames names ids) Xc body tb ∧ closedn 0 tb = true ∧
    FVIn (declParams d ++ ids) tb ∧ varsAll (fun x => !isPure x) body = true ∧
    (declParams d).all (fun x => !isPure x) = true ∧ declParams d ≠ []

/-- `fix defs j` is the member `c` of a recursive component translated by `addFix`. -/
def FixShapeX (Γ : Ctx) (Xc : Name → Prop) (allNames : List Name) (c : Name) (defs : List (@FixDef LBTerm))
    (j : Nat) : Prop :=
  ∃ names ids, names[j]? = some c ∧ FixDataX Γ Xc allNames names ids defs

/-- `FixDataX`, `FixShapeX` without extern constructors. -/
abbrev FixData (Γ : Ctx) := FixDataX Γ noX
abbrev FixShape (Γ : Ctx) := FixShapeX Γ noX

theorem closednD_of {k : Nat} : ∀ (ds : List (@FixDef LBTerm)),
    (∀ d ∈ ds, closedn k d.body = true) → closednD k ds = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [closednD, Bool.and_eq_true]
    exact ⟨h _ (.head _), closednD_of ds (fun d hd => h d (.tail _ hd))⟩

theorem hasFVarD_of {y : FVarId} : ∀ (ds : List (@FixDef LBTerm)),
    (∀ d ∈ ds, hasFVar y d.body = false) → hasFVarD y ds = false
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [hasFVarD, Bool.or_eq_false_iff]
    exact ⟨h _ (.head _), hasFVarD_of ds (fun d hd => h d (.tail _ hd))⟩

theorem FixDataX.body {Γ : Ctx} {Xc : Name → Prop} {allNames names : List Name} {ids : List FVarId}
    {defs : List (@FixDef LBTerm)} (hD : FixDataX Γ Xc allNames names ids defs) {df : @FixDef LBTerm}
    (hdf : df ∈ defs) : ∃ (k : Nat) (n : Name) (d : Decl .pure) (tb : LBTerm),
      names[k]? = some n ∧ Γ.D n = some d ∧
      df.body = brBody ids (lambdas d.params tb) ∧ closedn 0 tb = true ∧
      FVIn (declParams d ++ ids) tb := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hdf
  have hk' : k < names.length := hD.2.2.2.1 ▸ hk
  obtain ⟨-, d, body, tb, nm, hd, -, hdk, -, hcl, hfv, -, -⟩ :=
    hD.2.2.2.2 k names[k] (List.getElem?_eq_getElem hk')
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hdk
  exact ⟨k, names[k], d, tb, List.getElem?_eq_getElem hk', hd, by rw [hdk], hcl, hfv⟩

theorem FixDataX.closed {Γ : Ctx} {Xc : Name → Prop} {allNames names : List Name} {ids : List FVarId}
    {defs : List (@FixDef LBTerm)} (hD : FixDataX Γ Xc allNames names ids defs) (j : Nat) :
    closedn 0 (.fix defs j) = true := by
  simp only [closedn, Nat.zero_add]
  refine closednD_of _ (fun df hdf => ?_)
  obtain ⟨k, n, d, tb, -, -, hb, hcl, -⟩ := hD.body hdf
  rw [hb, hD.2.2.2.1, ← hD.2.2.1]
  exact brBody_closed _ _ ((lambdas_Lams _ _).closed hcl)

theorem FixDataX.noFV {Γ : Ctx} {Xc : Name → Prop} {allNames names : List Name} {ids : List FVarId}
    {defs : List (@FixDef LBTerm)} (hD : FixDataX Γ Xc allNames names ids defs) (j : Nat) :
    NoFV (.fix defs j) := by
  intro y
  simp only [hasFVar]
  refine hasFVarD_of _ (fun df hdf => ?_)
  obtain ⟨k, n, d, tb, -, -, hb, -, hfv⟩ := hD.body hdf
  rw [hb]
  have h1 : FVIn ids (lambdas d.params tb) := Lams.fv (lambdas_Lams _ _) hfv
  exact brBody_fv (xs := []) ids (by simpa using h1) y (by simp)

section
variable {σ : FVarId → LBTerm} {xs : List FVarId} (hσ : ∀ z ∈ xs, NoFV (σ z)) (y : FVarId)

include hσ in
mutual
theorem hasFVar_subst_in : ∀ (t : LBTerm), FVIn xs t → hasFVar y (subst σ t) = false
  | .box, _ => rfl
  | .bvar _, _ => rfl
  | .fvar z, h => by
    simp only [subst]
    by_cases hz : z ∈ xs
    · exact hσ z hz y
    · have := h z hz
      simp [hasFVar] at this
  | .lambda na b, h => by
    simp only [subst, hasFVar]
    exact hasFVar_subst_in b (fun z hz => by simpa [hasFVar] using h z hz)
  | .letIn na b b', h => by
    simp only [subst, hasFVar, Bool.or_eq_false_iff]
    exact ⟨hasFVar_subst_in b (fun z hz => by have := h z hz; simp [hasFVar] at this; exact this.1),
      hasFVar_subst_in b' (fun z hz => by have := h z hz; simp [hasFVar] at this; exact this.2)⟩
  | .app u v, h => by
    simp only [subst, hasFVar, Bool.or_eq_false_iff]
    exact ⟨hasFVar_subst_in u (fun z hz => by have := h z hz; simp [hasFVar] at this; exact this.1),
      hasFVar_subst_in v (fun z hz => by have := h z hz; simp [hasFVar] at this; exact this.2)⟩
  | .const _, _ => rfl
  | .construct i c args, h => by
    simp only [subst, hasFVar]
    exact hasFVarL_subst_in args (fun z hz => by simpa [hasFVar] using h z hz)
  | .case (_, _) c brs, h => by
    simp only [subst, hasFVar, Bool.or_eq_false_iff]
    exact ⟨hasFVar_subst_in c (fun z hz => by have := h z hz; simp [hasFVar] at this; exact this.1),
      hasFVarB_subst_in brs (fun z hz => by have := h z hz; simp [hasFVar] at this; exact this.2)⟩
  | .proj p c, h => by
    simp only [subst, hasFVar]
    exact hasFVar_subst_in c (fun z hz => by simpa [hasFVar] using h z hz)
  | .fix defs i, h => by
    simp only [subst, hasFVar]
    exact hasFVarD_subst_in defs (fun z hz => by simpa [hasFVar] using h z hz)
  | .prim _, _ => rfl
theorem hasFVarL_subst_in : ∀ (as : List LBTerm), (∀ z, z ∉ xs → hasFVarL z as = false) →
    hasFVarL y (substL σ as) = false
  | [], _ => rfl
  | a :: as, h => by
    simp only [substL, hasFVarL, Bool.or_eq_false_iff]
    exact ⟨hasFVar_subst_in a (fun z hz => by have := h z hz; simp [hasFVarL] at this; exact this.1),
      hasFVarL_subst_in as (fun z hz => by have := h z hz; simp [hasFVarL] at this; exact this.2)⟩
theorem hasFVarB_subst_in : ∀ (bs : List (List BinderName × LBTerm)),
    (∀ z, z ∉ xs → hasFVarB z bs = false) → hasFVarB y (substB σ bs) = false
  | [], _ => rfl
  | (ns, b) :: bs, h => by
    simp only [substB, hasFVarB, Bool.or_eq_false_iff]
    exact ⟨hasFVar_subst_in b (fun z hz => by have := h z hz; simp [hasFVarB] at this; exact this.1),
      hasFVarB_subst_in bs (fun z hz => by have := h z hz; simp [hasFVarB] at this; exact this.2)⟩
theorem hasFVarD_subst_in : ∀ (ds : List (@FixDef LBTerm)),
    (∀ z, z ∉ xs → hasFVarD z ds = false) → hasFVarD y (substD σ ds) = false
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, h => by
    simp only [substD, hasFVarD, Bool.or_eq_false_iff]
    exact ⟨hasFVar_subst_in b (fun z hz => by have := h z hz; simp [hasFVarD] at this; exact this.1),
      hasFVarD_subst_in ds (fun z hz => by have := h z hz; simp [hasFVarD] at this; exact this.2)⟩
end
end

theorem fixVals_get (defs : List (@FixDef LBTerm)) {k : Nat} (hk : k < defs.length) :
    (fixVals defs)[k]? = some (.fix defs k) := by
  simp [fixVals, hk]

/-- **`FixMember` from `FixShape`**: the substitution of the fixpoints for the variables of
`addFix` turns the translation in `Γfix` into the translation in `Γ`, whose heads include the
fixpoints. -/
theorem fixMember_of {Γ : Ctx} {Xc : Name → Prop} {allNames : List Name}
    (hHfix : ∀ c defs j, FixShapeX Γ Xc allNames c defs j → Γ.H c (.fix defs j))
    (hHc : ∀ c ∈ allNames, Γ.H c (.const (toKername c)))
    {names : List Name} {ids : List FVarId} {defs : List (@FixDef LBTerm)}
    (hFD : FixDataX Γ Xc allNames names ids defs) {j : Nat} {c : Name} {d : Decl .pure}
    {body : Code .pure} (hj : names[j]? = some c) (hd : Γ.D c = some d)
    (hb : d.value = .code body) : FixMemberX Γ Xc (declParams d) body defs j := by
  have hFD' := hFD
  obtain ⟨hnd, hpure, hlen1, hlen2, hall⟩ := hFD'
  obtain ⟨-, d', body', tb, nm, hd', hb', hdj, htr, hcl, hfv, hvars, hps, -⟩ := hall j c hj
  rw [hd] at hd'; cases hd'
  rw [hb] at hb'; cases hb'
  let σ := updMany .fvar ids (fixVals defs)
  have hσids : ∀ k x, ids[k]? = some x → σ x = .fix defs k := by
    intro k x hx
    have hk : k < defs.length := by
      rw [hlen2, ← hlen1]; exact (List.getElem?_eq_some_iff.mp hx).1
    exact updMany_get _ ids _ hnd k x _ hx (fixVals_get defs hk)
  have hS : SubstOk σ (fun x => !isPure x) := by
    refine ⟨fun x hx => ?_, fun z => ?_⟩
    · have : x ∉ ids := fun hm => by have := hpure x hm; simp_all
      exact updMany_not_mem _ ids _ this
    · by_cases hz : z ∈ ids
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
        rw [hσids k _ (List.getElem?_eq_getElem hk)]
        exact .inr ⟨hFD.closed k, hFD.noFV k⟩
      · exact .inl (updMany_not_mem _ ids _ hz)
  have hHs : ∀ n t, (Γfix Γ allNames names ids).H n t → Γ.H n (subst σ t) := by
    intro n t ht
    rcases ht with ⟨hn, rfl⟩ | ⟨k, x, hk, hx, rfl⟩
    · exact hHc n hn
    · simp only [subst]
      rw [hσids k x hx]
      exact hHfix n defs k ⟨names, ids, hk, hFD⟩
  have htr' := TrCode.substHeads (Γ₁ := Γfix Γ allNames names ids) (Γ₂ := Γ) rfl rfl hS hHs (fun _ h => h) htr hvars
  have hfvb : FVIn ids (lambdas d.params tb) := Lams.fv (lambdas_Lams _ _) hfv
  refine ⟨hFD.closed j, hFD.noFV j, nm, ids, lambdas d.params tb, subst σ tb,
    subst σ (lambdas d.params tb), hdj, by rw [hlen1, hlen2], (lambdas_Lams _ _).closed hcl, htr',
    Lams.substHeads hS (lambdas_Lams _ _) hps, ?_, rfl⟩
  intro y
  refine hasFVar_subst_in (xs := ids) (fun z hz => ?_) y _ hfvb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  rw [hσids k _ (List.getElem?_eq_getElem hk)]
  exact hFD.noFV k

end LcnfProof.Sim.Adequacy
