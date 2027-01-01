import LcnfProof.PassB5.Wfix0

/-!
# The fixpoint of a recursor satisfies the condition `wfix`

`wfix t` (`PassB5/GuardedRepr0.lean`) asks that every fixpoint definition in the λ□ term `t` has
principal argument `0` or begins with enough λs. This file proves it for the fixpoint that the eraser
builds for a recursor (`RecFixOf`, `wfix_of_recFixOf`) and for an application `mkApps f args` whose
function and arguments satisfy it (`wfix_mkApps_of`).
-/

open Lean EraseProof Erasure

namespace LcnfProof.LBEnv.G0

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EraseProof.EvalEnv} {lps : List Name}
  {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}

theorem forall_mem_of_getElem' {α β : Type} {as : List α} {bs : List β} {Q : β → Prop}
    (hlen : as.length = bs.length)
    (h : ∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → Q b) : ∀ b ∈ bs, Q b := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  exact h i _ _ (List.getElem?_eq_getElem (hlen ▸ hi)) (List.getElem?_eq_getElem hi)

theorem wfix_of_recFixOf {rv : RecursorVal} {us : List Level} {minors : List RecMinor}
    {F : LBTerm} (hF : RecFixOf E B σ rv us minors F) : wfix F = true := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, hFe, -⟩ := hF
  rw [hFe]
  exact wfix_recFix _ _ _ _ _

theorem wfix_mkApps_of {f : LBTerm} {args : List LBTerm} (hf : wfix f = true)
    (ha : ∀ a ∈ args, wfix a = true) : wfix (mkApps f args) = true := by
  rw [wfix_mkApps, hf, Bool.true_and]
  exact List.all_eq_true.mpr ha

/-- The fixpoint of a block satisfies `wfix`, when the erased bodies do. -/
theorem wfix_fixDefs {ℓ : Nat} {ms : List (FixMember ζ ℓ)} (h : ∀ m ∈ ms, wfix m.b = true) (i : Nat) :
    wfix (.fix (fixDefs ms) i) = true := by
  have key : ∀ (ys : List FVarId) (k : Nat) (b : LBTerm), wfix b = true → wfix (absFixAt ys k b) = true := by
    intro ys
    induction ys with
    | nil => exact fun _ _ h => h
    | cons y ys ih => exact fun k b h => ih (k + 1) _ (wfix_toBvar y k b h)
  have hD : ∀ ds : List (@FixDef LBTerm), (∀ d ∈ ds, wfix d.body = true ∧ d.principalArgIdx = 0) → wfixD ds = true := by
    intro ds
    induction ds with
    | nil => exact fun _ => rfl
    | cons d ds ih =>
      intro h'
      have hds := ih fun d hd => h' d (.tail _ hd)
      obtain ⟨h1, h2⟩ := h' d (.head _)
      obtain ⟨nm, b, r⟩ := d
      dsimp only at h1 h2
      subst h2
      simp [wfixD, h1, hds]
  simp only [wfix]
  refine hD _ fun d hd => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hd
  exact ⟨key _ 0 _ (h m hm), rfl⟩

/-- **Every erasure satisfies the relaxed condition `G0.wfix`.** -/
theorem Erases.wfix0 {e : Lean.Expr} {tb : LBTerm} (h : Erases E B lps σ Γ Δ e tb) :
    wfix tb = true := by
  refine Erases.rec (motive_1 := fun _ _ _ tb _ => wfix tb = true)
    (motive_2 := fun _ _ _ _ br _ => wfix br.2 = true)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h
  case bvar | fvar | const | fixVar | box | litZero => intros; rfl
  case constFix =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih
    exact wfix_fixDefs ih _
  case lam => intro _ _ _ _ _ _ _ _ _ _ _ _ ih; simpa [wfix] using ih
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihv ihb
    simp only [wfix, Bool.and_eq_true]
    exact ⟨ihv, ihb⟩
  case app =>
    intro _ _ _ _ _ _ _ _ _ _ ihf iha
    simp only [wfix, Bool.and_eq_true]
    exact ⟨ihf, iha⟩
  case ctor =>
    intro _ _ _ _ _ _ _ as as' _ _ _ _ hlen _ ih
    exact wfix_mkApps_of rfl (forall_mem_of_getElem' hlen ih)
  case cases =>
    intro _ iv _ _ _ _ _ maj _ pre alts extra brs _ _ _ _ _ _ hlalts _ hlbrs hcf _ hlex _ ihm iha ihe
    refine wfix_mkApps_of ?_ (forall_mem_of_getElem' hlex ihe)
    simp only [wfix, Bool.and_eq_true]
    refine ⟨ihm, ?_⟩
    rw [wfixB_iff]
    refine List.all_eq_true.mpr fun br hbr => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbr
    have hia : i < alts.length := hlbrs ▸ hi
    have hic : i < iv.ctors.length := hlalts ▸ hia
    obtain ⟨kf, hkf⟩ := Option.isSome_iff_exists.1 (hcf i _ (List.getElem?_eq_getElem hic))
    exact iha i _ _ _ kf (List.getElem?_eq_getElem hic) (List.getElem?_eq_getElem hia)
      (List.getElem?_eq_getElem hi) hkf
  case casesReduced =>
    intro _ _ _ _ _ _ _ alt _ _ _ _ extra extra' _ _ _ _ _ _ _ hlex _ iha ihe
    refine wfix_mkApps_of iha fun a ha => ?_
    rcases List.mem_append.1 ha with ha | ha
    · rw [List.eq_of_mem_replicate ha]; rfl
    · exact forall_mem_of_getElem' hlex ihe a ha
  case eta => intro _ _ _ _ _ _ _ _ _ _ ih; exact ih
  case quotMk =>
    intros; rename_i hlex _ iha ihe
    exact wfix_mkApps_of iha (forall_mem_of_getElem' hlex ihe)
  case quotLift =>
    intros; rename_i hlex _ ihf ihq ihe
    refine wfix_mkApps_of ihf fun x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ihq
    · exact forall_mem_of_getElem' hlex ihe x hx
  case recLet =>
    intro _ rv _ minors F _ _ _ maj maj' _ _ _ _ _ mins' is' _ _ hF _ _ hmins _ hlm _ hli _ _ hle _
      ihmin ihis ihmaj ihext
    refine wfix_mkApps_of ?_ (forall_mem_of_getElem' hle ihext)
    refine wfix_recLets 0 _ _ (fun p hp => ?_) ?_
    · exact forall_mem_of_getElem' hlm ihmin p.1 (List.of_mem_zip hp).1
    · refine wfix_mkApps_of (wfix_of_recFixOf hF) fun a ha => ?_
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
      refine wfix_lbLift _ 0 a₀ ?_
      rcases List.mem_append.1 ha₀ with h | h
      · exact forall_mem_of_getElem' hli ihis a₀ h
      · rw [List.mem_singleton.1 h]; exact ihmaj
  case recFix =>
    intro _ rv _ minors F _ _ _ maj _ _ _ _ _ _ ws _ _ _ hF _ _ hmins _ hlw _ hws hli _ _ hle _
      ihmin ihis ihmaj ihext
    refine wfix_mkApps_of ?_ fun a ha => ?_
    · refine wfix_substl _ (fun w hw => ?_) _ (wfix_of_recFixOf hF)
      exact forall_mem_of_getElem' hlw ihmin w (List.mem_reverse.mp hw)
    · rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact forall_mem_of_getElem' hli ihis a ha
        · rw [List.mem_singleton.1 ha]; exact ihmaj
      · exact forall_mem_of_getElem' hle ihext a ha
  case proj => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih; simpa [wfix] using ih
  case litSucc =>
    intro _ _ _ _ _ _ _ _ ih
    simp only [wfix, Bool.and_eq_true]
    exact ⟨rfl, ih⟩
  case mdata => intros; rename_i ih; exact ih
  case done => intros; rename_i ih; exact ih
  case alam => intros; rename_i ih; exact ih
  case intro => intros; rename_i ih; exact ih

end

end LcnfProof.LBEnv.G0
