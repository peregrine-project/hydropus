import NaturalModel.Er.Heads.Defs
import NaturalModel.Struct3.BlockAll

/-!
# The recursor case of `HeadCases` at the subsingleton eliminators

`hcRecr_empty`: a block without constructors, for every erasure — no valuation gives a major
premise. `hcRecr_prop`: a block at level `0` with at most one constructor per sort, no recursive
field and proofs as fields (`And`, `Eq`, `True`), for the erasure with the reference recursor `RSv`:
the minor premise applied to boxes. These are the ports of `headOC_emptyZ` and `real_recrC_enc`.

A constructor with recursive fields is not covered: `RSv` copies the minor premises under binders, and
`HeadCases` does not say that their realizers are closed.
-/

set_option autoImplicit false

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.E4 (RealP EnvOK realP_typeEq)
open NaturalModel.Struct3 (compR_fwd compR_val)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

section empty

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}
variable (W : TreeRelK (MR hm hi ρ) LBTerm)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)} {ι : IndSig}
  (I : Inductive ζ₀ ι)
  (hs : ∀ us k, I.level.eval us = k + 1 → ∀ pv x, (SKX hm hi W).Small k
    (Block.Tree E₀ (MR hm hi ρ) H₀ I us pv x))
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρ) H ν0)
  (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι)
    (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
include hs hE HS hX

/-- **The field `recr` of `HeadCases`** at the head of a block without constructors, for every
erasure: there is no valuation with a major premise. -/
theorem hcRecr_empty (hc : ∀ s, ι.nctors s = 0) {Ep : E4.ErParamsZ ζ} :
    E4.HCRecr E H (SR hm hi ρ) Ep (Head.here.map pre.sigs) := by
  intro n Γ P hP hΓ si ls l ps ms mins is maj tm tmaj T _ hty _ _ γ σ hσ
  exfalso
  obtain ⟨ps₁, ms₁, mins₁, is₁, maj₁, hal, hps, hms, hmins, his, hmaj, hres, hT⟩ := hty.recr_inv
  have hmem := (snd hE HS hΓ hmaj.right (hP.val γ σ hσ)).2
  rw [den_ind, hX.ind Head.here] at hmem
  obtain ⟨t⟩ := NaturalModel.Struct3.SK.nonempty_tree_of_mem (fun k hk => hs _ k hk _) hmem
  cases t with
  | sup x a ch => exact Fin.elim0 (Fin.cast (hc _) a.1)

end empty

section prop

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat} {ρ : RParams}
  {ns : Nat} {Ns : Fin ns → Nat} {ni : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (W : TreeRelK (MR hm hi ρ) LBTerm)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)}
  (I : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg))
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρ) H ν0)
  (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg))
    (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
  (hE₀ : EnvWF (E₀.snoc (.inductive I)))
  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi ρ) H₀ ν)
include hE HS hX hE₀ HS₀

/-- **The recursor case at a subsingleton eliminator**: at level `0`, a recursor node whose minor
premises are realised by `tm` is realised by the minor premise of the constructor applied to boxes,
whatever realises the major premise. -/
theorem realP_recrProp (law : FlatLaw ns Ns N fl) (hNs : ∀ s, Ns s ≤ 1) (hj : ∀ c, j c = 0)
    (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → (MR hm hi ρ).Obj) → List LBTerm → Prop}
    (hP : EnvOK E H P Γ) (hΓ : E[Γ] ⊢ ok) {s : Fin ns} {ls : Fin nl → Level 0} {l : Level 0}
    (h0 : I.level.eval (fun i => (ls i).eval ν0) = 0) (hl : l.eval ν0 ≠ 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin ns → Expr ζ 0 n}
    {mins : (s : Fin ns) → Fin (Ns s) → Expr ζ 0 n}
    {is : Fin (ni s) → Expr ζ 0 n} {maj : Expr ζ 0 n} {T : Expr ζ 0 n}
    (hty : E[Γ] ⊢ .recr (Head.here.map pre.sigs) s ls l ps ms mins is maj : T)
    (tm : (s : Fin ns) → Fin (Ns s) → LBTerm)
    (ih : ∀ s c T', E[Γ] ⊢ mins s c : T' → RealP E H (SR hm hi ρ) P Γ (mins s c) T' (tm s c)) :
    RealP E H (SR hm hi ρ) P Γ (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) T
      (RSv Ns fl k j ar tg (ns + 1) s
        (List.flatten (List.ofFn fun s => List.ofFn fun c => tm s c))) := by
  obtain ⟨ps₁, ms₁, mins₁, is₁, maj₁, hal, hps, hms, hmins, his, hmaj, hres, hT⟩ := hty.recr_inv
  have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
  refine realP_typeEq (SR hm hi ρ) hE HS hP hΓ hT.symm ?_
  clear hty hT
  have hps1 := fun p => (hps p).left
  have hms1 := fun t => (hms t).left
  have hmaj1 : E[Γ] ⊢ maj : .ind (Head.here.map pre.sigs) s ls ps₁ is₁ := hmaj.right
  have CM' := fun s c => ih s c _ (hmins s c).right
  intro γ σ hσ
  have hγ := hP.val γ σ hσ
  rw [substl_RSv _ _ _ _ _ _ (hP.closed γ σ hσ), law.flatten, List.map_ofFn]
  -- the values of the minor premises, in the flat order
  have CM := fun i => CM' (law.unfl i).1 (law.unfl i).2 γ σ hσ
  choose vs hvs using fun i => (CM i).1
  have hvv := fun i => (CM i).2 (vs i) (hvs i)
  have hvv' : ∀ s c, Val ρ (vs (fl s c)) ∧
      (SR hm hi ρ).RelO ((MR hm hi ρ).decode
        (den E (MR hm hi ρ) H ν0 Γ
          ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps₁ ms₁ s c)
          γ))
        (den E (MR hm hi ρ) H ν0 Γ (mins s c) γ) (vs (fl s c)) := by
    intro s c
    have h := hvv (fl s c)
    rw [law.right s c] at h
    exact h
  -- the major premise is a proof, so some tree exists
  have hmem := (snd hE HS hΓ hmaj1 hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change (MR hm hi ρ).Mem _ ((MR hm hi ρ).decode
    (Block.indVal E₀ (MR hm hi ρ) H₀ I _ _ (SKX hm hi W) s _)) at hmem
  simp only [Block.indVal, h0] at hmem
  rw [(MR hm hi ρ).decode_tyVal, (MR hm hi ρ).mem_zero, (MR hm hi ρ).prop_nonempty_iff,
    Equiv.apply_symm_apply] at hmem
  obtain ⟨hnone, hne⟩ := hmem
  have hne : Nonempty (Block.Tree E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps₁ p) γ)
      ⟨s, fun i => den E (MR hm hi ρ) H ν0 Γ (is₁ i) γ⟩) := hne
  have hrec : den E (MR hm hi ρ) H ν0 Γ
      (.recr (Head.here.map pre.sigs) s ls l ps₁ ms₁ mins₁ is₁ maj₁) γ =
      recrVal (SKX hm hi W) ζ₀ E₀ H₀ _ I s (fun i => (ls i).eval ν0) (l.eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps₁ p) γ)
        (fun t => den E (MR hm hi ρ) H ν0 Γ (ms₁ t) γ)
        (fun t c => den E (MR hm hi ρ) H ν0 Γ (mins₁ t c) γ)
        (fun i => den E (MR hm hi ρ) H ν0 Γ (is₁ i) γ)
        (den E (MR hm hi ρ) H ν0 Γ maj₁ γ) := by
    rw [den_recr, hX.recr Head.here]; rfl
  unfold recrVal at hrec
  simp only [h0, hne, ↓reduceDIte] at hrec
  revert hrec
  generalize Classical.choice hne = t
  intro hrec
  have hmv : (fun s c => den E (MR hm hi ρ) H ν0 Γ (mins₁ s c) γ) =
      fun s c => den E (MR hm hi ρ) H ν0 Γ (mins s c) γ := by
    funext s c
    exact (snd hE HS hΓ (hmins s c) hγ).1
  have hcase := NaturalModel.Struct3.SK.caseRule (SKX hm hi W) pre hX hE hE₀ HS₀ ν0 hΓ hps1 hms1
    (fun s c => (hmins s c).right)
    (fun p γ hγ => soundness_env (MR hm hi ρ) H ν0 hE HS (hps1 p) hΓ γ hγ)
    (fun t γ hγ => soundness_env (MR hm hi ρ) H ν0 hE HS (hms1 t) hΓ γ hγ)
    (fun s c γ hγ => soundness_env (MR hm hi ρ) H ν0 hE HS
      (hmins s c).right hΓ γ hγ) γ hγ
  have hmsc : ∀ w ∈ List.ofFn vs, closedn 0 w = true := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
    exact (hvv i).1.2
  have hget : ∀ (f : Fin N → LBTerm) (i : Fin N), (List.ofFn f).getD i .box = f i := by
    intro f i
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  have hvsC : ∀ s c, CompR ρ ((SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
        ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps₁ ms₁ s c)
        γ)) (den E (MR hm hi ρ) H ν0 Γ (mins s c) γ)) ((List.ofFn vs).getD (fl s c) .box) := by
    intro s c
    rw [hget]
    exact compR_val ρ (hvv' s c).1 (hvv' s c).2
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' := envWF_of_snoc hE₀
  have C := rec_claimC (SR hm hi ρ) (SKX hm hi W) pre hX hE hE₀ HS HS₀ hNs
    (fun s => (reachSet (MR hm hi ρ) E₀ H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps₁ p) γ) s).card)
    hfl hΓ hl h0 hps1 hms1 hγ
    (fun _ _ c f tv _ ht hval => card_reach_lt hNs hE₀' hI₀ (HS₀ _) hfl ⟨c, f, tv, rfl, hval⟩ ht)
    (fun s c => den E (MR hm hi ρ) H ν0 Γ (mins s c) γ) _ hmsc hcase hvsC _ t (ns + 1)
    (lt_of_le_of_lt (card_reach_le _) (Nat.lt_succ_self _))
  -- the values
  have hv : den E (MR hm hi ρ) H ν0 Γ
      (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) γ =
      Block.recVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps₁ p) γ) (SKX hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi ρ) H ν0 Γ (mins s c) γ) _ t := by
    rw [← (snd hE HS hΓ hd hγ).1, hrec, hmv]
  have hval0 : Block.treeVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps₁ p) γ) (SKX hm hi W) _ t = none := by
    unfold Block.treeVal; rw [h0]
  have hres' : den E (MR hm hi ρ) H ν0 Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁) γ =
      (MR hm hi ρ).app
        (appChain (den E (MR hm hi ρ) H ν0 Γ (ms₁ s) γ)
          (fun i => den E (MR hm hi ρ) H ν0 Γ (is₁ i) γ))
        (Block.treeVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi ρ) H ν0 Γ (ps₁ p) γ) (SKX hm hi W) _ t) := by
    rw [hval0, ← hnone]
    simp only [Inductive.motiveResult, den_app, den_apps]
    rw [(snd hE HS hΓ hmaj hγ).1]
  show CompR _ _ _
  rw [hv, hres']
  refine compR_fwd (fun r hr => ?_) C
  -- the recursor at the values of the minor premises, and at their realizers
  by_cases h : 0 < Ns s
  · have e : ∀ xs : List LBTerm, RSv Ns fl k j ar tg (ns + 1) s xs =
        mkApps (xs.getD (fl s ⟨0, h⟩) .box)
          (List.ofFn (fun _ : Fin (k (fl s ⟨0, h⟩)) => LBTerm.box) ++
            List.ofFn (fun _ : Fin (j (fl s ⟨0, h⟩)) => LBTerm.box)) := by
      intro xs
      rw [RSv, dite_eq_left h]
      congr 1
      refine (congrArg _ (List.eq_nil_of_length_eq_zero ?_)).trans (List.append_nil _)
      rw [List.length_ofFn, hj]
    rw [e, hget] at hr ⊢
    have hhead : ∀ r', Ev ρ (vs (fl s ⟨0, h⟩)) r' → Ev ρ
        (substl σ (tm (law.unfl (fl s ⟨0, h⟩)).1 (law.unfl (fl s ⟨0, h⟩)).2)) r' := by
      intro r' hr'
      obtain rfl := (hvv (fl s ⟨0, h⟩)).1.1.2 r' hr'
      exact hvs (fl s ⟨0, h⟩)
    exact ev_mkApps_head _ hhead hr
  · rw [RSv, dite_eq_right h] at hr ⊢
    exact hr

/-- **The field `recr` of `HeadCases`** at the head of a subsingleton that is a proposition at every
assignment and has no recursive field, for every erasure that gives the recursor the minor premise
applied to boxes. -/
theorem hcRecr_prop (law : FlatLaw ns Ns N fl) (hNs : ∀ s, Ns s ≤ 1) (hj : ∀ c, j c = 0)
    (hp : ∀ us, I.level.eval us = 0) (hsub : I.Subsingleton) {Ep : E4.ErParamsZ ζ}
    (hEp : ∀ (s : Fin ns) xs m, Ep.recr (Head.here.map pre.sigs) s.val xs m =
      RSv Ns fl k j ar tg (ns + 1) s xs) :
    E4.HCRecr E H (SR hm hi ρ) Ep (Head.here.map pre.sigs) := by
  intro n Γ P hP hΓ si ls l ps ms mins is maj tm tmaj T hl hty ih _
  rw [hEp]
  exact realP_recrProp hm hi W I hE HS pre hX hE₀ HS₀ law hNs hj
    (fun s c f => Level.ext fun us => NaturalModel.Struct3.SK.field_level_zero hsub (hp us) s c f)
    hP hΓ (hp _) hl hty tm ih

end prop

end NaturalModel.Struct3.SK.GP
