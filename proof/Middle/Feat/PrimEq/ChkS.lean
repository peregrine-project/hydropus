import Middle.Feat.PrimEq.ChkS1

/-!
# Soundness of the checker without proof terms

`rc_sound`: the checker of `Chk.lean` over the table of `E` answers with judgements of `E`, at every fuel
and for every list of opaque constants. `okB_sound`, `tyB_sound`, `cvB_sound`: the entry points.

`neqS` compares the arguments of two terms with the same head at the types that the left term gives them.
That the right arguments have these types follows from the inversion of the right term and the congruence
of the argument types, in the order of the telescopes (`ltFin`).

Counterpart: Metalean's `Checker/Slow/{Whnf,Infer}.lean`.
-/

open Metalean Metalean.Checker.Slow
open EraseProof.ProgModel
open Middle.FrontProg.EnvLit (allFin allFin_iff)

namespace Middle.Prim.Eq.PF

variable {ζ : Sigs} {ℓ : Nat} {E : Env ζ}

section
variable (hE : EnvWF E) {R : Rc ζ ℓ} (hR : Sound E R) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
include hE

theorem etaS_ok (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    {e e₃ : Expr ζ ℓ n} (h : etaS? (Tab.std E) η s ls ps e = some e₃) (he : E[Γ] ⊢ e : .ind η s ls ps is) :
    E[Γ] ⊢ e ≡ e₃ : .ind η s ls ps is := by
  unfold etaS? at h
  split at h
  · split at h
    · rename_i hs
      cases h
      have ⟨_, hind⟩ := he.regular
      exact structure_eta hs hE hΓ (Defeq.ind_typed hE hind).1 he
    · cases h
  · cases h

include hR

theorem kStep_ok (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {ms : Fin ι.nsorts → Expr ζ ℓ n} {mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj e₂ t : Expr ζ ℓ n}
    (h : kStep (Tab.std E) R Γ η s ls l ps ms mins is = some e₂)
    (he : E[Γ] ⊢ .recr η s ls l ps ms mins is maj : t) :
    E[Γ] ⊢ .recr η s ls l ps ms mins is maj ≡ e₂ : t := by
  unfold kStep at h
  split at h
  · rename_i hc
    split at h
    · rename_i hf
      split at h
      · rename_i hr
        split at h
        · rename_i hp
          split at h
          · rename_i hidx
            cases h
            have hp : (E.get η).block.level = .zero := eqL_ok hp
            have ⟨_, hps, _, _, his, hmaj⟩ := Defeq.recr_typed hE he
            have hfields : IsEmpty (Fin (ι.ctors s ⟨0, by omega⟩).nfields) := by
              rw [hf]; infer_instance
            have hrec : IsEmpty (Fin (ι.ctors s ⟨0, by omega⟩).nrecFields) := by
              rw [hr]; infer_instance
            have hctor : E[Γ] ⊢ .ctor η s ⟨0, by omega⟩ ls ps (fun f => (f.cast hf).elim0)
                (fun f => (f.cast hr).elim0) : .ind η s ls ps fun i =>
                  ((E.get η).block.ctors s ⟨0, by omega⟩).targetIndex ls ps (fun f => (f.cast hf).elim0) i :=
              Defeq.nullaryCtor (hE.entryWF η).block hfields hrec hps
            have hidx := hR.teq hΓ hctor.regular ⟨_, .indDF hps his⟩ hidx
            have hprop : E[Γ] ⊢ .ind η s ls ps is : .prop := by
              have hind := Defeq.indDF hps his
              rwa [hp] at hind
            exact WHRed.klike_defeq hE hΓ hprop hmaj (hidx.conv hctor) he
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem stepS_ok (hΓ : E[Γ] ⊢ ok) {e e₂ t : Expr ζ ℓ n} (h : stepS (Tab.std E) R Γ e = some e₂)
    (he : E[Γ] ⊢ e : t) : E[Γ] ⊢ e ≡ e₂ : t := by
  unfold stepS at h
  split at h
  · rename_i f a
    split at h
    · cases h
    · split at h
      · rename_i f' hf
        split at h
        · cases h
        · cases h
          exact (Frame.app a).plug_defeq (hR.wh hΓ hf) he
      · cases h
  · rename_i ι η s ls l ps ms mins is maj
    split at h
    · rename_i e₃ hk
      cases h
      exact kStep_ok hE hR hΓ hk he
    · split at h
      · rename_i maj₂ hm
        have hmaj := (Defeq.recr_typed hE he).2.2.2.2.2
        have hw := hR.wh hΓ hm hmaj
        split at h
        · rename_i maj₃ hη
          have h : some (.recr η s ls l ps ms mins is maj₃) = some e₂ := by
            repeat' split at h
            all_goals first | exact h | cases h
          cases h
          have hη : etaS? (Tab.std E) η s ls ps maj₂ = some maj₃ := by
            repeat' split at hη
            all_goals first | exact hη | cases hη
          have h2 := hw.trans (etaS_ok hE hΓ hη hw.right)
          exact (Frame.recr η s ls l ps ms mins is).plug_defeq (fun h => h2.retype hE hΓ h) he
        · split at h
          · cases h
          · cases h
            exact (Frame.recr η s ls l ps ms mins is).plug_defeq (fun h => hw.retype hE hΓ h) he
      · cases h
  · cases h

theorem whS_ok (hΓ : E[Γ] ⊢ ok) {e e₂ t : Expr ζ ℓ n} (h : whS (Tab.std E) R Γ e = some e₂)
    (he : E[Γ] ⊢ e : t) : E[Γ] ⊢ e ≡ e₂ : t := by
  unfold whS at h
  split at h
  · rename_i e₁ h1
    have h1 := WHRedS.defeq hE hΓ (hR.whC h1) he
    split at h
    · cases h; exact h1
    · split at h
      · rename_i e₃ h3
        have h3 := stepS_ok hE hR hΓ h3 h1.right
        exact h1.trans (h3.trans (hR.wh hΓ h h3.right))
      · cases h; exact h1
  · cases h

/-! ## Conversion -/

theorem params_ok (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ}
    {ps ps₁ : Fin ι.nparams → Expr ζ ℓ n} (hl : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hr : ∀ p, E[Γ] ⊢ ps₁ p : (E.get η).block.paramType ls ps₁ p)
    (h : ∀ p, R.deq Γ ((E.get η).block.paramType ls ps p) (ps p) (ps₁ p) = true) :
    ∀ p, E[Γ] ⊢ ps p ≡ ps₁ p : (E.get η).block.paramType ls ps p :=
  ltFin fun p hlt => hR.deq hΓ (hl p)
    ((Inductive.paramType_congrLt (hE.entryWF η).block p hl hlt).symm.conv (hr p)) (h p)

theorem indices_ok (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ}
    {ps ps₁ : Fin ι.nparams → Expr ζ ℓ n} {is is₁ : Fin (ι.nindices s) → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p ≡ ps₁ p : (E.get η).block.paramType ls ps p)
    (hl : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i)
    (hr : ∀ i, E[Γ] ⊢ is₁ i : (E.get η).block.indexType ls s ps₁ is₁ i)
    (h : ∀ i, R.deq Γ ((E.get η).block.indexType ls s ps is i) (is i) (is₁ i) = true) :
    ∀ i, E[Γ] ⊢ is i ≡ is₁ i : (E.get η).block.indexType ls s ps is i :=
  ltFin fun i hlt => hR.deq hΓ (hl i)
    ((Inductive.indexType_congrLt (hE.entryWF η).block i hps hl hlt).symm.conv (hr i)) (h i)

theorem neqS_ok (hΓ : E[Γ] ⊢ ok) {a b t : Expr ζ ℓ n} (ha : ∃ u, E[Γ] ⊢ a : u) (hb : ∃ u, E[Γ] ⊢ b : u)
    (h : neqS (Tab.std E) R Γ a b = some t) : E[Γ] ⊢ a ≡ b : t := by
  obtain ⟨ua, ha⟩ := ha
  obtain ⟨ub, hb⟩ := hb
  unfold neqS at h
  split at h
  · rename_i v w
    split at h
    · rename_i hv
      cases h
      cases Fin.ext hv
      exact hΓ.var _
    · cases h
  · split at h
    · rename_i hl
      cases h
      cases eqL_ok hl
      exact .sortDF
    · cases h
  · rename_i k nl η ls k₁ nl₁ η₁ ls₁
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hs, he⟩ := hidx_inj _ _ (Nat.eq_of_beq_eq_true hc.1)
      injection hs with hk hn
      subst hk hn
      cases eq_of_heq he
      cases lvTab_ok hc.2
      exact const_typed hE _ _
    · cases h
  · rename_i ι η s ls ps is ι₁ η₁ s₁ ls₁ ps₁ is₁
    split at h
    · rename_i hh
      obtain ⟨hs, he⟩ := hidx_inj _ _ hh
      injection hs with hs
      subst hs
      cases eq_of_heq he
      simp only at h
      split at h
      · rename_i hs
        subst hs
        simp only at h
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, allFin_iff] at hc
          obtain ⟨hl, hp, hi⟩ := hc
          cases lvTab_ok hl
          have ⟨hpl, hil⟩ := Defeq.ind_typed hE ha
          have ⟨hpr, hir⟩ := Defeq.ind_typed hE hb
          have hps := params_ok hE hR hΓ hpl hpr hp
          exact .indDF hps (indices_ok hE hR hΓ hps hil hir hi)
        · cases h
      · cases h
    · cases h
  · rename_i ι η s c ls ps fds recFds ι₁ η₁ s₁ c₁ ls₁ ps₁ fds₁ recFds₁
    split at h
    · rename_i hh
      obtain ⟨hs, he⟩ := hidx_inj _ _ hh
      injection hs with hs
      subst hs
      cases eq_of_heq he
      simp only at h
      split at h
      · rename_i hs
        subst hs
        simp only at h
        split at h
        · rename_i hc
          subst hc
          simp only at h
          split at h
          · rename_i hc
            cases h
            simp only [Bool.and_eq_true, allFin_iff] at hc
            obtain ⟨hl, hp, hf, hrf⟩ := hc
            cases lvTab_ok hl
            have ⟨hpl, hfl, hrl⟩ := Defeq.ctor_typed hE ha
            have ⟨hpr, hfr, hrr⟩ := Defeq.ctor_typed hE hb
            have hi := (hE.entryWF η₁).block
            have hps := params_ok hE hR hΓ hpl hpr hp
            have hfds := ltFin fun f hlt => hR.deq hΓ (hfl f)
              ((TypeEq.ofDefEq ((hi.ctors s₁ c₁).ordinaryFieldExpr_congr hi.params f hps hlt)).symm.conv
                (hfr f)) (hf f)
            have hrec := fun f => hR.deq hΓ (hrl f)
              ((TypeEq.ofDefEq ((hi.ctors s₁ c₁).recursiveFieldExpr_congr hi.params rfl f hps
                hfds).choose_spec).symm.conv (hrr f)) (hrf f)
            exact .ctorDF hps hfds hrec
              (fun f => (hi.ctors s₁ c₁).ordinaryFieldExpr_congr hi.params f hps (fun g _ => hfds g))
              (fun f => ((hi.ctors s₁ c₁).recursiveFieldExpr_congr hi.params rfl f hps hfds).choose_spec)
              ((hE.entryWF η₁).ctorType s₁ c₁ hps hfds)
          · cases h
        · cases h
      · cases h
    · cases h
  · rename_i ι η s ls l ps ms mins is maj ι₁ η₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁
    split at h
    · rename_i hh
      obtain ⟨hs, he⟩ := hidx_inj _ _ hh
      injection hs with hs
      subst hs
      cases eq_of_heq he
      simp only at h
      split at h
      · rename_i hs
        subst hs
        simp only at h
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, allFin_iff] at hc
          obtain ⟨hl, hls, hj, hp, hi, hm, hmi⟩ := hc
          cases eqL_ok hl
          cases lvTab_ok hls
          have ⟨hrec, hpl, hml, hmil, hil, hjl⟩ := Defeq.recr_typed hE ha
          have ⟨_, hpr, hmr, hmir, hir, hjr⟩ := Defeq.recr_typed hE hb
          have hB := (hE.entryWF η₁).block
          have hps := params_ok hE hR hΓ hpl hpr hp
          have his := indices_ok hE hR hΓ hps hil hir hi
          have hms := fun t => hR.deq hΓ (hml t)
            ((Inductive.motiveType_congr hB hps).symm.conv (hmr t)) (hm t)
          have hmins := fun t c => hR.deq hΓ (hmil t c)
            ((Inductive.caseFnType_congr hB hps hms).symm.conv (hmir t c)) (hmi t c)
          have hmaj := hR.deq hΓ hjl ((TypeEq.ofDefEq (Defeq.indDF hps his)).symm.conv hjr) hj
          exact .recrDF hrec hps hms hmins his hmaj (hB.motiveResult_congr hΓ hps hms his hmaj)
        · cases h
      · cases h
    · cases h
  · rename_i f x f₁ x₁
    split at h
    · rename_i tf hf
      split at h
      · rename_i t₁ t' hpi
        split at h
        · rename_i hc
          cases h
          have ⟨_, _, hfa, hxa, _⟩ := ha.app_inv
          have ⟨_, _, hfb, hxb, _⟩ := hb.app_inv
          have hff := hR.neq hΓ ⟨_, hfa⟩ ⟨_, hfb⟩ hf
          have hp := pi_ok hR hΓ hff.left hpi
          have hff := hff.retype hE hΓ hp
          have ⟨hd, _, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hfa hp)
          have ⟨hd₁, _, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hfb hff.right)
          have hxx := hR.deq hΓ (hd.conv hxa) (hd₁.conv hxb) hc
          have ⟨_, hty⟩ := hp.regular
          have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hty.forallE_inv
          exact .appDF ht ht' hff hxx (ht'.inst_congr hxx)
        · cases h
      · cases h
    · cases h
  · rename_i t₁ t' t₂ t₂'
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have ⟨h1, h1'⟩ := ha.forallE_inv
      have ⟨h2, h2'⟩ := hb.forallE_inv
      have hd := hR.teq hΓ h1 h2 hc.1
      have h2'' : E[Γ.snoc t₁] ⊢ t₂' typ :=
        have ⟨u, h⟩ := h2'
        ⟨u, Defeq.snocConvTy hd.symm h⟩
      have hc' := hR.teq (hΓ.snoc h1) h1' h2'' hc.2
      have ⟨_, hpi⟩ := (TypeEq.forallE_congr hd hc').sort_uniq hE hΓ
      exact Defeq.retype hE hΓ hpi (ityS_ok hE hR hΓ ⟨_, ha⟩ h)
    · cases h
  · cases h

theorem etaF_ok (hΓ : E[Γ] ⊢ ok) {t e₁ e₂ : Expr ζ ℓ n} (h1 : E[Γ] ⊢ e₁ : t) (h2 : E[Γ] ⊢ e₂ : t)
    (h : etaF R Γ e₂ e₁ = true) : E[Γ] ⊢ e₁ ≡ e₂ : t := by
  unfold etaF at h
  split at h
  · rename_i a b
    split at h
    · rename_i tb hb
      have ⟨_, hta, hb', hT⟩ := h1.lam_inv
      have hb := hR.ity (hΓ.snoc hta) ⟨_, hb'⟩ hb
      have ⟨_, ha⟩ := hta
      have ⟨_, htb⟩ := hb.regular
      have hlam : E[Γ] ⊢ .lam a b : .forallE a tb := .lamDF ha htb htb hb hb
      have hU := Defeq.uniqTy hE hΓ hlam h1
      have h2 := hU.symm.conv h2
      refine hU.conv ?_
      split at h
      · rename_i a₂ b₂
        have ⟨_, hta₂, hb₂, hT₂⟩ := h2.lam_inv
        have ⟨hd, hc, _⟩ := TypeEq.forallE_inj hE hΓ hT₂
        have hb₂ := hc.symm.conv (Defeq.snocConvTy hd.symm hb₂)
        have hbb := hR.deq (hΓ.snoc ⟨_, ha⟩) hb hb₂ h
        have ⟨_, hd⟩ := hd.sort_uniq hE hΓ
        exact Defeq.retype hE hΓ (.lamDF hd (hb.regular.choose_spec) (hd.snocConv hb.regular.choose_spec)
          hbb (hd.snocConv hbb)) hlam
      · have hv : E[Γ.snoc a] ⊢ .app e₂.wk (.var (Fin.last n)) : tb := by
          have hΓ' : E[Γ.snoc a] ⊢ ok := hΓ.snoc ⟨_, ha⟩
          have hw : E[Γ.snoc a] ⊢ e₂.wk : .forallE a.wk (tb.wkFrom n) := by
            simpa [Expr.wk] using h2.wk a
          have := hw.app (by simpa using hΓ'.var (Fin.last n))
          rwa [Expr.inst_wkFrom_last] at this
        have hbb := hR.deq (hΓ.snoc ⟨_, ha⟩) hb hv h
        have heta : E[Γ] ⊢ .lam a (.app e₂.wk (.var (Fin.last n))) ≡ e₂ : .forallE a tb :=
          Defeq.eta ha htb (by simpa [Expr.wk] using ha.wk a)
            (by simpa [Expr.wk] using h2.wk a) h2
        exact (Defeq.lamDF ha htb htb hbb hbb).trans heta
    · cases h
  · cases h

theorem etaC_ok (hΓ : E[Γ] ⊢ ok) {t e₁ e₂ : Expr ζ ℓ n} (h1 : E[Γ] ⊢ e₁ : t) (h2 : E[Γ] ⊢ e₂ : t)
    (h : etaC (Tab.std E) R Γ e₂ e₁ = true) : E[Γ] ⊢ e₁ ≡ e₂ : t := by
  unfold etaC at h
  split at h
  · split at h
    · rename_i e₃ h3
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
      have hT := UniqTyFrom.ctor h1
      have h3 := hT.conv (etaS_ok hE hΓ h3 (hT.symm.conv h2))
      exact ((hR.neq hΓ ⟨_, h1⟩ ⟨_, h3.right⟩ hu).retype hE hΓ h1).trans h3.symm
    · cases h
  · cases h

theorem unitT_ok (hΓ : E[Γ] ⊢ ok) {t e₁ e₂ : Expr ζ ℓ n} (h1 : E[Γ] ⊢ e₁ : t) (h2 : E[Γ] ⊢ e₂ : t)
    (h : unitT (Tab.std E) R Γ t = true) : E[Γ] ⊢ e₁ ≡ e₂ : t := by
  unfold unitT at h
  split at h
  · rename_i ι η s ls ps is hw
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have ⟨_, ht⟩ := h1.regular
      have hT := TypeEq.ofDefEq (hR.wh hΓ hw ht)
      have hf : IsEmpty (Fin (ι.ctors s ⟨0, by omega⟩).nfields) := by
        rw [Nat.eq_of_beq_eq_true h.2]; infer_instance
      have ⟨_, hind⟩ := hT.right
      exact hT.symm.conv (unit_like_eta h.1 hf hE hΓ (Defeq.ind_typed hE hind).1 (hT.conv h1) (hT.conv h2))
    · cases h
  · cases h

theorem cmpS_ok (hΓ : E[Γ] ⊢ ok) {t a b : Expr ζ ℓ n} (ha : E[Γ] ⊢ a : t) (hb : E[Γ] ⊢ b : t)
    (h : cmpS (Tab.std E) R Γ t a b = true) : E[Γ] ⊢ a ≡ b : t := by
  simp only [cmpS, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
    exact (neqS_ok hE hR hΓ ⟨_, ha⟩ ⟨_, hb⟩ hu).retype hE hΓ ha
  · exact etaF_ok hE hR hΓ ha hb h
  · exact (etaF_ok hE hR hΓ hb ha h).symm
  · exact etaC_ok hE hR hΓ ha hb h
  · exact (etaC_ok hE hR hΓ hb ha h).symm
  · exact unitT_ok hE hR hΓ ha hb h
  · cases eqR_ok h
    exact ha

theorem deqS_ok (hΓ : E[Γ] ⊢ ok) {t a b : Expr ζ ℓ n} (ha : E[Γ] ⊢ a : t) (hb : E[Γ] ⊢ b : t)
    (h : deqS (Tab.std E) R Γ t a b = true) : E[Γ] ⊢ a ≡ b : t := by
  simp only [deqS, Bool.or_eq_true] at h
  rcases h with h | h
  · cases eqR_ok h
    exact ha
  · split at h
    · cases h
    · rename_i l hl
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · cases eqL_ok h
        exact .proofIrrel (srt_ok hR hΓ ha.regular hl) ha hb
      · split at h
        · rename_i a' b' ha' hb'
          have ha' := hR.wh hΓ ha' ha
          have hb' := hR.wh hΓ hb' hb
          exact ha'.trans ((cmpS_ok hE hR hΓ ha'.right hb'.right h).trans hb'.symm)
        · cases h

theorem teqS_ok (hΓ : E[Γ] ⊢ ok) {t u : Expr ζ ℓ n} (ht : E[Γ] ⊢ t typ) (hu : E[Γ] ⊢ u typ)
    (h : teqS (Tab.std E) R Γ t u = true) : E[Γ] ⊢ t ≡ u typ := by
  simp only [teqS, Bool.or_eq_true] at h
  have ⟨_, ht'⟩ := ht
  have ⟨_, hu'⟩ := hu
  rcases h with h | h
  · cases eqR_ok h
    exact .ofDefEq ht'
  · split at h
    · rename_i t₁ u₁ h1 h2
      have h1 := hR.wh hΓ h1 ht'
      have h2 := hR.wh hΓ h2 hu'
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
        have h3 := (neqS_ok hE hR hΓ ⟨_, h1.right⟩ ⟨_, h2.right⟩ hv).retype hE hΓ h1.right
        exact (TypeEq.ofDefEq (h1.trans h3)).trans (TypeEq.ofDefEq h2).symm
      · cases eqR_ok h
        exact (TypeEq.ofDefEq h1).trans (TypeEq.ofDefEq h2).symm
    · cases h

/-- **One level is sound when the calls are.** -/
theorem Sound.step (st : List Nat) : Sound E (stepR (Tab.std E) st R) where
  whC h := whCS_ok hR h
  wh hΓ h _ he := whS_ok hE hR hΓ h he
  inf hΓ h := infS_ok hE hR hΓ h
  ity hΓ he h := ityS_ok hE hR hΓ he h
  teq hΓ ht hu h := teqS_ok hE hR hΓ ht hu h
  deq hΓ ha hb h := deqS_ok hE hR hΓ ha hb h
  neq hΓ ha hb h := neqS_ok hE hR hΓ ha hb h

end

/-- **The checker is sound**, at every fuel and for every list of opaque constants. -/
theorem rc_sound (hE : EnvWF E) (st : List Nat) : ∀ k : Nat, Sound E (rc (Tab.std E) st k : Rc ζ ℓ)
  | 0 => Sound.bot
  | k + 1 => (rc_sound hE st k).step hE st

section
variable (hE : EnvWF E) {R : Rc ζ ℓ} (hR : Sound E R)
include hR

theorem okB_sound : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, okB R Γ = true → E[Γ] ⊢ ok
  | 0, .nil, _ => .nil
  | n + 1, .snoc Γ t, h => by
    simp only [okB, Bool.and_eq_true] at h
    have hΓ := okB_sound h.1
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h.2
    exact hΓ.snoc ⟨l, isTy_ok hR hΓ hl⟩

theorem tyB_sound {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e t : Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok)
    (h : tyB R Γ e t = true) : E[Γ] ⊢ e : t := by
  simp only [tyB, Bool.and_eq_true] at h
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h.1
  exact chk_ok hR hΓ ⟨l, isTy_ok hR hΓ hl⟩ h.2

theorem cvB_sound {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t a b : Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok)
    (h : cvB R Γ t a b = true) : E[Γ] ⊢ a ≡ b : t := by
  simp only [cvB, Bool.and_eq_true] at h
  have ha := tyB_sound hR hΓ h.1
  exact hR.deq hΓ ha (chk_ok hR hΓ ha.regular h.2.1) h.2.2

end

end Middle.Prim.Eq.PF
