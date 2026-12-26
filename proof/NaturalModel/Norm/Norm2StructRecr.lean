import MetaleanExt.Compat.Syntax.MotiveResult
import NaturalModel.Norm.Norm2PropStruct
import NaturalModel.Norm.Norm2Closure
import NaturalModel.Norm.Norm2CoRed

/-!
# Recursors of structures

`recr_structNoVar_valid`: recursors with a motive not into `Prop` at a structure of a block of
level other than `0`, whose two minors are not variables under λ's (`StructNoVar`), are valid. Each recursor reduces to its minor applied to field values: ι at a
constructor major, η and ι otherwise (no substitution instance of such a minor is a selector,
`not_sel_subst`, so η fires at every level). The field values are
the projections of the major or, at a constructor, its fields, to which the projections reduce
(`projTerm_ctor_red`). `StructEl` relates the projections of the two majors; the relation is
closed under weak-head reduction (`TyB2U.red`) and is a PER, so the field values are related,
and `TyB2.apps_rel` relates the minors' applications at the motive applied to the constructor of
the left field values, which the motive, related to itself, relates to the motive's result: the
major is related to its η-expansion (`eta_rel`). `StructEl` relates the projections taken with
the left parameters; the right recursor's η-expansion takes them with its own, convertible
parameters, which `TyB2.proj_params` (`Norm2CoRed.lean`) transfers.

The minors that can become selectors under a substitution: `VarSpine.of_subst_sel`,
`VarSpine.of_map`.
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory Relation

variable {ζ ζ₀ : Sigs}

/-! ## Selectors under substitutions -/

/-- **Only a variable under λ's becomes a selector under a substitution.** -/
theorem VarSpine.of_subst_sel {m₀ k : Nat} : ∀ {b : Nat} {e' : Expr ζ 0 b}, Sel m₀ k e' →
    ∀ {a : Nat} (σ : Subst ζ 0 a b) (e : Expr ζ 0 a), e' = e.subst σ → VarSpine k e := by
  intro b e' h
  induction h with
  | var w hw =>
    intro a σ e he
    cases e <;> simp only [Expr.subst, reduceCtorEq] at he
    exact .var _
  | lam A b' _ ih =>
    intro a σ e he
    cases e <;> simp only [Expr.subst, reduceCtorEq] at he
    case var v => exact .var v
    case lam A₀ b₀ =>
      simp only [Expr.lam.injEq] at he
      exact .lam _ _ (ih σ.lift b₀ he.2)

theorem VarSpine.of_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {k : Nat} : ∀ {b : Nat}
    {e' : Expr ζ₂ 0 b}, VarSpine k e' → ∀ (e : Expr ζ₁ 0 b), e' = e.map pre → VarSpine k e := by
  intro b e' h
  induction h with
  | var v =>
    intro e he
    cases e <;> simp only [Expr.map, reduceCtorEq] at he
    exact .var _
  | lam A b' _ ih =>
    intro e he
    cases e <;> simp only [Expr.map, reduceCtorEq] at he
    rename_i A₀ b₀
    simp only [Expr.lam.injEq] at he
    exact .lam _ _ (ih b₀ he.2)

/-- No instance of a minor that is not a variable under λ's is a selector. -/
theorem not_sel_subst {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {n m k : Nat} {e : Expr ζ₁ 0 n}
    (σ : Subst ζ₂ 0 n m) (h : ¬ VarSpine k e) : ¬ Sel m k ((e.map pre).subst σ) := fun h' =>
  h (VarSpine.of_map pre (VarSpine.of_subst_sel h' σ (e.map pre) rfl) e rfl)

/-! ## Recursors of structures -/

/-- **Recursors of structures whose minors are not variables under λ's**, of a block of level other
than `0`, are valid for a motive not into `Prop`. -/
theorem recr_structNoVar_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n}
    (hc0 : 0 < ι.nctors s) (hstr : StructNoVar (E₀.get η).block s mins₁ mins₂)
    (hl : (E₀.get η).block.level{ls} ≠ .zero)
    (hal : (E₀.get η).block.RecAllowed l)
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihms : ∀ s, ValidP E p Γ (ms₁ s) (ms₂ s) ((E₀.get η).block.motiveType η ls ps₁ l s))
    (ihmins : ∀ s c, ValidP E p Γ (mins₁ s c) (mins₂ s c)
      ((E₀.get η).block.caseFnType η ls ps₁ ms₁ s c))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i))
    (ihmaj : ValidP E p Γ maj₁ maj₂ (.ind η s ls ps₁ is₁))
    (ihres : ValidP E p Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) :
    ValidP E p Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  have hi : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty (hstr ⟨0, hc0⟩).1.no_indices
  intro m Δ σ σ' hs
  have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
  have hlevm : (E.get (η.map p.sigs)).block.level = (E₀.get η).block.level := by
    rw [hblk]; rfl
  have e1 : ∀ q, E[Δ] ⊢ ((ps₁ q).map p.sigs).subst σ ≡ ((ps₂ q).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₁ q).map p.sigs).subst σ) q :=
    fun q => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihps q Δ σ σ' hs).typed_left
  have e2 : ∀ s, E[Δ] ⊢ ((ms₁ s).map p.sigs).subst σ ≡ ((ms₂ s).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.motiveType (η.map p.sigs) ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) l s :=
    fun s => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihms s Δ σ σ' hs).typed_left
  have e3 : ∀ s c, E[Δ] ⊢ ((mins₁ s c).map p.sigs).subst σ ≡ ((mins₂ s c).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.caseFnType (η.map p.sigs) ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) (fun s => ((ms₁ s).map p.sigs).subst σ) s c :=
    fun s c => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihmins s c Δ σ σ' hs).typed_left
  have e4 : ∀ i, E[Δ] ⊢ ((is₁ i).map p.sigs).subst σ ≡ ((is₂ i).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.indexType ls s (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) i :=
    fun i => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihis i Δ σ σ' hs).typed_left
  have e5 : E[Δ] ⊢ (maj₁.map p.sigs).subst σ ≡ (maj₂.map p.sigs).subst σ' :
      .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) := by
    simpa using (ihmaj Δ σ σ' hs).typed_left
  have e6 : E[Δ] ⊢ Inductive.motiveResult (((ms₁ s).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ) ≡
      Inductive.motiveResult (((ms₂ s).map p.sigs).subst σ')
        (fun i => ((is₂ i).map p.sigs).subst σ') ((maj₂.map p.sigs).subst σ') : .sort l := by
    simpa using (ihres Δ σ σ' hs).typed_left
  have e0 : (E.get (η.map p.sigs)).block.RecAllowed l := by
    rw [hblk]; exact (Inductive.recAllowed_map _ _ _).mpr hal
  have D := Defeq.recrDF e0 e1 e2 e3 e4 e5 e6
  have hL := VOut2.left_refl hE hs.1 (ihres Δ σ σ' hs) (ihres Δ σ' σ' (hs.refl' hE))
  obtain ⟨hTT, hU, _⟩ := VOut2.sort_inv hE hs.1 hL
  obtain ⟨R, hR, hR'⟩ := hU.at_id hs.1
  refine ⟨_, R, hR, hR', ?_⟩
  simp only [Expr.map, Expr.subst, Inductive.motiveResult_map, Inductive.motiveResult_subst]
    at hR ⊢
  have happs : ∀ (X : Expr ζ 0 m) (ys : Fin (ι.nindices s) → Expr ζ 0 m), X.apps ys = X :=
    fun X ys => Expr.apps_eq_self_of_zero hi X ys
  have hT₁ : ∀ (X M : Expr ζ 0 m) (ys : Fin (ι.nindices s) → Expr ζ 0 m),
      Inductive.motiveResult X ys M = .app X M := fun X M ys => by
    simp only [Inductive.motiveResult, happs]
  simp only [Expr.apps_eq_self_of_zero hi] at hR
  have DR := D
  simp only [hT₁, happs] at DR
  -- the relation of the majors' type
  obtain ⟨Kq, Q, hQ, -, hMM⟩ := ihmaj Δ σ σ' hs
  simp only [Expr.map, Expr.subst] at hQ hMM
  have hIS : (fun i => ((is₁ i).map p.sigs).subst σ) = (fun i => (Fin.cast hi i).elim0) :=
    funext fun i => (Fin.cast hi i).elim0
  rw [hIS] at hQ e5
  -- the motive, related to itself
  obtain ⟨Km, Pm, hPm, -, hMS⟩ := VOut2.refl_left hE hs.1 (ihms s Δ σ σ' hs)
  simp only [Inductive.motiveType_map, Inductive.motiveType_subst] at hPm
  rw [motiveType_noIdx _ _ _ _ _ _ hi] at hPm
  have hhind : E[Δ] ⊢ .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
      (fun i => (Fin.cast hi i).elim0) : .sort (E.get (η.map p.sigs)).block.level{ls} :=
    Defeq.indDF (fun q => (e1 q).left) (fun i => (Fin.cast hi i).elim0)
  have hQ0 := hQ
  rw [TyB2_eq] at hQ0
  cases hQ0 with
  | prop hTp hP =>
    have hl0 : (E.get (η.map p.sigs)).block.level{ls} = .zero := (sort_uniq hE hs.1 hTp hhind).symm
    exact absurd (by rw [← hlevm]; exact hl0) hl
  | ne _ _ hTe he _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ne he) .refl hTe
    subst this; cases he
  | univ l' hl' _ hTs _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.sort l') .refl hTs
    cases this
  | pi PA PB _ _ hTp _ _ _ _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) .refl hTp
    cases this
  | ind PF hns' hl' hT hTi hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    have hstm : (E.get (η.map p.sigs)).block.IsStructure s ⟨0, hc0⟩ := by
      rw [hblk]; exact (hstr ⟨0, hc0⟩).1.map p.sigs
    exact (hns' s _ hstm).elim
  | struct hst PF hpsT hl' hT hTi hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    rename_i c
    have hr0 : (ι.ctors s c).nrecFields = 0 := Fin.eq_zero_of_isEmpty hst.no_recursive
    have hrec : (hst.recursive : Fin (ι.ctors s c).nrecFields → Expr ζ 0 m) =
        fun f => (Fin.cast hr0 f).elim0 :=
      funext fun f => (Fin.cast hr0 f).elim0
    have hUs : ∀ (l : Level 0) (hl : lev l < Kq) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n),
        UnivB2 E l Γ A A' → UnivB2 E l Γ A' A := fun _ _ _ _ _ _ h => h.symm
    have hUt : ∀ (l : Level 0) (hl : lev l < Kq) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' A'' : Expr ζ 0 n),
        E[Γ] ⊢ ok → UnivB2 E l Γ A A' → UnivB2 E l Γ A' A'' → UnivB2 E l Γ A A'' :=
      fun _ _ _ _ _ _ _ _ h h' => h.trans hE h'
    -- the majors' relation is a PER
    have hQper := TyB2U.per hE hUs hUt (by rw [TyB2_eq] at hQ; exact hQ) hs.1
    have hQ11 : Q ((maj₁.map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ) :=
      hQper.2 _ _ _ hMM (hQper.1 _ _ hMM)
    obtain ⟨-, hSE⟩ := (hP _ _).1 hMM
    have hM₁t : E[Δ] ⊢ (maj₁.map p.sigs).subst σ :
        .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ) hst.indices := by
      rw [← hst.indices_eq]; exact e5.left
    have hM₂t : E[Δ] ⊢ (maj₂.map p.sigs).subst σ' :
        .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ) hst.indices := by
      rw [← hst.indices_eq]; exact e5.right
    have hselL : ¬ ((E.get (η.map p.sigs)).block.level{ls} ≠ .zero ∧
        Sel m (ι.ctors s c).nfields (((mins₁ s c).map p.sigs).subst σ)) :=
      fun h => not_sel_subst p.sigs σ ((hstr c).2.1) h.2
    have hselR : ¬ ((E.get (η.map p.sigs)).block.level{ls} ≠ .zero ∧
        Sel m (ι.ctors s c).nfields (((mins₂ s c).map p.sigs).subst σ')) :=
      fun h => not_sel_subst p.sigs σ' ((hstr c).2.2) h.2
    -- the field relations: closure under reduction and expansion
    have hF0 : ∀ f fds, PreRel (PF Δ Ren.id) s c fds fds f →
        TyB2U E Kq (fun l _ {_} Γ A A' => UnivB2 E l Γ A A') Δ
          (fieldTy E (η.map p.sigs) s c ls (fun q => ((ps₁ q).map p.sigs).subst σ) fds f)
          (PF Δ Ren.id s c fds f) := fun f fds pre => by
      have := hF Δ Ren.id (TRen.id hs.1) f fds pre
      simpa only [ren_id_eq] using this
    have hred0 : ∀ f fds, PreRel (PF Δ Ren.id) s c fds fds f → ∀ {a b b' : Expr ζ 0 m},
        E ⊢ a ⤳ₓ* b →
        E[Δ] ⊢ a : fieldTy E (η.map p.sigs) s c ls (fun q => ((ps₁ q).map p.sigs).subst σ) fds f →
          PF Δ Ren.id s c fds f a b' → PF Δ Ren.id s c fds f b b' :=
      fun f fds pre a b b' hr ha hb =>
        TyB2U.red hE (U := fun l _ {_} Γ A A' => UnivB2 E l Γ A A')
          (fun _ _ _ _ _ _ _ h hred _ => UnivB2.red hE h hred) hUs hUt (hF0 f fds pre) hs.1 hr ha hb
    have hhead0 : ∀ f fds, PreRel (PF Δ Ren.id) s c fds fds f → ∀ {a b b' : Expr ζ 0 m},
        E ⊢ a ⤳ₓ* b →
        E[Δ] ⊢ a : fieldTy E (η.map p.sigs) s c ls (fun q => ((ps₁ q).map p.sigs).subst σ) fds f →
          PF Δ Ren.id s c fds f b b' → PF Δ Ren.id s c fds f a b' :=
      fun f fds pre a b b' hr ha hb =>
        TyB2U.head hE (U := fun l _ {_} Γ A A' => UnivB2 E l Γ A A')
          (fun _ _ _ _ _ _ _ h hred ht => UnivB2.head hE h hred ht) hUs hUt (hF0 f fds pre) hs.1 hr
          ha hb
    -- the left reduct
    obtain ⟨args₁, r1, hx1, hq1⟩ : ∃ args₁ : Fin (ι.ctors s c).nfields → Expr ζ 0 m,
        E ⊢ .recr (η.map p.sigs) s ls l (fun q => ((ps₁ q).map p.sigs).subst σ)
          (fun s => ((ms₁ s).map p.sigs).subst σ) (fun s c => ((mins₁ s c).map p.sigs).subst σ)
          (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ)
          ⤳ₓ* (((mins₁ s c).map p.sigs).subst σ).apps args₁ ∧
        (∀ g, E ⊢ hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) g
          ((maj₁.map p.sigs).subst σ) ⤳ₓ* args₁ g) ∧
        Q ((maj₁.map p.sigs).subst σ) (.ctor (η.map p.sigs) s c ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) args₁ (fun f => (Fin.cast hr0 f).elim0)) := by
      by_cases hct : CtorOf (η.map p.sigs) s ((maj₁.map p.sigs).subst σ)
      · obtain ⟨c', ls', ps', fds, rfs, hM⟩ := hct
        obtain rfl : c' = c := hst.ctor_unique c'
        have hls : ls' = ls := ctor_levels_eq hE hs.1 hi (fun q => (e1 q).left) (hM ▸ e5.left)
        subst hls
        have hrfs : rfs = fun f => (Fin.cast hr0 f).elim0 := funext fun f => (Fin.cast hr0 f).elim0
        subst hrfs
        refine ⟨fds, ?_, fun g => ?_, ?_⟩
        · rw [hM]; exact .single (iota_flat hr0)
        · rw [hM, ← hrec]; exact projTerm_ctor_red hst fds g
        · -- the major and the constructor of its fields with the recursor's parameters
          have hX : E[Δ] ⊢ (maj₁.map p.sigs).subst σ ≡
              .ctor (η.map p.sigs) s c' ls' (fun q => ((ps₁ q).map p.sigs).subst σ) fds
                (fun f => (Fin.cast hr0 f).elim0) :
              .ind (η.map p.sigs) s ls' (fun q => ((ps₁ q).map p.sigs).subst σ) hst.indices := by
            have h := ctor_flat_defeq hE hs.1 hi hr0 (fun q => (e1 q).left) (hM ▸ e5.left)
            rw [hM, ← hst.indices_eq]
            exact h
          obtain ⟨-, hSE1⟩ := (hP _ _).1 hQ11
          refine (hP _ _).2 ⟨hX, hSE1.1, fun g => ?_⟩
          have pre1 : PreRel (PF Δ Ren.id) s c'
              (fun g => hst.projTerm (η.map p.sigs) ls' (fun q => ((ps₁ q).map p.sigs).subst σ) g
                ((maj₁.map p.sigs).subst σ))
              (fun g => hst.projTerm (η.map p.sigs) ls' (fun q => ((ps₁ q).map p.sigs).subst σ) g
                ((maj₁.map p.sigs).subst σ)) g := fun g' _ => hSE1.1 g'
          have hper := TyB2U.per hE hUs hUt (hF0 g _ pre1) hs.1
          have ha : E ⊢ hst.projTerm (η.map p.sigs) ls' (fun q => ((ps₁ q).map p.sigs).subst σ) g
              ((maj₁.map p.sigs).subst σ) ⤳ₓ* fds g := by
            rw [hM, ← hrec]; exact projTerm_ctor_red hst fds g
          have hb : E ⊢ hst.projTerm (η.map p.sigs) ls' (fun q => ((ps₁ q).map p.sigs).subst σ) g
              (.ctor (η.map p.sigs) s c' ls' (fun q => ((ps₁ q).map p.sigs).subst σ) fds
                (fun f => (Fin.cast hr0 f).elim0)) ⤳ₓ* fds g := by
            rw [← hrec]; exact projTerm_ctor_red hst fds g
          have hat := proj_facts hE hs.1 hst (fun q => (e1 q).left) hM₁t g
          have hbt := (Defeq.retype hE hs.1
            (hst.projTerm_congr (hE.entryWF _).block g (fun q => (e1 q).left) hX) hat).right
          have h1 := hred0 g _ pre1 ha hat (hSE1.1 g)
          have h3 := hhead0 g _ pre1 hb hbt h1
          exact hper.1 _ _ h3
      · have hred : E ⊢ .recr (η.map p.sigs) s ls l (fun q => ((ps₁ q).map p.sigs).subst σ)
            (fun s => ((ms₁ s).map p.sigs).subst σ) (fun s c => ((mins₁ s c).map p.sigs).subst σ)
            (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ) ⤳ₓ
            .recr (η.map p.sigs) s ls l (fun q => ((ps₁ q).map p.sigs).subst σ)
            (fun s => ((ms₁ s).map p.sigs).subst σ) (fun s c => ((mins₁ s c).map p.sigs).subst σ)
            (fun i => ((is₁ i).map p.sigs).subst σ)
            (hst.rebuildTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ)
              ((maj₁.map p.sigs).subst σ)) :=
          WHRedX.eta hst hselL hct
        refine ⟨fun g => hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) g
          ((maj₁.map p.sigs).subst σ), (ReflTransGen.single hred).tail (iota_flat hr0),
          fun g => .refl, ?_⟩
        have hreb := hst.rebuildTerm_hasType (hE.entryWF _).block (fun i => (Fin.cast hi i).elim0) hs.1
          (fun q => (e1 q).left) hM₁t
        have hd0 := Defeq.etaStruct hst (fun q => (e1 q).left) e5.left hreb
        have h1 := eta_rel hE hs.1 hst hQ hd0 hQ11
        have h2 := hQper.1 _ _ h1
        simp only [Inductive.IsStructure.rebuildTerm, hrec] at h2
        exact h2
    -- the right reduct
    obtain ⟨args₂, r2, hy2⟩ : ∃ args₂ : Fin (ι.ctors s c).nfields → Expr ζ 0 m,
        E ⊢ .recr (η.map p.sigs) s ls l (fun q => ((ps₂ q).map p.sigs).subst σ')
          (fun s => ((ms₂ s).map p.sigs).subst σ') (fun s c => ((mins₂ s c).map p.sigs).subst σ')
          (fun i => ((is₂ i).map p.sigs).subst σ') ((maj₂.map p.sigs).subst σ')
          ⤳ₓ* (((mins₂ s c).map p.sigs).subst σ').apps args₂ ∧
        (∀ g, E ⊢ hst.projTerm (η.map p.sigs) ls (fun q => ((ps₂ q).map p.sigs).subst σ') g
          ((maj₂.map p.sigs).subst σ') ⤳ₓ* args₂ g) := by
      by_cases hct : CtorOf (η.map p.sigs) s ((maj₂.map p.sigs).subst σ')
      · obtain ⟨c', ls', ps', fds, rfs, hM⟩ := hct
        obtain rfl : c' = c := hst.ctor_unique c'
        have hrfs : rfs = hst.recursive := funext fun f => (Fin.cast hr0 f).elim0
        subst hrfs
        refine ⟨fds, ?_, fun g => ?_⟩
        · rw [hM]; exact .single (iota_flat hr0)
        · rw [hM]; exact projTerm_ctor_red hst fds g
      · have hred := WHRedX.eta (E := E) (l := l) (ls := ls)
          (ps := fun q => ((ps₂ q).map p.sigs).subst σ') (ms := fun s => ((ms₂ s).map p.sigs).subst σ')
          (mins := fun s c => ((mins₂ s c).map p.sigs).subst σ')
          (is := fun i => ((is₂ i).map p.sigs).subst σ') hst hselR hct
        exact ⟨fun g => hst.projTerm (η.map p.sigs) ls (fun q => ((ps₂ q).map p.sigs).subst σ') g
          ((maj₂.map p.sigs).subst σ'), (ReflTransGen.single hred).tail (iota_flat hr0),
          fun g => .refl⟩
    -- the field values are related
    have e := hresp Δ Ren.id (TRen.id hs.1)
    have pxx : ∀ f, PreRel (PF Δ Ren.id) s c
        (fun g => hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) g
          ((maj₁.map p.sigs).subst σ))
        (fun g => hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) g
          ((maj₁.map p.sigs).subst σ)) f := fun f g _ => hSE.1 g
    have key : ∀ f,
        PF Δ Ren.id s c (fun g => hst.projTerm (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) g ((maj₁.map p.sigs).subst σ)) f
          (hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) f
            ((maj₁.map p.sigs).subst σ)) (args₁ f) ∧
        PF Δ Ren.id s c (fun g => hst.projTerm (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) g ((maj₁.map p.sigs).subst σ)) f
          (args₁ f) (args₁ f) ∧
        PF Δ Ren.id s c (fun g => hst.projTerm (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) g ((maj₁.map p.sigs).subst σ)) f
          (args₁ f) (args₂ f) := by
      intro f
      have hper := TyB2U.per hE hUs hUt (hF0 f _ (pxx f)) hs.1
      have hxt := proj_facts hE hs.1 hst (fun q => (e1 q).left) hM₁t f
      have hxy₁ := hSE.2 f
      have hxy := TyB2.proj_params hE (by rw [TyB2_eq]; exact hF0 f _ (pxx f)) hs.1 hst f hl'
        (ps₂ := fun q => ((ps₂ q).map p.sigs).subst σ') e1 hM₂t hxy₁
      have hyt := (TyB2U.typed (hF0 f _ (pxx f)) hxy).right
      have a1 := hred0 f _ (pxx f) (hx1 f) hxt (hSE.1 f)
      have a2 := hper.1 _ _ a1
      have b1 := hred0 f _ (pxx f) (hx1 f) hxt hxy
      have b2 := hred0 f _ (pxx f) (hy2 f) hyt (hper.1 _ _ b1)
      exact ⟨a2, hper.2 _ _ _ a1 a2, hper.1 _ _ b2⟩
    have pxa : ∀ f, PreRel (PF Δ Ren.id) s c _ args₁ f := fun f g _ => (key g).1
    have hrel : ∀ f, PF Δ Ren.id s c args₁ f (args₁ f) (args₂ f) := fun f =>
      (e f _ _ (pxa f) _ _).1 (key f).2.2
    have hself : ∀ f, PF Δ Ren.id s c args₁ f (args₁ f) (args₁ f) := fun f =>
      (e f _ _ (pxa f) _ _).1 (key f).2.1
    -- the minor along the field values
    obtain ⟨Kc, Pc, hPc, -, hmins⟩ := ihmins s c Δ σ σ' hs
    simp only [Inductive.caseFnType_map, Inductive.caseFnType_subst] at hPc
    rw [caseFnType_flat _ _ _ _ _ _ _ hr0] at hPc
    obtain ⟨R', hR', hr'⟩ := TyB2.apps_rel hE hs.1 _ _ hPc hmins args₁ args₂ (fun j => by
      have hA0 := hF Δ Ren.id (TRen.id hs.1) j args₁ (fun g _ => hself g)
      simp only [ren_id_eq] at hA0
      refine ⟨Kq, _, ?_, hrel j⟩
      rw [← hblk, entry_fieldTele_subst]
      rw [TyB2_eq]
      exact hA0)
    rw [iotaType_flat_subst _ _ _ _ _ _ _ hi hr0] at hR'
    -- the motive at the major and at the constructor of the field values
    have happ := TyB2.app_rel hE hs.1 hPm hMS hQ hq1
      (tyB2_sort (K := lev l + 1) l (Nat.lt_succ_self _))
    obtain ⟨-, hUn, -⟩ := happ
    obtain ⟨P', hP1, hP2⟩ := hUn.at_id hs.1
    have eR : R = P' := TyB2.det_eq hE hR hP1 hs.1
    have eR' : R' = P' := TyB2.det_eq hE hR' hP2 hs.1
    exact TyB2.head2 hE hR hs.1 r1 DR.left r2 DR.right (by rw [eR, ← eR']; exact hr')

end NaturalModel.Norm
