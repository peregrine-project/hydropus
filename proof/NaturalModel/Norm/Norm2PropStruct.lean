import MetaleanExt.Compat.Syntax.MotiveResult
import NaturalModel.Norm.Norm2Flat
import MetaleanExt.Compat.Syntax.Structure.Projection
import MetaleanExt.Compat.Typing.Inversion

/-!
# Large eliminations of propositional structures

`recr_propStruct_valid`: recursors with a motive not into `Prop` at a structure of a block of
level `0` (a proposition with large elimination, a subsingleton) are valid. The recursor reduces
to the minor applied to field values (ι at a constructor major, η and ι otherwise:
`recr_struct_red_typed`); at a proposition the fields are proofs of propositions
(Metalean's `Subsingleton.eligible`), so the field values of two related majors are related by proof
irrelevance, and `TyB2.apps_rel` relates the applications of the minors.
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory Relation

variable {ζ ζ₀ : Sigs}

/-- The levels of a constructor typed at `ind η s ls ps is` are `ls`. -/
theorem ctor_levels_eq {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls ls' : Fin ι.nlevels → Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} (hi : ι.nindices s = 0)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hX : E[Γ] ⊢ .ctor η s c ls' ps' fds recFds : .ind η s ls ps is) : ls' = ls := by
  have ⟨_, _, _, _, _, _, _, htc⟩ := Defeq.ctor_inv hX
  have ⟨_, htc_typed⟩ := htc.sort_uniq hE hΓ
  have hindSelf := Defeq.indDF (E := E) (η := η) (s := s) (ls := ls) (is₁ := is) (is₂ := is) hps
    (fun i => (Fin.cast hi i).elim0)
  obtain ⟨hls, -, -⟩ := (htc_typed.retype hE hΓ hindSelf).ind_inj hE hΓ
  exact hls.symm

/-- The fields of a constructor without recursive fields typed at `ind η s ls ps is` (no indices)
are typed at the field types at the parameters `ps`. -/
theorem ctor_flat_fields_typed {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} (hi : ι.nindices s = 0)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hX : E[Γ] ⊢ .ctor η s c ls ps' fds recFds : .ind η s ls ps is) :
    ∀ f, E[Γ] ⊢ fds f : fieldTy E η s c ls ps fds f := by
  have ⟨psc, fdsc, _, hpsc, hfdsc, _, _, htc⟩ := Defeq.ctor_inv hX
  have ⟨_, htc_typed⟩ := htc.sort_uniq hE hΓ
  have hindSelf := Defeq.indDF (E := E) (η := η) (s := s) (ls := ls) (is₁ := is) (is₂ := is) hps
    (fun i => (Fin.cast hi i).elim0)
  obtain ⟨-, hpsInj, -⟩ := (htc_typed.retype hE hΓ hindSelf).ind_inj hE hΓ
  have hpsc' p := (hpsInj p).retype hE hΓ (hps p)
  have hcp : ∀ p, E[Γ] ⊢ psc p ≡ ps p : (E.get η).block.paramType ls psc p := fun p =>
    (hpsc' p).symm.retype hE hΓ (hpsc p).left
  have hB := (hE.entryWF η).block
  intro f
  have hc := (hB.ctors s c).ordinaryFieldExpr_congr (fds₁ := fdsc) (fds₂ := fds) hB.params f
    hcp (fun g _ => hfdsc g)
  exact Defeq.defeqDF hc (hfdsc f).right

/-- **The reduct of the recursor of a propositional structure**: the minor applied to field
values typed at the field types (the constructor's fields at a constructor major, by ι; the
projections otherwise, by η and ι). -/
theorem recr_struct_red_typed {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (h : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0}
    {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hl0 : (E.get η).block.level{ls} = .zero)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is) :
    ∃ args : Fin (ι.ctors s c).nfields → Expr ζ 0 n,
      E ⊢ .recr η s ls l ps ms mins is maj ⤳ₓ* (mins s c).apps args ∧
        ∀ f, E[Γ] ⊢ args f : fieldTy E η s c ls ps args f := by
  have hi : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty h.no_indices
  have hr : (ι.ctors s c).nrecFields = 0 := Fin.eq_zero_of_isEmpty h.no_recursive
  by_cases hct : CtorOf η s maj
  · obtain ⟨c', ls', ps', fds, rfs, rfl⟩ := hct
    obtain rfl : c' = c := h.ctor_unique c'
    obtain rfl := ctor_levels_eq hE hΓ hi hps hmaj
    exact ⟨fds, .single (iota_flat hr), ctor_flat_fields_typed hE hΓ hi hps hmaj⟩
  · have hred : E ⊢ .recr η s ls l ps ms mins is maj ⤳ₓ
        .recr η s ls l ps ms mins is (h.rebuildTerm η ls ps maj) :=
      WHRedX.eta h (fun hh => hh.1 hl0) hct
    refine ⟨fun f => h.projTerm η ls ps f maj, (ReflTransGen.single hred).tail (iota_flat hr), ?_⟩
    have hIS : is = h.indices := funext fun i => (Fin.cast hi i).elim0
    subst hIS
    intro f
    have hf := h.projTerm_hasType (hE.entryWF η).block f hΓ hps hmaj
    rw [Inductive.IsStructure.projType_eq_projTypeWith] at hf
    exact hf

/-- **Large eliminations of propositional structures**: recursors with a motive not into `Prop`
at a sort of a block of level `0` whose constructor is a structure constructor (`True`, `And`,
`W`) are valid. Both recursors reduce to their minors applied to field values (ι at a constructor
major, η and ι otherwise, `recr_struct_red_typed`); the field types are propositions
(`Subsingleton.eligible`), so the field values are related by proof irrelevance, the minors'
applications are related (`TyB2.apps_rel`) at the motive applied to the constructor of the left
field values, and the motive, related to itself, relates it to the motive's result (the major and
that constructor are proofs of one proposition). -/
theorem recr_propStruct_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n}
    (hc0 : 0 < ι.nctors s)
    (hst : ∀ c, (E₀.get η).block.IsStructure s c)
    (hlev : (E₀.get η).block.level{ls} = .zero) (hl : l ≠ .zero)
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
  have hi : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty (hst ⟨0, hc0⟩).no_indices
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
  -- the structure, its level, its subsingleton
  let c₀ : Fin (ι.nctors s) := ⟨0, hc0⟩
  have hstm : (E.get (η.map p.sigs)).block.IsStructure s c₀ := by
    rw [hblk]; exact (hst c₀).map p.sigs
  have hl0 : (E.get (η.map p.sigs)).block.level{ls} = .zero := by
    show InstLevel.inst ls (E.get (η.map p.sigs)).block.level = .zero
    rw [hlevm]; exact hlev
  have hsub : (E.get (η.map p.sigs)).block.Subsingleton := by
    rcases e0 with (h | h1) | h0
    · exact h
    · -- `1 ≤ level` contradicts `level{ls} = 0`
      exfalso
      have h3 := congrArg (Level.eval (fun i : Param 0 => i.elim0)) hl0
      rw [Level.eval_inst] at h3
      have h2 := h1 (Level.eval (fun i : Param 0 => i.elim0) ∘ ls)
      simp only [Level.eval_one] at h2 h3
      simp only [Level.eval_zero] at h3
      omega
    · exact (hl h0).elim
  have hB := (hE.entryWF (η.map p.sigs)).block
  have hzero : ∀ f, (((E.get (η.map p.sigs)).block.ctors s c₀).ordinary f).level{ls} = .zero :=
    fun f => hsub.field_zero hl0 f
  have hr0 : (ι.ctors s c₀).nrecFields = 0 := Fin.eq_zero_of_isEmpty hstm.no_recursive
  -- the second side's parameters and major at its own parameters
  have e1' : ∀ q, E[Δ] ⊢ ((ps₁ q).map p.sigs).subst σ' ≡ ((ps₂ q).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₁ q).map p.sigs).subst σ') q :=
    fun q => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using
        (ihps q Δ σ' σ' (hs.refl' hE)).typed_left
  have hps₂ : ∀ q, E[Δ] ⊢ ((ps₂ q).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₂ q).map p.sigs).subst σ') q :=
    fun q => (Inductive.paramType_congr hB q e1').conv (e1' q).right
  have hmaj₂ : E[Δ] ⊢ (maj₂.map p.sigs).subst σ' :
      .ind (η.map p.sigs) s ls (fun q => ((ps₂ q).map p.sigs).subst σ')
        (fun i => ((is₂ i).map p.sigs).subst σ') := by
    have h5 : E[Δ] ⊢ (maj₁.map p.sigs).subst σ' ≡ (maj₂.map p.sigs).subst σ' :
        .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ')
          (fun i => ((is₁ i).map p.sigs).subst σ') := by
      simpa using (ihmaj Δ σ' σ' (hs.refl' hE)).typed_left
    exact Defeq.defeqDF (Defeq.indDF e1' (fun i => (Fin.cast hi i).elim0)) h5.right
  -- the reducts
  obtain ⟨args₁, r1, ht1⟩ := recr_struct_red_typed (l := l)
    (ms := fun s => ((ms₁ s).map p.sigs).subst σ) (mins := fun s c => ((mins₁ s c).map p.sigs).subst σ)
    (is := fun i => ((is₁ i).map p.sigs).subst σ)
    hE hs.1 hstm hl0 (fun q => (e1 q).left) (by rw [hIS]; exact e5.left)
  obtain ⟨args₂, r2, ht2⟩ := recr_struct_red_typed (l := l)
    (ms := fun s => ((ms₂ s).map p.sigs).subst σ') (mins := fun s c => ((mins₂ s c).map p.sigs).subst σ')
    hE hs.1 hstm hl0 hps₂ hmaj₂
  -- the field values are related (proof irrelevance)
  have hprop : ∀ f, E[Δ] ⊢ fieldTy E (η.map p.sigs) s c₀ ls
      (fun q => ((ps₁ q).map p.sigs).subst σ) args₁ f : .prop := fun f => by
    have hc := (hB.ctors s c₀).ordinaryFieldExpr_congr (fds₁ := args₁) (fds₂ := args₁) hB.params f
      (fun q => (e1 q).left) (fun g _ => ht1 g)
    rw [hzero f] at hc
    exact hc
  have harg : ∀ (k : Nat) (j : Fin (ι.ctors s c₀).nfields), j.val = k →
      E[Δ] ⊢ args₁ j ≡ args₂ j : fieldTy E (η.map p.sigs) s c₀ ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) args₁ j := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hj
      have hc := (hB.ctors s c₀).ordinaryFieldExpr_congr (fds₁ := args₁) (fds₂ := args₂) hB.params j
        e1 (fun g hg => ih g.val (by rw [← hj]; exact hg) g rfl)
      exact Defeq.proofIrrel (hprop j) (ht1 j) (Defeq.defeqDF hc.symm (ht2 j))
  -- the minor along the fields
  obtain ⟨Kc, Pc, hPc, -, hmins⟩ := ihmins s c₀ Δ σ σ' hs
  simp only [Inductive.caseFnType_map, Inductive.caseFnType_subst] at hPc
  rw [caseFnType_flat _ _ _ _ _ _ _ hr0] at hPc
  obtain ⟨R', hR', hr'⟩ := TyB2.apps_rel hE hs.1 _ _ hPc hmins args₁ args₂ (fun j => by
    refine ⟨0, fun t t' => E[Δ] ⊢ t ≡ t' : fieldTy E (η.map p.sigs) s c₀ ls
      (fun q => ((ps₁ q).map p.sigs).subst σ) args₁ j, ?_, harg _ j rfl⟩
    rw [← hblk, entry_fieldTele_subst]
    rw [TyB2_eq]
    exact .prop (hprop j) fun _ _ => Iff.rfl)
  rw [iotaType_flat_subst _ _ _ _ _ _ _ hi hr0] at hR'
  -- the major and the constructor of its field values
  have hX : E[Δ] ⊢ .ctor (η.map p.sigs) s c₀ ls (fun q => ((ps₁ q).map p.sigs).subst σ) args₁
      (fun f => (Fin.cast hr0 f).elim0) :
      .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => (Fin.cast hi i).elim0) := by
    have h := Defeq.ctorDF (E := E) (Γ := Δ) (η := η.map p.sigs) (s := s) (c := c₀) (ls := ls)
      (ps₁ := fun q => ((ps₁ q).map p.sigs).subst σ) (ps₂ := fun q => ((ps₁ q).map p.sigs).subst σ)
      (fds₁ := args₁) (fds₂ := args₁)
      (recFds₁ := fun f => (Fin.cast hr0 f).elim0) (recFds₂ := fun f => (Fin.cast hr0 f).elim0)
      (fieldLevels := fun f => (((E.get (η.map p.sigs)).block.ctors s c₀).ordinary f).level{ls})
      (recFieldLevels := fun f => (Fin.cast hr0 f).elim0)
      (fun q => (e1 q).left) ht1 (fun f => (Fin.cast hr0 f).elim0)
      (fun f => (hB.ctors s c₀).ordinaryFieldExpr_congr hB.params f (fun q => (e1 q).left)
        (fun g _ => ht1 g))
      (fun f => (Fin.cast hr0 f).elim0)
      (Defeq.indDF (fun q => (e1 q).left) (fun i => (Fin.cast hi i).elim0))
    have heq : ((E.get (η.map p.sigs)).block.ctors s c₀).targetIndex ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) args₁ = (fun i => (Fin.cast hi i).elim0) :=
      funext fun i => (Fin.cast hi i).elim0
    rw [heq] at h
    exact h
  have hQ0 := hQ
  rw [TyB2_eq] at hQ0
  cases hQ0 with
  | prop hTp hP =>
    have hq := (hP _ _).2 (Defeq.proofIrrel hTp e5.left hX)
    have happ := TyB2.app_rel hE hs.1 hPm hMS hQ hq
      (tyB2_sort (K := lev l + 1) l (Nat.lt_succ_self _))
    obtain ⟨-, hUn, -⟩ := happ
    obtain ⟨P', hP1, hP2⟩ := hUn.at_id hs.1
    have eR : R = P' := TyB2.det_eq hE hR hP1 hs.1
    have eR' : R' = P' := TyB2.det_eq hE hR' hP2 hs.1
    exact TyB2.head2 hE hR hs.1 r1 DR.left r2 DR.right (by rw [eR, ← eR']; exact hr')
  | ne _ _ hTe he _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ne he) .refl hTe
    subst this; cases he
  | univ l' hl' _ hTs _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.sort l') .refl hTs
    cases this
  | pi PA PB _ _ hTp _ _ _ _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) .refl hTp
    cases this
  | struct _ _ _ hl' _ hTi _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    exact (hl' hl0).elim
  | ind _ _ hl' _ hTi _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    exact (hl' hl0).elim

end NaturalModel.Norm
