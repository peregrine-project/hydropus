import NaturalModel.Struct3.SK.GenParamCase
import NaturalModel.Struct3.SK.IndCaseType
import NaturalModel.Struct3.SK.IndCaseFields

/-!
# The recursor of the generic class is realised

For every block of the class of `GenParam.lean` (one sort, no indices, `N` constructors, no
recursive fields, fields typed by parameters), interpreted with the small types `SKG` whose
relation on its trees is `RGt`, `rec` is realised by the erased recursor `recG` of
`GenParamCase.lean` (`real_recrGen`). The proof: the major premise is the value of a tree with
constructor `c` and fields `fv` (`recr_valG`), its realizer is the λ□ constructor `c` applied to
realizers `ws` of `fv` (`RGt`), the case telescope of `c` is non-dependent (`caseTele_eqG`), so
the realizer of the minor premise of `c` applied to `ws` realises the case type at `fv`
(`comp_appWsND`), whose value is the motive at the major premise (`den_caseType`); `ev_recG`
evaluates the erased recursor to that application.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u w

section values

variable {nl np N : Nat} {k : Fin N → Nat}
variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M}
  {I : Inductive ζ (genSig nl np N k)} {us : Fin nl → Nat} {pv : Fin np → M.Obj} {S : SmallModelK M}
  {lev : Nat} (hL : I.level.eval us = lev + 1)
  (hs : ∀ x, S.Small lev (Metalean.StructSemantics.Block.Tree E M H I us pv x))
include hL hs

theorem indVal_eqG (iv : Fin 0 → M.Obj) :
    Block.indVal E M H I us pv S 0 iv = M.tyVal ⟨lev + 1, S.codeK (hs ⟨0, iv⟩)⟩ := by
  unfold Block.indVal
  rw [hL]
  dsimp only
  rw [dite_eq_left (hs _)]

theorem treeVal_eqG (x : IdxSet M (genSig nl np N k))
    (t : Metalean.StructSemantics.Block.Tree E M H I us pv x) :
    Block.treeVal E M H I us pv S x t = M.enc ⟨lev + 1, S.codeK (hs x)⟩ ((S.codeKEquiv (hs x)).symm t) := by
  unfold Block.treeVal
  rw [hL]
  dsimp only
  rw [dite_eq_left hs]

theorem ctorVal_eqG (c : Fin N) (fv : Fin (k c) → M.Obj)
    (hF : Metalean.StructSemantics.Block.FieldsOK E M H I us pv 0 c fv) :
    ∃ ch, Block.ctorVal E M H I us pv S 0 c fv Fin.elim0 =
      M.enc ⟨lev + 1, S.codeK (hs ⟨0, Metalean.StructSemantics.Block.tgt E M H I us pv 0 c fv⟩)⟩
        ((S.codeKEquiv _).symm (.sup _ ⟨c, fv, hF, rfl⟩ ch)) := by
  have hR : Block.RecOK E M H I us pv S lev hs 0 c fv Fin.elim0 := fun f => f.elim0
  unfold Block.ctorVal
  rw [hL]
  dsimp only
  rw [dite_eq_left hs, dite_eq_left ⟨hF, hR⟩]
  exact ⟨_, rfl⟩

/-- The value of the constructor of a tree at its fields is the value of the tree. -/
theorem ctorVal_treeValG (iv : Fin 0 → M.Obj)
    (a : Metalean.StructSemantics.Block.Shape E M H I us pv ⟨0, iv⟩)
    (ch : (b : Metalean.StructSemantics.Block.Pos E M H I us pv ⟨0, iv⟩ a) →
      Metalean.StructSemantics.Block.Tree E M H I us pv
        (Metalean.StructSemantics.Block.src E M H I us pv ⟨0, iv⟩ a b)) :
    Block.ctorVal E M H I us pv S 0 a.1 a.2.1 Fin.elim0 =
      Block.treeVal E M H I us pv S ⟨0, iv⟩ (.sup _ a ch) := by
  obtain ⟨c, fv, hF, ht⟩ := a
  obtain ⟨ch', e⟩ := ctorVal_eqG hL hs c fv hF
  show Block.ctorVal E M H I us pv S 0 c fv Fin.elim0 = _
  rw [e, ← treeVal_eqG hL hs]
  have key : ∀ (iv' : Fin 0 → M.Obj)
      (ht' : Metalean.StructSemantics.Block.tgt E M H I us pv 0 c fv = iv') ch'',
      Block.treeVal E M H I us pv S
          (⟨0, Metalean.StructSemantics.Block.tgt E M H I us pv 0 c fv⟩ : IdxSet M (genSig nl np N k))
          (.sup _ ⟨c, fv, hF, rfl⟩ ch') =
        Block.treeVal E M H I us pv S (⟨0, iv'⟩ : IdxSet M (genSig nl np N k))
          (.sup _ ⟨c, fv, hF, ht'⟩ ch'') := by
    intro iv' ht' ch''
    subst ht'
    obtain rfl : ch' = ch'' := funext fun b => b.1.elim0
    rfl
  exact key iv ht ch

/-- **The value of a constructor determines its fields.** -/
theorem ctorVal_fields_injG (c : Fin N) {fv₁ fv₂ : Fin (k c) → M.Obj}
    (hF₁ : Metalean.StructSemantics.Block.FieldsOK E M H I us pv 0 c fv₁)
    (hF₂ : Metalean.StructSemantics.Block.FieldsOK E M H I us pv 0 c fv₂)
    (h : Block.ctorVal E M H I us pv S 0 c fv₁ Fin.elim0 =
      Block.ctorVal E M H I us pv S 0 c fv₂ Fin.elim0) : fv₁ = fv₂ := by
  have ht : ∀ fv : Fin (k c) → M.Obj,
      Metalean.StructSemantics.Block.tgt E M H I us pv 0 c fv = Fin.elim0 :=
    fun _ => funext fun i => i.elim0
  let a : (fv : Fin (k c) → M.Obj) →
      Metalean.StructSemantics.Block.FieldsOK E M H I us pv 0 c fv →
      Metalean.StructSemantics.Block.Shape E M H I us pv ⟨0, Fin.elim0⟩ :=
    fun fv hF => ⟨c, fv, hF, ht fv⟩
  have e₁ := ctorVal_treeValG hL hs Fin.elim0 (a fv₁ hF₁) (fun b => b.1.elim0)
  have e₂ := ctorVal_treeValG hL hs Fin.elim0 (a fv₂ hF₂) (fun b => b.1.elim0)
  change Block.ctorVal E M H I us pv S 0 c fv₁ Fin.elim0 = _ at e₁
  change Block.ctorVal E M H I us pv S 0 c fv₂ Fin.elim0 = _ at e₂
  rw [e₁, e₂, treeVal_eqG hL hs, treeVal_eqG hL hs] at h
  have h' := (S.codeKEquiv (hs ⟨0, Fin.elim0⟩)).symm.injective (M.enc_inj _ h)
  have h'' := (IW.sup.inj h').1
  have h3 := eq_of_heq (Sigma.mk.inj_iff.1 h'').2
  exact congrArg Subtype.val h3

omit hs in
/-- A defined constructor value has valid fields. -/
theorem fieldsOK_of_ctorVal_ne (c : Fin N) (fv : Fin (k c) → M.Obj)
    (h : Block.ctorVal E M H I us pv S 0 c fv Fin.elim0 ≠ none) :
    Metalean.StructSemantics.Block.FieldsOK E M H I us pv 0 c fv := by
  unfold Block.ctorVal at h
  rw [hL] at h
  dsimp only at h
  split_ifs at h with h1 h2
  · exact h2.1
  all_goals exact absurd rfl h

/-- **A defined constructor value determines its fields.** -/
theorem ctorVal_fields_injG' (c : Fin N) {fv₁ fv₂ : Fin (k c) → M.Obj}
    (hne : Block.ctorVal E M H I us pv S 0 c fv₁ Fin.elim0 ≠ none)
    (h : Block.ctorVal E M H I us pv S 0 c fv₁ Fin.elim0 =
      Block.ctorVal E M H I us pv S 0 c fv₂ Fin.elim0) : fv₁ = fv₂ :=
  ctorVal_fields_injG hL hs c (fieldsOK_of_ctorVal_ne hL c fv₁ hne)
    (fieldsOK_of_ctorVal_ne hL c fv₂ (h ▸ hne)) h

end values

theorem appWs_eq_mkApps : ∀ (m : Nat) (ws : Fin m → LBTerm) (w : LBTerm),
    appWs m ws w = mkApps w (List.ofFn ws)
  | 0, _, _ => rfl
  | m + 1, ws, w => by
    rw [appWs, appWs_eq_mkApps m, List.ofFn_succ', List.concat_eq_append,
      NaturalModel.Asm.mkApps_snoc]
    rfl

/-! ## The recursor -/

section recr

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {nl np N : Nat} {k : Fin N → Nat} (fieldPar : (c : Fin N) → Fin (k c) → Fin np)
variable (W : TreeRelK (MR hm hi (ρG N k)) LBTerm)

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρG N k))}
  {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρG N k))} {I₀ : Inductive ζ₀ (genSig nl np N k)}
  (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (genSig nl np N k))
    (blockSem (SKG hm hi W) (recrVal (SKG hm hi W)) E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀))) (HS : HeadSound E (MR hm hi (ρG N k)) H ν0)
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I₀.level.eval us = lev us + 1)
  (hs : ∀ us pv x, (SKG hm hi W).Small (lev us) (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρG N k)) H₀ I₀ us pv x))
  (hW : ∀ us pv x t v, W E₀ H₀ I₀ us pv x t v ↔ RGt hm hi fieldPar t v)
  (hPF : ParamFields (E.get (Head.here.map pre.sigs)).block fieldPar)
  {Ep : ErParams ζ} (hEp : ∀ xs m, Ep.recr (Head.here.map pre.sigs) 0 xs m = recG N k xs m)
include hX hE hE₀ HS hlev hs hW hPF hEp

/-- **The recursor of every block of the class is realised by the erased recursor `recG`.** -/
theorem real_recrGen {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin nl → Level 0} {l : Level 0}
    {ps : Fin np → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    {mins : (s : Fin 1) → Fin N → Expr ζ 0 n}
    {is : Fin 0 → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hpsS : ∀ p, ∃ lp, E[Γ] ⊢ ps p : .sort lp)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind (Head.here.map pre.sigs) s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj' ≡
      .recr (Head.here.map pre.sigs) s ls l ps ms mins is maj : Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c :
      (E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind (Head.here.map pre.sigs) s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (mins' s c)
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c))
    (ihmaj : Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ maj' (.ind (Head.here.map pre.sigs) s ls ps is)) :
    Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl
  have hpf : canonPf E Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl
  obtain rfl : s = 0 := Subsingleton.elim _ _
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep (canonPf E) Γ (mins' s c)) =
      List.ofFn fun c => erS Ep (canonPf E) Γ (mins' 0 c) := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hpf, hL, show ((0 : Fin 1) : Nat) = 0 from rfl, hEp, substl_recG,
    List.map_ofFn]
  -- the minor premises
  have CM := fun c => ihmins 0 c γ σ hσ
  choose vs hvs using fun c => (CM c).1
  have hvv := fun c => (CM c).2 (vs c) (hvs c)
  -- the major premise is the value of a tree
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change (MR hm hi (ρG N k)).Mem _ ((MR hm hi (ρG N k)).decode (Block.indVal E₀ (MR hm hi (ρG N k)) H₀
    I₀ (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi (ρG N k)) H ν0 Γ (ps p) γ) (SKG hm hi W) 0
    (fun i => den E (MR hm hi (ρG N k)) H ν0 Γ (is i) γ))) at hmem
  obtain ⟨a, ch, ho, hrec⟩ := recr_valG (hlev _) (hs _ _) (l.eval ν0)
    (fun t => den E (MR hm hi (ρG N k)) H ν0 Γ (ms t) γ)
    (fun t c => den E (MR hm hi (ρG N k)) H ν0 Γ (mins t c) γ) _ hmem
  -- the realizer of the major premise
  have CA := ihmaj γ σ hσ
  obtain ⟨w, hw⟩ := CA.1
  obtain ⟨-, hrw⟩ := CA.2 w hw
  rw [(snd hE HS hΓ hmaj' hγ).1, den_ind, hX.ind Head.here] at hrw
  change (SR hm hi (ρG N k)).RelO ((MR hm hi (ρG N k)).decode (Block.indVal E₀ (MR hm hi (ρG N k)) H₀
    I₀ (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi (ρG N k)) H ν0 Γ (ps p) γ) (SKG hm hi W) 0
    (fun i => den E (MR hm hi (ρG N k)) H ν0 Γ (is i) γ))) _ w at hrw
  rw [ho, indVal_eqG (hlev _) (hs _ _), (MR hm hi (ρG N k)).decode_tyVal,
    treeVal_eqG (hlev _) (hs _ _)] at hrw
  have hrw' := (hW _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ _ _).1 ((SR hm hi (ρG N k)).relO_enc.1 hrw))
  rw [Equiv.apply_symm_apply] at hrw'
  obtain ⟨-, ws, hwdef, hws⟩ := hrw'
  -- the case telescope of the constructor of the tree
  have htele := caseTele_eqG hPF (Head.here.map pre.sigs) a.1 ls ps ms
  have ihps : ∀ p, Sound E (MR hm hi (ρG N k)) H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env (MR hm hi (ρG N k)) H ν0 hE HS (hps p) hΓ γ hγ
  have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ a.2.1).2 a.2.2.1
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓcase := (hB.caseTele (s := 0) (c := a.1) hΓ hps hms).appendCtxWF hΓ
  have hct := caseType_typed pre hX hE hE₀ hΓ (s := 0) (c := a.1) hps hms
  have hγf' : CtxVal E (MR hm hi (ρG N k)) H ν0 (Γ ++ ndTele (k a.1) fun f => ps (fieldPar a.1 f))
      (Fin.append γ a.2.1) := by
    rw [← htele]; exact hγf
  rw [htele] at hΓcase hct
  choose lp hlp using hpsS
  have hWc : CompR (ρG N k) ((SR hm hi (ρG N k)).RelO ((MR hm hi (ρG N k)).decode
      (den E (MR hm hi (ρG N k)) H ν0 Γ ((ndTele (k a.1) fun f => ps (fieldPar a.1 f)).pi
        ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms 0 a.1)) γ))
      (den E (MR hm hi (ρG N k)) H ν0 Γ (mins' 0 a.1) γ)) (vs a.1) := by
    have h1 := (hvv a.1).2
    simp only [Inductive.caseFnType] at h1
    rw [htele] at h1
    exact ⟨⟨_, (hvv a.1).1.1.1⟩, fun r hr => by
      obtain rfl := (hvv a.1).1.1.2 r hr
      exact ⟨(hvv a.1).1, h1⟩⟩
  have C := comp_appWsND (S := SR hm hi (ρG N k)) hE HS (fun f => ps (fieldPar a.1 f))
    (lA := fun f => lp (fieldPar a.1 f)) (fun f => hlp _) hΓcase hct hl hγf' (ws := ws)
    (fun f => (hws f).1) (fun f => (hws f).2) hWc
  rw [appWs_eq_mkApps] at C
  -- the value of the case body
  have hbody : den E (MR hm hi (ρG N k)) H ν0 (Γ ++ ndTele (k a.1) fun f => ps (fieldPar a.1 f))
      ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms 0 a.1)
      (Fin.append γ a.2.1) =
      den E (MR hm hi (ρG N k)) H ν0 Γ (Inductive.motiveResult (ms 0) is maj) γ := by
    have hcty := den_caseType pre hX hE hE₀ hΓ (ν := ν0) (s := 0) (c := a.1) hps hms γ a.2.1
      Fin.elim0 Fin.elim0
    simp only [append_zeroG] at hcty
    rw [htele] at hcty
    rw [hcty, ctorVal_treeValG (hlev _) (hs _ _) _ a ch, ← ho]
    simp only [Inductive.motiveResult, den_app, den_apps]
    congr 2
    funext i
    exact i.elim0
  rw [hbody] at C
  -- the value of the recursor
  have hv : den E (MR hm hi (ρG N k)) H ν0 Γ
      (.recr (Head.here.map pre.sigs) 0 ls l ps' ms' mins' is' maj') γ =
      appChain (den E (MR hm hi (ρG N k)) H ν0 Γ (mins' 0 a.1) γ) a.2.1 := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, hX.recr Head.here, (snd hE HS hΓ (hmins' 0 a.1) hγ).1]
    exact hrec
  -- the run
  show CompR (ρG N k) _ _
  rw [hv]
  obtain ⟨r0, hr0⟩ := C.1
  have hm : Ev (ρG N k) (substl σ (erS Ep (canonPf E) Γ maj'))
      (mkApps (.construct iidG a.1.val List.nil) (List.ofFn ws)) := hwdef ▸ hw
  have hev := ev_recG a.1 (fun f => (hws f).1.2) hm
    (fun c => substl σ (erS Ep (canonPf E) Γ (mins' 0 c))) vs hvs (fun c => (hvv c).1.2) hr0
  refine ⟨⟨r0, hev⟩, fun r hr => ?_⟩
  obtain rfl := NaturalModel.SetModel.Real.Ev.det hr hev
  exact C.2 r hr0

end recr

end NaturalModel.Struct3.SK.GP
