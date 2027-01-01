import NaturalModel.Struct3.SK.GenDep

/-!
# The recursor of every block with one sort, no indices and no recursive fields

`RGtD`: the relation of a tree: its realizers are the λ□ constructor applied to realizers of the
fields, each at the value of its field type in the field telescope of the block, at the parameter
values and the earlier fields. `real_recrGenD`: the recursor of every block of `genSig` (one sort,
no indices, no recursive fields, any field types) is realised by `recG`. The proof of
`real_recrGen` with `relTele_fields` and `comp_appTele` in place of the non-dependent telescope.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

section rel

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {nl np N : Nat} {k : Fin N → Nat}

/-- **The relation of a tree** of a block of `genSig`: its constructor applied to realizers of the
fields, each at the value of its field type in the field telescope of the block. -/
def RGtD {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρG N k))}
    {I : Inductive ζ (genSig nl np N k)} {us : Fin nl → ℕ} {pv : Fin np → (MR hm hi (ρG N k)).Obj}
    {x : IdxSet (MR hm hi (ρG N k)) (genSig nl np N k)} :
    Block.Tree E (MR hm hi (ρG N k)) H I us pv x → LBTerm → Prop
  | .sup _ a _, v => Val (ρG N k) v ∧ ∃ ws : Fin (k a.1) → LBTerm,
      v = mkApps (.construct iidG a.1.val List.nil) (List.ofFn ws) ∧
      ∀ f, Val (ρG N k) (ws f) ∧
        (SR hm hi (ρG N k)).RelO ((MR hm hi (ρG N k)).decode
          (den E (MR hm hi (ρG N k)) H us
            (I.params ++ (I.ctors 0 a.1).ordinaryTeleAux f.val f.isLt.le)
            ((I.ctors 0 a.1).ordinary f).type
            (Fin.append pv (fun i : Fin f.val => a.2.1 (i.castLE f.isLt.le))))) (a.2.1 f) (ws f)

end rel

section recrD

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {nl np N : Nat} {k : Fin N → Nat}
variable (W : TreeRelK (MR hm hi (ρG N k)) LBTerm)

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρG N k))}
  {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρG N k))} {I₀ : Inductive ζ₀ (genSig nl np N k)}
  (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (genSig nl np N k))
    (blockSem (SKG hm hi W) (recrVal (SKG hm hi W)) E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀))) (HS : HeadSound E (MR hm hi (ρG N k)) H ν0)
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I₀.level.eval us = lev us + 1)
  (hs : ∀ us pv x, (SKG hm hi W).Small (lev us) (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρG N k)) H₀ I₀ us pv x))
  (hW : ∀ us pv x t v, W E₀ H₀ I₀ us pv x t v ↔ RGtD hm hi t v)
  {Ep : ErParams ζ} (hEp : ∀ xs m, Ep.recr (Head.here.map pre.sigs) 0 xs m = recG N k xs m)
include hX hE hE₀ HS hlev hs hW hEp

/-- **The recursor of every block with one sort, no indices and no recursive fields is realised
by the erased recursor `recG`**, field types arbitrary (possibly dependent on earlier fields). -/
theorem real_recrGenD {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin nl → Level 0} {l : Level 0}
    {ps : Fin np → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    {mins : (s : Fin 1) → Fin N → Expr ζ 0 n}
    {is : Fin 0 → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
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
  have ihps : ∀ p, Sound E (MR hm hi (ρG N k)) H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env (MR hm hi (ρG N k)) H ν0 hE HS (hps p) hΓ γ hγ
  have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ a.2.1).2 a.2.2.1
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓcase := (hB.caseTele (s := 0) (c := a.1) hΓ hps hms).appendCtxWF hΓ
  have hct := caseType_typed pre hX hE hE₀ hΓ (s := 0) (c := a.1) hps hms
  have hR := relTele_fields (S' := SR hm hi (ρG N k)) pre hX hE hE₀ hΓ hps γ a.2.1 ws
    (fun f => (hws f).1) (fun f => (hws f).2) (k a.1) le_rfl
  have hWc : CompR (ρG N k) ((SR hm hi (ρG N k)).RelO ((MR hm hi (ρG N k)).decode
      (den E (MR hm hi (ρG N k)) H ν0 Γ
        (((E.get (Head.here.map pre.sigs)).block.caseTele (Head.here.map pre.sigs) ls ps ms 0 a.1).pi
        ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms 0 a.1)) γ))
      (den E (MR hm hi (ρG N k)) H ν0 Γ (mins' 0 a.1) γ)) (vs a.1) := by
    have h1 := (hvv a.1).2
    simp only [Inductive.caseFnType] at h1
    exact ⟨⟨_, (hvv a.1).1.1.1⟩, fun r hr => by
      obtain rfl := (hvv a.1).1.1.2 r hr
      exact ⟨(hvv a.1).1, h1⟩⟩
  have C := comp_appTele (S := SR hm hi (ρG N k)) hE HS
    (Δ := (E.get (Head.here.map pre.sigs)).block.caseTele (Head.here.map pre.sigs) ls ps ms 0 a.1)
    (tv := a.2.1) (ws := ws) (by exact hR) hΓcase hct hl (by exact hγf) hWc
  rw [appWs_eq_mkApps] at C
  -- the value of the case body
  have hbody : den E (MR hm hi (ρG N k)) H ν0
      (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele (Head.here.map pre.sigs) ls ps ms 0 a.1)
      ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms 0 a.1)
      (show Fin (n + k a.1) → (MR hm hi (ρG N k)).Obj from Fin.append γ a.2.1) =
      den E (MR hm hi (ρG N k)) H ν0 Γ (Inductive.motiveResult (ms 0) is maj) γ := by
    have hcty := den_caseType pre hX hE hE₀ hΓ (ν := ν0) (s := 0) (c := a.1) hps hms γ a.2.1
      Fin.elim0 Fin.elim0
    simp only [append_zeroG] at hcty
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

end recrD

end NaturalModel.Struct3.SK.GP
