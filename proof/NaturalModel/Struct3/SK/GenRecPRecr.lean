import NaturalModel.Struct3.SK.GenPiTele
import NaturalModel.Struct3.SK.GenRecP
import NaturalModel.Struct3.SK.GenRecPDecode
import NaturalModel.Struct3.SK.GenRecRecr

/-!
# The recursor of every block with one sort, no indices and recursive fields of any arity

`genSigP nl np N k j ar`: constructor `c` with `k c` ordinary fields (any types) and `j c`
recursive fields, the `i`-th with a telescope of `ar c i` arguments (any types) and target the
block itself. `RGtP`: the relation of a tree, by recursion along the tree: the λ□ constructor
applied to realizers of the ordinary fields and to realizers `rs` of the recursive fields, `rs i`
realising the `Π` over the field's telescope (in the block, `PiRelL`) with the relation of the
child at the end. `rec_claimGP` (induction along trees) and `real_recrGP`: the recursor is
realised by `recGPI iid`. For `ar = 0` this is `genSigR` and `RGtR` up to `PiRelL` at the empty
telescope.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK (PiRelL RelTeleL relO_piLv_iff piRelL_mono piRelL_app piRelL_lams
  relTeleL_closed)

universe u w

/-- One sort, no indices; constructor `c` with `k c` ordinary and `j c` recursive fields, the
`i`-th of arity `ar c i`. -/
abbrev genSigP (nl np N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) :
    IndSig where
  nlevels := nl
  nparams := np
  nsorts := 1
  nindices _ := 0
  nctors _ := N
  ctors _ c :=
    { nfields := k c, nrecFields := j c, recursiveArity := ar c, recursiveTarget := fun _ => 0 }

section rel

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]

/-- **The relation of a tree with children of any arity**, by recursion along the tree. -/
noncomputable def RGtP [GEnvC ρ iid N (fun c => k c + j c)] {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρ))}
    {I : Inductive ζ (genSigP nl np N k j ar)} {us : Fin nl → ℕ}
    {pv : Fin np → (MR hm hi (ρ)).Obj}
    {x : IdxSet (MR hm hi (ρ)) (genSigP nl np N k j ar)}
    (t : Block.Tree E (MR hm hi (ρ)) H I us pv x) : LBTerm → Prop :=
  IW.rec (motive := fun _ _ => LBTerm → Prop)
    (fun x a _ ih v => Val (ρ) v ∧
      ∃ (ws : Fin (k a.1) → LBTerm) (rs : Fin (j a.1) → LBTerm),
        v = mkApps (.construct iid a.1.val List.nil) (List.ofFn ws ++ List.ofFn rs) ∧
        (∀ f, Val (ρ) (ws f) ∧
          (SR hm hi (ρ)).RelO
            ((MR hm hi (ρ)).decode
              (den E (MR hm hi (ρ)) H us
                (I.params ++ (I.ctors 0 a.1).ordinaryTeleAux f.val f.isLt.le)
                ((I.ctors 0 a.1).ordinary f).type
                (Fin.append pv (fun i : Fin f.val => a.2.1 (i.castLE f.isLt.le))))) (a.2.1 f) (ws f)) ∧
        ∀ f, Val (ρ) (rs f) ∧
          PiRelL E (MR hm hi (ρ)) H us (ρ)
            (SR hm hi (ρ)) (Metalean.StructSemantics.Block.fieldCtx I x.1 a.1)
            (Fin.append pv a.2.1) (ar a.1 f) ((I.ctors x.1 a.1).recursive f).tele
            (fun tv w => ∀ h, ih ⟨f, tv, h⟩ w) (rs f))
    t

theorem rgtP_val {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρ))}
    {I : Inductive ζ (genSigP nl np N k j ar)} {us : Fin nl → ℕ}
    {pv : Fin np → (MR hm hi (ρ)).Obj}
    {x : IdxSet (MR hm hi (ρ)) (genSigP nl np N k j ar)}
    (t : Block.Tree E (MR hm hi (ρ)) H I us pv x) {v : LBTerm}
    (h : RGtP hm hi t v) : Val (ρ) v := by
  cases t with
  | sup x a ch => exact h.1

end rel

/-! ## Values of trees of `genSigP` -/

section values

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M}
  {I : Inductive ζ (genSigP nl np N k j ar)} {us : Fin nl → Nat} {pv : Fin np → M.Obj}
  {S : SmallModelK M}
variable {lev : Nat} (hL : I.level.eval us = lev + 1)
  (hs : ∀ x, S.Small lev (Metalean.StructSemantics.Block.Tree E M H I us pv x))
include hL hs

theorem indVal_eqP (iv : Fin 0 → M.Obj) :
    Block.indVal E M H I us pv S 0 iv = M.tyVal ⟨lev + 1, S.codeK (hs ⟨0, iv⟩)⟩ := by
  unfold Block.indVal
  rw [hL]
  dsimp only
  rw [dite_eq_left (hs _)]

theorem treeVal_eqP (x : IdxSet M (genSigP nl np N k j ar))
    (t : Metalean.StructSemantics.Block.Tree E M H I us pv x) :
    Block.treeVal E M H I us pv S x t =
      M.enc ⟨lev + 1, S.codeK (hs x)⟩ ((S.codeKEquiv (hs x)).symm t) := by
  unfold Block.treeVal
  rw [hL]
  dsimp only
  rw [dite_eq_left hs]

theorem treeTy_eqP (iv : Fin 0 → M.Obj) :
    (⟨I.level.eval us, Block.treeTy E M H I us pv S ⟨0, iv⟩⟩ : M.Ty) =
      ⟨lev + 1, S.codeK (hs ⟨0, iv⟩)⟩ := by
  unfold Block.treeTy
  rw [indVal_eqP hL hs]
  exact ty_decodeAt _ hL.symm

/-- A member of the type of the block is the value of a tree. -/
theorem mem_treeValP (iv : Fin 0 → M.Obj) {o : M.Obj}
    (hmem : M.Mem o (M.decode (Block.indVal E M H I us pv S 0 iv))) :
    ∃ t, o = Block.treeVal E M H I us pv S ⟨0, iv⟩ t := by
  rw [indVal_eqP hL hs, M.decode_tyVal] at hmem
  obtain ⟨y, hy⟩ := hmem
  refine ⟨(S.codeKEquiv (hs ⟨0, iv⟩)) y, ?_⟩
  rw [treeVal_eqP hL hs, Equiv.symm_apply_apply, hy]

end values

theorem substAll_ihBody (a : Nat) (ws : Fin a → LBTerm) (hws : ∀ i, closedn 0 (ws i) = true)
    {G R : LBTerm} (hG : closedn 0 G = true) (hR : closedn 0 R = true) {N : Nat} (vs : Fin N → LBTerm)
    (hvs : ∀ i, closedn 0 (vs i) = true) :
    substAll a ws (mkApps G (mkApps R (List.ofFn fun y : Fin a => .bvar (a - 1 - y)) :: List.ofFn vs)) =
      mkApps G (mkApps R (List.ofFn ws) :: List.ofFn vs) := by
  rw [substAll_mkApps, substAll_closed' hG, List.map_cons, substAll_mkApps, substAll_closed' hR,
    List.map_ofFn, List.map_ofFn]
  have h1 : (substAll a ws ∘ fun y : Fin a => LBTerm.bvar (a - 1 - y)) = ws := by
    funext y
    simp only [Function.comp_apply]
    rw [substAll_bvar a ws hws, dite_eq_left (by omega)]
    congr 1
    ext; simp; omega
  have h2 : (substAll a ws ∘ vs) = vs := funext fun l => substAll_closed' (hvs l)
  rw [h1, h2]

/-! ## The claim along trees -/

section claim

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
variable (W : TreeRelK (MR hm hi (ρ)) LBTerm)

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρ))}
  {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρ))}
  {I₀ : Inductive ζ₀ (genSigP nl np N k j ar)}
  (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (genSigP nl np N k j ar))
    (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
  (HS : HeadSound E (MR hm hi (ρ)) H ν0)
  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I₀.level.eval us = lev us + 1)
  (hs : ∀ us pv x, (SKX hm hi W).Small (lev us)
    (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρ)) H₀ I₀ us pv x))
  (hW : ∀ us pv x t v, W E₀ H₀ I₀ us pv x t v ↔ RGtP hm hi t v)
include hX hE hE₀ HS HS₀ hlev hs hW

set_option maxHeartbeats 2000000 in
/-- **The erased recursor along trees**, recursive fields of any arity. -/
theorem rec_claimGP {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {ls : Fin nl → Level 0} {l : Level 0} (hl : l.eval ν0 ≠ 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    {γ : Fin n → (MR hm hi (ρ)).Obj}
    (hγ : CtxVal E (MR hm hi (ρ)) H ν0 Γ γ)
    (minsv : Fin N → (MR hm hi (ρ)).Obj) (vs : Fin N → LBTerm)
    (hcase : Block.CaseOK E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W)
      (motiveFam (l.eval ν0) fun t => den E (MR hm hi (ρ)) H ν0 Γ (ms t) γ)
      (fun _ => minsv))
    (hvs : ∀ c, Val (ρ) (vs c) ∧
      (SR hm hi (ρ)).RelO ((MR hm hi (ρ)).decode
        (den E (MR hm hi (ρ)) H ν0 Γ
          ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms 0 c) γ))
        (minsv c) (vs c)) :
    ∀ (x : IdxSet (MR hm hi (ρ)) (genSigP nl np N k j ar))
      (t : Block.Tree E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) x) (v : LBTerm),
      RGtP hm hi t v → ∀ (m : LBTerm) (xs : Fin N → LBTerm), Ev (ρ) m v →
      (∀ i, Ev (ρ) (xs i) (vs i)) →
      CompR (ρ) ((SR hm hi (ρ)).RelO
        ((MR hm hi (ρ)).decode ((MR hm hi (ρ)).app
          (den E (MR hm hi (ρ)) H ν0 Γ (ms 0) γ)
          (Block.treeVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) x t)))
        (Block.recVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W)
          (l.eval ν0) (fun _ => minsv) x t))
        (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) := by
  intro x t
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  have ihps : ∀ p, Sound E (MR hm hi (ρ)) H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env (MR hm hi (ρ)) H ν0 hE HS (hps p) hΓ γ hγ
  have ihms : ∀ t, Sound E (MR hm hi (ρ)) H ν0 Γ (ms t) (ms t)
      ((E.get (Head.here.map pre.sigs)).block.motiveType (Head.here.map pre.sigs) ls ps l t) :=
    fun t γ hγ => soundness_env (MR hm hi (ρ)) H ν0 hE HS (hms t) hΓ γ hγ
  have hS0 : ∀ k', I₀.level.eval (fun i => (ls i).eval ν0) = k' + 1 → ∀ x,
      (SKX hm hi W).Small k' (Metalean.StructSemantics.Block.Tree E₀
        (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) x) := by
    intro k' hk' x
    obtain rfl : k' = lev (fun i => (ls i).eval ν0) := Nat.succ.inj (hk'.symm.trans (hlev _))
    exact hs _ _ x
  induction t with
  | sup x a ch ih =>
    intro v hv m xs hmv hxs
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain ⟨c, fv, hF, htgt⟩ := a
    obtain ⟨hvv, ws, rs, rfl, hws, hrs⟩ := hv
    have happ := Block.appChain_recFieldVals hE₀' hI₀ (HS₀ _) hS0 ⟨0, iv⟩ ⟨c, fv, hF, htgt⟩ ch
    set rv := Block.recFieldVals E₀ (MR hm hi (ρ)) H₀ I₀
      (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ)
      (SKX hm hi W) ⟨0, iv⟩ ⟨c, fv, hF, htgt⟩ ch with hrv
    set ihv := Block.ihVals E₀ (MR hm hi (ρ)) H₀ I₀
      (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ)
      (l.eval ν0) ⟨0, iv⟩ ⟨c, fv, hF, htgt⟩
      (fun b => Block.recVal E₀ (MR hm hi (ρ)) H₀ I₀
        (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ)
        (SKX hm hi W) (l.eval ν0) (fun _ => minsv) _ (ch b)) with hihv
    set calls : Fin (j c) → LBTerm := ihValPI iid N k j ar c rs vs with hcalls
    -- the typings of the case telescope in three stages
    have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors 0 c).ordinaryFieldTele
      (η := Head.here.map pre.sigs) hps) hΓ
    have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors 0 c).fieldTele rfl hΓ hps) hΓ
    have hΓ₂' := hΓ₂
    have hΓ₃ := (hB.caseTele (s := 0) (c := c) hΓ hps hms).appendCtxWF hΓ
    have hct := caseType_typed pre hX hE hE₀ hΓ (s := 0) (c := c) hps hms
    rw [Inductive.caseTele, ← Tele.append_assoc] at hΓ₃ hct
    obtain ⟨l3, hT3, hl3⟩ := pi_typed_ne (ν := ν0) hΓ₃ hct hl
    rw [Ctor.fieldTele, ← Tele.append_assoc] at hΓ₂ hΓ₃ hct hT3
    obtain ⟨l2, hT2, hl2⟩ := pi_typed_ne (ν := ν0) hΓ₂ hT3 hl3
    -- stage 1: the ordinary fields
    have hpi : (E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms 0 c =
        Ctx.pi (Ctx.pi (Ctx.pi ((E.get (Head.here.map pre.sigs)).block.caseType
          (Head.here.map pre.sigs) ls ps ms 0 c)
          (((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ihTele ls ps ms))
          (((E.get (Head.here.map pre.sigs)).block.ctors 0 c).recursiveFieldTeleAux
            (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k c))
            (Expr.boundVars n (k c) 0) _ le_rfl))
          (((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinaryFieldTele
            (Head.here.map pre.sigs) ls ps) := by
      unfold Inductive.caseFnType Inductive.caseTele Ctor.fieldTele
      simp only [Ctx.pi, Tele.foldr_append]
    have hW0 := compR_val (ρ := ρ) (R := (SR hm hi (ρ)).RelO
      ((MR hm hi (ρ)).decode (den E (MR hm hi (ρ))
        H ν0 Γ ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms
          0 c) γ)) (minsv c)) (hvs c).1 (hvs c).2
    rw [hpi] at hW0
    have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hF
    have hR := relTele_fields (S' := SR hm hi (ρ)) pre hX hE hE₀ hΓ hps γ fv
      ws (fun f => (hws f).1) (fun f => (hws f).2) (k c) le_rfl
    have C1 := comp_appTele (S := SR hm hi (ρ)) hE HS
      (Δ := ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) (tv := fv) (ws := ws) (by exact hR) hΓ₁ hT2 hl2 hγf hW0
    -- stage 2: the recursive fields, realised as `Π`s over their telescopes
    have hu0 : I₀.level.eval (fun i => (ls i).eval ν0) ≠ 0 := by rw [hlev]; omega
    have hRr : RelTeleC E (MR hm hi (ρ)) H (ρ)
        (SR hm hi (ρ))
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinaryFieldTele
          (Head.here.map pre.sigs) ls ps) (Fin.append γ fv) (j c)
        (((E.get (Head.here.map pre.sigs)).block.ctors 0 c).recursiveFieldTeleAux
            (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k c))
            (Expr.boundVars n (k c) 0) _ le_rfl) rv rs := by
      refine relTeleC_ofTypes hE hΓ₁ (Fin.append γ fv) _
        (fun f => recFieldTypes_typed pre hX hE hE₀ hΓ hps f) rv rs fun f => ?_
      refine compR_val (ρ := ρ) (hrs f).1 ?_
      rw [decode_recEntry pre hX hE hE₀ HS₀ hΓ hps ihps hγ hF f]
      refine (relO_piLv_iff hE₀' _ (Block.fieldTele_ok hI₀ 0 c f)
        (Block.fieldTele_sem hE₀' hI₀ (HS₀ _) 0 c f) hu0 hF _
        (Block.recFieldVals_mem hE₀' hI₀ (HS₀ _) hS0 ⟨0, iv⟩ ⟨c, fv, hF, htgt⟩ ch f) _).2 ?_
      refine piRelL_mono hF (hrs f).2 fun tv w htv hw => ?_
      have hch := hw htv
      rw [happ ⟨f, tv, htv⟩, treeVal_eqP (hlev _) (hs _ _)]
      have hT := treeTy_eqP (S := SKX hm hi W)
        (pv := fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ)
        (hlev (fun i => (ls i).eval ν0)) (hs _ _)
        (Block.srcIdx E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) 0 c fv f tv).2
      erw [hT]
      exact (SR hm hi (ρ)).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2
        ((hW _ _ _ _ _).2 (by erw [Equiv.apply_symm_apply]; exact hch)))
    have hγ₂ := ctxVal_of_relTeleC hγf hRr
    have C2 := comp_appTeleC hE HS hRr hΓ₂ hT3 hl3 hγ₂ C1
    -- stage 3: the induction hypotheses, realised by the abstractions `ihValPI iid`
    have hγ₂f : CtxVal E (MR hm hi (ρ)) H ν0
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).fieldTele (Head.here.map pre.sigs) ls ps)
        (Fin.append (Fin.append γ fv) rv) := by
      rw [Ctor.fieldTele, ← Tele.append_assoc]; exact hγ₂
    have hmemR : ∀ (f : Fin (j c)) tv (htv : CtxVal E₀ (MR hm hi (ρ)) H₀
        (fun i => (ls i).eval ν0) (Metalean.StructSemantics.Block.fieldCtx I₀ 0 c ++
          ((I₀.ctors 0 c).recursive f).tele) (Fin.append (Fin.append
            (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) fv) tv)),
        (MR hm hi (ρ)).Mem
          (Block.recVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W)
            (l.eval ν0) (fun _ => minsv) _ (ch ⟨f, tv, htv⟩))
          ⟨l.eval ν0, motiveFam (l.eval ν0)
            (fun t => den E (MR hm hi (ρ)) H ν0 Γ (ms t) γ)
            (Block.srcIdx E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) 0 c fv f tv)
            (appChain (rv f) tv)⟩ := by
      intro f tv htv
      have h := Block.recVal_mem hE₀' hI₀ (HS₀ _) hS0 hcase _ (ch ⟨f, tv, htv⟩)
      rw [← happ ⟨f, tv, htv⟩] at h
      exact h
    have hRih : RelTeleC E (MR hm hi (ρ)) H (ρ)
        (SR hm hi (ρ))
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinaryFieldTele
          (Head.here.map pre.sigs) ls ps ++
          ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).recursiveFieldTeleAux
            (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k c))
            (Expr.boundVars n (k c) 0) _ le_rfl) (Fin.append (Fin.append γ fv) rv) (j c)
        (((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ihTele ls ps ms) ihv calls := by
      have hts := ihTypes_typed pre hX hE hE₀ hΓ hps hms (s := 0) (c := c)
      simp only [Ctor.fieldTele, ← Tele.append_assoc] at hts
      refine relTeleC_ofTypes hE hΓ₂ _ _ hts ihv calls fun f => ?_
      have hd := decode_ihEntry pre hX hE hE₀ HS₀ hΓ hps ihps hms ihms hγ₂f f
      rw [Ctor.fieldTele, ← Tele.append_assoc] at hd
      rw [hd]
      have hsem := Block.fieldTele_sem hE₀' hI₀ (HS₀ (fun i => (ls i).eval ν0)) 0 c f
      have hok := Block.fieldTele_ok hI₀ 0 c f
      have hmemI : (MR hm hi (ρ)).Mem (ihv f) (piLv E₀
          (MR hm hi (ρ)) H₀ (fun i => (ls i).eval ν0)
          (Metalean.StructSemantics.Block.fieldCtx I₀ 0 c) ((I₀.ctors 0 c).recursive f).tele (l.eval ν0)
          (Fin.append (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) fv)
          fun tv => motiveFam (l.eval ν0)
            (fun t => den E (MR hm hi (ρ)) H ν0 Γ (ms t) γ)
            (Block.srcIdx E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
              (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) 0 c fv f tv)
            (appChain (rv f) tv)) :=
        mem_lamLv_piLv hE₀' _ hok hsem hF fun tv htv => by
          rw [dif_pos htv]; exact hmemR f tv htv
      refine compR_piLv_lams hE₀' _ hok hsem hl hF _ hmemI ?_ fun tv ws hR => ?_
      · refine closedn_mkAppsJ (TargetLift.closedn_mono _ _ _ closedn_recGP (Nat.zero_le _)) ?_
        intro a ha
        simp only [List.mem_cons, List.mem_ofFn] at ha
        rcases ha with rfl | ⟨l', rfl⟩
        · refine closedn_mkAppsJ (TargetLift.closedn_mono _ _ _ (hrs f).1.2 (Nat.zero_le _)) ?_
          intro y hy
          obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hy
          simp only [closedn, decide_eq_true_eq]; omega
        · exact TargetLift.closedn_mono _ _ _ (hvs l').1.2 (Nat.zero_le _)
      have htv := NaturalModel.Struct3.SK.ctxVal_of_relTeleL hF hR
      rw [substAll_ihBody _ ws (fun i => (relTeleL_closed hR i).2) closedn_recGP (hrs f).1.2 vs
        (fun i => (hvs i).1.2)]
      have CC := NaturalModel.Struct3.SK.piRelL_app' (hrs f).2 (hrs f).1 hR
      obtain ⟨vch, hvch⟩ := CC.1
      have hRG := (CC.2 vch hvch).2 htv
      have IH := ih ⟨f, tv, htv⟩ vch hRG (mkApps (rs f) (List.ofFn ws)) vs hvch
        (fun i => (hvs i).1.1.1)
      have hap : appChain (ihv f) tv = Block.recVal E₀ (MR hm hi (ρ)) H₀ I₀
          (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W)
          (l.eval ν0) (fun _ => minsv) _ (ch ⟨f, tv, htv⟩) := by
        show appChain (lamLv _ _ _ _ _ _ _ _ _) tv = _
        rw [appChain_lamLv_sem hE₀' _ hok hsem (fun tv htv => by rw [dif_pos htv]; exact hmemR f tv htv)
          tv htv, dif_pos htv]
      obtain ⟨cc, hcc⟩ := motive_app_tyVal pre hX hE hE₀ HS₀ hΓ hps ihps (hms 0) (ihms 0) hγ
        (Block.srcIdx_idxOK hE₀' hI₀ (HS₀ _) fv f tv htv)
        (o := Block.treeVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) _
          (ch ⟨f, tv, htv⟩))
        (by
          have := Block.treeVal_mem (S := SKX hm hi W) hS0 _ (ch ⟨f, tv, htv⟩)
          erw [treeTy_eqP (hlev _) (hs _ _)] at this
          erw [indVal_eqP (hlev _) (hs _ _), (MR hm hi (ρ)).decode_tyVal]
          exact this)
      have e1 : motiveFam (l.eval ν0)
          (fun t => den E (MR hm hi (ρ)) H ν0 Γ (ms t) γ)
          (Block.srcIdx E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) 0 c fv f tv)
          (Block.treeVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) _
            (ch ⟨f, tv, htv⟩)) = cc := by
        refine (congrArg ((MR hm hi (ρ)).decodeAt (l.eval ν0)) hcc).trans ?_
        exact (MR hm hi (ρ)).decodeAt_tyVal' _ _
      have e2 : (MR hm hi (ρ)).decode ((MR hm hi (ρ)).app
          (den E (MR hm hi (ρ)) H ν0 Γ (ms 0) γ)
          (Block.treeVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) _
            (ch ⟨f, tv, htv⟩))) = ⟨l.eval ν0, cc⟩ := by
        erw [hcc, (MR hm hi (ρ)).decode_tyVal]
      rw [hap, happ ⟨f, tv, htv⟩, e1]
      rw [e2] at IH
      exact IH
    have hγ₃ := ctxVal_of_relTeleC hγ₂ hRih
    have C3 := comp_appTeleC hE HS hRih hΓ₃ hct hl hγ₃ C2
    -- the value of the case body and the run
    have hd := den_caseType pre hX hE hE₀ hΓ hps hms (S := SKX hm hi W) (ν := ν0) (s := 0) (c := c)
      γ fv rv ihv
    rw [Inductive.caseTele, ← Tele.append_assoc, Ctor.fieldTele, ← Tele.append_assoc] at hd
    rw [appWs_eq_mkApps, appWs_eq_mkApps, appWs_eq_mkApps, ← mkApps_appendR, ← mkApps_appendR,
      ← List.append_assoc] at C3
    have htv := Block.ctorVal_recFieldVals hS0 ⟨0, iv⟩ ⟨c, fv, hF, htgt⟩ ch happ
    refine compR_fwd (fun r hr => ev_recGP c (fun f => (hws f).1.2) (fun f => (hrs f).1.2) hmv
      hvv.1.1 xs vs hxs (fun i => (hvs i).1.2) (fun i => (hvs i).1.1.1) hr) ?_
    refine compR_mono _ (fun w hw => ?_) C3
    convert hw using 3
    · rw [hd, ← htv]
      rfl
    · rw [← appChain_append (minsv c) fv rv, ← appChain_append (minsv c) (Fin.append fv rv) ihv]
      rfl
set_option maxHeartbeats 1000000 in
/-- **The recursor of every block with one sort, no indices and recursive fields of any arity
is realised by the erased recursor `recGPI iid`** (a λ□ fixpoint), field and telescope types arbitrary. -/
theorem real_recrGP {Ep : ErParams ζ}
    (hEp : ∀ xs m, Ep.recr (Head.here.map pre.sigs) 0 xs m = mkApps (.app (recGPI iid N k j ar) m) xs)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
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
    (ihmins : ∀ s c, Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ (mins' s c)
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c))
    (ihmaj : Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ maj'
      (.ind (Head.here.map pre.sigs) s ls ps is)) :
    Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ
      (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj')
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
  rw [erS, boxIf_of_not hpf, hL, show ((0 : Fin 1) : Nat) = 0 from rfl, hEp, NaturalModel.Asm.substl_mkApps,
    substl_app, substl_closed _ _ closedn_recGP, List.map_ofFn]
  -- the minor premises
  have CM := fun c => ihmins 0 c γ σ hσ
  choose vs hvs using fun c => (CM c).1
  have hvv := fun c => (CM c).2 (vs c) (hvs c)
  -- the major premise is the value of a tree
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change (MR hm hi (ρ)).Mem _ ((MR hm hi (ρ)).decode
    (Block.indVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) 0
      (fun i => den E (MR hm hi (ρ)) H ν0 Γ (is i) γ))) at hmem
  obtain ⟨t, ho⟩ := mem_treeValP (hlev _) (hs _ _) _ hmem
  -- the realizer of the major premise
  have CA := ihmaj γ σ hσ
  obtain ⟨w, hw⟩ := CA.1
  obtain ⟨hwv, hrw⟩ := CA.2 w hw
  rw [(snd hE HS hΓ hmaj' hγ).1, den_ind, hX.ind Head.here] at hrw
  change (SR hm hi (ρ)).RelO ((MR hm hi (ρ)).decode
    (Block.indVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) 0
      (fun i => den E (MR hm hi (ρ)) H ν0 Γ (is i) γ))) _ w at hrw
  rw [ho, indVal_eqP (hlev _) (hs _ _), (MR hm hi (ρ)).decode_tyVal,
    treeVal_eqP (hlev _) (hs _ _)] at hrw
  have hrw' := (hW _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ _ _).1
    ((SR hm hi (ρ)).relO_enc.1 hrw))
  rw [Equiv.apply_symm_apply] at hrw'
  -- the claim along trees
  have hmv : (fun s c => den E (MR hm hi (ρ)) H ν0 Γ (mins s c) γ) =
      fun _ c => den E (MR hm hi (ρ)) H ν0 Γ (mins' 0 c) γ := by
    funext s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    exact (snd hE HS hΓ (hmins' 0 c) hγ).1.symm
  have hcase := NaturalModel.Struct3.SK.caseRule (SKX hm hi W) pre hX hE hE₀ HS₀ ν0 hΓ hps hms
    (fun s c => (hmins' s c).right)
    (fun p γ hγ => soundness_env (MR hm hi (ρ)) H ν0 hE HS (hps p) hΓ γ hγ)
    (fun t γ hγ => soundness_env (MR hm hi (ρ)) H ν0 hE HS (hms t) hΓ γ hγ)
    (fun s c γ hγ => soundness_env (MR hm hi (ρ)) H ν0 hE HS
      (hmins' s c).right hΓ γ hγ) γ hγ
  rw [hmv] at hcase
  have C := rec_claimGP hm hi W pre hX hE hE₀ HS HS₀ lev hlev hs hW hΓ hl hps hms hγ
    (fun c => den E (MR hm hi (ρ)) H ν0 Γ (mins' 0 c) γ) vs hcase
    (fun c => (hvv c)) _ t w hrw' _ _ hw hvs
  -- the values
  have hv : den E (MR hm hi (ρ)) H ν0 Γ
      (.recr (Head.here.map pre.sigs) 0 ls l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W)
        (l.eval ν0) (fun _ c => den E (MR hm hi (ρ)) H ν0 Γ (mins' 0 c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, hX.recr Head.here]
    rw [hmv, ho]
    exact Block.recrVal_treeVal (hlev _) (hs _ _) (l.eval ν0)
      (fun t => den E (MR hm hi (ρ)) H ν0 Γ (ms t) γ) _ 0 _ t
  have hres' : den E (MR hm hi (ρ)) H ν0 Γ
      (Inductive.motiveResult (ms 0) is maj) γ =
      (MR hm hi (ρ)).app
        (den E (MR hm hi (ρ)) H ν0 Γ (ms 0) γ)
        (Block.treeVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) _ t) := by
    rw [← ho]
    simp only [Inductive.motiveResult, den_app, den_apps]
    rfl
  show CompR _ _ _
  rw [hv, hres']
  exact C

end claim

end NaturalModel.Struct3.SK.GP
