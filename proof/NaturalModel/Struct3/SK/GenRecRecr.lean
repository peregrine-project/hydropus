import NaturalModel.Struct3.SK.GenRecTele
import NaturalModel.Struct3.SK.GenRecR

/-!
# The recursor of every block with one sort, no indices and recursive fields of arity `0`

`genSigR nl np N k j`: constructor `c` with `k c` ordinary fields (any types, possibly dependent)
and `j c` recursive fields of arity `0`. The relation of a tree is `RGtR` (`GenRecRel.lean`); the
erased recursor is the λ□ fixpoint `recGR` (`GenRecR.lean`).

* `rec_claimGR`: by induction along trees, the erased recursor applied to a realizer of a tree and
  to realizers of the minor premises computes a realizer of the value of the recursor at the tree,
  at the motive applied to the tree. The case telescope `ordinary ++ recursive ++ ih` is passed
  in three stages (`comp_appTele`, `comp_appTeleC` twice): the ordinary fields by
  `relTele_fields`, the recursive fields by the relation of the children (`RGtR` through the code
  of the block), the induction hypotheses by the claim at the children.
* `real_recrGenR`: the recursor node is realised.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u w

/-! ## Values of trees of `genSigR` -/

section values

variable {nl np N : Nat} {k j : Fin N → Nat}
variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M}
  {I : Inductive ζ (genSigR nl np N k j)} {us : Fin nl → Nat} {pv : Fin np → M.Obj}
  {S : SmallModelK M}

/-- The position of a recursive field of arity `0`. -/
def posR {x : IdxSet M (genSigR nl np N k j)} (a : Metalean.StructSemantics.Block.Shape E M H I us pv x)
    (f : Fin (j a.1)) : Metalean.StructSemantics.Block.Pos E M H I us pv x a :=
  ⟨f, Fin.elim0, (ctxVal_append_zero (Γ := I.params ++ (I.ctors x.1 a.1).ordinaryTele)
    ((I.ctors x.1 a.1).recursive f).tele (Fin.append pv a.2.1) Fin.elim0).2 a.2.2.1⟩

theorem pos_eq_posR {x : IdxSet M (genSigR nl np N k j)}
    (a : Metalean.StructSemantics.Block.Shape E M H I us pv x)
    (b : Metalean.StructSemantics.Block.Pos E M H I us pv x a) : b = posR a b.1 := by
  obtain ⟨f, tv, h⟩ := b
  obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
  rfl

variable {lev : Nat} (hL : I.level.eval us = lev + 1)
  (hs : ∀ x, S.Small lev (Metalean.StructSemantics.Block.Tree E M H I us pv x))
include hL hs

theorem indVal_eqR (iv : Fin 0 → M.Obj) :
    Block.indVal E M H I us pv S 0 iv = M.tyVal ⟨lev + 1, S.codeK (hs ⟨0, iv⟩)⟩ := by
  unfold Block.indVal
  rw [hL]
  dsimp only
  rw [dite_eq_left (hs _)]

theorem treeVal_eqR (x : IdxSet M (genSigR nl np N k j))
    (t : Metalean.StructSemantics.Block.Tree E M H I us pv x) :
    Block.treeVal E M H I us pv S x t =
      M.enc ⟨lev + 1, S.codeK (hs x)⟩ ((S.codeKEquiv (hs x)).symm t) := by
  unfold Block.treeVal
  rw [hL]
  dsimp only
  rw [dite_eq_left hs]

/-- A member of the type of the block is the value of a tree. -/
theorem mem_treeValR (iv : Fin 0 → M.Obj) {o : M.Obj}
    (hmem : M.Mem o (M.decode (Block.indVal E M H I us pv S 0 iv))) :
    ∃ t, o = Block.treeVal E M H I us pv S ⟨0, iv⟩ t := by
  rw [indVal_eqR hL hs, M.decode_tyVal] at hmem
  obtain ⟨y, hy⟩ := hmem
  refine ⟨(S.codeKEquiv (hs ⟨0, iv⟩)) y, ?_⟩
  rw [treeVal_eqR hL hs, Equiv.symm_apply_apply, hy]

/-- **The value of a tree with children** of arity `0`: the constructor value at the fields and
the values of the children. -/
theorem treeVal_supR (x : IdxSet M (genSigR nl np N k j))
    (a : Metalean.StructSemantics.Block.Shape E M H I us pv x)
    (ch : (b : Metalean.StructSemantics.Block.Pos E M H I us pv x a) →
      Metalean.StructSemantics.Block.Tree E M H I us pv
        (Metalean.StructSemantics.Block.src E M H I us pv x a b)) :
    Block.treeVal E M H I us pv S x (.sup x a ch) = Block.ctorVal E M H I us pv S x.1 a.1 a.2.1
      (fun f => Block.treeVal E M H I us pv S _ (ch (posR a f))) := by
  have hS0 : ∀ k', I.level.eval us = k' + 1 → ∀ x,
      S.Small k' (Metalean.StructSemantics.Block.Tree E M H I us pv x) := by
    intro k' hk' x
    obtain rfl : k' = lev := by rw [hL] at hk'; omega
    exact hs x
  have hrf : Block.recFieldVals E M H I us pv S x a ch =
      fun f => Block.treeVal E M H I us pv S _ (ch (posR a f)) :=
    funext fun f => recFieldVals_zeroArity x a ch f (posR a f).2.2
  rw [← Block.ctorVal_recFieldVals hS0 x a ch, hrf]
  intro b
  obtain ⟨f, tv, h⟩ := b
  obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
  exact recFieldVals_zeroArity x a ch f h

end values

theorem mkApps_appendR : ∀ (t : LBTerm) (l l' : List LBTerm),
    mkApps t (l ++ l') = mkApps (mkApps t l) l'
  | _, [], _ => rfl
  | t, a :: l, l' => mkApps_appendR (.app t a) l l'

/-! ## The claim along trees -/

section claim

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {nl np N : Nat} {k j : Fin N → Nat}
variable (W : TreeRelK (MR hm hi (ρG N (fun c => k c + j c))) LBTerm)

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρG N (fun c => k c + j c)))}
  {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρG N (fun c => k c + j c)))}
  {I₀ : Inductive ζ₀ (genSigR nl np N k j)}
  (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (genSigR nl np N k j))
    (blockSem (SKG hm hi W) (recrVal (SKG hm hi W)) E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
  (HS : HeadSound E (MR hm hi (ρG N (fun c => k c + j c))) H ν0)
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I₀.level.eval us = lev us + 1)
  (hs : ∀ us pv x, (SKG hm hi W).Small (lev us)
    (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ us pv x))
  (hW : ∀ us pv x t v, W E₀ H₀ I₀ us pv x t v ↔ RGtR hm hi t v)

theorem rgtR_val {us : Fin nl → ℕ} {pv : Fin np → (MR hm hi (ρG N (fun c => k c + j c))).Obj}
    {x : IdxSet (MR hm hi (ρG N (fun c => k c + j c))) (genSigR nl np N k j)}
    (t : Block.Tree E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ us pv x) {v : LBTerm}
    (h : RGtR hm hi t v) : Val (ρG N (fun c => k c + j c)) v := by
  cases t with
  | sup x a ch => exact h.1

include hX hE hE₀ HS hlev hs hW

/-- The value of the type of a recursive field of arity `0`, read in the ordinary fields. -/
theorem den_recFieldType {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin N}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (γ : Fin n → (MR hm hi (ρG N (fun c => k c + j c))).Obj) (fv : Fin (k c) → _)
    (f : Fin (j c)) (iv : Fin 0 → (MR hm hi (ρG N (fun c => k c + j c))).Obj) :
    den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0
      (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps)
      ((((E.get (Head.here.map pre.sigs)).block.ctors 0 c).recursive f).instantiatedType
        (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k c))
        (Fin.append (fun p => (ps p).wkN (k c)) (Expr.boundVars n (k c) 0)))
      (Fin.append γ fv) =
    Block.indVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W) 0 iv := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors 0 c).ordinaryFieldTele
    (η := Head.here.map pre.sigs) hps) hΓ
  unfold RecField.instantiatedType
  rw [ctx_zero (RecField.instantiatedTelescope _ _ _)]
  show den _ _ _ _ _ (Expr.ind (Head.here.map pre.sigs) 0 ls (fun p => (ps p).wkN (k c)) _) _ = _
  rw [den_ind, hX.ind Head.here]
  change Block.indVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0) _
    (SKG hm hi W) 0 _ = _
  congr 1
  · funext p
    exact den_wkN hE (hps p) γ _ hΓ₁ fv
  · funext i
    exact i.elim0

/-- The value of an induction hypothesis of a recursive field of arity `0`. -/
theorem den_ihTypeR {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin N}
    {ls : Fin nl → Level 0} {l : Level 0} {ps : Fin np → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    (γ : Fin n → (MR hm hi (ρG N (fun c => k c + j c))).Obj) (fv : Fin (k c) → _)
    (rv : Fin (j c) → (MR hm hi (ρG N (fun c => k c + j c))).Obj) (f : Fin (j c)) :
    den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0
      (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).fieldTele (Head.here.map pre.sigs) ls ps)
      (((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ihType ls ps ms f)
      (Fin.append (Fin.append γ fv) rv) =
    (MR hm hi (ρG N (fun c => k c + j c))).app
      (den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ms 0) γ) (rv f) := by
  unfold Ctor.ihType Ctor.ihTypeWith RecField.ihType
  rw [ctx_zero (RecField.instantiatedTelescope _ _ _)]
  have hmot := congrFun (den_fieldMotive pre hE hΓ hps hms (H := H) (ν := ν0) (s := 0) (c := c) γ fv rv) 0
  rw [show ∀ {m : Nat} (e : Expr ζ 0 m), Ctx.pi e Ctx.nil = e from fun _ => rfl]
  simp only [Inductive.motiveResult, den_app, den_apps]
  have hr : den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0
      (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).fieldTele (Head.here.map pre.sigs) ls ps)
      ((genSigR nl np N k j).ctors 0 c |>.fieldRecursive f) (Fin.append (Fin.append γ fv) rv) = rv f := by
    unfold CtorSig.fieldRecursive
    rw [den_var, Fin.append_right]
  exact congrArg₂ (MR hm hi (ρG N (fun c => k c + j c))).app hmot hr

set_option maxHeartbeats 1000000 in
/-- **The erased recursor along trees.** -/
theorem rec_claimGR {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {ls : Fin nl → Level 0} {l : Level 0} (hl : l.eval ν0 ≠ 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    {γ : Fin n → (MR hm hi (ρG N (fun c => k c + j c))).Obj}
    (hγ : CtxVal E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ γ)
    (minsv : Fin N → (MR hm hi (ρG N (fun c => k c + j c))).Obj) (vs : Fin N → LBTerm)
    (hvs : ∀ c, Val (ρG N (fun c => k c + j c)) (vs c) ∧
      (SR hm hi (ρG N (fun c => k c + j c))).RelO ((MR hm hi (ρG N (fun c => k c + j c))).decode
        (den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ
          ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms 0 c) γ))
        (minsv c) (vs c)) :
    ∀ (x : IdxSet (MR hm hi (ρG N (fun c => k c + j c))) (genSigR nl np N k j))
      (t : Block.Tree E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) x) (v : LBTerm),
      RGtR hm hi t v → ∀ (m : LBTerm) (xs : Fin N → LBTerm), Ev (ρG N (fun c => k c + j c)) m v →
      (∀ i, Ev (ρG N (fun c => k c + j c)) (xs i) (vs i)) →
      CompR (ρG N (fun c => k c + j c)) ((SR hm hi (ρG N (fun c => k c + j c))).RelO
        ((MR hm hi (ρG N (fun c => k c + j c))).decode ((MR hm hi (ρG N (fun c => k c + j c))).app
          (den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ms 0) γ)
          (Block.treeVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W) x t)))
        (Block.recVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W)
          (l.eval ν0) (fun _ => minsv) x t))
        (mkApps (.app (recGR N k j) m) (List.ofFn xs)) := by
  intro x t
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have ihps : ∀ p, Sound E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env (MR hm hi (ρG N (fun c => k c + j c))) H ν0 hE HS (hps p) hΓ γ hγ
  induction t with
  | sup x a ch ih =>
    intro v hv m xs hmv hxs
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain ⟨c, fv, hF, htgt⟩ := a
    obtain ⟨hvv, ws, rs, rfl, hws, hrs⟩ := hv
    -- positions, values of the children, recursor at the children
    set rv : Fin (j c) → (MR hm hi (ρG N (fun c => k c + j c))).Obj := fun f =>
      Block.treeVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W) _
        (ch (posR ⟨c, fv, hF, htgt⟩ f)) with hrv
    set ihv : Fin (j c) → (MR hm hi (ρG N (fun c => k c + j c))).Obj := fun f =>
      Block.recVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W)
        (l.eval ν0) (fun _ => minsv) _ (ch (posR ⟨c, fv, hF, htgt⟩ f)) with hihv
    set calls : Fin (j c) → LBTerm := fun f => mkApps (.app (recGR N k j) (rs f)) (List.ofFn vs)
      with hcalls
    -- the typings of the case telescope in three stages
    have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors 0 c).ordinaryFieldTele
      (η := Head.here.map pre.sigs) hps) hΓ
    have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors 0 c).fieldTele rfl hΓ hps) hΓ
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
    have hW0 := compR_val (ρ := ρG N (fun c => k c + j c)) (R := (SR hm hi (ρG N (fun c => k c + j c))).RelO
      ((MR hm hi (ρG N (fun c => k c + j c))).decode (den E (MR hm hi (ρG N (fun c => k c + j c)))
        H ν0 Γ ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms
          0 c) γ)) (minsv c)) (hvs c).1 (hvs c).2
    rw [hpi] at hW0
    have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hF
    have hR := relTele_fields (S' := SR hm hi (ρG N (fun c => k c + j c))) pre hX hE hE₀ hΓ hps γ fv
      ws (fun f => (hws f).1) (fun f => (hws f).2) (k c) le_rfl
    have C1 := comp_appTele (S := SR hm hi (ρG N (fun c => k c + j c))) hE HS
      (Δ := ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) (tv := fv) (ws := ws) (by exact hR) hΓ₁ hT2 hl2 hγf hW0
    -- stage 2: the recursive fields
    have hRr : RelTeleC E (MR hm hi (ρG N (fun c => k c + j c))) H (ρG N (fun c => k c + j c))
        (SR hm hi (ρG N (fun c => k c + j c)))
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinaryFieldTele
          (Head.here.map pre.sigs) ls ps) (Fin.append γ fv) (j c)
        (((E.get (Head.here.map pre.sigs)).block.ctors 0 c).recursiveFieldTeleAux
            (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k c))
            (Expr.boundVars n (k c) 0) _ le_rfl) rv rs := by
      refine relTeleC_ofTypes hE hΓ₁ (Fin.append γ fv) _
        (fun f => recFieldTypes_typed pre hX hE hE₀ hΓ hps f) rv rs fun f => ?_
      refine compR_val (ρ := ρG N (fun c => k c + j c)) (rgtR_val hm hi _ (hrs (posR ⟨c, fv, hF, htgt⟩ f))) ?_
      rw [den_recFieldType hm hi W pre hX hE hE₀ HS lev hlev hs hW hΓ hps γ fv f
        (Block.src E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) ⟨0, iv⟩
          ⟨c, fv, hF, htgt⟩ (posR ⟨c, fv, hF, htgt⟩ f)).2,
        indVal_eqR (hlev _) (hs _ _), (MR hm hi (ρG N (fun c => k c + j c))).decode_tyVal]
      simp only [hrv]
      rw [treeVal_eqR (hlev _) (hs _ _)]
      exact (SR hm hi (ρG N (fun c => k c + j c))).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2
        ((hW _ _ _ _ _).2 (by erw [Equiv.apply_symm_apply]; exact hrs _)))
    have hγ₂ := ctxVal_of_relTeleC hγf hRr
    have C2 := comp_appTeleC hE HS hRr hΓ₂ hT3 hl3 hγ₂ C1
    -- stage 3: the induction hypotheses
    have hRih : RelTeleC E (MR hm hi (ρG N (fun c => k c + j c))) H (ρG N (fun c => k c + j c))
        (SR hm hi (ρG N (fun c => k c + j c)))
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinaryFieldTele
          (Head.here.map pre.sigs) ls ps ++
          ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).recursiveFieldTeleAux
            (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (k c))
            (Expr.boundVars n (k c) 0) _ le_rfl) (Fin.append (Fin.append γ fv) rv) (j c)
        (((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ihTele ls ps ms) ihv calls := by
      have hts := ihTypes_typed pre hX hE hE₀ hΓ hps hms (s := 0) (c := c)
      simp only [Ctor.fieldTele, ← Tele.append_assoc] at hts
      refine relTeleC_ofTypes hE hΓ₂ _ _ hts ihv calls fun f => ?_
      have hd := den_ihTypeR hm hi W pre hX hE hE₀ HS lev hlev hs hW hΓ hps hms γ fv rv f
      rw [Ctor.fieldTele, ← Tele.append_assoc] at hd
      rw [hd]
      exact ih (posR ⟨c, fv, hF, htgt⟩ f) (rs f) (hrs _) (rs f) vs
        (rgtR_val hm hi _ (hrs (posR ⟨c, fv, hF, htgt⟩ f))).1.1 (fun i => (hvs i).1.1.1)
    have hγ₃ := ctxVal_of_relTeleC hγ₂ hRih
    have C3 := comp_appTeleC hE HS hRih hΓ₃ hct hl hγ₃ C2
    -- the value of the case body and the run
    have hd := den_caseType pre hX hE hE₀ hΓ hps hms (S := SKG hm hi W) (ν := ν0) (s := 0) (c := c)
      γ fv rv ihv
    rw [Inductive.caseTele, ← Tele.append_assoc, Ctor.fieldTele, ← Tele.append_assoc] at hd
    rw [appWs_eq_mkApps, appWs_eq_mkApps, appWs_eq_mkApps, ← mkApps_appendR, ← mkApps_appendR,
      ← List.append_assoc] at C3
    have htv := treeVal_supR (S := SKG hm hi W) (hlev _) (hs _ _) ⟨0, iv⟩ ⟨c, fv, hF, htgt⟩ ch
    have hrec := recVal_supR (S := SKG hm hi W) (l.eval ν0) (fun _ => minsv) ⟨0, iv⟩
      ⟨c, fv, hF, htgt⟩ ch (fun f => (posR ⟨c, fv, hF, htgt⟩ f).2.2)
    refine compR_fwd (fun r hr => ev_recGR c (fun f => (hws f).1.2)
      (fun f => (rgtR_val hm hi _ (hrs (posR ⟨c, fv, hF, htgt⟩ f))).2) hmv hvv.1.1 xs vs
      hxs (fun i => (hvs i).1.2) (fun i => (hvs i).1.1.1) hr) ?_
    refine compR_mono _ (fun w hw => ?_) C3
    convert hw using 3
    · rw [hd, htv]
      rfl
    · rw [hrec, appChain_append, appChain_append]
      rfl

omit hlev hs hW in
include hlev hs hW in
set_option maxHeartbeats 1000000 in
/-- **The recursor of every block with one sort, no indices and recursive fields of arity `0` is
realised by the erased recursor `recGR`** (a λ□ fixpoint), ordinary field types arbitrary. -/
theorem real_recrGenR {Ep : ErParams ζ}
    (hEp : ∀ xs m, Ep.recr (Head.here.map pre.sigs) 0 xs m = mkApps (.app (recGR N k j) m) xs)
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
    (ihmins : ∀ s c, Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ (mins' s c)
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c))
    (ihmaj : Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ maj'
      (.ind (Head.here.map pre.sigs) s ls ps is)) :
    Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ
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
    substl_app, substl_closed _ _ closedn_recGR, List.map_ofFn]
  -- the minor premises
  have CM := fun c => ihmins 0 c γ σ hσ
  choose vs hvs using fun c => (CM c).1
  have hvv := fun c => (CM c).2 (vs c) (hvs c)
  -- the major premise is the value of a tree
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change (MR hm hi (ρG N (fun c => k c + j c))).Mem _ ((MR hm hi (ρG N (fun c => k c + j c))).decode
    (Block.indVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W) 0
      (fun i => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (is i) γ))) at hmem
  obtain ⟨t, ho⟩ := mem_treeValR (hlev _) (hs _ _) _ hmem
  -- the realizer of the major premise
  have CA := ihmaj γ σ hσ
  obtain ⟨w, hw⟩ := CA.1
  obtain ⟨hwv, hrw⟩ := CA.2 w hw
  rw [(snd hE HS hΓ hmaj' hγ).1, den_ind, hX.ind Head.here] at hrw
  change (SR hm hi (ρG N (fun c => k c + j c))).RelO ((MR hm hi (ρG N (fun c => k c + j c))).decode
    (Block.indVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W) 0
      (fun i => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (is i) γ))) _ w at hrw
  rw [ho, indVal_eqR (hlev _) (hs _ _), (MR hm hi (ρG N (fun c => k c + j c))).decode_tyVal,
    treeVal_eqR (hlev _) (hs _ _)] at hrw
  have hrw' := (hW _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ _ _).1
    ((SR hm hi (ρG N (fun c => k c + j c))).relO_enc.1 hrw))
  rw [Equiv.apply_symm_apply] at hrw'
  -- the claim along trees
  have C := rec_claimGR hm hi W pre hX hE hE₀ HS lev hlev hs hW hΓ hl hps hms hγ
    (fun c => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (mins' 0 c) γ) vs
    (fun c => (hvv c)) _ t w hrw' _ _ hw hvs
  -- the values
  have hv : den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ
      (.recr (Head.here.map pre.sigs) 0 ls l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W)
        (l.eval ν0) (fun _ c => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (mins' 0 c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, hX.recr Head.here]
    have hmv : (fun s c => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (mins s c) γ) =
        fun _ c => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (mins' 0 c) γ := by
      funext s c
      obtain rfl : s = 0 := Subsingleton.elim _ _
      exact (snd hE HS hΓ (hmins' 0 c) hγ).1.symm
    rw [hmv, ho]
    exact Block.recrVal_treeVal (hlev _) (hs _ _) (l.eval ν0)
      (fun t => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ms t) γ) _ 0 _ t
  have hres' : den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ
      (Inductive.motiveResult (ms 0) is maj) γ =
      (MR hm hi (ρG N (fun c => k c + j c))).app
        (den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ms 0) γ)
        (Block.treeVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W) _ t) := by
    rw [← ho]
    simp only [Inductive.motiveResult, den_app, den_apps]
    rfl
  show CompR _ _ _
  rw [hv, hres']
  exact C

end claim

end NaturalModel.Struct3.SK.GP
