import NaturalModel.Er.Gen.Cert
import NaturalModel.Er.Heads.Quot
import NaturalModel.Struct3.SK.GenRecXOC

/-!
# The laws of the blocks, for the interpretation by named constructors with parameters

* `RGtG`: the relation of a tree by the emitted constructors: `CtorName` gives the inductive, the tag,
  the number of parameters and the order of the fields; any terms may stand at the parameters.
* `IndG`: the interpretation of all blocks with this relation.
* `relO_ctorG`, `caseInvG`: the fields `ctor` and `caseInv` of `BlockLaws` for every block, of any
  signature and at any level; `blockLaws_of_models`: all of `BlockLaws` in a model of the environment.

The lemmas on values of trees (`ctorVal_specG`, `treeVal_eqG`, `treeTy_eqG`, `mem_treeValG`,
`decode_recArgG`) are those of `Struct3/SK/GenRecX*.lean` at an arbitrary signature.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK
open NaturalModel.Struct3.SK.GP (SKX)
open NaturalModel.Struct3.VDecideB (ty_eq_of_enc)

universe u w

/-! ## Values of trees -/

section values

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ι : IndSig}
  {I : Inductive ζ ι} {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.Obj}
  {S : SmallModelK M} {lev : Nat} (hL : I.level.eval us = lev + 1)
  (hs : ∀ x, S.Small lev (Block.Tree E M H I us pv x))
include hL hs

theorem indVal_eqG (s : Fin ι.nsorts) (iv : Fin (ι.nindices s) → M.Obj) :
    Block.indVal E M H I us pv S s iv = M.tyVal ⟨lev + 1, S.codeK (hs ⟨s, iv⟩)⟩ := by
  unfold SK.Block.indVal
  rw [hL]
  dsimp only
  rw [dite_eq_left (hs _)]

theorem treeVal_eqG (x : IdxSet M ι) (t : Block.Tree E M H I us pv x) :
    Block.treeVal E M H I us pv S x t =
      M.enc ⟨lev + 1, S.codeK (hs x)⟩ ((S.codeKEquiv (hs x)).symm t) := by
  unfold SK.Block.treeVal
  rw [hL]
  dsimp only
  rw [dite_eq_left hs]

theorem treeTy_eqG (x : IdxSet M ι) :
    (⟨I.level.eval us, Block.treeTy E M H I us pv S x⟩ : M.Ty) = ⟨lev + 1, S.codeK (hs x)⟩ := by
  obtain ⟨s, iv⟩ := x
  unfold SK.Block.treeTy
  rw [indVal_eqG hL hs]
  exact ty_decodeAt _ hL.symm

/-- **A defined constructor value is the value of a tree** with the same fields, whose children have
the values of the recursive arguments. -/
theorem ctorVal_specG (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fv : Fin (ι.ctors s c).nfields → M.Obj) (rv : Fin (ι.ctors s c).nrecFields → M.Obj)
    (hne : Block.ctorVal E M H I us pv S s c fv rv ≠ none) :
    ∃ (hF : Block.FieldsOK E M H I us pv s c fv)
      (ch : (b : Block.Pos E M H I us pv ⟨s, Block.tgt E M H I us pv s c fv⟩ ⟨c, fv, hF, rfl⟩) →
          Block.Tree E M H I us pv (Block.src E M H I us pv _ _ b)),
      Block.ctorVal E M H I us pv S s c fv rv =
        Block.treeVal E M H I us pv S ⟨s, Block.tgt E M H I us pv s c fv⟩
          (.sup _ ⟨c, fv, hF, rfl⟩ ch) ∧
      ∀ b, Block.treeVal E M H I us pv S _ (ch b) = appChain (rv b.1) b.2.1 := by
  unfold SK.Block.ctorVal at hne ⊢
  rw [hL] at hne ⊢
  dsimp only at hne ⊢
  split_ifs at hne ⊢ with h1
  · refine ⟨h1.1, fun b => (S.codeKEquiv _) (M.toElt (h1.2 b.1 b.2.1 b.2.2)), ?_, fun b => ?_⟩
    · rw [treeVal_eqG hL hs]
    · rw [treeVal_eqG hL hs]
      dsimp only
      erw [Equiv.symm_apply_apply, M.enc_toElt]
  · exact absurd rfl hne

end values

/-! ## The relation of a tree -/

/-- A λ□ name for every constructor of every block. -/
abbrev NameFam := ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Inductive ζ ι → Nat → Nat → CtorName

/-- The names that the family gives to the block of a head, at the environment before the block. -/
def NameFam.at (nf : NameFam) : ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Head ζ (.inductive ι) →
    Nat → Nat → CtorName
  | _, .snoc E (.inductive I), _, .here => nf E I
  | _, .snoc E _, _, .there η => NameFam.at nf E η

theorem NameFam.at_prefix (nf : NameFam) {ζ' ζ : Sigs} {E' : Env ζ'} {E : Env ζ}
    (pre : Env.Prefix E' E) {ι : IndSig} (η : Head ζ' (.inductive ι)) :
    NameFam.at nf E (η.map pre.sigs) = NameFam.at nf E' η := by
  induction pre with
  | refl => rfl
  | @step _ _ _ _ entry p ih => cases entry <;> exact ih

theorem NameFam.at_map (nf : NameFam) {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ζ : Sigs} {E : Env ζ} (pre : (E₀.snoc (.inductive I)).as ⟶ E.as) :
    NameFam.at nf E (Head.here.map pre.sigs) = nf E₀ I :=
  NameFam.at_prefix nf pre _

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}

/-- **The relation of a tree by the emitted constructors.** The parameters are arbitrary terms. -/
def RGtG (nm : Nat → Nat → CtorName) {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
    {ι : IndSig} {I : Inductive ζ ι} {us : Fin ι.nlevels → ℕ}
    {pv : Fin ι.nparams → (MR hm hi ρ).Obj} {x : IdxSet (MR hm hi ρ) ι}
    (t : Block.Tree E (MR hm hi ρ) H I us pv x) : LBTerm → Prop :=
  IW.rec (motive := fun _ _ => LBTerm → Prop)
    (fun x a _ ih v =>
      ∃ (tps : List LBTerm) (ws : Fin (ι.ctors x.1 a.1).nfields → LBTerm)
        (rs : Fin (ι.ctors x.1 a.1).nrecFields → LBTerm),
        tps.length = (nm x.1.val a.1.val).npars ∧
        v = ctorTerm (nm x.1.val a.1.val) tps (List.ofFn ws ++ List.ofFn rs) ∧
        (∀ f, Val ρ (ws f) ∧
          (SR hm hi ρ).RelO
            ((MR hm hi ρ).decode
              (den E (MR hm hi ρ) H us
                (I.params ++ (I.ctors x.1 a.1).ordinaryTeleAux f.val f.isLt.le)
                ((I.ctors x.1 a.1).ordinary f).type
                (Fin.append pv (fun i : Fin f.val => a.2.1 (i.castLE f.isLt.le)))))
            (a.2.1 f) (ws f)) ∧
        ∀ f, Val ρ (rs f) ∧
          PiRelL E (MR hm hi ρ) H us ρ
            (SR hm hi ρ) (Block.fieldCtx I x.1 a.1)
            (Fin.append pv a.2.1) ((ι.ctors x.1 a.1).recursiveArity f)
            ((I.ctors x.1 a.1).recursive f).tele
            (fun tv w => ∀ h, ih ⟨f, tv, h⟩ w) (rs f))
    t

/-- The relation family for all blocks, by the emitted constructors. -/
def WG (nf : NameFam) : TreeRelK (MR hm hi ρ) LBTerm :=
  fun {_} E _ {_} I _ _ _ t v => RGtG hm hi (nf E I) t v

/-- **The interpretation of all blocks by the emitted constructors.** -/
noncomputable abbrev IndG (nf : NameFam) : IndInterp (MR hm hi ρ) :=
  structInterpK (SKX hm hi (WG hm hi nf))

/-! ## The two laws -/

section block

variable (nf : NameFam) {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ} {H₀ : HeadSem ζ₀ (MR hm hi ρ)}
  {H : HeadSem ζ (MR hm hi ρ)} {ι : IndSig} {I : Inductive ζ₀ ι}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρ) H ν0)
  (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι) (blockSem (SKX hm hi (WG hm hi nf))
    (recrVal (SKX hm hi (WG hm hi nf))) E₀ H₀ I)).ExtendsP pre.sigs H)
  (hE₀ : EnvWF (E₀.snoc (.inductive I)))
  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi ρ) H₀ ν)
include hE HS hX hE₀ HS₀

omit hX HS hE hE₀ HS₀ in
theorem level_eqG (ls : Fin ι.nlevels → Level 0) :
    ((E.get (Head.here.map pre.sigs)).block.level{ls}).eval ν0 =
      I.level.eval (fun i => (ls i).eval ν0) := by
  rw [SK.block_of_pre pre, show ((I.map stepP).map pre.sigs).level = I.level from rfl, Level.eval_inst]
  rfl

/-- **The type of a recursive argument of a typed constructor node**, at any signature. -/
theorem decode_recArgG {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} {T : Expr ζ 0 n}
    (hty : E[Γ] ⊢ .ctor (Head.here.map pre.sigs) s c ls ps fds recFds : T)
    (f : Fin (ι.ctors s c).nrecFields) {γ : Fin n → (MR hm hi ρ).Obj}
    (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) :
    (MR hm hi ρ).decode
      (den E (MR hm hi ρ) H ν0 Γ
        ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
          (Head.here.map pre.sigs) ls ps (Fin.append ps fds)) γ) =
      piLv E₀ (MR hm hi ρ) H₀ (fun i => (ls i).eval ν0)
        (Block.fieldCtx I s c) ((I.ctors s c).recursive f).tele
        (I.level.eval fun i => (ls i).eval ν0)
        (Fin.append (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ)
          (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ))
        fun tv => Block.treeTy E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi (WG hm hi nf))
          (Block.srcIdx E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s c
            (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ) f tv) := by
  obtain ⟨ps', fds', -, hps', hfds', -, -⟩ := Defeq.ctor_inv hty
  have hBk := (hE.entryWF (Head.here.map pre.sigs)).block
  obtain ⟨u, hcong⟩ := (hBk.ctors s c).recursiveFieldExpr_congr hBk.params rfl f hps' hfds'
  have e := (snd hE HS hΓ hcong hγ).1
  unfold Ctor.recursiveFieldExpr at e
  rw [← e]
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hBk.params .nil
  have hΘ : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux _ le_rfl] ⊢ ok :=
    TeleWF.appendCtxWF ((hBk.ctors s c).ordinaryTeleAux _ _) hpar
  have hσ := fieldsSubst pre (fun p => (hps' p).left) (ι.ctors s c).nfields le_rfl fds'
    (fun i => (hfds' i).left)
  have hσval : ∀ γ', CtxVal E (MR hm hi ρ) H ν0 Γ γ' →
      CtxVal E (MR hm hi ρ) H ν0
        (((E.get (Head.here.map pre.sigs)).block.params ++
          ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux _ le_rfl){ls})
        (fun v => den E (MR hm hi ρ) H ν0 Γ
          ((Fin.append ps' fds' : Subst ζ 0 (ι.nparams + (ι.ctors s c).nfields) n) v) γ') :=
    fun γ' hγ' => ctxVal_subst hE hΓ γ' _ (CtxWF.instLevel ls hΘ) hσ
      (fun v => (snd hE HS hΓ (hσ v) hγ').2)
  have hty' := (hBk.ctors s c).recursiveFieldExpr (η := Head.here.map pre.sigs) rfl f hΓ
    (fun p => (hps' p).left) (fun f => (hfds' f).left)
  have hpv : ∀ p, den E (MR hm hi ρ) H ν0 Γ (ps' p) γ = den E (MR hm hi ρ) H ν0 Γ (ps p) γ :=
    fun p => (snd hE HS hΓ (hps' p) hγ).1
  have hσγ : (fun v => den E (MR hm hi ρ) H ν0 Γ
      ((Fin.append ps' fds' : Subst ζ 0 (ι.nparams + (ι.ctors s c).nfields) n) v) γ) =
      Fin.append (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ)
        (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ) := by
    funext v
    cases v using Fin.addCases with
    | left v => simp only [Fin.append_left]; exact hpv v
    | right i => simp only [Fin.append_right]; exact (snd hE HS hΓ (hfds' i) hγ).1
  exact decode_instantiatedType pre hX hE hE₀ hΓ (fun p => (hps' p).left)
    hσ hσval f hty' HS₀ hγ _ _ hpv hσγ

/-- **The law of the constructors**, for every block and level. -/
theorem relO_ctorG {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρ).Obj} (hΓ : E[Γ] ⊢ ok)
    (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} {T : Expr ζ 0 n}
    (hty : E[Γ] ⊢ .ctor (Head.here.map pre.sigs) s c ls ps fds recFds : T)
    (tps : List LBTerm) (ws : Fin (ι.ctors s c).nfields → LBTerm)
    (rs : Fin (ι.ctors s c).nrecFields → LBTerm)
    (hlen : tps.length = (nf E₀ I s.val c.val).npars)
    (hws : ∀ f T', E[Γ] ⊢ fds f : T' → Val ρ (ws f) ∧ (SR hm hi ρ).RelO
      ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ T' γ)) (den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
      (ws f))
    (hrs : ∀ f T', E[Γ] ⊢ recFds f : T' → Val ρ (rs f) ∧ (SR hm hi ρ).RelO
      ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ T' γ))
      (den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) (rs f)) :
    (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ T γ))
      (den E (MR hm hi ρ) H ν0 Γ (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds) γ)
      (ctorTerm (nf E₀ I s.val c.val) tps (List.ofFn ws ++ List.ofFn rs)) := by
  obtain ⟨ps', fds', recFds', hps', hfds', hrec', hind, hTi⟩ := Defeq.ctor_inv hty
  -- it is enough to realise the node at the type of its typing
  obtain ⟨T₀, l, hty₀, hT, hle, hTe⟩ : ∃ T₀ : Expr ζ 0 n, ∃ l : Level 0,
      E[Γ] ⊢ .ctor (Head.here.map pre.sigs) s c ls ps fds recFds : T₀ ∧
      E[Γ] ⊢ T₀ : .sort l ∧ l.eval ν0 = I.level.eval (fun i => (ls i).eval ν0) ∧
      E[Γ] ⊢ T₀ ≡ T typ :=
    ⟨_, _, hTi.conv hty, hind.left, level_eqG pre ls, hTi.symm⟩
  rw [← den_of_typeEq hE HS hΓ hTe hγ]
  clear hty hTe hTi hind
  have hdec := decode_of_typ hE HS hΓ hT hγ
  by_cases hpos : I.level.eval (fun i => (ls i).eval ν0) = 0
  · refine ((SR hm hi ρ).relO_zero ?_ _).2 (snd hE HS hΓ hty₀ hγ).2
    rw [hdec]
    exact hle.trans hpos
  have hl : l.eval ν0 ≠ 0 := by rw [hle]; exact hpos
  have hBk := (hE.entryWF (Head.here.map pre.sigs)).block
  have hI₀ : InductiveWF E₀ I := SK.inductiveWF_of_snoc hE₀
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  obtain ⟨lev, hlev1⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hsm1 : ∀ pv x, (SKX hm hi (WG hm hi nf)).Small lev
      (Block.Tree E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0) pv x) := fun pv x =>
    small_tree_of_wf (SKX hm hi (WG hm hi nf)) hE₀' hI₀ (HS₀ _) hlev1 pv x
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hBk.params .nil
  have hvr := fun f => hws f _ (hfds' f).right
  have hrr := fun f => hrs f _ (hrec' f).right
  have hpv : ∀ p, den E (MR hm hi ρ) H ν0 Γ (ps' p) γ = den E (MR hm hi ρ) H ν0 Γ (ps p) γ :=
    fun p => (snd hE HS hΓ (hps' p) hγ).1
  have hfv : ∀ f, den E (MR hm hi ρ) H ν0 Γ (fds' f) γ = den E (MR hm hi ρ) H ν0 Γ (fds f) γ :=
    fun f => (snd hE HS hΓ (hfds' f) hγ).1
  have hA : ∀ f : Fin (ι.ctors s c).nfields, den E (MR hm hi ρ) H ν0 Γ
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps' fun i : Fin f.val => fds' (i.castLE f.isLt.le))) γ =
      den E₀ (MR hm hi ρ) H₀ (fun i => (ls i).eval ν0)
        (I.params ++ (I.ctors s c).ordinaryTeleAux f.val f.isLt.le) ((I.ctors s c).ordinary f).type
        (Fin.append (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ)
          (fun i : Fin f.val => den E (MR hm hi ρ) H ν0 Γ (fds (i.castLE f.isLt.le)) γ)) := by
    intro f
    have hσ' := fieldsSubst pre (fun p => (hps' p).left) f.val f.isLt.le
      (fun i => fds' (i.castLE f.isLt.le)) (fun i => (hfds' (i.castLE f.isLt.le)).left)
    rw [den_fieldType pre hX hE hE₀ hΓ f (fun i => fds' (i.castLE f.isLt.le)) hσ' γ, funext hpv]
    congr 2
    funext i
    exact hfv _
  have e : den E (MR hm hi ρ) H ν0 Γ (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi (WG hm hi nf)) s c
        (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hX.ctor Head.here]
    rfl
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty₀ hγ).2
  have h1 : ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ T₀ γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi (WG hm hi nf)) s c
      (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi ρ).enc_ne_zero h1]; simp
  obtain ⟨hF, ch, ht, hch⟩ := ctorVal_specG hlev1 (hsm1 _) s c _ _ hne
  rw [treeVal_eqG hlev1 (hsm1 _)] at ht
  have hA' := ty_eq_of_enc h1 (hy.trans (e.trans ht))
  rw [e, ht, hA']
  refine (SR hm hi ρ).relO_enc.2
    ((rel_codeKK hm hi _ _ (WG hm hi nf) (hsm1 _ _) _ _).2 ?_)
  erw [Equiv.apply_symm_apply]
  refine ⟨tps, ws, rs, hlen, rfl, fun f => ⟨(hvr f).1, ?_⟩, fun f => ⟨(hrr f).1, ?_⟩⟩
  · have := (hvr f).2
    rw [hA f] at this
    exact this
  · have h1 := (hrr f).2
    obtain ⟨u, hcong⟩ := (hBk.ctors s c).recursiveFieldExpr_congr hBk.params rfl f hps' hfds'
    have eB := (snd hE HS hΓ hcong hγ).1
    unfold Ctor.recursiveFieldExpr at eB
    rw [eB, decode_recArgG hm hi nf hE HS pre hX hE₀ HS₀ hΓ hty₀ f hγ] at h1
    have h2 := (relO_piLv_iff hE₀' _ (SK.Block.fieldTele_ok hI₀ s c f)
      (SK.Block.fieldTele_sem hE₀' hI₀ (HS₀ _) s c f) hpos hF _
      ((SR hm hi ρ).relO_mem h1) _).1 h1
    refine piRelL_mono hF h2 fun tv w htv hw h' => ?_
    have e1 := hch ⟨f, tv, h'⟩
    rw [← e1, treeVal_eqG hlev1 (hsm1 _)] at hw
    erw [treeTy_eqG hlev1 (hsm1 _)] at hw
    have h3 := (rel_codeKK hm hi _ _ (WG hm hi nf) _ _ _).1 ((SR hm hi ρ).relO_enc.1 hw)
    erw [Equiv.apply_symm_apply] at h3
    exact h3

/-- **The inversion of a realizer of an element of a block of positive level.** -/
theorem caseInvG {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρ).Obj} (hΓ : E[Γ] ⊢ ok)
    (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) (si : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (is : Fin (ι.nindices si) → Expr ζ 0 n) (l : Level 0)
    (hty : E[Γ] ⊢ .ind (Head.here.map pre.sigs) si ls ps is : .sort l) (hl : l.eval ν0 ≠ 0)
    (o : (MR hm hi ρ).Obj) (w : LBTerm)
    (hr : (SR hm hi ρ).RelO ((MR hm hi ρ).decode
      (den E (MR hm hi ρ) H ν0 Γ (.ind (Head.here.map pre.sigs) si ls ps is) γ)) o w) :
    ∃ (c : Fin (ι.nctors si)) (tps : List LBTerm) (ws : Fin (ι.ctors si c).nfields → LBTerm)
      (rs : Fin (ι.ctors si c).nrecFields → LBTerm)
      (fv : Fin (ι.ctors si c).nfields → (MR hm hi ρ).Obj)
      (rv : Fin (ι.ctors si c).nrecFields → (MR hm hi ρ).Obj),
      tps.length = (nf E₀ I si.val c.val).npars ∧
      w = ctorTerm (nf E₀ I si.val c.val) tps (List.ofFn ws ++ List.ofFn rs) ∧
      CtxVal E (MR hm hi ρ) H ν0
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele
          (Head.here.map pre.sigs) ls ps) (Fin.append (Fin.append γ fv) rv) ∧
      o = den E (MR hm hi ρ) H ν0
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele
          (Head.here.map pre.sigs) ls ps)
        (fieldNode (Head.here.map pre.sigs) si c ls ps) (Fin.append (Fin.append γ fv) rv) ∧
      (∀ i, den E (MR hm hi ρ) H ν0 Γ (is i) γ = den E (MR hm hi ρ) H ν0
        (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele
          (Head.here.map pre.sigs) ls ps)
        (fieldIndex E (Head.here.map pre.sigs) si c ls ps i) (Fin.append (Fin.append γ fv) rv)) ∧
      (∀ f T, E[Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele
            (Head.here.map pre.sigs) ls ps] ⊢ (ι.ctors si c).fieldOrdinary f : T → Val ρ (ws f) ∧
        (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0
          (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele
            (Head.here.map pre.sigs) ls ps) T (Fin.append (Fin.append γ fv) rv))) (fv f) (ws f)) ∧
      (∀ f T, E[Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele
            (Head.here.map pre.sigs) ls ps] ⊢ (ι.ctors si c).fieldRecursive f : T → Val ρ (rs f) ∧
        (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0
          (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele
            (Head.here.map pre.sigs) ls ps) T (Fin.append (Fin.append γ fv) rv))) (rv f) (rs f)) := by
  have hps := (Defeq.ind_typed hE hty).1
  have ihps : ∀ p, Sound E (MR hm hi ρ) H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) := fun p γ hγ =>
    snd hE HS hΓ (hps p) hγ
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hI₀ : InductiveWF E₀ I := SK.inductiveWF_of_snoc hE₀
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  have hpos : I.level.eval (fun i => (ls i).eval ν0) ≠ 0 := by
    obtain ⟨_, _, _, _, h⟩ := Defeq.ind_inv hty
    rw [TypeEq.sort_inj hE hΓ h, level_eqG pre ls] at hl
    exact hl
  obtain ⟨lev, hlev1⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hsm1 : ∀ pv x, (SKX hm hi (WG hm hi nf)).Small lev
      (Block.Tree E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0) pv x) := fun pv x =>
    SK.small_tree_of_wf (SKX hm hi (WG hm hi nf)) hE₀' hI₀ (HS₀ _) hlev1 pv x
  have hS0 : ∀ (pv : Fin ι.nparams → (MR hm hi ρ).Obj) (k' : ℕ),
      I.level.eval (fun i => (ls i).eval ν0) = k' + 1 → ∀ x : IdxSet (MR hm hi ρ) ι,
      (SKX (ρ := ρ) hm hi (WG hm hi nf)).Small k' (Block.Tree E₀ (MR hm hi ρ) H₀ I
        (fun i => (ls i).eval ν0) pv x) := by
    intro pv k' hk' x
    obtain rfl : k' = lev := Nat.succ.inj (hk'.symm.trans hlev1)
    exact hsm1 pv x
  -- the element is the value of a tree with the relation to `w`
  obtain ⟨t, rfl, ht⟩ : ∃ t : Block.Tree E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ)
      ⟨si, fun i => den E (MR hm hi ρ) H ν0 Γ (is i) γ⟩,
      SK.Block.treeVal E₀ (MR hm hi ρ) H₀ I _ _ (SKX hm hi (WG hm hi nf)) _ t = o ∧
        RGtG hm hi (nf E₀ I) t w := by
    rw [den_ind, hX.ind Head.here] at hr
    change (SR hm hi ρ).RelO ((MR hm hi ρ).decode (SK.Block.indVal E₀ (MR hm hi ρ) H₀ I
      (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ)
      (SKX hm hi (WG hm hi nf)) si fun i => den E (MR hm hi ρ) H ν0 Γ (is i) γ)) o w at hr
    rw [indVal_eqG hlev1 (hsm1 _), (MR hm hi ρ).decode_tyVal] at hr
    obtain ⟨y, hy, hry⟩ := hr
    refine ⟨(SKX hm hi (WG hm hi nf)).codeKEquiv (hsm1 _ _) y, ?_, ?_⟩
    · rw [treeVal_eqG hlev1 (hsm1 _), Equiv.symm_apply_apply]
      exact hy
    · exact (rel_codeKK hm hi _ _ (WG hm hi nf) _ _ _).1 hry
  clear hr
  cases t with
  | sup _ a ch =>
  obtain ⟨c, fv, hF, htgt⟩ := a
  obtain ⟨tps, ws, rs, hlen, rfl, hws, hrs⟩ := ht
  have happ := SK.Block.appChain_recFieldVals hE₀' hI₀ (HS₀ _) (hS0 _) _ ⟨c, fv, hF, htgt⟩ ch
  have hcv := SK.Block.ctorVal_recFieldVals (hS0 _) _ ⟨c, fv, hF, htgt⟩ ch happ
  have hmem := SK.Block.recFieldVals_mem hE₀' hI₀ (HS₀ _) (hS0 _) _ ⟨c, fv, hF, htgt⟩ ch
  set rv := SK.Block.recFieldVals E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
    (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi (WG hm hi nf)) _
    ⟨c, fv, hF, htgt⟩ ch with hrv
  -- the recursive fields at their semantic types
  have hrel : ∀ f, (SR hm hi ρ).RelO (piLv E₀ (MR hm hi ρ) H₀ (fun i => (ls i).eval ν0)
      (Block.fieldCtx I si c) ((I.ctors si c).recursive f).tele
      (I.level.eval fun i => (ls i).eval ν0)
      (Fin.append (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) fv)
      fun tv => SK.Block.treeTy E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi (WG hm hi nf))
        (Block.srcIdx E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) si c fv f tv)) (rv f) (rs f) := by
    intro f
    refine (relO_piLv_iff hE₀' _ (SK.Block.fieldTele_ok hI₀ si c f)
      (SK.Block.fieldTele_sem hE₀' hI₀ (HS₀ _) si c f) hpos hF _ (hmem f) _).2 ?_
    refine piRelL_mono hF (hrs f).2 fun tv w htv hw => ?_
    have hch := hw htv
    rw [happ ⟨f, tv, htv⟩, treeVal_eqG hlev1 (hsm1 _)]
    erw [treeTy_eqG hlev1 (hsm1 _)]
    refine (SR hm hi ρ).relO_enc.2 ((rel_codeKK hm hi _ _ (WG hm hi nf) _ _ _).2 ?_)
    erw [Equiv.apply_symm_apply]
    exact hch
  -- the valuation of the fields
  have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors si c).ordinaryFieldTele
    (η := Head.here.map pre.sigs) hps) hΓ
  have hγf := (SK.ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hF
  have hRr : RelTeleC E (MR hm hi ρ) H ρ (SR hm hi ρ)
      (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) (Fin.append γ fv) (ι.ctors si c).nrecFields
      (((E.get (Head.here.map pre.sigs)).block.ctors si c).recursiveFieldTeleAux
          (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (ι.ctors si c).nfields)
          (Expr.boundVars n (ι.ctors si c).nfields 0) _ le_rfl) rv rs := by
    refine relTeleC_ofTypes hE hΓ₁ (Fin.append γ fv) _
      (fun f => SK.recFieldTypes_typed pre hX hE hE₀ hΓ hps f) rv rs fun f => ?_
    refine compR_val (ρ := ρ) (hrs f).1 ?_
    rw [SK.decode_recEntry pre hX hE hE₀ HS₀ hΓ hps ihps hγ hF f]
    exact hrel f
  have hγ₂ : CtxVal E (MR hm hi ρ) H ν0
      (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele
        (Head.here.map pre.sigs) ls ps) (Fin.append (Fin.append γ fv) rv) := by
    rw [Ctor.fieldTele, ← Tele.append_assoc]
    exact ctxVal_of_relTeleC hγf hRr
  have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors si c).fieldTele rfl hΓ hps) hΓ
  have hfp := fun p => ((CtorWF.fieldParams
    ((E.get (Head.here.map pre.sigs)).block.ctors si c) p hps))
  have hfo := fun f => (hB.ctors si c).fieldOrdinary (η := Head.here.map pre.sigs) (Γ := Γ)
    (ls := ls) f hps
  have hfr := fun f => (hB.ctors si c).fieldRecursive (η := Head.here.map pre.sigs) (ls := ls) f
    hΓ hps
  -- the values of the parameters and fields in the longer context
  have vp : ∀ p, den E (MR hm hi ρ) H ν0
      (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele
        (Head.here.map pre.sigs) ls ps) ((ι.ctors si c).fieldParams ps p)
        (Fin.append (Fin.append γ fv) rv) = den E (MR hm hi ρ) H ν0 Γ (ps p) γ := fun p =>
    (wk2 hE hΓ₂ (hps p)).2 γ fv rv
  have vf : ∀ f, den E (MR hm hi ρ) H ν0
      (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele
        (Head.here.map pre.sigs) ls ps) ((ι.ctors si c).fieldOrdinary f)
        (Fin.append (Fin.append γ fv) rv) = fv f := fun f => by
    unfold CtorSig.fieldOrdinary
    rw [wkN_var, den_var, Fin.append_left, Fin.append_right]
  have vr : ∀ f, den E (MR hm hi ρ) H ν0
      (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors si c).fieldTele
        (Head.here.map pre.sigs) ls ps) ((ι.ctors si c).fieldRecursive f)
        (Fin.append (Fin.append γ fv) rv) = rv f := fun f => by
    unfold CtorSig.fieldRecursive
    rw [den_var, Fin.append_right]
  refine ⟨c, tps, ws, rs, fv, rv, hlen, rfl, hγ₂, ?_, fun i => ?_, fun f T hT => ⟨(hws f).1, ?_⟩,
    fun f T hT => ⟨(hrs f).1, ?_⟩⟩
  · rw [← hcv, fieldNode, den_ctor, hX.ctor Head.here, funext vp, funext vf, funext vr]
    rfl
  · have h := SK.tgt_eq_of_sound (ν := ν0) pre hX hE hE₀ hΓ₂ hfp hfo (Fin.append (Fin.append γ fv) rv) i
    rw [funext vp, funext vf] at h
    exact (congrFun htgt i).symm.trans h.symm
  · rw [← den_of_typeEq hE HS hΓ₂ (Defeq.uniqTy hE hΓ₂ (hfo f) hT) hγ₂]
    have hσ' := fieldsSubst pre hfp f.val f.isLt.le
      (fun i => (ι.ctors si c).fieldOrdinary (i.castLE f.isLt.le))
      (fun i => hfo (i.castLE f.isLt.le))
    unfold Ctor.ordinaryFieldExpr Ctor.fieldType
    rw [den_fieldType pre hX hE hE₀ hΓ₂ f _ hσ', funext vp]
    simp only [vf]
    exact (hws f).2
  · rw [← den_of_typeEq hE HS hΓ₂ (Defeq.uniqTy hE hΓ₂ (hfr f) hT) hγ₂,
      decode_recArgG hm hi nf hE HS pre hX hE₀ HS₀ hΓ₂ (Defeq.ctor_congr hB hfp hfo hfr) f hγ₂,
      funext vp, funext vf]
    exact hrel f

end block

/-! ## All laws of the blocks in a model -/

/-- **The laws of the blocks hold in every model of the environment** with the interpretation by the
emitted constructors, if λ□ declares the constructors under the names of the family. -/
theorem blockLaws_of_models {nf : NameFam} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
    {N : Names ζ} {A : AllowG ζ} (hE : EnvWF E) (hM : Models (Multi.QL hm hi ρ) (IndG hm hi nf) E H)
    (hD : DeclOK ρ N A)
    (hN : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (z : ZPat ι.nlevels),
      A.ctor η z ∨ A.cas η z → N.ctor η = nf.at E η) :
    BlockLaws E H (SR hm hi ρ) N A := by
  have hok := hM.ok hE
  have HS : HeadSound E (MR hm hi ρ) H ν0 := headSound_of_ok hE hok ν0
  have hB : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), SK.BlockOK (SKX hm hi (WG hm hi nf))
      (recrVal (SKX hm hi (WG hm hi nf))) E H η := fun η => hok.ind η
  have hQ := fun η : Head ζ .quot => hcQuot_of_models (S := SR hm hi ρ) hE HS
    (quotRel_tower hm hi _) hM η
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · intro n Γ γ hΓ hγ ι η si c ls ps fds recFds T tps ws rs hA hty hlen _ hws hrs
    obtain ⟨ζ₀, E₀, H₀, I, pre, rfl, hX, hE₀, HS₀⟩ := hB η
    have e : N.ctor (Head.here.map pre.sigs) = nf E₀ I :=
      (hN _ _ (.inl hA)).trans (nf.at_map pre)
    rw [e] at hlen ⊢
    exact relO_ctorG hm hi nf hE HS pre hX hE₀ HS₀ hΓ hγ hty tps ws rs hlen hws hrs
  · intro n Γ γ hΓ hγ ι η si ls ps is l hA hty hl o w _ hr
    obtain ⟨ζ₀, E₀, H₀, I, pre, rfl, hX, hE₀, HS₀⟩ := hB η
    have e : N.ctor (Head.here.map pre.sigs) = nf E₀ I :=
      (hN _ _ (.inr hA)).trans (nf.at_map pre)
    rw [e]
    exact caseInvG hm hi nf hE HS pre hX hE₀ HS₀ hΓ hγ si ls ps is l hty hl o w hr
  · intro n Γ P hP hΓ η l α r a T ta _ hty ih
    exact (hQ η).1 hP hΓ l α r a T ta hty ih
  · intro n Γ P hP hΓ η l₁ l₂ α r β f h a T tf ta _ hl hty ihf iha
    exact (hQ η).2 hP hΓ l₁ l₂ α r β f h a T tf ta hl hty ihf iha

end NaturalModel.E4.Gen
