import MetaleanExt.Compat.Typing.Inversion
import MetaleanExt.Compat.Semantics.Inversion
import MetaleanExt.Compat.Semantics.Shape
import Metalean.Injectivity.Identity
import Metalean.Injectivity.Inversion

/-!
# Constructor injectivity and disjointness for Metalean's judgemental equality

The proofs use upstream Metalean's injectivity domain (`Metalean/Injectivity/`), as
`TypeEq.ind_inj` (`Metalean/Injectivity/Inversion.lean`) does for inductive types: definitionally
equal terms have equal values (`value_eq`), and the value of a constructor term of a relevant block
(`Level.rel = true`) is the constructor layer of its head, its levels and the names
(`Metalean.name`, the chosen representative of a definitional-equality class) of its parameters
and fields (`constructorValue`). Equal names of terms of definitionally equal types are
definitionally equal terms (`of_name_eq`); the types of the fields are definitionally equal by the
congruence of the constructor telescope (`CtorWF.ordinaryFieldExpr_congr`,
`CtorWF.recursiveFieldExpr_congr`), by induction on the field.
Literature counterpart: the injectivity of constructors from normalisation (Abel, Öhman,
Vezzosi, "Decidability of conversion for type theory in type theory", POPL 2018); in Lean's kernel
(lean4#14977) constructor applications are compared argumentwise.
-/

open CategoryTheory

namespace EraseProof.CtorInv

open Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}

section Model

variable {ι ι' : IndSig} {η : Head ζ (.inductive ι)} {η' : Head ζ (.inductive ι')}
  {s : Fin ι.nsorts} {s' : Fin ι'.nsorts} {c : Fin (ι.nctors s)} {c' : Fin (ι'.nctors s')}
  {ls : Fin ι.nlevels → Level ℓ} {ls' : Fin ι'.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι'.nparams → Expr ζ ℓ n}
  {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {fds' : Fin (ι'.ctors s' c').nfields → Expr ζ ℓ n}
  {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
  {recFds' : Fin (ι'.ctors s' c').nrecFields → Expr ζ ℓ n} {X : Expr ζ ℓ n}

/-- The value of a constructor term of a block at a relevant level in upstream's injectivity
domain: the constructor layer of its head, levels and the names of its parameters and fields. -/
theorem value_ctor_rel (hrel : Level.rel (E.get η).block.level{ls} = true) :
    ∃ xs ys, value E Δ (.ctor η s c ls ps fds recFds) =
      pack (.ctor η s c ls (parameterNames E Δ η ls ps)
        (fun i => name E Δ (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds i) (fds i))
        (fun i => name E Δ (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fds i)
          (recFds i)) xs ys) := by
  refine ⟨fun i => eval E Δ (fds i) Subst.id (valuation E Δ),
    fun i => eval E Δ (recFds i) Subst.id (valuation E Δ), ?_⟩
  simp only [value, eval_eq E Δ (.ctor ..), evaluate, constructorValue, hrel, ite_true,
    Expr.subst_id]

/-- The value of a constructor term of a block at an irrelevant level is bottom. -/
theorem value_ctor_irrel (hrel : Level.rel (E.get η).block.level{ls} = false) :
    value E Δ (.ctor η s c ls ps fds recFds) = ⊥ := by
  simp only [value, eval_eq E Δ (.ctor ..), evaluate, constructorValue, hrel]
  rfl

/-- Definitionally equal constructor terms, the left one at a relevant level, have equal
constructor layers. -/
theorem Defeq.ctor_layer_eq (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    (hrel : Level.rel (E.get η).block.level{ls} = true)
    (h : E[Δ] ⊢ .ctor η s c ls ps fds recFds ≡ .ctor η' s' c' ls' ps' fds' recFds' : X) :
    ∃ xs ys xs' ys', (Layer.ctor η s c ls (parameterNames E Δ η ls ps)
        (fun i => name E Δ (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds i) (fds i))
        (fun i => name E Δ (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fds i)
          (recFds i)) xs ys : Layer ζ ℓ n (V ζ ℓ n)) =
      Layer.ctor η' s' c' ls' (parameterNames E Δ η' ls' ps')
        (fun i => name E Δ (((E.get η').block.ctors s' c').ordinaryFieldExpr ls' ps' fds' i) (fds' i))
        (fun i => name E Δ (((E.get η').block.ctors s' c').recursiveFieldExpr η' ls' ps' fds' i)
          (recFds' i)) xs' ys' := by
  have he := value_eq hE hΔ h
  obtain ⟨xs, ys, hv⟩ := value_ctor_rel (Δ := Δ) (c := c) (ps := ps) (fds := fds)
    (recFds := recFds) hrel
  rw [hv] at he
  cases hrel' : Level.rel (E.get η').block.level{ls'} with
  | false =>
    rw [value_ctor_irrel hrel', ← pack_bot] at he
    have := congrArg unpack he
    simp only [unpack_pack] at this
    cases this
  | true =>
    obtain ⟨xs', ys', hv'⟩ := value_ctor_rel (Δ := Δ) (c := c') (ps := ps') (fds := fds')
      (recFds := recFds') hrel'
    rw [hv'] at he
    have := congrArg unpack he
    simp only [unpack_pack] at this
    exact ⟨xs, ys, xs', ys', this⟩

/-- Disjointness, heterogeneous form: definitionally equal constructor terms of a relevant
non-structural constructor have the same constructor head (inductive, sort and index). -/
theorem Defeq.ctor_model_head_eq (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    (hrel : Level.rel (E.get η).block.level{ls} = true)
    (hns : ¬ (E.get η).block.IsStructure s c)
    (h : E[Δ] ⊢ .ctor η s c ls ps fds recFds ≡ .ctor η' s' c' ls' ps' fds' recFds' : X) :
    (⟨η, s, c⟩ : CtorHead ζ) = ⟨η', s', c'⟩ := by
  obtain ⟨xs, ys, xs', ys', he⟩ := Defeq.ctor_layer_eq hE hΔ hrel h
  injection he with hι hη hs hc
  subst hι
  cases eq_of_heq hη
  cases eq_of_heq hs
  cases eq_of_heq hc
  rfl

/-- The inductive of two definitionally equal relevant non-structural constructor terms is the
same (heterogeneous in the signature `ι`). -/
theorem Defeq.ctor_model_ind_eq
    (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    (hrel : Level.rel (E.get η).block.level{ls} = true)
    (hns : ¬ (E.get η).block.IsStructure s c)
    (h : E[Δ] ⊢ .ctor η s c ls ps fds recFds ≡ .ctor η' s' c' ls' ps' fds' recFds' : X) :
    ι = ι' ∧ HEq η η' ∧ HEq s s' ∧ HEq c c' := by
  have := Defeq.ctor_model_head_eq hE hΔ hrel hns h
  simp only [CtorHead.mk.injEq] at this
  exact this

/-- Disjointness: definitionally equal constructor terms of the same relevant inductive (sort
`s`), the left one non-structural, have the same constructor index. -/
theorem Defeq.ctor_model_idx_eq {c₂ : Fin (ι.nctors s)} {ls₂ : Fin ι.nlevels → Level ℓ}
    {ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₂ : Fin (ι.ctors s c₂).nfields → Expr ζ ℓ n}
    {recFds₂ : Fin (ι.ctors s c₂).nrecFields → Expr ζ ℓ n}
    (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    (hrel : Level.rel (E.get η).block.level{ls} = true)
    (hns : ¬ (E.get η).block.IsStructure s c)
    (h : E[Δ] ⊢ .ctor η s c ls ps fds recFds ≡ .ctor η s c₂ ls₂ ps₂ fds₂ recFds₂ : X) :
    c = c₂ := by
  exact eq_of_heq (Defeq.ctor_model_ind_eq hE hΔ hrel hns h).2.2.2

/-- Injectivity: definitionally equal applications of the same relevant non-structural
constructor have pairwise definitionally equal fields (ordinary and recursive). -/
theorem Defeq.ctor_model_inv {ls₂ : Fin ι.nlevels → Level ℓ}
    {ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    (hrel : Level.rel (E.get η).block.level{ls} = true)
    (hns : ¬ (E.get η).block.IsStructure s c)
    (h : E[Δ] ⊢ .ctor η s c ls ps fds recFds ≡ .ctor η s c ls₂ ps₂ fds₂ recFds₂ : X) :
    (∀ f, ∃ t : Expr ζ ℓ n, E[Δ] ⊢ fds f ≡ fds₂ f : t) ∧
      ∀ f, ∃ t : Expr ζ ℓ n, E[Δ] ⊢ recFds f ≡ recFds₂ f : t := by
  obtain ⟨xs, ys, xs', ys', he⟩ := Defeq.ctor_layer_eq hE hΔ hrel h
  simp only [Layer.ctor.injEq, heq_eq_eq, true_and] at he
  obtain ⟨rfl, hpn, hfn, hrn, -⟩ := he
  have hB := (hE.entryWF η).block
  have hC := hB.ctors s c
  have ⟨hp₁, hf₁, hr₁⟩ := Defeq.ctor_typed hE h.left
  have ⟨hp₂, hf₂, hr₂⟩ := Defeq.ctor_typed hE h.right
  unfold parameterNames at hpn
  have hpT (p) : E[Δ] ⊢ (E.get η).block.paramType ls ps p ≡
      (E.get η).block.paramType ls ps₂ p typ :=
    (Inductive.paramType_congr hB p (fun j => eq_name (hp₁ j))).trans
      (hpn ▸ (Inductive.paramType_congr hB p (fun j => eq_name (hp₂ j))).symm)
  have hps : ∀ p, E[Δ] ⊢ ps p ≡ ps₂ p : (E.get η).block.paramType ls ps p := fun p =>
    of_name_eq (hpT p) (hp₁ p) (hp₂ p) (congrFun hpn p)
  have hfs : ∀ k (f : Fin (ι.ctors s c).nfields), f.val = k →
      E[Δ] ⊢ fds f ≡ fds₂ f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro f hk
      have hA := hC.ordinaryFieldExpr_congr hB.params f hps fun g hg => ih g.val (hk ▸ hg) g rfl
      exact of_name_eq (TypeEq.ofDefEq hA) (hf₁ f) (hf₂ f) (congrFun hfn f)
  refine ⟨fun f => ⟨_, hfs _ f rfl⟩, fun f => ?_⟩
  obtain ⟨u, hA⟩ := hC.recursiveFieldExpr_congr hB.params rfl f hps fun g => hfs _ g rfl
  exact ⟨_, of_name_eq (TypeEq.ofDefEq hA) (hr₁ f) (hr₂ f) (congrFun hrn f)⟩

end Model

section Ind

variable {ι ι' : IndSig} {η : Head ζ (.inductive ι)} {η' : Head ζ (.inductive ι')}
  {s : Fin ι.nsorts} {s' : Fin ι'.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {ls' : Fin ι'.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι'.nparams → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {is' : Fin (ι'.nindices s') → Expr ζ ℓ n}
  {X : Expr ζ ℓ n}

/-- The layers of definitionally equal inductive types are equal. -/
theorem TypeEq.ind_layer_eq (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    (h : E[Δ] ⊢ .ind η s ls ps is ≡ .ind η' s' ls' ps' is' typ) :
    ∃ f f', (Layer.ind η s ls (parameterNames E Δ η ls ps) (indexNames E Δ η s ls ps is) f :
        Layer ζ ℓ n (V ζ ℓ n)) =
      Layer.ind η' s' ls' (parameterNames E Δ η' ls' ps') (indexNames E Δ η' s' ls' ps' is') f' := by
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  simp only [value, eval_eq E Δ (.ind ..), evaluate, inductiveCode, unpack_pack,
    Expr.subst_id] at e
  exact ⟨_, _, e⟩

/-- The `TypeEq` form of `Defeq.ind_model_inv`, with the parameters equal at their declared
types (`IndTyping.param`), not at an unknown type. -/
theorem TypeEq.ind_model_params {η₂ : Head ζ (.inductive ι)} {s₂ : Fin ι.nsorts}
    {ls₂ : Fin ι.nlevels → Level ℓ} {ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₂ : Fin (ι.nindices s₂) → Expr ζ ℓ n}
    (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    (h : E[Δ] ⊢ .ind η s ls ps is ≡ .ind η₂ s₂ ls₂ ps₂ is₂ typ) :
    η = η₂ ∧ ls = ls₂ ∧ ∀ p, E[Δ] ⊢ ps p ≡ ps₂ p : (E.get η).block.paramType ls ps p ∧
      E[Δ] ⊢ (E.get η).block.paramType ls ps p ≡ (E.get η₂).block.paramType ls₂ ps₂ p typ := by
  obtain ⟨f, f', he⟩ := TypeEq.ind_layer_eq hE hΔ h
  injection he with hι hη hs
  subst hη
  subst hs
  obtain ⟨rfl, hp, -⟩ := TypeEq.ind_inj hE hΔ h
  have hB := (hE.entryWF η).block
  exact ⟨rfl, rfl, fun p => ⟨hp p, Inductive.paramType_congr hB p hp⟩⟩

/-- Definitionally equal inductive types have the same head (the form for type equality
`TypeEq`). -/
theorem TypeEq.ind_model_head_eq (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    (h : E[Δ] ⊢ .ind η s ls ps is ≡ .ind η' s' ls' ps' is' typ) :
    ι = ι' ∧ HEq η η' ∧ HEq s s' := by
  obtain ⟨f, f', he⟩ := TypeEq.ind_layer_eq hE hΔ h
  injection he with hι hη hs
  exact ⟨hι, hη, hs⟩

end Ind

section Structure

open Metalean.Inductive Metalean.Inductive.IsStructure

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}

/-- The ι rule of a structure projection on a constructor application whose parameters `ps`
are definitionally equal to the parameters `ps₁` of its type. -/
theorem struct_proj_ctor (hst : (E.get η).block.IsStructure s c)
    (hB : InductiveWF E (E.get η).block) (hΔ : E[Δ] ⊢ ok) {ps₁ : Fin ι.nparams → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hps₁ : ∀ p, E[Δ] ⊢ ps₁ p ≡ ps p : (E.get η).block.paramType ls ps₁ p)
    (hmaj : E[Δ] ⊢ .ctor η s c ls ps fds recFds : .ind η s ls ps₁ hst.indices)
    (f : Fin (ι.ctors s c).nfields) :
    E[Δ] ⊢ hst.projTerm η ls ps₁ f (.ctor η s c ls ps fds recFds) ≡ fds f :
      hst.projType η ls ps₁ f (.ctor η s c ls ps fds recFds) := by
  have hfdsT : ∀ current, E[Δ] ⊢ fds current :
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds current := by
    have .ctor _ hps hfds _ _ := hmaj.generation
    intro current
    exact (TypeEq.ofDefEq ((hB.ctors s c).ordinaryFieldExpr_congr hB.params current hps
      fun g _ => hfds g)).conv (hfds current).right
  rw [hst.recursive_eq recFds] at hmaj ⊢
  have hpsT : ∀ p, E[Δ] ⊢ ps p : (E.get η).block.paramType ls ps p :=
    fun p => Inductive.paramType_conv hB p hps₁
  have hindT : E[Δ] ⊢ .ind η s ls ps₁ hst.indices ≡ .ind η s ls ps hst.indices typ :=
    TypeEq.ofDefEq (Defeq.indDF hps₁ hst.no_indices.elim)
  have hmaj' := hindT.conv hmaj
  have hι := hst.projTerm_ctor hB f fds hΔ hpsT hmaj' hfdsT
  have hc := hst.projTerm_congr hB f hps₁ hmaj
  have hty := hst.projType_congr hB f hps₁ hmaj
  exact hc.trans (hty.symm.conv hι)

/-- Structures: injectivity from the congruence and the ι rule of the projections
(`struct_proj_ctor`). Disjointness is vacuous for a structure (`IsStructure.ctor_unique`). The
statement holds at every level: it is proved syntactically, and for a structure in `Prop` its
conclusion on proof fields is also given by proof irrelevance. -/
theorem Defeq.struct_ctor_inv (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    (hst : (E.get η).block.IsStructure s c)
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    {ls' : Fin ι.nlevels → Level ℓ} {ps' : Fin ι.nparams → Expr ζ ℓ n}
    {fds' : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds' : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} {X : Expr ζ ℓ n}
    (h : E[Δ] ⊢ .ctor η s c ls ps fds recFds ≡ .ctor η s c ls' ps' fds' recFds' : X)
    (f : Fin (ι.ctors s c).nfields) : ∃ A : Expr ζ ℓ n, E[Δ] ⊢ fds f ≡ fds' f : A := by
  have hB := (hE.entryWF η).block
  obtain ⟨ps₁, _, _, hps₁, _, _, _, hT₁⟩ := Defeq.ctor_inv h.left
  obtain ⟨ps₂, _, _, hps₂, _, _, _, hT₂⟩ := Defeq.ctor_inv h.right
  have hTT := TypeEq.trans (TypeEq.symm hT₁) hT₂
  obtain ⟨-, hls, hpp⟩ := TypeEq.ind_model_params hE hΔ hTT
  subst hls
  rw [hst.indices_eq (fun i => _)] at hT₁ hT₂
  have hd₁ := hT₁.conv h
  have hl₁ := struct_proj_ctor hst hB hΔ hps₁ hd₁.left f
  have hl₂ := struct_proj_ctor hst hB hΔ hps₂ (hT₂.conv h.right) f
  exact ⟨_, hl₁.symm.trans ((hst.projTerm_congr hB f (fun p => (hpp p).1) hd₁).trans
    ((hst.projType_congr hB f (fun p => (hpp p).1) hd₁).symm.conv hl₂))⟩

end Structure

section FirstOrder

/-- The constructor skeleton of a Metalean term. -/
inductive Skel (ζ : Sigs) where
  | leaf
  | node (head : CtorHead ζ) (k : Nat) (args : Fin k → Skel ζ)

open Classical in
/-- The skeleton: a constructor application of a block at a relevant level is a node with the
skeletons of its parameters, ordinary fields and recursive fields; every other term is a leaf. -/
noncomputable def skel (E : Env ζ) : {n : Nat} → Expr ζ ℓ n → Skel ζ
  | _, .ctor η s c ls ps fds recFds =>
    if Level.rel (E.get η).block.level{ls} = true then
      .node ⟨η, s, c⟩ _ (Fin.append (Fin.append (fun p => skel E (ps p)) (fun f => skel E (fds f)))
        (fun f => skel E (recFds f)))
    else .leaf
  | _, _ => .leaf

/-- A leaf of a first-order value: no type of it is an inductive at a relevant level (proofs, whose
types are propositions, and types, whose types are sorts). -/
def NotRelInd (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Prop :=
  ∀ {T : Expr ζ ℓ n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n},
    E[Δ] ⊢ t : T → E[Δ] ⊢ T ≡ .ind η s ls ps is typ → Level.rel (E.get η).block.level{ls} = false

/-- Metalean first-order values: trees of constructor applications of blocks at relevant levels
(structures included), whose parameters and fields are first-order values, with `NotRelInd`
leaves. -/
inductive MFO (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Prop
  | ctor {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
      {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
      {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
      {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} :
      Level.rel (E.get η).block.level{ls} = true →
      (∀ p, MFO E Δ (ps p)) → (∀ f, MFO E Δ (fds f)) → (∀ f, MFO E Δ (recFds f)) →
      MFO E Δ (.ctor η s c ls ps fds recFds)
  | leaf {t : Expr ζ ℓ n} : NotRelInd E Δ t → MFO E Δ t

theorem NotRelInd.skel_eq {t T : Expr ζ ℓ n} (hl : NotRelInd E Δ t) (ht : E[Δ] ⊢ t : T) :
    skel E t = .leaf := by
  cases t with
  | ctor η s c ls ps fds recFds =>
    rw [skel]
    split
    · next hc =>
      obtain ⟨_, _, _, _, _, _, _, hT⟩ := Defeq.ctor_inv ht
      rw [hl ht hT] at hc
      cases hc
    · rfl
  | _ => rfl

/-- A constructor application at a relevant level is not definitionally equal to a leaf. -/
theorem NotRelInd.not_ctor {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} {t T : Expr ζ ℓ n}
    (hl : NotRelInd E Δ t) (hrel : Level.rel (E.get η).block.level{ls} = true)
    (hct : E[Δ] ⊢ .ctor η s c ls ps fds recFds : T) (ht : E[Δ] ⊢ t : T) : False := by
  obtain ⟨_, _, _, _, _, _, _, hT⟩ := Defeq.ctor_inv hct
  rw [hl ht hT] at hrel
  cases hrel

/-- Step (d) on the Metalean side: definitionally equal first-order values have the same
skeleton. -/
theorem MFO.skel_eq (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) {t : Expr ζ ℓ n} (h : MFO E Δ t) :
    ∀ {t' T : Expr ζ ℓ n}, MFO E Δ t' → E[Δ] ⊢ t ≡ t' : T → skel E t = skel E t' := by
  induction h with
  | @ctor ι η s c ls ps fds recFds hrel _ _ _ ihp ihf ihr =>
    intro t' T h' hd
    cases h' with
    | leaf hl' => exact (hl'.not_ctor hrel hd.left hd.right).elim
    | @ctor ι' η' s' c' ls' ps' fds' recFds' hrel' hp' hf' hr' =>
      have hB := (hE.entryWF η).block
      obtain ⟨ps₁, fds₁, rfs₁, hps₁, _, _, _, hT₁⟩ := Defeq.ctor_inv hd.left
      obtain ⟨ps₂, fds₂, rfs₂, hps₂, _, _, _, hT₂⟩ := Defeq.ctor_inv hd.right
      have hTT := TypeEq.trans (TypeEq.symm hT₁) hT₂
      obtain ⟨hι, hη, hs⟩ := TypeEq.ind_model_head_eq hE hΔ hTT
      subst hι
      cases eq_of_heq hη
      cases eq_of_heq hs
      obtain ⟨-, hls, hpp⟩ := TypeEq.ind_model_params hE hΔ hTT
      subst hls
      have hp : ∀ p, ∃ A, E[Δ] ⊢ ps p ≡ ps' p : A := fun p =>
        ⟨_, (hps₁ p).symm.trans ((hpp p).1.trans ((hpp p).2.symm.conv (hps₂ p)))⟩
      by_cases hns : (E.get η).block.IsStructure s c
      · -- a structure: one constructor, fields by the projections
        cases hns.ctor_unique c'
        have hf : ∀ f, ∃ A, E[Δ] ⊢ fds f ≡ fds' f : A := Defeq.struct_ctor_inv hE hΔ hns hd
        rw [skel, skel]
        simp only [hrel, ↓reduceIte]
        congr 1
        congr 1
        · congr 1
          · exact (funext fun p => ihp p (hp' p) (hp p).choose_spec)
          · exact (funext fun f => ihf f (hf' f) (hf f).choose_spec)
        · exact (funext fun f => hns.no_recursive.elim f)
      · have hc := Defeq.ctor_model_idx_eq hE hΔ hrel hns hd
        subst hc
        have ⟨hf, hr⟩ := Defeq.ctor_model_inv hE hΔ hrel hns hd
        rw [skel, skel]
        simp only [hrel, ↓reduceIte]
        congr 1
        congr 1
        · congr 1
          · exact (funext fun p => ihp p (hp' p) (hp p).choose_spec)
          · exact (funext fun f => ihf f (hf' f) (hf f).choose_spec)
        · exact (funext fun f => ihr f (hr' f) (hr f).choose_spec)
  | leaf hl =>
    intro t' T h' hd
    rw [hl.skel_eq hd.left]
    cases h' with
    | leaf hl' => rw [hl'.skel_eq hd.right]
    | ctor hrel' _ _ _ => exact (hl.not_ctor hrel' hd.right hd.left).elim

end FirstOrder

end EraseProof.CtorInv
