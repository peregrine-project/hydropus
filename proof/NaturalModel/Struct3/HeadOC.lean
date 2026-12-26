import NaturalModel.Struct3.FundThmX
import NaturalModel.Struct3.DefChosen
import MetaleanExt.StructSemantics.EnvPrefix

/-!
# Extension of erasure parameters along a prefix of the signatures

`ErExtendsP p Ep₀ Ep`: the erasure parameters `Ep` agree with `Ep₀` on the heads of the prefix `p`,
for constants, constructors and recursors.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams)
open CategoryTheory

universe u

variable {ζ : Sigs} {M : StructModel.{u}} {ρ : RParams}
  (S : AsmStruct M (kleene.{u} ρ))

section OCAt

variable (E : Env ζ) (H : HeadSem ζ M) (Ep : ErParams ζ) (pf : ProofOracle ζ) (A : Allow ζ)

/-- The `const` field of `OpenCasesX` at `η`. -/
def OCConst {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n}
      {ls : Fin nl → Level 0} {l : Level 0},
      E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l →
      FT E H S Ep pf A Γ (E.get η).constType{ls}.wkClosed (E.get η).constType{ls}.wkClosed (.sort l) →
      FT E H S Ep pf A Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed

/-- The `delta` field of `OpenCasesX` at `η`. -/
def OCDelta {nlevels : Nat} (η : Head ζ (.const .def nlevels)) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {ls u},
      E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u →
      FT E H S Ep pf A Γ (E.get η).defValue{ls}.wkClosed (E.get η).defValue{ls}.wkClosed
        (E.get η).constType{ls}.wkClosed →
      FT E H S Ep pf A Γ (.const η ls) (E.get η).defValue{ls}.wkClosed (E.get η).constType{ls}.wkClosed

/-- The `ctor` field of `OpenCasesX` at `η`. -/
def OCCtor {ι : IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n}
      {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂}
      {fieldLevels : Fin (ι.ctors s c).nfields → Level 0}
      {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level 0},
      E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
        .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) →
      (∀ p, FT E H S Ep pf A Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
      (∀ f, FT E H S Ep pf A Γ (fds₁ f) (fds₂ f)
        ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
      (∀ f, FT E H S Ep pf A Γ (recFds₁ f) (recFds₂ f)
        ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
          (Fin.append ps₁ fds₁))) →
      (∀ f, FT E H S Ep pf A Γ (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f)
        (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f) (.sort (fieldLevels f))) →
      (∀ f, FT E H S Ep pf A Γ (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f)
        (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f)
        (.sort (recFieldLevels f))) →
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
      (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
        ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
      (∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
        ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
          (Fin.append ps₁ fds₁))) →
      FT E H S Ep pf A Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
        (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))

/-- The `recr` field of `OpenCasesX` at `η`. -/
def OCRecr {ι : IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n}
      {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
      (E.get η).block.RecAllowed l →
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
      (∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s : (E.get η).block.motiveType η ls ps₁ l s) →
      (∀ s c, E[Γ] ⊢ mins₁ s c ≡ mins₂ s c : (E.get η).block.caseFnType η ls ps₁ ms₁ s c) →
      (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
      E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ →
      E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ :
        .sort l →
      (∀ p, FT E H S Ep pf A Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
      (∀ s, FT E H S Ep pf A Γ (ms₁ s) (ms₂ s) ((E.get η).block.motiveType η ls ps₁ l s)) →
      (∀ s c, FT E H S Ep pf A Γ (mins₁ s c) (mins₂ s c)
        ((E.get η).block.caseFnType η ls ps₁ ms₁ s c)) →
      (∀ i, FT E H S Ep pf A Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
      FT E H S Ep pf A Γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
      FT E H S Ep pf A Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
        (Inductive.motiveResult (ms₁ s) is₁ maj₁)

/-- The `quotMk` field of `OpenCasesX` at `η`. -/
def OCQuotMk (η : Head ζ .quot) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {l α₁ α₂ r₁ r₂ a₁ a₂},
      E[Γ] ⊢ α₁ ≡ α₂ : .sort l → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ → E[Γ] ⊢ a₁ ≡ a₂ : α₁ →
      FT E H S Ep pf A Γ α₁ α₂ (.sort l) → FT E H S Ep pf A Γ a₁ a₂ α₁ →
      FT E H S Ep pf A Γ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) (.quot η l α₁ r₁)

/-- The `quotLift` field of `OpenCasesX` at `η`. -/
def OCQuotLift (η : Head ζ .quot) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n}
      {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂},
      E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁ → E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ → E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂ →
      E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk →
      E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁ →
      E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
      FT E H S Ep pf A Γ β₁ β₂ (.sort l₂) → FT E H S Ep pf A Γ f₁ f₂ (.forallE α₁ β₁.wk) →
      FT E H S Ep pf A Γ a₁ a₂ (.quot η l₁ α₁ r₁) →
      FT E H S Ep pf A Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) β₁

/-- **The fields of `OpenCasesX` at one head.** -/
def OCAt : {sig : Sig} → Head ζ sig → Prop
  | .const kind _, η => OCConst S E H Ep pf A η ∧
      ∀ h : kind = .def, OCDelta S E H Ep pf A (h ▸ η)
  | .inductive _, η => OCCtor S E H Ep pf A η ∧ OCRecr S E H Ep pf A η
  | .quot, η => OCQuotMk S E H Ep pf A η ∧ OCQuotLift S E H Ep pf A η

/-- **`OpenCasesX` from its fields at every head.** -/
theorem openCasesX_of_OCAt (h : ∀ {sig : Sig} (θ : Head ζ sig), OCAt S E H Ep pf A θ) :
    OpenCasesX E H S Ep pf A where
  const {_ _ _ _ η} := (h η).1
  ctor {_ _ _ η} := (h η).1
  recr {_ _ _ η} := (h η).2
  quotMk {_ _ η} := (h η).1
  quotLift {_ _ η} := (h η).2
  delta {_ _ _ η} := (h η).2 rfl

end OCAt

/-! ## Extensions -/

/-- `Ep` agrees with `Ep₀` on the heads of the prefix `p`. -/
structure ErExtendsP {ζ₀ ζ : Sigs} (p : ζ₀ ⟶ ζ) (Ep₀ : ErParams ζ₀) (Ep : ErParams ζ) : Prop where
  cst : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₀ (.const kind nl)), Ep.cst (η.map p) = Ep₀.cst η
  ctor : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)) s c args,
    Ep.ctor (η.map p) s c args = Ep₀.ctor η s c args
  recr : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)) s xs m,
    Ep.recr (η.map p) s xs m = Ep₀.recr η s xs m

theorem ErExtendsP.refl (Ep : ErParams ζ) : ErExtendsP (𝟙 ζ) Ep Ep :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A head of `E` read through the step to `E.snoc entry` and a prefix of an extension. -/
theorem map_trans_step {sig₁ : Sig} {ζ' : Sigs} (q : Sigs.Prefix (ζ.snoc sig₁) ζ') {sig : Sig}
    (θ : Head ζ sig) : θ.map (Sigs.Prefix.trans (.step .refl) q) = θ.there.map q := by
  induction q with
  | refl => rfl
  | step q ih => exact congrArg Head.there ih

/-- The prefix of `E` in an extension of `E.snoc entry`. -/
def preStep {sig₁ : Sig} {entry : Entry ζ sig₁} {E : Env ζ} {ζ' : Sigs} {E' : Env ζ'}
    (pre : (E.snoc entry).as ⟶ E'.as) : E.as ⟶ E'.as :=
  Env.Prefix.trans (Env.Prefix.step Env.Prefix.refl : Env.Prefix E (E.snoc entry)) pre

theorem sigs_trans_step {sig₁ : Sig} {entry : Entry ζ sig₁} {E : Env ζ} {ζ' : Sigs} {E' : Env ζ'}
    (pre : (E.snoc entry).as ⟶ E'.as) :
    (preStep pre).sigs =
      Sigs.Prefix.trans (.step .refl) pre.sigs :=
  Env.forget.map_comp (X := E.as) (Y := (E.snoc entry).as) (Z := E'.as)
    (Env.Prefix.step Env.Prefix.refl) pre

theorem extendsP_trans_step {sig₁ : Sig} {entry : Entry ζ sig₁} {E : Env ζ} {ζ' : Sigs}
    {E' : Env ζ'} (pre : (E.snoc entry).as ⟶ E'.as) {H : HeadSem ζ M} {H₂ : HeadSem (ζ.snoc sig₁) M}
    {H' : HeadSem ζ' M} (hX : H.Extends H₂) (hX' : H₂.ExtendsP pre.sigs H') :
    H.ExtendsP (preStep pre).sigs
      H' where
  const η := by rw [sigs_trans_step, map_trans_step]; exact (hX'.const _).trans (hX.const η)
  ind η := by rw [sigs_trans_step, map_trans_step]; exact (hX'.ind _).trans (hX.ind η)
  ctor η := by rw [sigs_trans_step, map_trans_step]; exact (hX'.ctor _).trans (hX.ctor η)
  recr η := by rw [sigs_trans_step, map_trans_step]; exact (hX'.recr _).trans (hX.recr η)
  quot η := by rw [sigs_trans_step, map_trans_step]; exact (hX'.quot _).trans (hX.quot η)
  quotMk η := by rw [sigs_trans_step, map_trans_step]; exact (hX'.quotMk _).trans (hX.quotMk η)
  quotLift η := by rw [sigs_trans_step, map_trans_step]; exact (hX'.quotLift _).trans (hX.quotLift η)
  quotInd η := by rw [sigs_trans_step, map_trans_step]; exact (hX'.quotInd _).trans (hX.quotInd η)

theorem erExtendsP_trans_step {sig₁ : Sig} {entry : Entry ζ sig₁} {E : Env ζ} {ζ' : Sigs}
    {E' : Env ζ'} (pre : (E.snoc entry).as ⟶ E'.as) {Ep : ErParams ζ} {Ep₂ : ErParams (ζ.snoc sig₁)}
    {Ep' : ErParams ζ'} (hX : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep₂)
    (hX' : ErExtendsP pre.sigs Ep₂ Ep') :
    ErExtendsP (preStep pre).sigs
      Ep Ep' where
  cst η := by rw [sigs_trans_step, map_trans_step]; exact (hX'.cst _).trans (hX.cst η)
  ctor η s c args := by
    rw [sigs_trans_step, map_trans_step]; exact (hX'.ctor _ s c args).trans (hX.ctor η s c args)
  recr η s xs m := by
    rw [sigs_trans_step, map_trans_step]; exact (hX'.recr _ s xs m).trans (hX.recr η s xs m)

/-! ## Certificates of heads -/

/-- **The fields of `OpenCasesX` at the image of `θ` in every extension of `E`.** -/
def HeadOC (E : Env ζ) (H : HeadSem ζ M) (Ep : ErParams ζ) {sig : Sig} (θ : Head ζ sig) : Prop :=
  ∀ {ζ' : Sigs} (E' : Env ζ') (H' : HeadSem ζ' M) (Ep' : ErParams ζ') (A' : Allow ζ')
    (pre : E.as ⟶ E'.as), H.ExtendsP pre.sigs H' → ErExtendsP pre.sigs Ep Ep' → EnvWF E' →
    HeadSound E' M H' ν0 → OCAt S E' H' Ep' (canonPf E') A' (θ.map pre.sigs)

/-- **`OpenCasesX` of an environment from certificates of all its heads.** -/
theorem openCasesX_of_headOC {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} (hE : EnvWF E)
    (HS : HeadSound E M H ν0) (h : ∀ {sig : Sig} (θ : Head ζ sig), HeadOC S E H Ep θ) (A : Allow ζ) :
    OpenCasesX E H S Ep (canonPf E) A :=
  openCasesX_of_OCAt S E H Ep _ A fun θ =>
    h θ E H Ep A (𝟙 E.as) (HeadSem.ExtendsP.refl H) (ErExtendsP.refl Ep) hE HS

/-- **Certificates move along `E.snoc entry`**: a head of `E` keeps its certificate in
`E.snoc entry`, for head values and an erasure that extend those of `E`. -/
theorem headOC_there {sig₁ : Sig} {E : Env ζ} {entry : Entry ζ sig₁} {H : HeadSem ζ M}
    {H₂ : HeadSem (ζ.snoc sig₁) M} {Ep : ErParams ζ} {Ep₂ : ErParams (ζ.snoc sig₁)}
    (hX : H.Extends H₂) (hEp : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep₂) {sig : Sig}
    {θ : Head ζ sig} (h : HeadOC S E H Ep θ) : HeadOC S (E.snoc entry) H₂ Ep₂ θ.there := by
  intro ζ' E' H' Ep' A' pre hX' hEp' hE' HS'
  have C := h E' H' Ep' A' (preStep pre) (extendsP_trans_step pre hX hX') (erExtendsP_trans_step pre hEp hEp')
    hE' HS'
  rw [sigs_trans_step, map_trans_step] at C
  exact C

/-! ## Definitions -/

/-- **`DefRealC` moves along a prefix**: the type and the body of the definition have the same
values in every extension (`den_map`), and the levels of the type agree (`Defeq.uniqTy`). -/
theorem defRealC_map {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} (hE : EnvWF E) {nl : Nat}
    {η : Head ζ (.const .def nl)} (hD : DefRealC E H S Ep η) {ζ' : Sigs} {E' : Env ζ'}
    {H' : HeadSem ζ' M} {Ep' : ErParams ζ'} (pre : E.as ⟶ E'.as) (hX : H.ExtendsP pre.sigs H')
    (hEp : ErExtendsP pre.sigs Ep Ep') (hE' : EnvWF E') :
    DefRealC E' H' S Ep' (η.map pre.sigs) := by
  intro ls u hT hu
  have hget := Env.get_map pre η
  rw [hget, Entry.constType_map', ← Expr.map_instL] at hT
  rw [hget, Entry.constType_map', Entry.defValue_map', ← Expr.map_instL, ← Expr.map_instL,
    hEp.cst]
  obtain ⟨u₀, hT0⟩ := (hE.entryWF η).type
  have hT0ls : E[.nil] ⊢ (E.get η).constType{ls} : .sort (u₀{ls}) := by
    simpa using hT0.instLevel ls
  have hV : E[.nil] ⊢ (E.get η).defValue{ls} : (E.get η).constType{ls} :=
    ((hE.entryWF η).value).instLevel ls
  have hTm : E'[.nil] ⊢ ((E.get η).constType{ls}).map pre.sigs : .sort (u₀{ls}) :=
    Defeq.map pre hT0ls
  have heq := TypeEq.sort_inj hE' .nil (Defeq.uniqTy hE' .nil hT hTm)
  subst heq
  have C := hD ls _ hT0ls hu
  have e1 := den_map (ν := ν0) pre hX hE' (Γ := .nil) .nil hT0ls Fin.elim0
  have e2 := den_map (ν := ν0) pre hX hE' (Γ := .nil) .nil hV Fin.elim0
  change den E' M H' ν0 .nil (((E.get η).constType{ls}).map pre.sigs) Fin.elim0 = _ at e1
  change den E' M H' ν0 .nil (((E.get η).defValue{ls}).map pre.sigs) Fin.elim0 = _ at e2
  rw [e1, e2]
  exact C

/-- **The certificate of a definition** realised by a chosen closed term (`DefRealC`). -/
theorem headOC_defC {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} (hE : EnvWF E) {nl : Nat}
    {η : Head ζ (.const .def nl)} (hcl : closedn 0 (Ep.cst η) = true) (hD : DefRealC E H S Ep η) :
    HeadOC S E H Ep η := by
  intro ζ' E' H' Ep' A' pre hX hEp hE' HS'
  have hD' := defRealC_map S hE hD pre hX hEp hE'
  have hcl' : closedn 0 (Ep'.cst (η.map pre.sigs)) = true := by rw [hEp.cst]; exact hcl
  have R := fun (ls : Fin nl → Level 0) {n : Nat} {Γ : Ctx ζ' 0 0 n} (hΓ : E'[Γ] ⊢ ok) =>
    real_const_defC (pf := canonPf E') hE' HS' (canonPf_ok hE') hcl' hD' ls hΓ
  refine ⟨fun {_ _ ls _} _ _ hΓ => ⟨fun _ => R ls hΓ, fun _ => R ls hΓ⟩, fun h => ?_⟩
  cases h
  exact fun {_ _ ls _} _ ihv hΓ => ⟨fun _ => R ls hΓ, (ihv hΓ).1⟩

/-- **`DefRealC` of a monomorphic definition from the realisation of its body** in the prefix,
when the erasure of the constant is the erasure of the body. -/
theorem defRealC_snoc_of_real {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} {pf : ProofOracle ζ}
    {T b : Expr ζ 0 0} {Ep₂ : ErParams (ζ.snoc (.const .def 0))}
    (hE₂ : EnvWF (E.snoc (.def T b))) (hcst : Ep₂.cst .here = erS Ep pf .nil b)
    (hcl : closedn 0 (erS Ep pf .nil b) = true) (hb : Real E H S Ep pf .nil b T) :
    DefRealC (E.snoc (.def T b)) (H.snoc (defSem E M H b)) S Ep₂ .here := by
  intro ls u _ _
  obtain rfl : ls = (fun p : Fin 0 => (Level.param p : Level 0)) := funext fun i => i.elim0
  have hEW := entryWF_of_snoc hE₂
  obtain ⟨_, hTb⟩ := hEW.type
  have hbb : E[.nil] ⊢ b : T := hEW.value
  have C := hb Fin.elim0 List.nil rfl
  rw [NaturalModel.SetModel.Real.substl_closed _ _ hcl] at C
  rw [hcst, Expr.instL_param, Expr.instL_param]
  change Comp S (M.decode (den (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0 .nil
      ((Entry.def T b).map stepP).constType Fin.elim0))
    (den (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0 .nil
      ((Entry.def T b).map stepP).defValue Fin.elim0) _
  rw [Entry.constType_map', Entry.defValue_map', den_snoc_closed hE₂ (H.extends_snoc _) hTb]
  exact (den_snoc_closed hE₂ (H.extends_snoc _) hbb ν0).symm ▸ C

end NaturalModel.Struct3
