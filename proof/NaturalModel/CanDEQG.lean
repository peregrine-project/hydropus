import NaturalModel.CanDEQ
import NaturalModel.CanIndOpen3

open Metalean.OldSet

/-!
# Environments of definitions, `Eq` blocks, quotients and glued blocks

`DEQG`: the class `DEQ` extended by inductive blocks whose recursive fields have arity
`0` (signature different from `Eq.sig`). For such an environment and a glued interpretation
(`CEQModel` for definitions, `Eq` and quotients; `GlueBlocksNE` for the other blocks; `ZRules`),
the closure conditions of the fundamental lemma hold (`copenImg_of_constG`): constructors and
recursors of the glued blocks by `cr_indCtor`, `cr_indRecrX` along the prefixes (`img_glueCtor`,
`img_glueRecr`), then the `Eq` and quotient heads, and the constants by induction over the prefixes (`deqg_constOK`, as
`ceq_constOK`). The canonicity theorems then hold with hypotheses on the interpretation only.
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Definitions, `Eq` blocks, quotients and blocks with recursive fields of arity `0`. -/
inductive DEQG : {ζ : Sigs} → Env ζ → Prop
  | nil : DEQG .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : DEQG E → DEQG (E.snoc (.def t e))
  | eq {ζ : Sigs} {E : Env ζ} : DEQG E → DEQG (E.snoc (.inductive Eq.block))
  | quot {ζ : Sigs} {E : Env ζ} (η : Head ζ (.inductive Eq.sig)) : DEQG E → DEQG (E.snoc (.quot η))
  | glue {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (h0 : ∀ s c f, (ι.ctors s c).recursiveArity f = 0) : DEQG E → DEQG (E.snoc (.inductive I))

namespace DEQG

variable {ζ : Sigs} {E : Env ζ}

theorem kind (h : DEQG E) {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) :
    kind = .def := by
  induction h with
  | nil => nomatch η
  | «def» _ ih => cases η with
    | here => rfl
    | there η => exact ih η
  | eq _ ih => cases η with
    | there η => exact ih η
  | quot _ _ ih => cases η with
    | there η => exact ih η
  | glue _ _ _ ih => cases η with
    | there η => exact ih η

theorem eqBlock (h : DEQG E) (η : Head ζ (.inductive Eq.sig)) : (E.get η).block = Eq.block := by
  induction h with
  | nil => nomatch η
  | «def» _ ih => cases η with
    | there η => show ((_ : Entry _ _).map _).block = _; rw [Entry.block_map, ih η]; simp
  | eq _ ih => cases η with
    | here => show ((Entry.inductive _).map _).block = _; rw [Entry.block_map]; simp [Entry.block]
    | there η => show ((_ : Entry _ _).map _).block = _; rw [Entry.block_map, ih η]; simp
  | quot _ _ ih => cases η with
    | there η => show ((_ : Entry _ _).map _).block = _; rw [Entry.block_map, ih η]; simp
  | glue hne _ _ ih => cases η with
    | here => exact absurd rfl hne
    | there η => show ((_ : Entry _ _).map _).block = _; rw [Entry.block_map, ih η]; simp

theorem arity0 (h : DEQG E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    ∀ s c f, (ι.ctors s c).recursiveArity f = 0 := by
  induction h with
  | nil => nomatch η
  | «def» _ ih => cases η with
    | there η => exact ih η
  | eq _ ih => cases η with
    | here => exact absurd rfl hne
    | there η => exact ih η
  | quot _ _ ih => cases η with
    | there η => exact ih η
  | glue _ h0 _ ih => cases η with
    | here => exact h0
    | there η => exact ih η

end DEQG

/-- The glued interpretation of the blocks other than `Eq`. -/
structure GlueBlocksNE {ζ : Sigs} (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u}) : Prop where
  atoms : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ι ≠ Eq.sig → GlueAtoms E ε ι η
  fib : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ι ≠ Eq.sig →
    ∀ ls : Fin ι.nlevels → Level 0, GlueFib E ε ι η ls
  motive : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ι ≠ Eq.sig →
    ∀ ls : Fin ι.nlevels → Level 0, MotiveLaw E ε ι η ls

section Img

variable {ζ ζ₁ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {ε : Atom ζ 0 → ZFSet.{u}} (pre : E₁.as ⟶ E.as)

theorem block_map_get {ι : IndSig} (η : Head ζ₁ (.inductive ι)) :
    (E.get (η.map pre.sigs)).block = (E₁.get η).block.map pre.sigs := by
  rw [Env.get_map, Entry.block_map]

theorem ctors_map_get {ι : IndSig} (η : Head ζ₁ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) :
    ((E₁.get η).block.ctors s c).map pre.sigs = (E.get (η.map pre.sigs)).block.ctors s c := by
  rw [block_map_get pre η]
  rfl

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E) (hD : DEQG E) (hG : GlueBlocksNE E ε)
include hrule hE hD hG

theorem img_glueCtor {n : Nat} {Γ : Ctx ζ₁ 0 0 n} {ι : IndSig} (hne : ι ≠ Eq.sig)
    {η : Head ζ₁ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₁ 0 n}
    {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ₁ 0 n}
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ₁ 0 n}
    {fieldLevels : Fin (ι.ctors s c).nfields → Level 0}
    {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level 0}
    (h0 : ∀ p, (E₁[Γ] ⊢ ps₁ p ≡ ps₂ p : (E₁.get η).block.paramType ls ps₁ p) ∧
      CMotMap E ε pre Γ (ps₁ p) (ps₂ p) ((E₁.get η).block.paramType ls ps₁ p))
    (h1 : ∀ f, (E₁[Γ] ⊢ fds₁ f ≡ fds₂ f : (((E₁.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) ∧
      CMotMap E ε pre Γ (fds₁ f) (fds₂ f) ((((E₁.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))))
    (h2 : ∀ f, (E₁[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
        (((E₁.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) ∧
      CMotMap E ε pre Γ (recFds₁ f) (recFds₂ f)
        ((((E₁.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)))
    (h3 : ∀ f, (E₁[Γ] ⊢ ((E₁.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡
        ((E₁.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f)) ∧
      CMotMap E ε pre Γ (((E₁.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f)
        (((E₁.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f) (.sort (fieldLevels f)))
    (h4 : ∀ f, (E₁[Γ] ⊢ ((E₁.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡
        ((E₁.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f : .sort (recFieldLevels f)) ∧
      CMotMap E ε pre Γ (((E₁.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f)
        (((E₁.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f) (.sort (recFieldLevels f)))
    (h5 : (E₁[Γ] ⊢ .ind η s ls ps₁ (((E₁.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡
        .ind η s ls ps₂ (((E₁.get η).block.ctors s c).targetIndex ls ps₂ fds₂) :
          .sort (E₁.get η).block.level{ls}) ∧
      CMotMap E ε pre Γ (.ind η s ls ps₁ (((E₁.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
        (.ind η s ls ps₂ (((E₁.get η).block.ctors s c).targetIndex ls ps₂ fds₂))
        (.sort (E₁.get η).block.level{ls})) :
    CMotMap E ε pre Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E₁.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  have D := Defeq.map pre (Defeq.ctorDF (fun p => (h0 p).1) (fun f => (h1 f).1)
    (fun f => (h2 f).1) (fun f => (h3 f).1) (fun f => (h4 f).1) h5.1)
  have hc := ctors_map_get pre η s c
  have e1 : ∀ f, (((E₁.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f).map pre.sigs =
      ((E.get (η.map pre.sigs)).block.ctors s c).ordinaryFieldExpr ls (fun i => (ps₁ i).map pre.sigs)
        (fun i => (fds₁ i).map pre.sigs) f := fun f => by
    rw [Ctor.ordinaryFieldExpr_map, hc]
  have e2 : ∀ f, (((E₁.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f).map pre.sigs =
      ((E.get (η.map pre.sigs)).block.ctors s c).recursiveFieldExpr (η.map pre.sigs) ls
        (fun i => (ps₁ i).map pre.sigs) (fun i => (fds₁ i).map pre.sigs) f := fun f => by
    rw [Ctor.recursiveFieldExpr_map, hc]
  have e3 : (fun i => (((E₁.get η).block.ctors s c).targetIndex ls ps₁ fds₁ i).map pre.sigs) =
      ((E.get (η.map pre.sigs)).block.ctors s c).targetIndex ls (fun i => (ps₁ i).map pre.sigs)
        (fun i => (fds₁ i).map pre.sigs) := by
    funext i
    rw [Ctor.targetIndex_map, hc]
  have D' : E[Γ.map pre.sigs] ⊢ .ctor (η.map pre.sigs) s c ls (fun i => (ps₁ i).map pre.sigs)
      (fun i => (fds₁ i).map pre.sigs) (fun i => (recFds₁ i).map pre.sigs) ≡
      (Expr.ctor η s c ls ps₂ fds₂ recFds₂).map pre.sigs :
      .ind (η.map pre.sigs) s ls (fun i => (ps₁ i).map pre.sigs)
        (((E.get (η.map pre.sigs)).block.ctors s c).targetIndex ls (fun i => (ps₁ i).map pre.sigs)
          (fun i => (fds₁ i).map pre.sigs)) := by
    rw [← e3]
    exact D
  have hrfds := fun f => by
    have := Defeq.map pre (h2 f).1.left
    change E[Γ.map pre.sigs] ⊢ _ : ((((E₁.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f).map
      pre.sigs) at this
    rw [e2] at this
    exact this
  have hrty := fun f => by
    have := Defeq.map pre (h4 f).1.left
    rw [e2] at this
    exact this
  have hfty := fun f => by
    have := Defeq.map pre (h3 f).1.left
    rw [e1] at this
    exact this
  have ifds := fun f => by
    have := (h1 f).2.1
    unfold CMotMap at this
    change CJ E ε _ _ ((((E₁.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f).map pre.sigs) at this
    rw [e1] at this
    exact this
  have irfds := fun f => by
    have := (h2 f).2.1
    unfold CMotMap at this
    change CJ E ε _ _ ((((E₁.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f).map
      pre.sigs) at this
    rw [e2] at this
    exact this
  have r := cr_indCtor ls hrule hE (hG.atoms (η.map pre.sigs) hne) (hD.arity0 (η.map pre.sigs) hne)
    D' hrfds hrty hfty ifds irfds
  unfold CMotMap
  change CMot E ε _ _ _ (.ind (η.map pre.sigs) s ls (fun i => (ps₁ i).map pre.sigs)
    (fun i => (((E₁.get η).block.ctors s c).targetIndex ls ps₁ fds₁ i).map pre.sigs))
  rw [e3]
  exact r

theorem img_glueRecr {n : Nat} {Γ : Ctx ζ₁ 0 0 n} {ι : IndSig} (hne : ι ≠ Eq.sig)
    {η : Head ζ₁ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ₁ 0 n} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₁ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₁ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₁ 0 n} {maj₁ maj₂ : Expr ζ₁ 0 n}
    (hall : (E₁.get η).block.RecAllowed l)
    (hps : ∀ p, (E₁[Γ] ⊢ ps₁ p ≡ ps₂ p : (E₁.get η).block.paramType ls ps₁ p) ∧
      CMotMap E ε pre Γ (ps₁ p) (ps₂ p) ((E₁.get η).block.paramType ls ps₁ p))
    (hms : ∀ s, (E₁[Γ] ⊢ ms₁ s ≡ ms₂ s : (E₁.get η).block.motiveType η ls ps₁ l s) ∧
      CMotMap E ε pre Γ (ms₁ s) (ms₂ s) ((E₁.get η).block.motiveType η ls ps₁ l s))
    (hmins : ∀ s c, (E₁[Γ] ⊢ mins₁ s c ≡ mins₂ s c :
        (E₁.get η).block.caseFnType η ls ps₁ ms₁ s c) ∧
      CMotMap E ε pre Γ (mins₁ s c) (mins₂ s c) ((E₁.get η).block.caseFnType η ls ps₁ ms₁ s c))
    (his : ∀ i, (E₁[Γ] ⊢ is₁ i ≡ is₂ i : (E₁.get η).block.indexType ls s ps₁ is₁ i) ∧
      CMotMap E ε pre Γ (is₁ i) (is₂ i) ((E₁.get η).block.indexType ls s ps₁ is₁ i))
    (hmaj : (E₁[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁) ∧
      CMotMap E ε pre Γ maj₁ maj₂ (.ind η s ls ps₁ is₁))
    (hres : (E₁[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
        Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l) ∧
      CMotMap E ε pre Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
        (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) :
    CMotMap E ε pre Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  have hb := block_map_get pre η
  have hall' : (E.get (η.map pre.sigs)).block.RecAllowed l := by
    rw [hb]; exact (Inductive.recAllowed_map _ pre.sigs l).mpr hall
  have dps := fun p => by
    have := Defeq.map pre (hps p).1
    rw [Inductive.paramType_map, ← hb] at this
    exact this
  have dms := fun s => by
    have := Defeq.map pre (hms s).1
    rw [Inductive.motiveType_map, ← hb] at this
    exact this
  have dmins := fun s c => by
    have := Defeq.map pre (hmins s c).1
    rw [Inductive.caseFnType_map, ← hb] at this
    exact this
  have dis := fun i => by
    have := Defeq.map pre (his i).1
    rw [Inductive.indexType_map, ← hb] at this
    exact this
  have dres := Defeq.map pre hres.1
  rw [Inductive.motiveResult_map, Inductive.motiveResult_map] at dres
  have imins := fun s c => by
    have := (hmins s c).2.1
    unfold CMotMap at this
    rw [Inductive.caseFnType_map, ← hb] at this
    exact this
  have r := cr_indRecrX hrule hE (hG.atoms (η.map pre.sigs) hne) (hG.fib (η.map pre.sigs) hne ls)
    (hG.motive (η.map pre.sigs) hne ls) (hD.arity0 (η.map pre.sigs) hne) hall' dps dms dmins dis
    (Defeq.map pre hmaj.1) dres imins hmaj.2.1
  unfold CMotMap
  rw [Inductive.motiveResult_map]
  exact r

end Img

/-! ## `Eq` heads and the closure conditions along a prefix, for `DEQG` -/

section ImgEq

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}
variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E) (hM : CEQModel E (𝟙 E.as) ε)
include hrule hE hM

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as)

theorem img_eqCtorG (hD₁ : DEQG E₁) {n : Nat} {Γ : Ctx ζ₁ 0 0 n} {ι : IndSig} (hι : ι = Eq.sig)
    {η : Head ζ₁ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₁ 0 n}
    {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ₁ 0 n}
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ₁ 0 n}
    (D : E₁[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (((E₁.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
    (d0 : ∀ p, E₁[Γ] ⊢ ps₁ p ≡ ps₂ p : (E₁.get η).block.paramType ls ps₁ p) :
    CMotMap E ε pre Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E₁.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  subst hι
  obtain rfl := Fin.eq_zero s
  obtain rfl := Fin.eq_zero c
  have hB := hD₁.eqBlock η
  have htgt : ((E₁.get η).block.ctors 0 0).targetIndex ls ps₁ fds₁ = ![ps₁ 1] := by
    rw [hB]
    funext i
    fin_cases i
    simp! [Ctor.targetIndex, Eq.ctorDecl]
  have hp : E₁[Γ] ⊢ ps₁ 1 : ps₁ 0 := by
    have := (d0 1).left
    rw [hB] at this
    simpa! [Inductive.paramType] using this
  rw [htgt] at D ⊢
  have hv : (fun i => (![ps₁ 1] i).map pre.sigs) = ![(ps₁ 1).map pre.sigs] := by
    funext i; fin_cases i; rfl
  have DM : E[Γ.map pre.sigs] ⊢ .ctor (η.map pre.sigs) 0 0 ls (fun i => (ps₁ i).map pre.sigs)
      (fun i => (fds₁ i).map pre.sigs) (fun i => (recFds₁ i).map pre.sigs) ≡
      (Expr.ctor η 0 0 ls ps₂ fds₂ recFds₂).map pre.sigs :
      .ind (η.map pre.sigs) 0 ls (fun i => (ps₁ i).map pre.sigs) ![(ps₁ 1).map pre.sigs] := by
    have := Defeq.map pre D
    change E[Γ.map pre.sigs] ⊢ _ ≡ _ : .ind (η.map pre.sigs) 0 ls (fun i => (ps₁ i).map pre.sigs)
      (fun i => (![ps₁ 1] i).map pre.sigs) at this
    rwa [hv] at this
  have r := cr_eqCtor hrule hE (hM.eqAtoms (η.map pre.sigs)) DM (Defeq.map pre hp)
  unfold CMotMap
  change CMot E ε _ _ _ (.ind (η.map pre.sigs) 0 ls (fun i => (ps₁ i).map pre.sigs)
    (fun i => (![ps₁ 1] i).map pre.sigs))
  rw [hv]
  exact r

theorem img_eqRecrG (hD₁ : DEQG E₁) {n : Nat} {Γ : Ctx ζ₁ 0 0 n} {ι : IndSig} (hι : ι = Eq.sig)
    {η : Head ζ₁ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ₁ 0 n} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₁ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₁ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₁ 0 n} {maj₁ maj₂ : Expr ζ₁ 0 n}
    (hall : (E₁.get η).block.RecAllowed l)
    (hps : ∀ p, (E₁[Γ] ⊢ ps₁ p ≡ ps₂ p : (E₁.get η).block.paramType ls ps₁ p) ∧
      CMotMap E ε pre Γ (ps₁ p) (ps₂ p) ((E₁.get η).block.paramType ls ps₁ p))
    (hms : ∀ s, (E₁[Γ] ⊢ ms₁ s ≡ ms₂ s : (E₁.get η).block.motiveType η ls ps₁ l s) ∧
      CMotMap E ε pre Γ (ms₁ s) (ms₂ s) ((E₁.get η).block.motiveType η ls ps₁ l s))
    (hmins : ∀ s c, (E₁[Γ] ⊢ mins₁ s c ≡ mins₂ s c :
        (E₁.get η).block.caseFnType η ls ps₁ ms₁ s c) ∧
      CMotMap E ε pre Γ (mins₁ s c) (mins₂ s c) ((E₁.get η).block.caseFnType η ls ps₁ ms₁ s c))
    (his : ∀ i, (E₁[Γ] ⊢ is₁ i ≡ is₂ i : (E₁.get η).block.indexType ls s ps₁ is₁ i) ∧
      CMotMap E ε pre Γ (is₁ i) (is₂ i) ((E₁.get η).block.indexType ls s ps₁ is₁ i))
    (hmaj : (E₁[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁) ∧
      CMotMap E ε pre Γ maj₁ maj₂ (.ind η s ls ps₁ is₁))
    (hres : (E₁[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
        Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l) ∧
      CMotMap E ε pre Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
        (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) :
    CMotMap E ε pre Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  subst hι
  obtain rfl := Fin.eq_zero s
  have hB₁ := hD₁.eqBlock η
  have hBf : (E.get (η.map pre.sigs)).block = Eq.block := by
    rw [Env.get_map, Entry.block_map, hB₁, Eq.block_map]
  have hall' : (E.get (η.map pre.sigs)).block.RecAllowed l := by
    rw [hB₁] at hall
    have := (Inductive.recAllowed_map Eq.block pre.sigs l).mpr hall
    rwa [Eq.block_map, ← hBf] at this
  have dps : ∀ p, E[Γ.map pre.sigs] ⊢ (ps₁ p).map pre.sigs ≡ (ps₂ p).map pre.sigs :
      (E.get (η.map pre.sigs)).block.paramType ls (fun i => (ps₁ i).map pre.sigs) p := fun p => by
    have := Defeq.map pre (hps p).1
    rw [hB₁, Inductive.paramType_map, Eq.block_map, ← hBf] at this
    exact this
  have dms : ∀ s, E[Γ.map pre.sigs] ⊢ (ms₁ s).map pre.sigs ≡ (ms₂ s).map pre.sigs :
      (E.get (η.map pre.sigs)).block.motiveType (η.map pre.sigs) ls
        (fun i => (ps₁ i).map pre.sigs) l s := fun s => by
    have := Defeq.map pre (hms s).1
    rw [hB₁, Inductive.motiveType_map, Eq.block_map, ← hBf] at this
    exact this
  have dmins : ∀ s c, E[Γ.map pre.sigs] ⊢ (mins₁ s c).map pre.sigs ≡ (mins₂ s c).map pre.sigs :
      (E.get (η.map pre.sigs)).block.caseFnType (η.map pre.sigs) ls
        (fun i => (ps₁ i).map pre.sigs) (fun s => (ms₁ s).map pre.sigs) s c := fun s c => by
    have := Defeq.map pre (hmins s c).1
    rw [hB₁, Inductive.caseFnType_map, Eq.block_map, ← hBf] at this
    exact this
  have dis : ∀ i, E[Γ.map pre.sigs] ⊢ (is₁ i).map pre.sigs ≡ (is₂ i).map pre.sigs :
      (E.get (η.map pre.sigs)).block.indexType ls 0 (fun i => (ps₁ i).map pre.sigs)
        (fun i => (is₁ i).map pre.sigs) i := fun i => by
    have := Defeq.map pre (his i).1
    rw [hB₁, Inductive.indexType_map, Eq.block_map, ← hBf] at this
    exact this
  have dres := Defeq.map pre hres.1
  rw [Inductive.motiveResult_map, Inductive.motiveResult_map] at dres
  have imins : CJ E ε (Γ.map pre.sigs) ((mins₁ 0 0).map pre.sigs)
      ((E.get (η.map pre.sigs)).block.caseFnType (η.map pre.sigs) ls
        (fun i => (ps₁ i).map pre.sigs) (fun s => (ms₁ s).map pre.sigs) 0 0) := by
    have := (hmins 0 0).2.1
    unfold CMotMap at this
    rw [hB₁, Inductive.caseFnType_map, Eq.block_map, ← hBf] at this
    exact this
  have r := cr_eqRecr hrule hE (hM.eqAtoms (η.map pre.sigs)) hBf hall' dps dms dmins dis
    (Defeq.map pre hmaj.1) dres imins hmaj.2.1
  unfold CMotMap
  rw [Inductive.motiveResult_map]
  exact r

variable (hD : DEQG E) (hG : GlueBlocksNE E ε)
include hD hG

/-- **The closure conditions along a prefix of a `DEQG` environment**, given the constants. -/
theorem copenImg_of_constG (hD₁ : DEQG E₁)
    (hc : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₁ (.const kind nl)),
      ConstOK E ε (η.map pre.sigs)) : COpenImg E ε pre where
  const η := hc η
  ctor := @fun _ _ ι _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => by
    by_cases hι : ι = Eq.sig
    · exact img_eqCtorG hrule hE hM pre hD₁ hι
        (Defeq.ctorDF (fun p => (h0 p).1) (fun f => (h1 f).1) (fun f => (h2 f).1) (fun f => (h3 f).1)
          (fun f => (h4 f).1) h5.1) (fun p => (h0 p).1)
    · exact img_glueCtor pre hrule hE hD hG hι h0 h1 h2 h3 h4 h5
  recr := @fun _ _ ι _ _ _ _ _ _ _ _ _ _ _ _ _ _ hall h1 h2 h3 h4 h5 h6 => by
    by_cases hι : ι = Eq.sig
    · exact img_eqRecrG hrule hE hM pre hD₁ hι hall h1 h2 h3 h4 h5 h6
    · exact img_glueRecr pre hrule hE hD hG hι hall h1 h2 h3 h4 h5 h6
  quotMk h0 h1 h2 := img_quotMk hrule hE hM pre h0 h1 h2
  quotLift h0 h1 h2 h3 h4 h5 := img_quotLift hrule hE hM pre h0 h1 h2 h3 h4 h5
  quotInd h0 h1 h2 h3 h4 h5 := img_quotInd hrule hE hM pre h0 h1 h2 h3 h4 h5

end ImgEq

/-! ## Constants, and the closed theorem -/

section Open

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}
variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E) (hM : CEQModel E (𝟙 E.as) ε)
  (hD : DEQG E) (hG : GlueBlocksNE E ε)
include hrule hE hM hD hG

/-- **Every constant of a prefix of a `DEQG` environment satisfies `ConstOK`.** -/
theorem deqg_constOK {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD₁ : DEQG E₁) (hE₁ : EnvWF E₁) :
    ∀ (pre : E₁.as ⟶ E.as) (kind : ConstKind) (nl : Nat) (η : Head ζ₁ (.const kind nl)),
      ConstOK E ε (η.map pre.sigs) := by
  induction hD₁ with
  | nil => exact fun _ _ _ η => (nomatch η)
  | @«def» ζ' E' ℓ t e hD' ih =>
    intro pre kind nl η
    obtain _ | ⟨hE', hentry⟩ := hE₁
    have he : E'[.nil] ⊢ e : t := by cases hentry with | «def» _ h => exact h
    have ih' := ih hE' (stepE E' (.def t e) ≫ pre)
    cases η with
    | here =>
      have O := copenImg_of_constG hrule hE hM (stepE E' (.def t e) ≫ pre) hD hG hD' (fun η => ih' _ _ η)
      have hval_eq : (E.get (Head.here.map pre.sigs)).defValue =
          e.map (stepE E' (.def t e) ≫ pre).sigs := by
        rw [Env.get_map, defValue_map, expr_map_comp]
        rfl
      have htype_eq : (E.get (Head.here.map pre.sigs)).constType =
          t.map (stepE E' (.def t e) ≫ pre).sigs := by
        rw [Env.get_map, constType_map, expr_map_comp]
        rfl
      have hval : ∀ ls : Fin ℓ → Level 0, E[.nil] ⊢ (E.get (Head.here.map pre.sigs)).defValue{ls} :
          (E.get (Head.here.map pre.sigs)).constType{ls} := fun ls => by
        have he' : E'[.nil] ⊢ e{ls} : t{ls} := Defeq.instLevel ls he
        have d := Defeq.map (stepE E' (.def t e) ≫ pre) he'
        rw [hval_eq, htype_eq, ← Expr.map_instL, ← Expr.map_instL]
        exact d
      have hbody : ∀ ls : Fin ℓ → Level 0, CJ E ε .nil (E.get (Head.here.map pre.sigs)).defValue{ls}
          (E.get (Head.here.map pre.sigs)).constType{ls} := fun ls => by
        have he' : E'[.nil] ⊢ e{ls} : t{ls} := Defeq.instLevel ls he
        have c := (can_fundamental_map hrule hE (stepE E' (.def t e) ≫ pre) O he').1
        rw [hval_eq, htype_eq, ← Expr.map_instL, ← Expr.map_instL]
        exact c
      intro n Γ ls l h
      exact constOK_of_body hrule hE _ hval hbody h
    | there η =>
      have key : ConstOK E ε (η.map (stepE E' (.def t e) ≫ pre).sigs) := ih' _ _ η
      rw [head_map_comp] at key
      intro n Γ ls l h
      exact key h
  | @eq ζ' E' hD' ih =>
    intro pre kind nl η
    obtain _ | ⟨hE', _⟩ := hE₁
    cases η with
    | there η =>
      have key : ConstOK E ε (η.map (stepE E' (.inductive Eq.block) ≫ pre).sigs) :=
        ih hE' (stepE E' (.inductive Eq.block) ≫ pre) _ _ η
      rw [head_map_comp] at key
      intro n Γ ls l h
      exact key h
  | @quot ζ' E' η₀ hD' ih =>
    intro pre kind nl η
    obtain _ | ⟨hE', _⟩ := hE₁
    cases η with
    | there η =>
      have key : ConstOK E ε (η.map (stepE E' (.quot η₀) ≫ pre).sigs) :=
        ih hE' (stepE E' (.quot η₀) ≫ pre) _ _ η
      rw [head_map_comp] at key
      intro n Γ ls l h
      exact key h
  | @glue ζ' E' ι' I' _ _ hD' ih =>
    intro pre kind nl η
    obtain _ | ⟨hE', _⟩ := hE₁
    cases η with
    | there η =>
      have key : ConstOK E ε (η.map (stepE E' (.inductive I') ≫ pre).sigs) :=
        ih hE' (stepE E' (.inductive I') ≫ pre) _ _ η
      rw [head_map_comp] at key
      intro n Γ ls l h
      exact key h

/-- **The glued model of a `DEQG` environment**: under the interpretation (`CEQModel` for
definitions, `Eq` and quotients, `GlueBlocksNE` for the other blocks, `ZRules`), every closed
term `t : A` gives the realizer `(A, t)` of `⟦t⟧` at `⟦A⟧`. -/
theorem can_closed_deqg {t A : Expr ζ 0 0} (ht : E[.nil] ⊢ t : A) :
    RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  have hC := deqg_constOK hrule hE hM hD hG hD hE (𝟙 E.as)
  have O := copenImg_of_constG hrule hE hM (𝟙 E.as) hD hG hD (fun η => hC _ _ η)
  have c := (can_fundamental_map hrule hE (𝟙 E.as) O ht).1
  rw [expr_map_id, expr_map_id] at c
  have r := c ![] Subst.id (fun v => v.elim0) (fun v => v.elim0) (fun v => v.elim0)
  rwa [Expr.subst_id, Expr.subst_id] at r

/-- **Canonicity at first-order types for `DEQG` environments**: a closed term of a type with a
first-order glued code is `≡` to a first-order value with the same denotation. -/
theorem can_closed_firstorder_deqg {t A : Expr ζ 0 0} (ht : E[.nil] ⊢ t : A)
    (hA : FOCode E ε (cden E ε ![] A)) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : A ∧ cden E ε ![] t = cden E ε ![] v := by
  obtain ⟨v, hv, hd⟩ := hcanon_foVal hE (rel_hcanon hA (can_closed_deqg hrule hE hM hD hG ht))
  exact ⟨v, hv, hd, ceq hrule hE hd ![] zctx_nil⟩

/-- **Head canonicity for `DEQG` environments**: a closed term of a glued block is `≡` to a
constructor. -/
theorem can_head_deqg {ι : IndSig} {η : Head ζ (.inductive ι)} (hne : ι ≠ Eq.sig)
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 0}
    {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is := by
  have r := can_closed_deqg hrule hE hM hD hG ht
  change RelC (ε (.ind η s ls _ _)) _ _ at r
  rw [hG.atoms η hne, relC_gcode] at r
  exact grel_ctor r.2

/-- **Consistency for `DEQG` environments**: no closed term of an empty glued block. -/
theorem can_empty_deqg {ι : IndSig} {η : Head ζ (.inductive ι)} (hne : ι ≠ Eq.sig)
    {s : Fin ι.nsorts} (hs : ι.nctors s = 0) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False := by
  obtain ⟨c, -⟩ := can_head_deqg hrule hE hM hD hG hne ht
  exact absurd (c.isLt.trans_eq hs) (Nat.not_lt_zero _)

end Open

end NaturalModel.Can
