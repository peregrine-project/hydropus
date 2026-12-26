import MetaleanExt.StructSemantics.Interpretation
import Metalean.SetTheory.ZFC.Aczel

/-!
# A heterogeneous relational denotation between two `StructModel`s

The denotation `tmH` (`NaturalModel/HRelSem.lean`) relates two ZF-presented models (`ZModel`) through
their raw interpretations `zden`. Here the two sides are Metalean `StructModel`s interpreted by
`StructSemantics.den`, whose values are `M.Obj` and whose binder clauses read levels off typing
witnesses (`bodyLevel`, `tyLevel`).

* Witnesses are sets (`ZFSet.{w}`), as for `tmH`. An object of either model enters a witness
  function through a coding that is a parameter of the pair (`code₁`, `code₂`, injective on the
  members of each semantic type), and is decoded relative to a semantic type (`decIn`).
* `HModelS`: two `StructModel`s, their codings and the admissible relations `U l c₁ c₂` between
  codes of level `l`.
* `denH E M H₁ H₂ HR ν Γ e γ₁ γ₂ ρ`: the relational denotation, by the clauses of `den`
  (`Interpretation.lean`): a type denotes a witness function with `witAt (denH t) x₁ x₂` the set of
  witnesses that `x₁`, `x₂` are related; `λ` is an Aczel function over the codes of the members of
  the domain type; `∀` relates the members of the two `Π`-types that send
  related arguments to related results;
  `let` is instantiation, as in `den`; the heads go to the relational head semantics `HR`.
* Proofs: the witness of a `λ` whose body is a
  proof is `∅`, and the relation of a `∀` into `Prop` is truncated to `{∅}` or `∅` (`trunc`).
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet

universe w

/-! ## Codes of the members of a semantic type -/

section Codes

variable (M : StructModel.{w}) (code : M.Obj → ZFSet.{w})

/-- The codes of the members of a semantic type. -/
noncomputable def codesOf (A : M.Ty) : ZFSet.{w} :=
  ZFSet.range fun x : M.Elt A => code (M.enc A x)

open Classical in
/-- The member of a semantic type with a given code (`none` if there is none). -/
noncomputable def decIn (A : M.Ty) (a : ZFSet.{w}) : M.Obj :=
  if h : ∃ x : M.Elt A, code (M.enc A x) = a then M.enc A h.choose else none

variable {M code}

theorem code_mem_codesOf {A : M.Ty} {o : M.Obj} (h : M.Mem o A) : code o ∈ codesOf M code A := by
  obtain ⟨x, rfl⟩ := h
  exact ZFSet.mem_range.2 ⟨x, rfl⟩

theorem mem_codesOf {A : M.Ty} {a : ZFSet.{w}} :
    a ∈ codesOf M code A ↔ ∃ x : M.Elt A, code (M.enc A x) = a := ZFSet.mem_range

theorem decIn_mem {A : M.Ty} {a : ZFSet.{w}} (ha : a ∈ codesOf M code A) :
    M.Mem (decIn M code A a) A ∧ code (decIn M code A a) = a := by
  have h := mem_codesOf.1 ha
  unfold decIn
  split
  next h' => exact ⟨⟨_, rfl⟩, h'.choose_spec⟩
  next h' => exact absurd h h'

theorem decIn_code {A : M.Ty}
    (hinj : ∀ x y : M.Elt A, code (M.enc A x) = code (M.enc A y) → x = y) {o : M.Obj} (h : M.Mem o A) : decIn M code A (code o) = o := by
  obtain ⟨x, rfl⟩ := h
  have hd := decIn_mem (code := code) (code_mem_codesOf (code := code) ⟨x, rfl⟩)
  obtain ⟨⟨y, hy⟩, hc⟩ := hd
  rw [← hy] at hc ⊢
  rw [hinj y x hc]

end Codes

open Classical in
/-- Truncation of a witness set to the canonical witness `∅`. -/
noncomputable def trunc (S : ZFSet.{w}) : ZFSet.{w} := if S = ∅ then ∅ else {∅}

/-! ## Pairs of structural models -/

/-- A pair of `StructModel`s, codings of their objects (injective on the members of each type),
and the admissible relations between codes of each level. -/
structure HModelS where
  M₁ : StructModel.{w}
  M₂ : StructModel.{w}
  /-- The coding of the objects of `M₁`. -/
  code₁ : M₁.Obj → ZFSet.{w}
  /-- The coding of the objects of `M₂`. -/
  code₂ : M₂.Obj → ZFSet.{w}
  code₁_inj : ∀ (A : M₁.Ty) (x y : M₁.Elt A), code₁ (M₁.enc A x) = code₁ (M₁.enc A y) → x = y
  code₂_inj : ∀ (A : M₂.Ty) (x y : M₂.Elt A), code₂ (M₂.enc A x) = code₂ (M₂.enc A y) → x = y
  /-- `U l c₁ c₂`: the admissible relations (witness functions) between the members of `c₁` and
  of `c₂`. -/
  U : (l : Nat) → M₁.U l → M₂.U l → ZFSet.{w}

namespace HModelS

variable (M : HModelS.{w})

/-- The codes of the members of a semantic type of `M₁`. -/
noncomputable abbrev D₁ (A : M.M₁.Ty) : ZFSet.{w} := codesOf M.M₁ M.code₁ A
/-- The codes of the members of a semantic type of `M₂`. -/
noncomputable abbrev D₂ (A : M.M₂.Ty) : ZFSet.{w} := codesOf M.M₂ M.code₂ A
/-- The member of a semantic type of `M₁` with a code. -/
noncomputable abbrev d₁ (A : M.M₁.Ty) (a : ZFSet.{w}) : M.M₁.Obj := decIn M.M₁ M.code₁ A a
/-- The member of a semantic type of `M₂` with a code. -/
noncomputable abbrev d₂ (A : M.M₂.Ty) (a : ZFSet.{w}) : M.M₂.Obj := decIn M.M₂ M.code₂ A a

/-- The witnesses that `x₁`, `x₂` are related by the witness function `R`. -/
noncomputable def witAt (R : ZFSet.{w}) (x₁ : M.M₁.Obj) (x₂ : M.M₂.Obj) : ZFSet.{w} :=
  Aczel.app (Aczel.app R (M.code₁ x₁)) (M.code₂ x₂)

/-- The semantic universe of level `l` in `M₁`. -/
abbrev univ₁ (l : Nat) : M.M₁.Ty := ⟨l + 1, M.M₁.univ l⟩
/-- The semantic universe of level `l` in `M₂`. -/
abbrev univ₂ (l : Nat) : M.M₂.Ty := ⟨l + 1, M.M₂.univ l⟩

/-- The witness of the universe of level `l`: the admissible relations between codes. -/
noncomputable def uR (l : Nat) : ZFSet.{w} :=
  Aczel.lam (M.D₁ (M.univ₁ l)) fun a₁ => Aczel.lam (M.D₂ (M.univ₂ l)) fun a₂ =>
    M.U l (M.M₁.decodeAt l (M.d₁ (M.univ₁ l) a₁)) (M.M₂.decodeAt l (M.d₂ (M.univ₂ l) a₂))

end HModelS

/-! ## Relational head semantics -/

/-- The values of a term in the two models and its witness. -/
abbrev Trip (M : HModelS.{w}) := M.M₁.Obj × M.M₂.Obj × ZFSet.{w}

/-- The witnesses of the heads of a signature, as functions of the values and witnesses of their
arguments (`HeadSem` with each argument a triple). -/
structure HeadSemH (ζ : Sigs) (M : HModelS.{w}) : Type (w + 1) where
  const : {kind : ConstKind} → {nl : Nat} → Head ζ (.const kind nl) → (Fin nl → Nat) → ZFSet.{w}
  ind : {ι : IndSig} → Head ζ (.inductive ι) → (s : Fin ι.nsorts) → (Fin ι.nlevels → Nat) →
    (Fin ι.nparams → Trip M) → (Fin (ι.nindices s) → Trip M) → ZFSet.{w}
  ctor : {ι : IndSig} → Head ζ (.inductive ι) → (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) →
    (Fin ι.nlevels → Nat) → (Fin ι.nparams → Trip M) → (Fin (ι.ctors s c).nfields → Trip M) →
    (Fin (ι.ctors s c).nrecFields → Trip M) → ZFSet.{w}
  recr : {ι : IndSig} → Head ζ (.inductive ι) → (s : Fin ι.nsorts) → (Fin ι.nlevels → Nat) →
    Nat → (Fin ι.nparams → Trip M) → (Fin ι.nsorts → Trip M) →
    ((s : Fin ι.nsorts) → Fin (ι.nctors s) → Trip M) → (Fin (ι.nindices s) → Trip M) → Trip M →
    ZFSet.{w}
  quot : Head ζ .quot → Nat → Trip M → Trip M → ZFSet.{w}
  quotMk : Head ζ .quot → Nat → Trip M → Trip M → Trip M → ZFSet.{w}
  quotLift : Head ζ .quot → Nat → Nat → Trip M → Trip M → Trip M → Trip M → Trip M → Trip M →
    ZFSet.{w}
  quotInd : Head ζ .quot → Nat → Trip M → Trip M → Trip M → Trip M → Trip M → ZFSet.{w}

/-! ## The relational denotation -/

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat} (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁)
  (H₂ : HeadSem ζ M.M₂) (HR : HeadSemH ζ M) (ν : Param ℓ → Nat)

/-- The values and the witness of a term. -/
noncomputable abbrev trip {n : Nat} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) (γ₁ : Fin n → M.M₁.Obj)
    (γ₂ : Fin n → M.M₂.Obj) (w : ZFSet.{w}) : Trip M :=
  (den E M.M₁ H₁ ν Γ e γ₁, den E M.M₂ H₂ ν Γ e γ₂, w)

open Classical in
/-- **The relational denotation** of a raw term in a context. -/
noncomputable def denH : {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → (Fin n → M.M₁.Obj) →
    (Fin n → M.M₂.Obj) → (Fin n → ZFSet.{w}) → ZFSet.{w}
  | _, _, .var v, _, _, ρ => ρ v
  | _, _, .sort l, _, _, _ => M.uR (l.eval ν)
  | _, Γ, .app f a, γ₁, γ₂, ρ =>
      Aczel.app (Aczel.app (Aczel.app (denH Γ f γ₁ γ₂ ρ) (M.code₁ (den E M.M₁ H₁ ν Γ a γ₁)))
        (M.code₂ (den E M.M₂ H₂ ν Γ a γ₂))) (denH Γ a γ₁ γ₂ ρ)
  | _, Γ, .lam t e', γ₁, γ₂, ρ =>
      if (bodyLevel E (Γ.snoc t) e').eval ν = 0 then ∅ else
      Aczel.lam (M.D₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁))) fun a₁ =>
        Aczel.lam (M.D₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂))) fun a₂ =>
        Aczel.lam (M.witAt (denH Γ t γ₁ γ₂ ρ) (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁)
            (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂)) fun r =>
          denH (Γ.snoc t) e'
            (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁ (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁))
            (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂ (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂))
            (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r)
  | _, Γ, .forallE t t', γ₁, γ₂, ρ =>
      Aczel.lam (M.D₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ (.forallE t t') γ₁))) fun f₁ =>
        Aczel.lam (M.D₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ (.forallE t t') γ₂))) fun f₂ =>
          (if (tyLevel E (Γ.snoc t) t').eval ν = 0 then trunc else id) <|
          Aczel.pi (M.D₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁))) fun a₁ =>
            Aczel.pi (M.D₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂))) fun a₂ =>
            Aczel.pi (M.witAt (denH Γ t γ₁ γ₂ ρ) (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁)
                (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂)) fun r =>
              M.witAt (denH (Γ.snoc t) t'
                  (Fin.snoc (α := fun _ => M.M₁.Obj) γ₁
                    (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁))
                  (Fin.snoc (α := fun _ => M.M₂.Obj) γ₂
                    (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂))
                  (Fin.snoc (α := fun _ => ZFSet.{w}) ρ r))
                (M.M₁.app (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ (.forallE t t') γ₁)) f₁)
                  (M.d₁ (M.M₁.decode (den E M.M₁ H₁ ν Γ t γ₁)) a₁))
                (M.M₂.app (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ (.forallE t t') γ₂)) f₂)
                  (M.d₂ (M.M₂.decode (den E M.M₂ H₂ ν Γ t γ₂)) a₂))
  | _, Γ, .letE _ v e', γ₁, γ₂, ρ => denH Γ (e'.inst v) γ₁ γ₂ ρ
  | _, _, .const η ls, _, _, _ => HR.const η fun i => (ls i).eval ν
  | _, Γ, .ind η s ls ps is, γ₁, γ₂, ρ =>
      HR.ind η s (fun i => (ls i).eval ν)
        (fun p => trip E M H₁ H₂ ν Γ (ps p) γ₁ γ₂ (denH Γ (ps p) γ₁ γ₂ ρ))
        (fun i => trip E M H₁ H₂ ν Γ (is i) γ₁ γ₂ (denH Γ (is i) γ₁ γ₂ ρ))
  | _, Γ, .ctor η s c ls ps fds recFds, γ₁, γ₂, ρ =>
      HR.ctor η s c (fun i => (ls i).eval ν)
        (fun p => trip E M H₁ H₂ ν Γ (ps p) γ₁ γ₂ (denH Γ (ps p) γ₁ γ₂ ρ))
        (fun f => trip E M H₁ H₂ ν Γ (fds f) γ₁ γ₂ (denH Γ (fds f) γ₁ γ₂ ρ))
        (fun f => trip E M H₁ H₂ ν Γ (recFds f) γ₁ γ₂ (denH Γ (recFds f) γ₁ γ₂ ρ))
  | _, Γ, .recr η s ls l ps ms mins is maj, γ₁, γ₂, ρ =>
      HR.recr η s (fun i => (ls i).eval ν) (l.eval ν)
        (fun p => trip E M H₁ H₂ ν Γ (ps p) γ₁ γ₂ (denH Γ (ps p) γ₁ γ₂ ρ))
        (fun t => trip E M H₁ H₂ ν Γ (ms t) γ₁ γ₂ (denH Γ (ms t) γ₁ γ₂ ρ))
        (fun t c => trip E M H₁ H₂ ν Γ (mins t c) γ₁ γ₂ (denH Γ (mins t c) γ₁ γ₂ ρ))
        (fun i => trip E M H₁ H₂ ν Γ (is i) γ₁ γ₂ (denH Γ (is i) γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ maj γ₁ γ₂ (denH Γ maj γ₁ γ₂ ρ))
  | _, Γ, .quot η l α r, γ₁, γ₂, ρ =>
      HR.quot η (l.eval ν) (trip E M H₁ H₂ ν Γ α γ₁ γ₂ (denH Γ α γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ r γ₁ γ₂ (denH Γ r γ₁ γ₂ ρ))
  | _, Γ, .quotMk η l α r a, γ₁, γ₂, ρ =>
      HR.quotMk η (l.eval ν) (trip E M H₁ H₂ ν Γ α γ₁ γ₂ (denH Γ α γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ r γ₁ γ₂ (denH Γ r γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ a γ₁ γ₂ (denH Γ a γ₁ γ₂ ρ))
  | _, Γ, .quotLift η l₁ l₂ α r β f h a, γ₁, γ₂, ρ =>
      HR.quotLift η (l₁.eval ν) (l₂.eval ν) (trip E M H₁ H₂ ν Γ α γ₁ γ₂ (denH Γ α γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ r γ₁ γ₂ (denH Γ r γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ β γ₁ γ₂ (denH Γ β γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ f γ₁ γ₂ (denH Γ f γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ h γ₁ γ₂ (denH Γ h γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ a γ₁ γ₂ (denH Γ a γ₁ γ₂ ρ))
  | _, Γ, .quotInd η l α r β f a, γ₁, γ₂, ρ =>
      HR.quotInd η (l.eval ν) (trip E M H₁ H₂ ν Γ α γ₁ γ₂ (denH Γ α γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ r γ₁ γ₂ (denH Γ r γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ β γ₁ γ₂ (denH Γ β γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ f γ₁ γ₂ (denH Γ f γ₁ γ₂ ρ))
        (trip E M H₁ H₂ ν Γ a γ₁ γ₂ (denH Γ a γ₁ γ₂ ρ))
termination_by _ _ e => e.measure
decreasing_by
  all_goals first
    | exact Expr.measure_inst ..
    | exact Expr.measure_ind_param ..
    | exact measure_ind_index ..
    | exact measure_ctor_param ..
    | exact measure_ctor_field ..
    | exact measure_ctor_recField ..
    | exact Expr.measure_recr_param ..
    | exact Expr.measure_recr_motive ..
    | exact Expr.measure_recr_case ..
    | exact Expr.measure_recr_index ..
    | exact Expr.measure_recr_major ..
    | (refine Expr.measure_lt (by simp [Expr.headRank]) ?_
       simp [Expr.size, Expr.sizeWith, Var]
       done)
    | (refine Expr.measure_lt (by simp [Expr.headRank]) ?_
       simp [Expr.size, Expr.sizeWith, Var]
       omega)

end NaturalModel.HRelStruct
