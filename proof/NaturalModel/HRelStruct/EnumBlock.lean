import NaturalModel.HRelStruct.BoolBlock

/-!
# The relational rules of an enumeration block

A block of signature `enumSig k nl` (`nl` universe parameters, one sort, no parameters or indices, `k` constructors without
fields) at any level. The relation of the type relates two values exactly when they are the values
of the same constructor (`enumRelH`, canonical witness `∅`); constructors have the witness `∅`; the
recursor has the witness of the minor premise of the major premise's constructor (`EnumHeadH`).
For `k = 1` the block is a structure and the structure `η` rule holds.

Hypotheses on the models, besides Metalean's `HeadSound`: `EnumValid` in each model (distinct
constructor values, the recursor's value at a constructor value is that constructor's minor
premise), and `TruthFull M` (every relation with values in `{∅, {∅}}` between the members of two
types of the same level is admissible; `parS_truthFull` at `sTower`).

`hindRulesAt_enum`: the five rules. `Bool` (`BoolBlock`) is the same construction for the
signature `Bool.sig`.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe w

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- A constructor without fields. -/
abbrev enumCtor : CtorSig 1 where
  nfields := 0
  nrecFields := 0
  recursiveArity := ![]
  recursiveTarget := ![]

/-- The signature of an enumeration with `k` constructors and `nl` universe parameters. -/
abbrev enumSig (k nl : Nat) : IndSig where
  nlevels := nl
  nparams := 0
  nsorts := 1
  nindices _ := 0
  nctors _ := k
  ctors _ _ := enumCtor

theorem enum_caseFnType {k nl : Nat} {η : Head ζ (.inductive (enumSig k nl))} {n : Nat}
    {ls : Fin nl → Level ℓ} (ps : Fin 0 → Expr ζ ℓ n) (ms : Fin 1 → Expr ζ ℓ n) (c : Fin k) :
    ∃ (P : Fin 0 → Expr ζ ℓ n) (F : Fin 0 → Expr ζ ℓ n) (R : Fin 0 → Expr ζ ℓ n),
      (E.get η).block.caseFnType η ls ps ms 0 c = .app (ms 0) (.ctor η 0 c ls P F R) :=
  ⟨_, _, _, rfl⟩

theorem enum_iotaRhs {k nl : Nat} {η : Head ζ (.inductive (enumSig k nl))} {n : Nat}
    {ls : Fin nl → Level ℓ} {u : Level ℓ} (ps : Fin 0 → Expr ζ ℓ n) (ms : Fin 1 → Expr ζ ℓ n)
    (mins : (s : Fin (enumSig k nl).nsorts) → Fin ((enumSig k nl).nctors s) → Expr ζ ℓ n) (c : Fin k)
    (fds : Fin 0 → Expr ζ ℓ n) (recFds : Fin 0 → Expr ζ ℓ n) :
    (E.get η).block.iotaRhs η ls u ps ms mins 0 c fds recFds = mins 0 c := rfl

variable {M : HModelS.{w}} {H₁ : HeadSem ζ M.M₁} {H₂ : HeadSem ζ M.M₂} {HR : HeadSemH ζ M}
  {ν : Param ℓ → Nat}

/-! ## The law `TruthFull` -/

variable (M) in
/-- Every relation with values in `{∅, {∅}}` between the members of two types of one level is
admissible. -/
def TruthFull : Prop :=
  ∀ (k : Nat) (A₁ : M.M₁.U k) (A₂ : M.M₂.U k) (f : ZFSet.{w} → ZFSet.{w} → ZFSet.{w}),
    (∀ a₁ a₂, f a₁ a₂ ∈ truth) →
    (Aczel.lam (M.D₁ ⟨k, A₁⟩) fun a₁ => Aczel.lam (M.D₂ ⟨k, A₂⟩) fun a₂ => f a₁ a₂) ∈ M.U k A₁ A₂

theorem truthFull_of (hP : PropFull M) (hD : DataFull M) : TruthFull M := by
  intro k A₁ A₂ f hf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hP A₁ A₂ f hf
  · exact hD k (by omega) A₁ A₂ f hf

theorem parS_truthFull {M₁ M₂ : StructModel.{w}} {code₁ : M₁.Obj → ZFSet.{w}}
    {code₂ : M₂.Obj → ZFSet.{w}}
    {inj₁ : ∀ (A : M₁.Ty) (x y : M₁.Elt A), code₁ (M₁.enc A x) = code₁ (M₁.enc A y) → x = y}
    {inj₂ : ∀ (A : M₂.Ty) (x y : M₂.Elt A), code₂ (M₂.enc A x) = code₂ (M₂.enc A y) → x = y} :
    TruthFull (parS sTower M₁ M₂ code₁ code₂ inj₁ inj₂) :=
  truthFull_of parS_propFull parS_dataFull

/-! ## Constructor values and the relational heads -/

/-- The value of a constructor of an enumeration (in one model). -/
noncomputable def enumCtorV {k nl : Nat} {N : StructModel.{w}} (H : HeadSem ζ N)
    (η : Head ζ (.inductive (enumSig k nl))) (us : Fin nl → Nat) (c : Fin k) : N.Obj :=
  H.ctor η 0 c us (fun _ => none) (fun _ => none) (fun _ => none)

theorem enumCtor_eq {k nl : Nat} {N : StructModel.{w}} (H : HeadSem ζ N)
    (η : Head ζ (.inductive (enumSig k nl))) (us : Fin nl → Nat) (c : Fin k) (ps : Fin 0 → N.Obj)
    (fds : Fin 0 → N.Obj) (recFds : Fin 0 → N.Obj) :
    H.ctor η 0 c us ps fds recFds = enumCtorV H η us c := by
  have e₁ : ps = fun _ => none := funext fun i => i.elim0
  have e₂ : fds = fun _ => none := funext fun i => i.elim0
  have e₃ : recFds = fun _ => none := funext fun i => i.elim0
  rw [e₁, e₂, e₃]
  rfl

/-- The semantic hypotheses on one model: distinct constructor values, and the recursor at a
constructor value has the value of that constructor's minor premise. -/
structure EnumValid {k nl : Nat} {N : StructModel.{w}} (H : HeadSem ζ N)
    (η : Head ζ (.inductive (enumSig k nl))) : Prop where
  inj : ∀ us (c c' : Fin k), enumCtorV H η us c = enumCtorV H η us c' → c = c'
  recr : ∀ us l ps ms mins is (c : Fin k),
    H.recr η 0 us l ps ms mins is (enumCtorV H η us c) = mins 0 c

open Classical in
/-- The relation of an enumeration type: the values of the same constructor. -/
noncomputable def enumRelH {k nl : Nat} (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁) (H₂ : HeadSem ζ M.M₂)
    (η : Head ζ (.inductive (enumSig k nl))) (us : Fin nl → Nat) (ps : Fin 0 → Trip M)
    (is : Fin 0 → Trip M) : ZFSet.{w} :=
  Aczel.lam (M.D₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))))
    fun a₁ => Aczel.lam (M.D₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1)
      (fun i => (is i).2.1)))) fun a₂ =>
        if ∃ c : Fin k,
          M.d₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))) a₁ =
              enumCtorV H₁ η us c ∧
            M.d₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1) (fun i => (is i).2.1))) a₂ =
              enumCtorV H₂ η us c
        then {∅} else ∅

open Classical in
/-- The witness of the recursor: the minor premise's witness at the major premise's constructor. -/
noncomputable def enumRecH {k nl : Nat} (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁) (H₂ : HeadSem ζ M.M₂)
    (η : Head ζ (.inductive (enumSig k nl))) (us : Fin nl → Nat)
    (mins : (s : Fin (enumSig k nl).nsorts) → Fin ((enumSig k nl).nctors s) → Trip M) (maj : Trip M) :
    ZFSet.{w} :=
  if h : ∃ c : Fin k, maj.1 = enumCtorV H₁ η us c ∧ maj.2.1 = enumCtorV H₂ η us c
  then (mins 0 h.choose).2.2 else ∅

variable (M H₁ H₂ HR) in
/-- The relational head semantics at an enumeration head. -/
structure EnumHeadH {k nl : Nat} (η : Head ζ (.inductive (enumSig k nl))) : Prop where
  ind : ∀ us ps is, HR.ind η 0 us ps is = enumRelH M H₁ H₂ η us ps is
  ctor : ∀ c us ps fds recFds, HR.ctor η 0 c us ps fds recFds = ∅
  recr : ∀ us l ps ms mins is maj, HR.recr η 0 us l ps ms mins is maj =
    enumRecH M H₁ H₂ η us mins maj

theorem witAt_enumRelH {k nl : Nat} {η : Head ζ (.inductive (enumSig k nl))} {us : Fin nl → Nat}
    {ps : Fin 0 → Trip M} {is : Fin 0 → Trip M} {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj}
    (h₁ : M.M₁.Mem x₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))))
    (h₂ : M.M₂.Mem x₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1) (fun i => (is i).2.1)))) :
    open Classical in
    M.witAt (enumRelH M H₁ H₂ η us ps is) x₁ x₂ =
      if ∃ c : Fin k, x₁ = enumCtorV H₁ η us c ∧ x₂ = enumCtorV H₂ η us c then {∅} else ∅ := by
  rw [enumRelH, HModelS.witAt_lam _ _ _ _ _ _ (code_mem_codesOf h₁) (code_mem_codesOf h₂),
    M.d₁_code h₁, M.d₂_code h₂]

theorem enumRecH_congr {k nl : Nat} {η : Head ζ (.inductive (enumSig k nl))} {us : Fin nl → Nat}
    {mins mins' : (s : Fin (enumSig k nl).nsorts) → Fin ((enumSig k nl).nctors s) → Trip M}
    {maj maj' : Trip M} (h1 : maj.1 = maj'.1) (h2 : maj.2.1 = maj'.2.1)
    (hm : ∀ c : Fin k, (mins 0 c).2.2 = (mins' 0 c).2.2) :
    enumRecH M H₁ H₂ η us mins maj = enumRecH M H₁ H₂ η us mins' maj' := by
  obtain ⟨a₁, a₂, a₃⟩ := maj
  obtain ⟨b₁, b₂, b₃⟩ := maj'
  dsimp only at h1 h2
  subst h1 h2
  unfold enumRecH
  split
  · next h => exact hm _
  · rfl

/-! ## The rules -/

section Rules

variable {k nl : Nat} {η : Head ζ (.inductive (enumSig k nl))} (hE : EnvWF E) (HS₁ : HeadSound E M.M₁ H₁ ν)
  (HS₂ : HeadSound E M.M₂ H₂ ν) (hR : EnumHeadH M H₁ H₂ HR η)

include hE HS₁ HS₂ hR in
/-- Formation. -/
theorem enumRule_ind (hT : TruthFull M) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {s : Fin (enumSig k nl).nsorts} {ls : Fin (enumSig k nl).nlevels → Level ℓ}
    {ps₁ ps₂ : Fin (enumSig k nl).nparams → Expr ζ ℓ n} {is₁ is₂ : Fin ((enumSig k nl).nindices s) → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (his : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) :
    HSound E M H₁ H₂ HR ν Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂)
      (.sort (E.get η).block.level{ls}) := by
  classical
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sI₁ := sound_aux hE HS₁ (Defeq.indDF hps his) hΓ γ₁ hγ₁
  have sI₂ := sound_aux hE HS₂ (Defeq.indDF hps his) hΓ γ₂ hγ₂
  refine ⟨?_, ?_⟩
  · rw [denH_ind, denH_ind]
    congr 1
    · funext p
      exact p.elim0
    · funext i
      exact i.elim0
  · have m₁ := sI₁.2
    have m₂ := sI₂.2
    rw [den_sort] at m₁ m₂
    have d₁ := decode_of_mem_sortVal m₁
    have d₂ := decode_of_mem_sortVal m₂
    rw [decode_sortVal] at m₁ m₂
    rw [denH_sort, HModelS.witAt_uR _ _ m₁ m₂, denH_ind, hR.ind]
    rw [den_ind] at d₁ d₂
    revert d₁ d₂
    generalize ((E.get η).block.level{ls}).eval ν = K
    intro d₁ d₂
    rw [enumRelH, d₁, d₂, den_ind, den_ind]
    exact hT K _ _ _ fun _ _ => ite_mem_truth _

include hE HS₁ HS₂ hR in
/-- The constructors. -/
theorem enumRule_ctor {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin (enumSig k nl).nsorts}
    {c : Fin ((enumSig k nl).nctors s)} {ls : Fin (enumSig k nl).nlevels → Level ℓ}
    {ps₁ ps₂ : Fin (enumSig k nl).nparams → Expr ζ ℓ n}
    {fds₁ fds₂ : Fin ((enumSig k nl).ctors s c).nfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin ((enumSig k nl).ctors s c).nrecFields → Expr ζ ℓ n}
    {fieldLevels : Fin ((enumSig k nl).ctors s c).nfields → Level ℓ}
    {recFieldLevels : Fin ((enumSig k nl).ctors s c).nrecFields → Level ℓ} (hΓ : E[Γ] ⊢ ok)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hfds : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))
    (hrec : ∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁))
    (hfl : ∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f))
    (hrl : ∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f :
        .sort (recFieldLevels f))
    (htg : E[Γ] ⊢ .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡
      .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) :
        .sort (E.get η).block.level{ls}) :
    HSound E M H₁ H₂ HR ν Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  classical
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sC₁ := sound_aux hE HS₁ (Defeq.ctorDF hps hfds hrec hfl hrl htg) hΓ γ₁ hγ₁
  have sC₂ := sound_aux hE HS₂ (Defeq.ctorDF hps hfds hrec hfl hrl htg) hΓ γ₂ hγ₂
  refine ⟨by rw [denH_ctor, denH_ctor, hR.ctor, hR.ctor], ?_⟩
  have m₁ := sC₁.2
  have m₂ := sC₂.2
  rw [den_ind] at m₁ m₂
  rw [denH_ctor, hR.ctor, denH_ind, hR.ind, witAt_enumRelH m₁ m₂, den_ctor, den_ctor,
    enumCtor_eq, enumCtor_eq]
  have hc : ∃ c' : Fin k, enumCtorV H₁ η (fun i => (ls i).eval ν) c =
      enumCtorV H₁ η (fun i => (ls i).eval ν) c' ∧
      enumCtorV H₂ η (fun i => (ls i).eval ν) c = enumCtorV H₂ η (fun i => (ls i).eval ν) c' :=
    ⟨c, rfl, rfl⟩
  simp only [hc, ↓reduceIte]
  exact ZFSet.mem_singleton.2 rfl

include hE HS₁ HS₂ hR in
/-- The recursor: its witness is the minor premise's of the major premise's constructor. -/
theorem enumRule_recr (hV₁ : EnumValid H₁ η) (hV₂ : EnumValid H₂ η)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin (enumSig k nl).nsorts} {ls : Fin (enumSig k nl).nlevels → Level ℓ}
    {l : Level ℓ} {ps₁ ps₂ : Fin (enumSig k nl).nparams → Expr ζ ℓ n}
    {ms₁ ms₂ : Fin (enumSig k nl).nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (s : Fin (enumSig k nl).nsorts) → Fin ((enumSig k nl).nctors s) → Expr ζ ℓ n}
    {is₁ is₂ : Fin ((enumSig k nl).nindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (hmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁)
    (ihmins : ∀ t c, HSound E M H₁ H₂ HR ν Γ (mins₁ t c) (mins₂ t c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ t c))
    (ihmaj : HSound E M H₁ H₂ HR ν Γ maj₁ maj₂ (.ind η s ls ps₁ is₁)) :
    HSound E M H₁ H₂ HR ν Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  classical
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sM₁ := sound_aux hE HS₁ hmaj hΓ γ₁ hγ₁
  have sM₂ := sound_aux hE HS₂ hmaj hΓ γ₂ hγ₂
  refine ⟨?_, ?_⟩
  · rw [denH_recr, denH_recr, hR.recr, hR.recr]
    exact enumRecH_congr sM₁.1 sM₂.1 fun c => (ihmins 0 c γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1
  -- the major premise: the values of one constructor, with the witness `∅`
  have mm₁ := sM₁.2
  have mm₂ := sM₂.2
  rw [den_ind] at mm₁ mm₂
  have wm := (ihmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  rw [denH_ind, hR.ind, witAt_enumRelH mm₁ mm₂] at wm
  have hc : ∃ c : Fin k, den E M.M₁ H₁ ν Γ maj₁ γ₁ = enumCtorV H₁ η (fun i => (ls i).eval ν) c ∧
      den E M.M₂ H₂ ν Γ maj₁ γ₂ = enumCtorV H₂ η (fun i => (ls i).eval ν) c := by
    by_contra hne
    simp only [hne, ↓reduceIte] at wm
    exact ZFSet.notMem_empty _ wm
  simp only [hc, ↓reduceIte] at wm
  have hw : denH E M H₁ H₂ HR ν Γ maj₁ γ₁ γ₂ ρ = ∅ := ZFSet.mem_singleton.1 wm
  rw [denH_recr, hR.recr]
  unfold enumRecH
  split
  · next h =>
    obtain ⟨e₁, e₂⟩ := h.choose_spec
    have hmin := (ihmins 0 h.choose γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
    obtain ⟨P, F, R, hcf⟩ := enum_caseFnType (E := E) (η := η) (ls := ls) ps₁ ms₁ h.choose
    rw [hcf] at hmin
    have r₁ : den E M.M₁ H₁ ν Γ (.recr η 0 ls l ps₁ ms₁ mins₁ is₁ maj₁) γ₁ =
        den E M.M₁ H₁ ν Γ (mins₁ 0 h.choose) γ₁ := by
      rw [den_recr]
      exact (congrArg _ e₁).trans (hV₁.recr _ _ _ _ _ _ _)
    have r₂ : den E M.M₂ H₂ ν Γ (.recr η 0 ls l ps₁ ms₁ mins₁ is₁ maj₁) γ₂ =
        den E M.M₂ H₂ ν Γ (mins₁ 0 h.choose) γ₂ := by
      rw [den_recr]
      exact (congrArg _ e₂).trans (hV₂.recr _ _ _ _ _ _ _)
    rw [r₁, r₂]
    convert hmin using 2
    show denH E M H₁ H₂ HR ν Γ (.app (ms₁ 0) maj₁) γ₁ γ₂ ρ = _
    rw [denH_app, denH_app, den_ctor, den_ctor, enumCtor_eq, enumCtor_eq, denH_ctor, hR.ctor, hw]
    have c₁ : M.code₁ (den E M.M₁ H₁ ν Γ maj₁ γ₁) =
        M.code₁ (enumCtorV H₁ η (fun i => (ls i).eval ν) h.choose) := congrArg _ e₁
    have c₂ : M.code₂ (den E M.M₂ H₂ ν Γ maj₁ γ₂) =
        M.code₂ (enumCtorV H₂ η (fun i => (ls i).eval ν) h.choose) := congrArg _ e₂
    rw [c₁, c₂]
  · next h => exact absurd (by simpa only [trip] using hc) h

include hE HS₁ HS₂ hR in
/-- `ι`. -/
theorem enumRule_iota (hV₁ : EnumValid H₁ η) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {s : Fin (enumSig k nl).nsorts}
    {c : Fin ((enumSig k nl).nctors s)} {ls : Fin (enumSig k nl).nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin (enumSig k nl).nparams → Expr ζ ℓ n} {ms : Fin (enumSig k nl).nsorts → Expr ζ ℓ n}
    {mins : (s : Fin (enumSig k nl).nsorts) → Fin ((enumSig k nl).nctors s) → Expr ζ ℓ n}
    {fds : Fin ((enumSig k nl).ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin ((enumSig k nl).ctors s c).nrecFields → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (hra : (E.get η).block.LargeElim)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t)
    (hmins : ∀ t c, E[Γ] ⊢ mins t c : (E.get η).block.caseFnType η ls ps ms t c)
    (hfds : ∀ f, E[Γ] ⊢ fds f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))
    (hrec : ∀ f, E[Γ] ⊢ recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))
    (hty : E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c fds recFds : .sort u)
    (hl : E[Γ] ⊢ (E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds)
    (hr : E[Γ] ⊢ (E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds)
    (ihr : HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds)) :
    HSound E M H₁ H₂ HR ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) := by
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have hd := Defeq.iota hra hps hms hmins hfds hrec hty hl hr
  have s₁ := sound_aux hE HS₁ hd hΓ γ₁ hγ₁
  have s₂ := sound_aux hE HS₂ hd hΓ γ₂ hγ₂
  have heqH : denH E M H₁ H₂ HR ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins 0 c fds recFds)
      γ₁ γ₂ ρ = denH E M H₁ H₂ HR ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins 0 c fds recFds)
      γ₁ γ₂ ρ := by
    rw [enum_iotaRhs]
    show denH E M H₁ H₂ HR ν Γ (.recr η 0 ls u ps ms mins _ (.ctor η 0 c ls ps fds recFds)) γ₁ γ₂ ρ
      = _
    rw [denH_recr, hR.recr]
    unfold enumRecH
    split
    · next h =>
      have hv : den E M.M₁ H₁ ν Γ (.ctor η 0 c ls ps fds recFds) γ₁ =
          enumCtorV H₁ η (fun i => (ls i).eval ν) c := by
        rw [den_ctor, enumCtor_eq]
      exact congrArg (fun c' => denH E M H₁ H₂ HR ν Γ (mins 0 c') γ₁ γ₂ ρ)
        (hV₁.inj _ _ _ (hv.symm.trans h.choose_spec.1)).symm
    · next h =>
      exact absurd ⟨c, by simp only [den_ctor, enumCtor_eq], by
        simp only [den_ctor, enumCtor_eq]⟩ h
  refine ⟨heqH, ?_⟩
  rw [heqH, s₁.1, s₂.1]
  exact (ihr γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

include hE HS₁ HS₂ hR in
/-- `η` for a structure without fields (an enumeration with one constructor). -/
theorem enumRule_etaStruct {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin (enumSig k nl).nsorts}
    {c : Fin ((enumSig k nl).nctors s)} {ls : Fin (enumSig k nl).nlevels → Level ℓ}
    {ps : Fin (enumSig k nl).nparams → Expr ζ ℓ n} {is : Fin ((enumSig k nl).nindices s) → Expr ζ ℓ n}
    {maj : Expr ζ ℓ n} (h : (E.get η).block.IsStructure s c) (hΓ : E[Γ] ⊢ ok)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hr : E[Γ] ⊢ h.rebuildTerm η ls ps maj : .ind η s ls ps is)
    (ihmaj : HSound E M H₁ H₂ HR ν Γ maj maj (.ind η s ls ps is)) :
    HSound E M H₁ H₂ HR ν Γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is) := by
  classical
  obtain rfl := Fin.eq_zero s
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have mm₁ := (sound_aux hE HS₁ hmaj hΓ γ₁ hγ₁).2
  have mm₂ := (sound_aux hE HS₂ hmaj hΓ γ₂ hγ₂).2
  rw [den_ind] at mm₁ mm₂
  have wm := (ihmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  rw [denH_ind, hR.ind, witAt_enumRelH mm₁ mm₂] at wm
  have hw : denH E M H₁ H₂ HR ν Γ maj γ₁ γ₂ ρ = ∅ := by
    split at wm
    · exact ZFSet.mem_singleton.1 wm
    · exact absurd wm (ZFSet.notMem_empty _)
  have m₁ := (sound_aux hE HS₁ hr hΓ γ₁ hγ₁).2
  have m₂ := (sound_aux hE HS₂ hr hΓ γ₂ hγ₂).2
  rw [den_ind] at m₁ m₂
  have hc : h.rebuildTerm η ls ps maj = .ctor η 0 c ls ps (fun f => h.projTerm η ls ps f maj)
      h.recursive := rfl
  refine ⟨?_, ?_⟩
  · rw [hc, denH_ctor, hR.ctor, hw]
  · rw [denH_ind, hR.ind, witAt_enumRelH m₁ m₂, hc, denH_ctor, hR.ctor, den_ctor, den_ctor,
      enumCtor_eq, enumCtor_eq]
    have hcond : ∃ c' : Fin k, enumCtorV H₁ η (fun i => (ls i).eval ν) c =
        enumCtorV H₁ η (fun i => (ls i).eval ν) c' ∧
        enumCtorV H₂ η (fun i => (ls i).eval ν) c = enumCtorV H₂ η (fun i => (ls i).eval ν) c' :=
      ⟨c, rfl, rfl⟩
    simp only [hcond, ↓reduceIte]
    exact ZFSet.mem_singleton.2 rfl

end Rules

/-- **The relational rules of an enumeration block** (enumerations). -/
theorem hindRulesAt_enum {k nl : Nat} {η : Head ζ (.inductive (enumSig k nl))} (hE : EnvWF E)
    (HS₁ : HeadSound E M.M₁ H₁ ν) (HS₂ : HeadSound E M.M₂ H₂ ν) (hR : EnumHeadH M H₁ H₂ HR η)
    (hT : TruthFull M) (hV₁ : EnumValid H₁ η) (hV₂ : EnumValid H₂ η) :
    HIndRulesAt E M H₁ H₂ HR ν η where
  ind hΓ hps his _ _ := enumRule_ind hE HS₁ HS₂ hR hT hΓ hps his
  ctor hΓ hps hfds hrec hfl hrl htg _ _ _ _ :=
    enumRule_ctor hE HS₁ HS₂ hR hΓ hps hfds hrec hfl hrl htg
  recr hΓ _ _ _ _ _ hmaj _ _ _ ihmins _ ihmaj _ :=
    enumRule_recr hE HS₁ HS₂ hR hV₁ hV₂ hΓ hmaj ihmins ihmaj
  etaStruct h hΓ _ hmaj hr _ ihmaj _ := enumRule_etaStruct hE HS₁ HS₂ hR h hΓ hmaj hr ihmaj
  iota hΓ hra hps hms hmins hfds hrec hty hl hr _ _ _ _ _ _ ihr :=
    enumRule_iota hE HS₁ HS₂ hR hV₁ hΓ hra hps hms hmins hfds hrec hty hl hr ihr

end NaturalModel.HRelStruct
