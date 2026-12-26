import NaturalModel.HRelStruct.IffBlock
import Metalean.Checker.Acceleration.Literal

/-!
# The relational rules of a `Bool` block

A block of signature `Bool.sig` (one sort, no parameters or indices, two constructors without
fields) at a level `≠ 0`. The relation of the type relates two values exactly when they are the
values of the same constructor in the two models, with the canonical witness `∅` (`boolRelH`); the
constructors have the witness `∅`; the recursor has the witness of the minor premise of the
constructor that the major premise's values come from (`BoolHeadH`).

Hypotheses on the models, besides Metalean's `HeadSound`:
* `BoolValid` in each model: the two constructor values are distinct, and the recursor at a
  constructor value has the value of the minor premise of that constructor (the semantic `ι` rule),
* `DataFull M`: every relation between the members of two types of a level `≠ 0` with values in
  `{∅, {∅}}` is admissible (`parS_dataFull` at Metalean's tower `sTower`),
* the level of the block is not `0`.

`hindRulesAt_bool`: the five relational rules (formation, constructors, recursor, `ι`, and the
vacuous structure `η`).
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe w

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {M : HModelS.{w}} {H₁ : HeadSem ζ M.M₁}
  {H₂ : HeadSem ζ M.M₂} {HR : HeadSemH ζ M} {ν : Param ℓ → Nat}

/-! ## The law `DataFull` -/

variable (M) in
/-- Every relation between the members of two types of a level `≠ 0` with values in `{∅, {∅}}` is
admissible. -/
def DataFull : Prop :=
  ∀ (k : Nat), k ≠ 0 → ∀ (A₁ : M.M₁.U k) (A₂ : M.M₂.U k) (f : ZFSet.{w} → ZFSet.{w} → ZFSet.{w}),
    (∀ a₁ a₂, f a₁ a₂ ∈ truth) →
    (Aczel.lam (M.D₁ ⟨k, A₁⟩) fun a₁ => Aczel.lam (M.D₂ ⟨k, A₂⟩) fun a₂ => f a₁ a₂) ∈ M.U k A₁ A₂

theorem parS_dataFull {M₁ M₂ : StructModel.{w}} {code₁ : M₁.Obj → ZFSet.{w}}
    {code₂ : M₂.Obj → ZFSet.{w}}
    {inj₁ : ∀ (A : M₁.Ty) (x y : M₁.Elt A), code₁ (M₁.enc A x) = code₁ (M₁.enc A y) → x = y}
    {inj₂ : ∀ (A : M₂.Ty) (x y : M₂.Elt A), code₂ (M₂.enc A x) = code₂ (M₂.enc A y) → x = y} :
    DataFull (parS sTower M₁ M₂ code₁ code₂ inj₁ inj₂) := by
  intro k hk A₁ A₂ f hf
  dsimp only [parS]
  unfold relSetW
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact aczel_lam_mem_pi fun a₁ _ => aczel_lam_mem_pi fun a₂ _ =>
    mem_type_of_mem (truth_mem_type k') (hf a₁ a₂)

/-! ## Constructor values and the relational heads -/

/-- The value of a constructor of a `Bool` block (in one model). -/
noncomputable def boolCtor {N : StructModel.{w}} (H : HeadSem ζ N) (η : Head ζ (.inductive Bool.sig))
    (us : Fin 0 → Nat) (c : Fin 2) : N.Obj :=
  H.ctor η 0 c us (fun _ => none) (fun _ => none) (fun _ => none)

theorem bool_nfields (c : Fin 2) : (Bool.sig.ctors 0 c).nfields = 0 := by
  fin_cases c <;> rfl

theorem bool_nrecFields (c : Fin 2) : (Bool.sig.ctors 0 c).nrecFields = 0 := by
  fin_cases c <;> rfl

theorem bool_fun_eq {X : Sort _} {c : Fin 2} (f g : Fin (Bool.sig.ctors 0 c).nfields → X) :
    f = g :=
  funext fun i => by have h := i.isLt; have h2 := bool_nfields c; omega

theorem bool_rfun_eq {X : Sort _} {c : Fin 2} (f g : Fin (Bool.sig.ctors 0 c).nrecFields → X) :
    f = g :=
  funext fun i => by have h := i.isLt; have h2 := bool_nrecFields c; omega

/-- Any application of a constructor head is its value. -/
theorem boolCtor_eq {N : StructModel.{w}} (H : HeadSem ζ N) (η : Head ζ (.inductive Bool.sig))
    (us : Fin 0 → Nat) (c : Fin 2) (ps : Fin 0 → N.Obj)
    (fds : Fin (Bool.sig.ctors 0 c).nfields → N.Obj)
    (recFds : Fin (Bool.sig.ctors 0 c).nrecFields → N.Obj) :
    H.ctor η 0 c us ps fds recFds = boolCtor H η us c := by
  unfold boolCtor
  rw [bool_fun_eq fds (fun _ => none), bool_rfun_eq recFds (fun _ => none),
    Subsingleton.elim ps (fun _ => none)]

/-- The semantic hypotheses on one model: distinct constructor values, and the recursor at a
constructor value has the value of that constructor's minor premise. -/
structure BoolValid {N : StructModel.{w}} (H : HeadSem ζ N) (η : Head ζ (.inductive Bool.sig)) :
    Prop where
  inj : ∀ us, boolCtor H η us 0 ≠ boolCtor H η us 1
  recr : ∀ us l ps ms mins is (c : Fin 2),
    H.recr η 0 us l ps ms mins is (boolCtor H η us c) = mins 0 c

theorem boolCtor_inj {N : StructModel.{w}} {H : HeadSem ζ N} {η : Head ζ (.inductive Bool.sig)}
    (hV : BoolValid H η) {us : Fin 0 → Nat} {c c' : Fin 2}
    (h : boolCtor H η us c = boolCtor H η us c') : c = c' := by
  fin_cases c <;> fin_cases c'
  · rfl
  · exact absurd h (hV.inj us)
  · exact absurd h.symm (hV.inj us)
  · rfl

open Classical in
/-- The relation of a `Bool` type: the values of the same constructor. -/
noncomputable def boolRelH (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁) (H₂ : HeadSem ζ M.M₂)
    (η : Head ζ (.inductive Bool.sig)) (us : Fin 0 → Nat) (ps : Fin 0 → Trip M)
    (is : Fin 0 → Trip M) : ZFSet.{w} :=
  Aczel.lam (M.D₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))))
    fun a₁ => Aczel.lam (M.D₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1)
      (fun i => (is i).2.1)))) fun a₂ =>
        if ∃ c : Fin 2,
          M.d₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))) a₁ =
              boolCtor H₁ η us c ∧
            M.d₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1) (fun i => (is i).2.1))) a₂ =
              boolCtor H₂ η us c
        then {∅} else ∅

open Classical in
/-- The witness of the recursor of a `Bool` block: the minor premise's witness at the constructor of
the major premise's values. -/
noncomputable def boolRecH (M : HModelS.{w}) (H₁ : HeadSem ζ M.M₁) (H₂ : HeadSem ζ M.M₂)
    (η : Head ζ (.inductive Bool.sig)) (us : Fin 0 → Nat)
    (mins : (s : Fin Bool.sig.nsorts) → Fin (Bool.sig.nctors s) → Trip M) (maj : Trip M) :
    ZFSet.{w} :=
  if h : ∃ c : Fin 2, maj.1 = boolCtor H₁ η us c ∧ maj.2.1 = boolCtor H₂ η us c
  then (mins 0 h.choose).2.2 else ∅

variable (M H₁ H₂ HR) in
/-- The relational head semantics at a `Bool` head. -/
structure BoolHeadH (η : Head ζ (.inductive Bool.sig)) : Prop where
  ind : ∀ us ps is, HR.ind η 0 us ps is = boolRelH M H₁ H₂ η us ps is
  ctor : ∀ c us ps fds recFds, HR.ctor η 0 c us ps fds recFds = ∅
  recr : ∀ us l ps ms mins is maj, HR.recr η 0 us l ps ms mins is maj =
    boolRecH M H₁ H₂ η us mins maj

/-- The witnesses of the relational `Bool` at two members. -/
theorem witAt_boolRelH {η : Head ζ (.inductive Bool.sig)} {us : Fin 0 → Nat}
    {ps : Fin 0 → Trip M} {is : Fin 0 → Trip M} {x₁ : M.M₁.Obj} {x₂ : M.M₂.Obj}
    (h₁ : M.M₁.Mem x₁ (M.M₁.decode (H₁.ind η 0 us (fun p => (ps p).1) (fun i => (is i).1))))
    (h₂ : M.M₂.Mem x₂ (M.M₂.decode (H₂.ind η 0 us (fun p => (ps p).2.1) (fun i => (is i).2.1)))) :
    open Classical in
    M.witAt (boolRelH M H₁ H₂ η us ps is) x₁ x₂ =
      if ∃ c : Fin 2, x₁ = boolCtor H₁ η us c ∧ x₂ = boolCtor H₂ η us c then {∅} else ∅ := by
  rw [boolRelH, HModelS.witAt_lam _ _ _ _ _ _ (code_mem_codesOf h₁) (code_mem_codesOf h₂),
    M.d₁_code h₁, M.d₂_code h₂]

/-! ## Syntax of a `Bool` block -/

section Syntax

variable {η : Head ζ (.inductive Bool.sig)}

theorem bool_caseFnType {n : Nat} {ls : Fin 0 → Level ℓ} (ps : Fin 0 → Expr ζ ℓ n)
    (ms : Fin 1 → Expr ζ ℓ n) (c : Fin 2) :
    ∃ (P : Fin 0 → Expr ζ ℓ n) (F : Fin (Bool.sig.ctors 0 c).nfields → Expr ζ ℓ n)
      (R : Fin (Bool.sig.ctors 0 c).nrecFields → Expr ζ ℓ n),
      (E.get η).block.caseFnType η ls ps ms 0 c = .app (ms 0) (.ctor η 0 c ls P F R) := by
  fin_cases c
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

theorem bool_iotaRhs {n : Nat} {ls : Fin 0 → Level ℓ} {u : Level ℓ} (ps : Fin 0 → Expr ζ ℓ n)
    (ms : Fin 1 → Expr ζ ℓ n)
    (mins : (s : Fin Bool.sig.nsorts) → Fin (Bool.sig.nctors s) → Expr ζ ℓ n) (c : Fin 2)
    (fds : Fin (Bool.sig.ctors 0 c).nfields → Expr ζ ℓ n)
    (recFds : Fin (Bool.sig.ctors 0 c).nrecFields → Expr ζ ℓ n) :
    (E.get η).block.iotaRhs η ls u ps ms mins 0 c fds recFds = mins 0 c := by
  fin_cases c
  · rfl
  · rfl

end Syntax

theorem boolRecH_congr {η : Head ζ (.inductive Bool.sig)} {us : Fin 0 → Nat}
    {mins mins' : (s : Fin Bool.sig.nsorts) → Fin (Bool.sig.nctors s) → Trip M} {maj maj' : Trip M}
    (h1 : maj.1 = maj'.1) (h2 : maj.2.1 = maj'.2.1) (hm : ∀ c : Fin 2, (mins 0 c).2.2 = (mins' 0 c).2.2) :
    boolRecH M H₁ H₂ η us mins maj = boolRecH M H₁ H₂ η us mins' maj' := by
  obtain ⟨a₁, a₂, a₃⟩ := maj
  obtain ⟨b₁, b₂, b₃⟩ := maj'
  dsimp only at h1 h2
  subst h1 h2
  unfold boolRecH
  split
  · next h => exact hm _
  · rfl

/-! ## The rules -/

section Rules

variable {η : Head ζ (.inductive Bool.sig)} (hE : EnvWF E) (HS₁ : HeadSound E M.M₁ H₁ ν)
  (HS₂ : HeadSound E M.M₂ H₂ ν) (hR : BoolHeadH M H₁ H₂ HR η)

include hE HS₁ HS₂ hR in
/-- Formation. -/
theorem boolRule_ind (hD : DataFull M)
    (hL : ∀ ls : Fin 0 → Level ℓ, ((E.get η).block.level{ls}).eval ν ≠ 0) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {s : Fin Bool.sig.nsorts} {ls : Fin Bool.sig.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin Bool.sig.nparams → Expr ζ ℓ n} {is₁ is₂ : Fin (Bool.sig.nindices s) → Expr ζ ℓ n}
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
  · have hlev := hL ls
    have m₁ := sI₁.2
    have m₂ := sI₂.2
    rw [den_sort] at m₁ m₂
    have d₁ := decode_of_mem_sortVal m₁
    have d₂ := decode_of_mem_sortVal m₂
    rw [decode_sortVal] at m₁ m₂
    rw [denH_sort, HModelS.witAt_uR _ _ m₁ m₂, denH_ind, hR.ind]
    rw [den_ind] at d₁ d₂
    revert d₁ d₂
    generalize ((E.get η).block.level{ls}).eval ν = k at hlev ⊢
    intro d₁ d₂
    rw [boolRelH, d₁, d₂, den_ind, den_ind]
    exact hD k hlev _ _ _ fun _ _ => ite_mem_truth _

include hE HS₁ HS₂ hR in
/-- The constructors. -/
theorem boolRule_ctor {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Bool.sig.nsorts}
    {c : Fin (Bool.sig.nctors s)} {ls : Fin Bool.sig.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin Bool.sig.nparams → Expr ζ ℓ n}
    {fds₁ fds₂ : Fin (Bool.sig.ctors s c).nfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin (Bool.sig.ctors s c).nrecFields → Expr ζ ℓ n}
    {fieldLevels : Fin (Bool.sig.ctors s c).nfields → Level ℓ}
    {recFieldLevels : Fin (Bool.sig.ctors s c).nrecFields → Level ℓ} (hΓ : E[Γ] ⊢ ok)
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
  rw [denH_ctor, hR.ctor, denH_ind, hR.ind, witAt_boolRelH m₁ m₂, den_ctor, den_ctor,
    boolCtor_eq, boolCtor_eq]
  have hc : ∃ c' : Fin 2, boolCtor H₁ η (fun i => (ls i).eval ν) c =
      boolCtor H₁ η (fun i => (ls i).eval ν) c' ∧
      boolCtor H₂ η (fun i => (ls i).eval ν) c = boolCtor H₂ η (fun i => (ls i).eval ν) c' :=
    ⟨c, rfl, rfl⟩
  simp only [hc, ↓reduceIte]
  exact ZFSet.mem_singleton.2 rfl

include hE HS₁ HS₂ hR in
/-- The recursor: its witness is the minor premise's of the major premise's constructor. -/
theorem boolRule_recr (hV₁ : BoolValid H₁ η) (hV₂ : BoolValid H₂ η)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin Bool.sig.nsorts} {ls : Fin Bool.sig.nlevels → Level ℓ}
    {l : Level ℓ} {ps₁ ps₂ : Fin Bool.sig.nparams → Expr ζ ℓ n}
    {ms₁ ms₂ : Fin Bool.sig.nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (s : Fin Bool.sig.nsorts) → Fin (Bool.sig.nctors s) → Expr ζ ℓ n}
    {is₁ is₂ : Fin (Bool.sig.nindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n}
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
    exact boolRecH_congr sM₁.1 sM₂.1 fun c => (ihmins 0 c γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1
  -- the major premise: the values of one constructor, with the witness `∅`
  have mm₁ := sM₁.2
  have mm₂ := sM₂.2
  rw [den_ind] at mm₁ mm₂
  have wm := (ihmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  rw [denH_ind, hR.ind, witAt_boolRelH mm₁ mm₂] at wm
  have hc : ∃ c : Fin 2, den E M.M₁ H₁ ν Γ maj₁ γ₁ = boolCtor H₁ η (fun i => (ls i).eval ν) c ∧
      den E M.M₂ H₂ ν Γ maj₁ γ₂ = boolCtor H₂ η (fun i => (ls i).eval ν) c := by
    by_contra hne
    simp only [hne, ↓reduceIte] at wm
    exact ZFSet.notMem_empty _ wm
  simp only [hc, ↓reduceIte] at wm
  have hw : denH E M H₁ H₂ HR ν Γ maj₁ γ₁ γ₂ ρ = ∅ := ZFSet.mem_singleton.1 wm
  rw [denH_recr, hR.recr]
  unfold boolRecH
  split
  · next h =>
    obtain ⟨e₁, e₂⟩ := h.choose_spec
    have hmin := (ihmins 0 h.choose γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
    obtain ⟨P, F, R, hcf⟩ := bool_caseFnType (E := E) (η := η) (ls := ls) ps₁ ms₁ h.choose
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
    rw [denH_app, denH_app, den_ctor, den_ctor, boolCtor_eq, boolCtor_eq, denH_ctor, hR.ctor, hw]
    have c₁ : M.code₁ (den E M.M₁ H₁ ν Γ maj₁ γ₁) =
        M.code₁ (boolCtor H₁ η (fun i => (ls i).eval ν) h.choose) := congrArg _ e₁
    have c₂ : M.code₂ (den E M.M₂ H₂ ν Γ maj₁ γ₂) =
        M.code₂ (boolCtor H₂ η (fun i => (ls i).eval ν) h.choose) := congrArg _ e₂
    rw [c₁, c₂]
  · next h => exact absurd (by simpa only [trip] using hc) h

include hE HS₁ HS₂ hR in
/-- `ι`. -/
theorem boolRule_iota (hV₁ : BoolValid H₁ η) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {s : Fin Bool.sig.nsorts}
    {c : Fin (Bool.sig.nctors s)} {ls : Fin Bool.sig.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin Bool.sig.nparams → Expr ζ ℓ n} {ms : Fin Bool.sig.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin Bool.sig.nsorts) → Fin (Bool.sig.nctors s) → Expr ζ ℓ n}
    {fds : Fin (Bool.sig.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (Bool.sig.ctors s c).nrecFields → Expr ζ ℓ n}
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
    rw [bool_iotaRhs]
    show denH E M H₁ H₂ HR ν Γ (.recr η 0 ls u ps ms mins _ (.ctor η 0 c ls ps fds recFds)) γ₁ γ₂ ρ
      = _
    rw [denH_recr, hR.recr]
    unfold boolRecH
    split
    · next h =>
      have hv : den E M.M₁ H₁ ν Γ (.ctor η 0 c ls ps fds recFds) γ₁ =
          boolCtor H₁ η (fun i => (ls i).eval ν) c := by
        rw [den_ctor, boolCtor_eq]
      exact congrArg (fun c' => denH E M H₁ H₂ HR ν Γ (mins 0 c') γ₁ γ₂ ρ)
        (boolCtor_inj hV₁ (hv.symm.trans h.choose_spec.1)).symm
    · next h =>
      exact absurd ⟨c, by simp only [den_ctor, boolCtor_eq], by
        simp only [den_ctor, boolCtor_eq]⟩ h
  refine ⟨heqH, ?_⟩
  rw [heqH, s₁.1, s₂.1]
  exact (ihr γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

end Rules

/-- **The relational rules of a `Bool` block** (`Bool`). -/
theorem hindRulesAt_bool {η : Head ζ (.inductive Bool.sig)} (hE : EnvWF E)
    (HS₁ : HeadSound E M.M₁ H₁ ν) (HS₂ : HeadSound E M.M₂ H₂ ν) (hR : BoolHeadH M H₁ H₂ HR η)
    (hD : DataFull M) (hL : ∀ ls : Fin 0 → Level ℓ, ((E.get η).block.level{ls}).eval ν ≠ 0)
    (hV₁ : BoolValid H₁ η) (hV₂ : BoolValid H₂ η) :
    HIndRulesAt E M H₁ H₂ HR ν η where
  ind hΓ hps his _ _ := boolRule_ind hE HS₁ HS₂ hR hD hL hΓ hps his
  ctor hΓ hps hfds hrec hfl hrl htg _ _ _ _ :=
    boolRule_ctor hE HS₁ HS₂ hR hΓ hps hfds hrec hfl hrl htg
  recr hΓ _ _ _ _ _ hmaj _ _ _ ihmins _ ihmaj _ :=
    boolRule_recr hE HS₁ HS₂ hR hV₁ hV₂ hΓ hmaj ihmins ihmaj
  etaStruct := by
    intro n Γ s c ls ps is maj h
    exact absurd ((h.ctor_unique ⟨0, by show (0 : Nat) < 2; omega⟩).trans
      (h.ctor_unique ⟨1, by show (1 : Nat) < 2; omega⟩).symm)
      (by simp)
  iota hΓ hra hps hms hmins hfds hrec hty hl hr _ _ _ _ _ _ ihr :=
    boolRule_iota hE HS₁ HS₂ hR hV₁ hΓ hra hps hms hmins hfds hrec hty hl hr ihr

end NaturalModel.HRelStruct
