import NaturalModel.Er.FundEr

/-!
# The fields of `HeadCases` at one head

`HCConst`, `HCCtor`, `HCRecr`, `HCQuotMk`, `HCQuotLift`: the field of `HeadCases` at one head, for
every predicate on valuations and realizer lists with `EnvOK`. `headCases_of_heads` assembles
`HeadCases` from them at the allowed heads. Each class of heads is proved by one lemma in this
directory.
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3

universe u

variable {ζ : Sigs} (E : Env ζ) {M : StructModel.{u}} (H : HeadSem ζ M) {ρ : RParams}
  (S : AsmStruct M (kleene.{u} ρ)) (Ep : ErParamsZ ζ)

/-- The `const` field of `HeadCases` at `η`. -/
def HCConst {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ (ls : Fin nl → Level 0) (T : Expr ζ 0 n),
      E[Γ] ⊢ .const η ls : T → RealP E H S P Γ (.const η ls) T (Ep.cst η (zpat ls))

/-- The `ctor` field of `HeadCases` at `η`. -/
def HCCtor {ι : IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
      (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
      (fds : Fin (ι.ctors si c).nfields → Expr ζ 0 n)
      (recFds : Fin (ι.ctors si c).nrecFields → Expr ζ 0 n)
      (tf : Fin (ι.ctors si c).nfields → LBTerm) (tr : Fin (ι.ctors si c).nrecFields → LBTerm)
      (T : Expr ζ 0 n), E[Γ] ⊢ .ctor η si c ls ps fds recFds : T →
      (∀ f T', E[Γ] ⊢ fds f : T' → RealP E H S P Γ (fds f) T' (tf f)) →
      (∀ f T', E[Γ] ⊢ recFds f : T' → RealP E H S P Γ (recFds f) T' (tr f)) →
      RealP E H S P Γ (.ctor η si c ls ps fds recFds) T
        (Ep.ctor η si.val c.val (List.ofFn tf ++ List.ofFn tr))

/-- The `recr` field of `HeadCases` at `η`. -/
def HCRecr {ι : IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ (si : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0) (l : Level 0)
      (ps : Fin ι.nparams → Expr ζ 0 n) (ms : Fin ι.nsorts → Expr ζ 0 n)
      (mins : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Expr ζ 0 n)
      (is : Fin (ι.nindices si) → Expr ζ 0 n) (maj : Expr ζ 0 n)
      (tm : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → LBTerm) (tmaj : LBTerm) (T : Expr ζ 0 n),
      l.eval ν0 ≠ 0 → E[Γ] ⊢ .recr η si ls l ps ms mins is maj : T →
      (∀ s' c T', E[Γ] ⊢ mins s' c : T' → RealP E H S P Γ (mins s' c) T' (tm s' c)) →
      (∀ T', E[Γ] ⊢ maj : T' → RealP E H S P Γ maj T' tmaj) →
      RealP E H S P Γ (.recr η si ls l ps ms mins is maj) T
        (Ep.recr η si.val (List.flatten (List.ofFn fun s' => List.ofFn fun c => tm s' c)) tmaj)

/-- The `quotMk` field of `HeadCases` at `η`. -/
def HCQuotMk (η : Head ζ .quot) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ (l : Level 0) (α r a T : Expr ζ 0 n) (ta : LBTerm),
      E[Γ] ⊢ .quotMk η l α r a : T →
      (∀ T', E[Γ] ⊢ a : T' → RealP E H S P Γ a T' ta) →
      RealP E H S P Γ (.quotMk η l α r a) T ta

/-- The `quotLift` field of `HeadCases` at `η`. -/
def HCQuotLift (η : Head ζ .quot) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ (l₁ l₂ : Level 0) (α r β f h a T : Expr ζ 0 n)
      (tf ta : LBTerm), l₂.eval ν0 ≠ 0 → E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h a : T →
      (∀ T', E[Γ] ⊢ f : T' → RealP E H S P Γ f T' tf) →
      (∀ T', E[Γ] ⊢ a : T' → RealP E H S P Γ a T' ta) →
      RealP E H S P Γ (.quotLift η l₁ l₂ α r β f h a) T (.app tf ta)

variable {E H S Ep}

/-- **`HeadCases` from its fields at the allowed heads.** -/
theorem headCases_of_heads {A : Allow ζ}
    (hc : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), A.const η →
      HCConst E H S Ep η)
    (hk : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), A.ctor η → HCCtor E H S Ep η)
    (hr : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), A.recr η → HCRecr E H S Ep η)
    (hm : ∀ η : Head ζ .quot, A.quot η → HCQuotMk E H S η)
    (hl : ∀ η : Head ζ .quot, A.quot η → HCQuotLift E H S η) : HeadCases E H S Ep A where
  const hP hΓ _ _ η ls T hA ht := hc η hA hP hΓ ls T ht
  ctor hP hΓ _ η si c ls ps fds recFds tf tr T hA ht h1 h2 :=
    hk η hA hP hΓ si c ls ps fds recFds tf tr T ht h1 h2
  recr hP hΓ _ η si ls l ps ms mins is maj tm tmaj T hA hl ht h1 h2 :=
    hr η hA hP hΓ si ls l ps ms mins is maj tm tmaj T hl ht h1 h2
  quotMk hP hΓ η l α r a T ta hA ht h := hm η hA hP hΓ l α r a T ta ht h
  quotLift hP hΓ η l₁ l₂ α r β f h a T tf ta hA hl₂ ht h1 h2 :=
    hl η hA hP hΓ l₁ l₂ α r β f h a T tf ta hl₂ ht h1 h2

end NaturalModel.E4
