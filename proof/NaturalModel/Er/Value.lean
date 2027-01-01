import NaturalModel.Er.FundEr
import NaturalModel.Er.Arity
import NaturalModel.Tower.UsesB
import NaturalModel.Tower.ValueCert

/-!
# The certificate of an emitted program and its value theorem

`SrcTied`: the declaration of a kept definition holds an erasure of the kernel value of the
definition, **in which the kept constants are older than the definition** (`Allow.below`). Without
the order the declaration `c := c` is accepted, because `c` is convertible to its value
(`Er/Loop.lean`).

`CertZ`: the certificate, with the erasure parameters `epOf N`. `value_er`: every erasure of a closed
term of type `Nat` runs to the numeral that the term denotes. The numerals are a parameter: at
`epOf N` they are the named constructors `numZ`, and cannot be machine numbers (`natReal_enc_false`).
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  (S : AsmStruct M (kleene.{u} ρ))

/-- The allowed heads, with only the constants that are older than `η`: `headPos` counts from the last
entry, so an older entry has a larger number. -/
def Allow.below (A : Allow ζ) {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) :
    Allow ζ where
  const θ := A.const θ ∧ headPos η < headPos θ
  ctor := A.ctor
  recr := A.recr
  quot := A.quot

variable (E) in
/-- **A kept constant is a definition whose emitted body is an erasure of its kernel value**, at
every pattern, over older constants, or it is one of the given constants `G` (each with a realizer
proved from equations that the environment proves, as for `WellFounded.fix`). An `opaque` constant and
an axiom have no body in `E` and are kept only through `G`. -/
structure SrcTied (lenv : GlobalDeclarations) (N : Names ζ) (pf ty : ProofOracle ζ) (A : Allow ζ)
    (G : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → Prop) : Prop where
  kinds : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), A.const η →
    kind = .def ∨ G η
  bodies : ∀ {nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0), A.const η → ¬ G η →
    ∃ cb body, lookupConst lenv (N.cst η (zpat ls)) = some cb ∧ cb.cst_body = some body ∧
      Er (epOf N) pf ty (Allow.below A η) (CvE E) Ctx.nil Subst.id ((E.get η).defValue{ls}) body

variable (E H) in
/-- **The certificate of an emitted program.** Its erasure parameters are `epOf N`; nothing is
chosen. -/
structure CertZ (N : Names ζ) (pf ty : ProofOracle ζ) (A : Allow ζ)
    (G : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → Prop) : Prop where
  wf : EnvWF E
  sound : HeadSound E M H ν0
  pfOK : OracleOK E pf
  tyOK : TyOK E H ty
  heads : HeadCases E H S (epOf N) A
  src : SrcTied E ρ.lenv N pf ty A G

variable (E H) in
/-- The numbers of the model: a realizer of an element of `Nat` is the numeral `num k` of the literal
`k` that the element denotes. For machine numbers `num` is `AsmNat.enc`; for `nat := .peano` it is
`numZ`. -/
structure NatReal (num : ℕ → LBTerm) (η : Head ζ (.inductive EraseProof.Test.NVL.nSig)) : Prop where
  rel : ∀ o w, S.RelO (M.decode (den E M H ν0 .nil (EraseProof.Test.NVL.mN η) Fin.elim0)) o w →
    ∃ k : ℕ, w = num k ∧ o = den E M H ν0 .nil (natLitM η k) Fin.elim0
  inj : ∀ j k : ℕ, den E M H ν0 .nil (natLitM η j) Fin.elim0 =
    den E M H ν0 .nil (natLitM η k) Fin.elim0 → j = k

/-- The numeral `k` in the named constructors of `Nat`. -/
def numZ (N : Names ζ) (η : Head ζ (.inductive EraseProof.Test.NVL.nSig)) : ℕ → LBTerm
  | 0 => (N.ctor η 0 0).term List.nil
  | k + 1 => (N.ctor η 0 1).term (List.cons (numZ N η k) List.nil)

/-- The value of a constructor without arguments is no machine number. -/
theorem ev_construct_ne_enc {i : InductiveId} {c k : ℕ} :
    ¬ Ev ρ (.construct i c List.nil) (AsmNat.enc k) := by
  intro h
  have hne : ∀ as, AsmNat.enc k ≠ .construct i c as := by
    intro as
    unfold AsmNat.enc
    split
    · intro h; cases h
    · intro h; cases h
  generalize he : AsmNat.enc k = w at h hne
  cases h.inv with
  | atom _ => exact hne _ rfl
  | constructBlock _ _ _ _ => exact hne _ rfl

/-- **With the erasures `epOf N` the numbers cannot be machine numbers**, when the constructors of
`Nat` are allowed: zero is the named constructor, which has no machine number as its value. So the
value theorem at `epOf N` is about the numerals `numZ`. -/
theorem natReal_enc_false {N : Names ζ} {A : Allow ζ}
    {η : Head ζ (.inductive EraseProof.Test.NVL.nSig)}
    (hn : (E.get η).block = EraseProof.Test.NVL.nBlock) (hA : A.ctor η)
    (hp : (N.ctor η 0 0).npars = 0) (ho : (N.ctor η 0 0).order = List.nil)
    (HC : HeadCases E H S (epOf N) A) : ¬ NatReal E H S AsmNat.enc η := by
  intro hN
  have ht : E[.nil] ⊢ (EraseProof.Test.NVL.mZ η : Expr ζ 0 0) : EraseProof.Test.NVL.mN η :=
    EraseProof.Test.NVL.mZ_typed hn
  have R := HC.ctor (P := RSub E H S Ctx.nil Subst.id) (envOK_rsub S Ctx.nil Subst.id) .nil η 0 0
    _ _ _ _ Fin.elim0 Fin.elim0 _ hA ht (fun f => f.elim0) (fun f => f.elim0)
  obtain ⟨⟨w, hw⟩, hR⟩ := R Fin.elim0 List.nil ⟨trivial, rfl, by simp, fun v => Fin.elim0 v⟩
  obtain ⟨k, rfl, -⟩ := hN.rel _ _ (hR w hw).2
  have e : (epOf N).ctor η 0 0 (List.ofFn (Fin.elim0 : Fin 0 → LBTerm) ++ List.ofFn Fin.elim0) =
      .construct (N.ctor η 0 0).ind (N.ctor η 0 0).tag List.nil := by
    simp [epOf, CtorName.term, hp, ho, mkApps]
  exact ev_construct_ne_enc (e ▸ hw)

/-- **The value theorem for the relation**: every erasure of a closed term of type `Nat` runs to
the numeral that the term denotes. -/
theorem value_er {N : Names ζ} {pf ty : ProofOracle ζ} {A : Allow ζ}
    {G : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → Prop}
    (C : CertZ E H S N pf ty A G) {η : Head ζ (.inductive EraseProof.Test.NVL.nSig)}
    {num : ℕ → LBTerm} (hN : NatReal E H S num η) {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : EraseProof.Test.NVL.mN η) {tb : LBTerm}
    (he : Er (epOf N) pf ty A (CvE E) Ctx.nil Subst.id t tb) :
    ∃ k : ℕ, Ev ρ tb (num k) ∧
      ∀ j : ℕ, den E M H ν0 .nil t Fin.elim0 = den E M H ν0 .nil (natLitM η j) Fin.elim0 ↔ j = k := by
  have hsub : t.subst Subst.id = t := Expr.subst_id t
  have R := er_fundamental S C.wf C.sound C.pfOK C.tyOK (epOf_closed N) C.heads he .nil
    (fun v => Fin.elim0 v) (hsub.symm ▸ ht)
  rw [hsub] at R
  have C0 := R Fin.elim0 List.nil ⟨trivial, rfl, by simp, fun v => Fin.elim0 v⟩
  obtain ⟨⟨w, hw⟩, hR⟩ := C0
  obtain ⟨k, rfl, hk⟩ := hN.rel _ _ (hR w hw).2
  exact ⟨k, hw, fun j => ⟨fun hj => hN.inj _ _ (hj.symm.trans hk), fun hj => hj ▸ hk⟩⟩

end NaturalModel.E4
