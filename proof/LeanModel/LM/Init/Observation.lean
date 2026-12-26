import LM.Init.Initiality
import Pipeline.Front

open Metalean.OldSet

/-!
# The route's first-order observations, against the interface

The composites of the route conclude about the value of a source program `e` (its source value
`v`, `SrcEval`) under the front's hypotheses (`Pipeline.FrontHyp`: the program's Lean environment
is the Lean form of a Metalean environment `E`, the term is the Lean form of a typed Metalean term
`t`). Here that conclusion is read in every `LeanModel`:

* `source_value_interface`: a closed program under `FrontHyp` with source value `v` denotes, in
  every model of `E` in every `LeanModel`, the denotation of the translation `tv` of `v`, a member
  of the denotation of its type; Metalean's material reading (every set model of `E`) is the same
  statement for `Expr.denote`; con-leche's reading is the instance at `conlecheModel V`
  (`source_value_conleche`).
* `source_nat_value`: when the value is a natural number, the program denotes `numW n` in every
  `LeanModel` (`NatReading`), given that the translation of the value is Metalean-equal to the
  numeral (`NumeralTr`: the open step from a first-order value of `Nat` to the numeral; it holds for
  the literal `n`, `numeralTr_lit`).
-/

noncomputable section

namespace LM.Init

open Lean Erasure EraseProof Metalean Metalean.StructSemantics

universe u w

variable {ζ : Sigs}

/-- **The source value of a closed program in every `LeanModel`.** Under the front's
hypotheses (`FrontHyp`, closed: no universe parameters), a program with source value `v` is
Metalean-equal to the translation `tv` of `v`; in every model of `E` in every `LeanModel` it
denotes what `tv` denotes, a member of its type; and the same holds in Metalean's material
reading, in every set model of `E`. -/
theorem source_value_interface {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {e v : Lean.Expr} {t : Metalean.Expr ζ 0 0}
    (hp : Pipeline.FrontHyp ⟨P, ζ, E, B, view, cfg, List.nil, e, t⟩)
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B List.nil) e v) :
    ∃ T tv : Metalean.Expr ζ 0 0, TrM0 E B v tv ∧ E[.nil] ⊢ t ≡ tv : T ∧
      (∀ (M : LeanModel.{w}) (H : HeadSem ζ M.tagged), Models M.taggedQuot M.blocksT E H →
        denC M E H t = denC M E H tv ∧
          M.tagged.Mem (denC M E H t) (M.tagged.decode (denC M E H T))) ∧
      ∀ m : Env.Model.{u} E,
        LM.SetInst.setDen m t = LM.SetInst.setDen m tv ∧
          LM.SetInst.setDen m t ∈ LM.SetInst.setDen m T := by
  obtain ⟨T, hT⟩ := hp.hty
  obtain ⟨tv, htv, hd⟩ :=
    SrcEval.defeq hp.henv hp.hwf (fun _ => CollectSub.findDecl_of_view hp.hview) hp.he hT hev
  refine ⟨T, tv, htv, hd, fun M H hM => ?_, fun m => ?_⟩
  · have s := soundness_tagged M M.blocksT hM hp.hwf (fun _ => 0) hd .nil Fin.elim0 trivial
    exact ⟨s.1, s.2⟩
  · exact LM.SetInst.defeq_set hp.hwf hd m

/-- The instance at con-leche's model: the program denotes the translated value in every model
of `E` in `conlecheModel V`. -/
theorem source_value_conleche (V : Type (u + 1)) [_root_.ConLeche.SetTheory V]
    {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {e v : Lean.Expr} {t : Metalean.Expr ζ 0 0}
    (hp : Pipeline.FrontHyp ⟨P, ζ, E, B, view, cfg, List.nil, e, t⟩)
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B List.nil) e v) :
    ∃ tv : Metalean.Expr ζ 0 0, TrM0 E B v tv ∧
      ∀ H : HeadSem ζ (LM.CL.conlecheModel V).tagged,
        Models (LM.CL.conlecheModel V).taggedQuot (LM.CL.conlecheModel V).blocksT E H →
        denC (LM.CL.conlecheModel V) E H t = denC (LM.CL.conlecheModel V) E H tv := by
  obtain ⟨T, tv, htv, -, hR, -⟩ := source_value_interface.{u, u + 1} hp hev
  exact ⟨tv, htv, fun H hM => (hR _ H hM).1⟩

/-- **The open step from a first-order value of `Nat` to the numeral**: every translation of the
value `v` is Metalean-equal to the numeral `natLitM ηN n`. -/
def NumeralTr (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive natSig)) (v : Lean.Expr)
    (n : Nat) : Prop :=
  ∀ tv : Metalean.Expr ζ 0 0, TrM0 E B v tv → ∀ T, E[.nil] ⊢ tv : T → E[.nil] ⊢ tv ≡ natLitM ηN n : T

/-- The literal `n` satisfies `NumeralTr`. -/
theorem numeralTr_lit {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive natSig)} {n : Nat}
    (hB : B ``Nat = some (.ind ηN 0)) : NumeralTr E B ηN (.lit (.natVal n)) n := by
  intro tv htv T hT
  obtain ⟨ηN', hB', rfl⟩ := CLB.trM_lit_inv htv
  rw [hB] at hB'
  cases hB'
  exact hT

/-- **A program of type `Nat` in every `LeanModel`.** Under the front's hypotheses, a program
whose source value `v` is a natural number `n` (`NumeralTr`) denotes `numW n` in every model of
`E` in every `LeanModel` (`NatReading`). -/
theorem source_nat_value {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {e v : Lean.Expr} {t : Metalean.Expr ζ 0 0}
    (hp : Pipeline.FrontHyp ⟨P, ζ, E, B, view, cfg, List.nil, e, t⟩)
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B List.nil) e v)
    {ηN : Head ζ (.inductive natSig)} {n : Nat} (hlev : NatAbove E ηN)
    (htr : NumeralTr E B ηN v n) :
    ∀ (M : LeanModel.{w}) (H : HeadSem ζ M.tagged), Models M.taggedQuot M.blocksT E H →
      NatReading M E H ηN (denC M E H t) n := by
  obtain ⟨T, tv, htv, hd, -, -⟩ := source_value_interface.{0, w} hp hev
  have hd' := hd.trans (htr tv htv T hd.right)
  exact fun M H hM => lm_nat_value M hM hp.hwf hlev hd'

end LM.Init

end
