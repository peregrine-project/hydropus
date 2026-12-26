import LM.Init.Numeral
import MetaleanExt.Compat.Typing.Inversion
import LM.Metalean.Instance
import LcnfProof.ProgModel.LitResult
import EraseProof.Final

/-!
# Adequacy in MetaRocq's form

MetaRocq proves erasure correct with the source evaluation as a premise (`erases_correct`,
`MR E/ErasureCorrectness.v`: `wf_ext Σ → welltyped Σ [] t → t ⇝ℇ t' → erases_deps Σ Σ' t' →
Σ ⊢ t ⇓ v → ∃ v', v ⇝ℇ v' ∧ Σ' ⊢ t' ⇓ v'`); it never concludes that a source program terminates.
This file states and proves the adequacy of the erased program of type `Nat` in that form: for
every source value `v` of the program that is a natural number `n` (`IsNatVal v n`), the erased
program evaluates in λ□ to the unary numeral of `n`, and the program's denotation in Metalean's
set model reads back to `n`.

* `IsNatVal v n`: `v` is a value of `Nat` that source evaluation produces, a literal
  `.lit (.natVal n)` (the evaluation rule for literals) or the constructor form
  `Nat.succ (… Nat.zero)` (the rule for constructors), whose argument may again be a literal.
  `IsNatCtor` is the constructor form alone.
* `NatDeclOK P` (decided by `natDeclB`, `natDeclB_sound`): the program declares `Nat` as the only
  type of its block, in `Type` without universe parameters, with the constructors `Nat.zero` and
  `Nat.succ` at indices `0`, `1` with `0` and `1` fields. Without it the conclusion is false: a
  `ProgEnv` may declare `Nat` in `Prop` (its values erase to `□`) or in a block with further types
  (its λ□ name is not `natIndE`).
* `foErase_nat`: the structural erasure of the constructor form is `numL natIndE n`
  (MetaRocq: `compile_value_erase`, `MR E/ErasureFunctionProperties.v:2860`).
* `erases_natVal`: every erasure of a value `IsNatVal v n` is `numL natIndE n` (MetaRocq:
  `firstorder_erases_deterministic`, `MR E/ErasureFunctionProperties.v:2079`).
* `srcEval_sound`: source evaluation is definitional equality, at the evaluation environment of
  the view (MetaRocq: `subject_reduction_eval`, `MR P/PCUICWcbvEval.v`, with
  `wcbveval_red`).
* `natReading_of_defeq`: a term definitionally equal to a translation of a value `IsNatVal v n`
  reads back to `n` in every `LeanModel` (Metalean's `soundness`, through `soundness_tagged`, and the
  reading of numerals; MetaRocq has no model: its counterpart is the canonicity of closed values
  of a first-order inductive, `PCUICCanonicity.v`).
* `erasedAdequacyE_core`: the theorem, for a program on the pure path of the erasure (the
  fragment test `collectDeps` succeeds) with `NatDeclOK`. MetaRocq: `erases_correct` with the
  readback of the value.

The bundled statement `ErasedAdequacyE` over `Middle.AllProg.AdeqProg` and the routes are in
`Middle/AllProg/UniReal.lean` (the package `proof/Middle` imports this one, not conversely).
-/

open Lean Erasure EraseProof
open Metalean (Defeq EnvWF)
open Metalean.StructSemantics

namespace NaturalModel.AdeqUni.Eval

/-- The λ□ name of `Nat`'s block (`Middle.AllProg.natIndP'`, repeated: this package does not
import `Middle`). -/
def natIndE : InductiveId := { mutualBlockName := mutualBlockKername [``Nat], idx := 0 }

/-- **A value of `Nat`**: a literal, or `Nat.zero`, or `Nat.succ` applied to a value of `Nat`. -/
inductive IsNatVal : Lean.Expr → Nat → Prop
  | lit {n : Nat} : IsNatVal (.lit (.natVal n)) n
  | zero {us : List Level} : IsNatVal (.const ``Nat.zero us) 0
  | succ {us : List Level} {a : Lean.Expr} {n : Nat} :
      IsNatVal a n → IsNatVal (.app (.const ``Nat.succ us) a) (n + 1)

/-- The constructor form of a value of `Nat` (no literal). -/
inductive IsNatCtor : Lean.Expr → Nat → Prop
  | zero {us : List Level} : IsNatCtor (.const ``Nat.zero us) 0
  | succ {us : List Level} {a : Lean.Expr} {n : Nat} :
      IsNatCtor a n → IsNatCtor (.app (.const ``Nat.succ us) a) (n + 1)

theorem IsNatCtor.isNatVal {v : Lean.Expr} {n : Nat} (h : IsNatCtor v n) : IsNatVal v n := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

/-- **`Nat`'s declarations in the program.** -/
def NatDeclOK (P : List ConstantInfo) : Prop :=
  (∃ iv : InductiveVal, findDecl P ``Nat = some (.inductInfo iv) ∧ iv.levelParams = List.nil ∧
    iv.type = .sort (.succ .zero) ∧ iv.all = [``Nat]) ∧
  (∃ z : ConstructorVal, findDecl P ``Nat.zero = some (.ctorInfo z) ∧ z.induct = ``Nat ∧
    z.cidx = 0 ∧ z.numParams = 0 ∧ z.numFields = 0) ∧
  (∃ s : ConstructorVal, findDecl P ``Nat.succ = some (.ctorInfo s) ∧ s.induct = ``Nat ∧
    s.cidx = 1 ∧ s.numParams = 0 ∧ s.numFields = 1)

/-- The type `Type` (`Sort 1`) as a test. -/
def isType1 : Lean.Expr → Bool
  | .sort (.succ .zero) => true
  | _ => false

/-- **The decision of `NatDeclOK`.** -/
def natDeclB (P : List ConstantInfo) : Bool :=
  match findDecl P ``Nat, findDecl P ``Nat.zero, findDecl P ``Nat.succ with
  | some (.inductInfo iv), some (.ctorInfo z), some (.ctorInfo s) =>
    iv.levelParams.isEmpty && isType1 iv.type && decide (iv.all = [``Nat]) &&
      decide (z.induct = ``Nat) && z.cidx == 0 && z.numParams == 0 && z.numFields == 0 &&
      decide (s.induct = ``Nat) && s.cidx == 1 && s.numParams == 0 && s.numFields == 1
  | _, _, _ => false

theorem isType1_eq {e : Lean.Expr} (h : isType1 e = true) : e = .sort (.succ .zero) := by
  unfold isType1 at h
  split at h
  · rfl
  · cases h

theorem natDeclB_sound {P : List ConstantInfo} (h : natDeclB P = true) : NatDeclOK P := by
  unfold natDeclB at h
  split at h
  · rename_i iv z s hN hz hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlp, hty⟩, hall⟩, hzI⟩, hzC⟩, hzP⟩, hzF⟩, hsI⟩, hsC⟩, hsP⟩, hsF⟩ := h
    exact ⟨⟨iv, hN, hlp, isType1_eq hty, hall⟩, ⟨z, hz, hzI, hzC, hzP, hzF⟩,
      ⟨s, hs, hsI, hsC, hsP, hsF⟩⟩
  · cases h

/-! ## The λ□ side -/

/-- `Nat`'s λ□ name in the evaluation environment of a program with `NatDeclOK`. -/
theorem indIdOf_nat {P : List ConstantInfo} (hn : NatDeclOK P) (view : EnvView)
    (cfg : ErasureConfig) : IndIdOf (evalEnvOf view cfg P) ``Nat = some natIndE := by
  obtain ⟨⟨iv, hN, -, -, hall⟩, -, -⟩ := hn
  unfold IndIdOf
  rw [show (evalEnvOf view cfg P).decls = P from rfl, hN]
  simp [hall, blockKername, natIndE]

/-- `Nat` of a program with `NatDeclOK` is not a proposition. -/
theorem propInd_nat {P : List ConstantInfo} (hn : NatDeclOK P) (view : EnvView)
    (cfg : ErasureConfig) : (evalEnvOf view cfg P).propInd ``Nat = false := by
  obtain ⟨⟨iv, hN, -, hty, -⟩, -, -⟩ := hn
  unfold EvalEnv.propInd
  rw [show (evalEnvOf view cfg P).decls = P from rfl, hN]
  simp only [hty]
  rfl

/-- **The structural erasure of the constructor form of `n` is the numeral `n`.** -/
theorem foErase_nat {P : List ConstantInfo} (hn : NatDeclOK P) (view : EnvView)
    (cfg : ErasureConfig) {v : Lean.Expr} {n : Nat} (hv : IsNatCtor v n) :
    foErase (evalEnvOf view cfg P) v List.nil = LM.Init.numL natIndE n := by
  have hid := indIdOf_nat hn view cfg
  have hp := propInd_nat hn view cfg
  obtain ⟨-, ⟨z, hz, hzI, hzC, -, -⟩, ⟨s, hs, hsI, hsC, -, -⟩⟩ := hn
  induction hv with
  | zero =>
    rw [foErase, show (evalEnvOf view cfg P).decls = P from rfl, hz]
    simp only [hzI, hp, hid, hzC, Bool.false_eq_true, ite_false]
    rfl
  | succ _ ih =>
    rw [foErase, foErase, show (evalEnvOf view cfg P).decls = P from rfl, hs, ih]
    simp only [hsI, hp, hid, hsC, Bool.false_eq_true, ite_false]
    rfl

/-- `NaturalModel.LitSmall.natLB` is `numL`. -/
theorem natLB_eq_numL (iid : InductiveId) :
    ∀ k, NaturalModel.LitSmall.natLB iid k = LM.Init.numL iid k
  | 0 => rfl
  | k + 1 => by
    show LBTerm.app _ (NaturalModel.LitSmall.natLB iid k) = LBTerm.app _ (LM.Init.numL iid k)
    rw [natLB_eq_numL iid k]

/-- **Every erasure of a value of `Nat` is its numeral.** -/
theorem erases_natVal {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} (henv : ProgEnv P ζ E B)
    (hE : EnvWF E) (hview : ViewAgrees view P) (hn : NatDeclOK P) {v : Lean.Expr} {n : Nat}
    (hv : IsNatVal v n) {vb : LBTerm}
    (her : Erases E B List.nil (evalEnvOf view cfg P) .nil List.nil v vb) :
    vb = LM.Init.numL natIndE n := by
  have hsub : SubEnv (evalEnvOf view cfg P).decls P := fun _ => CollectSub.findDecl_of_view hview
  have hid := indIdOf_nat hn view cfg
  obtain ⟨⟨iv, hN, -, hty, -⟩, ⟨z, hz, hzI, hzC, hzP, hzF⟩, ⟨s, hs, hsI, hsC, hsP, hsF⟩⟩ := hn
  have har : arityShape iv.type = some (0, .succ .zero) := by rw [hty]; rfl
  have hnz : (Level.succ .zero).isNeverZero = true := rfl
  induction hv generalizing vb with
  | lit =>
    rw [ProgModel.Gen.erases_lit_inv henv hE hsub hN har hnz hid _ her]
    exact natLB_eq_numL _ _
  | @zero us =>
    have hz' : findDecl (evalEnvOf view cfg P).decls ``Nat.zero = some (.ctorInfo z) := hz
    have hiv : findDecl (evalEnvOf view cfg P).decls z.induct = some (.inductInfo iv) := by
      rw [hzI]; exact hN
    have hlen : (List.nil : List Lean.Expr).length = z.numParams + z.numFields := by
      rw [hzP, hzF]; rfl
    change Erases _ _ _ _ _ _ (mkAppN (.const ``Nat.zero us) (List.nil : List Lean.Expr).toArray) vb
      at her
    rcases Erases.ctor_inv hz' (Nat.le_of_eq hlen.symm) (fun _ => rfl) her with
      ⟨-, hb⟩ | ⟨iid, as', hid', rfl, hlen', -⟩
    · exact absurd hb (SimInd.ctor_not_erasable henv hE hsub hiv har hnz hz' hlen)
    · rw [hzI, hid] at hid'
      cases hid'
      obtain rfl : as' = List.nil := List.eq_nil_of_length_eq_zero hlen'.symm
      rw [hzC]
      rfl
  | @succ us a k _ ih =>
    have hs' : findDecl (evalEnvOf view cfg P).decls ``Nat.succ = some (.ctorInfo s) := hs
    have hiv : findDecl (evalEnvOf view cfg P).decls s.induct = some (.inductInfo iv) := by
      rw [hsI]; exact hN
    have hlen : (List.cons a List.nil).length = s.numParams + s.numFields := by
      rw [hsP, hsF]; rfl
    change Erases _ _ _ _ _ _ (mkAppN (.const ``Nat.succ us) (List.cons a List.nil).toArray) vb
      at her
    rcases Erases.ctor_inv hs' (Nat.le_of_eq hlen.symm) (fun _ => rfl) her with
      ⟨-, hb⟩ | ⟨iid, as', hid', rfl, hlen', hall⟩
    · exact absurd hb (SimInd.ctor_not_erasable henv hE hsub hiv har hnz hs' hlen)
    · rw [hsI, hid] at hid'
      cases hid'
      match as', hlen', hall with
      | [a'], _, hall =>
        have ha' := ih (hall 0 a a' rfl rfl)
        subst ha'
        rw [hsC]
        rfl

/-! ## The source side -/

/-- **Source evaluation is definitional equality**, at the evaluation environment of the view. -/
theorem srcEval_sound {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} (henv : ProgEnv P ζ E B)
    (hE : EnvWF E) (hview : ViewAgrees view P) {e v : Lean.Expr} {t T : Metalean.Expr ζ 0 0}
    (he : TrM E B List.nil .nil List.nil e t) (ht : E[.nil] ⊢ t : T)
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B List.nil) e v) :
    ∃ tv, TrM E B List.nil .nil List.nil v tv ∧ E[.nil] ⊢ t ≡ tv : T :=
  SrcEval.defeq henv hE (fun _ => CollectSub.findDecl_of_view hview) he ht hev

/-- **The translation of a value of `Nat` is its numeral term.** -/
theorem isNumeral_of_natVal {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} (henv : ProgEnv P ζ E B)
    (hview : ViewAgrees view P) (hn : NatDeclOK P)
    {ηN : Metalean.Head ζ (.inductive natSig)} (hB : B ``Nat = some (.ind ηN 0))
    {v : Lean.Expr} {n : Nat} (hv : IsNatVal v n) :
    ∀ {tv : Metalean.Expr ζ 0 0}, TrM E B List.nil .nil List.nil v tv → LM.Init.IsNumeral ηN n tv := by
  have hsub : SubEnv (evalEnvOf view cfg P).decls P := fun _ => CollectSub.findDecl_of_view hview
  obtain ⟨-, ⟨z, hz, hzI, hzC, hzP, hzF⟩, ⟨s, hs, hsI, hsC, hsP, hsF⟩⟩ := hn
  induction hv with
  | lit =>
    intro tv htr
    obtain ⟨ηNat, hB', rfl⟩ := CasesWhred.trM_lit_inv htr
    rw [hB] at hB'
    cases hB'
    exact LM.Init.isNumeral_natLitM ηN _
  | @zero us =>
    intro tv htr
    have hz' : findDecl (evalEnvOf view cfg P).decls ``Nat.zero = some (.ctorInfo z) := hz
    have hlen : (List.nil : List Lean.Expr).length = z.numParams + z.numFields := by
      rw [hzP, hzF]; rfl
    change TrM0 E B (mkAppN (.const ``Nat.zero us) (List.nil : List Lean.Expr).toArray) tv at htr
    obtain ⟨ι', η', s', k', o', ls, ps, fds, rfs, hBc', hcidx', hI', -, -, -, htv, -, -⟩ :=
      ctor_decomp henv hsub hz' hlen htr
    rw [hzI, hB] at hI'
    cases Option.some.inj hI'
    have hk0 : k' = 0 := Fin.ext (by rw [← hcidx', hzC]; rfl)
    subst hk0 htv
    exact .zero
  | @succ us a k _ ih =>
    intro tv htr
    have hs' : findDecl (evalEnvOf view cfg P).decls ``Nat.succ = some (.ctorInfo s) := hs
    have hlen : (List.cons a List.nil).length = s.numParams + s.numFields := by
      rw [hsP, hsF]; rfl
    change TrM0 E B (mkAppN (.const ``Nat.succ us) (List.cons a List.nil).toArray) tv at htr
    obtain ⟨ι', η', s', k', o', ls, ps, fds, rfs, hBc', hcidx', hI', -, -, hord', htv, -, hfl⟩ :=
      ctor_decomp henv hsub hs' hlen htr
    rw [hsI, hB] at hI'
    cases Option.some.inj hI'
    have hk1 : k' = 1 := Fin.ext (by rw [← hcidx', hsC]; rfl)
    subst hk1 htv
    refine .succ (ih ?_)
    obtain ⟨j, hj, hta⟩ := hfl ⟨0, by decide⟩
    obtain ⟨ords, recs, -, -, -, -, -, hperm⟩ := hord'
    have ho : o' = [0] := List.perm_singleton.mp hperm
    subst ho
    obtain rfl : j = 0 := by simpa using hj.symm
    exact hta a rfl

/-- **A term definitionally equal to a translation of a value of `Nat` reads back to it** in
every model of the environment in every `LeanModel`. -/
theorem natReading_of_defeq.{w} {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {view : EnvView} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hview : ViewAgrees view P) (hn : NatDeclOK P)
    {ηN : Metalean.Head ζ (.inductive natSig)} (hB : B ``Nat = some (.ind ηN 0))
    {t tv T : Metalean.Expr ζ 0 0} (hd : E[.nil] ⊢ t ≡ tv : T) {v : Lean.Expr} {n : Nat}
    (htv : TrM E B List.nil .nil List.nil v tv) (hv : IsNatVal v n)
    (M : LM.LeanModel.{w}) (H : HeadSem ζ M.tagged) (hM : Models M.taggedQuot M.blocksT E H) :
    LM.Init.NatReading M E H ηN (LM.denC M E H t) n := by
  have hnum := isNumeral_of_natVal (cfg := {}) henv hview hn hB hv htv
  obtain ⟨⟨iv, hN, hlp, hty, -⟩, -, -⟩ := hn
  have hlev := LM.Init.natAbove_of_progEnv henv hE hB hN hlp hty M hM
  have s := LM.soundness_tagged M M.blocksT hM hE (fun _ => 0) hd .nil Fin.elim0 trivial
  exact LM.Init.natReading_of_eq M hM hE hlev (s.1.trans (LM.Init.denC_isNumeral M E H hnum))

/-! ## The theorem -/

/-- **The adequacy of the erased program, with the source value as a premise.**
For a program on the pure path of the eraser (`collectDeps` succeeds) that declares `Nat` as Lean
does (`NatDeclOK`), with the front's hypotheses and the typing of the main term at `Nat`: if the
erasure returns `(lenv, tb)` and the source term evaluates to a value of `Nat` that is the number
`n`, then `tb` evaluates in λ□ to the numeral of `n`, and the term's denotation in Metalean's set
model reads back to `n` in every model of the environment. -/
theorem erasedAdequacyE_core.{u} {P decls : List ConstantInfo} {ζ : Metalean.Sigs}
    {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    {t : Metalean.Expr ζ 0 0} {ηN : Metalean.Head ζ (.inductive natSig)}
    (hn : NatDeclOK P) (hfrag : collectDeps view cfg e = .ok decls)
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) (he : TrM E B List.nil .nil List.nil e t)
    (hB : B ``Nat = some (.ind ηN 0)) (hty : E[.nil] ⊢ t : LM.Init.natTyM ηN)
    {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername}
    (hrun : eraseEntry view cfg e = pure (.untyped lenv (some tb), inl))
    {v : Lean.Expr} {n : Nat} (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B List.nil) e v)
    (hv : IsNatVal v n) :
    LBEval defaultFlags lenv tb (LM.Init.numL natIndE n) ∧
      ∀ (C : LM.SetInst.SetChain.{u}) (H : HeadSem ζ (LM.SetInst.metaleanModel C).tagged),
        Models (LM.SetInst.metaleanModel C).taggedQuot (LM.SetInst.metaleanModel C).blocksT E H →
        LM.Init.NatReading (LM.SetInst.metaleanModel C) E H ηN
          (LM.denC (LM.SetInst.metaleanModel C) E H t) n := by
  obtain ⟨lenv', tb', vb, hp, hEr, hlb, hdef⟩ :=
    erase_correct henv hwf hview hpre he ⟨_, hty⟩ hfrag hrun hev
  cases hp
  have hvb := erases_natVal henv hwf hview hn hv hEr
  subst hvb
  refine ⟨hlb, fun C H hM => ?_⟩
  obtain ⟨tv, htv, hd⟩ := hdef _ hty
  exact natReading_of_defeq henv hwf hview hn hB hd htv hv _ H hM

end NaturalModel.AdeqUni.Eval
