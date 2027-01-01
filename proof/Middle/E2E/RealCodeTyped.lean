import Middle.E2E.RealUnique
import Middle.E2E.RealRuns

/-!
# From a typed Lean program to the emitted code

The chain for a program `c : Nat → Nat`: the shipped eraser runs on `c`, a computed check accepts its output, the output realizes the Lean function
that `c` is, and the passes take the realizer to emitted code that computes this function.

* `Computes`: what the emitted code does for `f : Nat → Nat`.
* `Passes`, `passesB`: the computed conditions of the passes on the output of the eraser.
* `code_of_realizes`: realizability gives the emitted code, for a function between types of data with one realizer for each element.
* `code_of_denotes`: the end theorem with the general premise that the source denotes `f`.
* `code_of_runs`: **the end theorem for users.** The premise on the source is `RunsTo`: runs of the source semantics on numerals.
-/

set_option autoImplicit false

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Plain Ev Final)
open NaturalModel.Struct3 NaturalModel.E4

namespace KleeneReal
universe u
open NaturalModel.Asm NaturalModel.SetModel
open NaturalModel.E4.Gen
open EraseProof.Test.NVL (nSig nBlock mN)
open LcnfProof.LBEnv LcnfProof.PassB
open Lean (ConstantInfo Name)
open Lean.Compiler.LCNF (Decl)
open Erasure (ErasureConfig EnvView)
open Veir (MemoryState RuntimeValue TypeAttr)
open PureVeir.Compiler (MTy sym mangle nameStr)
open PureVeir.WeakForm (CntLinked CVal CW pureStr)
open PureVeir.Proof (costF PapBudget Extends)
open PureVeir.Proof.RcMain (fueled progC arC tableC)
open PureVeir.Proof.RcMain.Free (NumM LiveB NumRt knotRC)

variable [NumM] [LiveB] [NumRt] {T : MTy → TypeAttr} {Cs Bs : List Name}

/-! ## Realizers of functions between types of data -/

/-- **The emitted code computes the Lean function `f : X → Y`.** `hx` is the conclusion of `realizes_checked`; the other premises are those of
`RealCode.realizable_code_data`, all computed. The statement has no code of the assembly model and no λ□ term as a value. -/
theorem code_of_realizes {ρ : RParams} {tb : LBTerm} {out : PassBOut} {ι : Type} {X : ι → Type} {ev : ∀ i, X i → EVal}
    (hb : ∀ i x y, rbE (ev i x) = rbE (ev i y) → x = y)
    (hf : ∀ i x, Final ρ (rbE (ev i x))) (ht : ∀ i x, Tree ρ.lenv (ev i x)) {i j : ι} {f : X i → X j}
    (hx : CompR ρ (Rz ρ (fun i x w => w = rbE (ev i x)) (.arr (.data i) (.data j)) f) tb)
    (hρ : AsmF.Std ρ) (hcl : BodiesClosedL ρ.lenv) (hwl : G0.LenvWfix ρ.lenv) (hc : closedn 0 tb = true)
    (hw : G0.wfix tb = true) (hout : passBOut ρ.lenv tb = .ok out) (hin : inputCheck ρ.lenv tb = true)
    (H : CntLinked T out.decls.toList Cs Bs mainName) (fi fuel n : Nat) :
    let ds := out.decls.toList
    let K := knotRC T fi (fueled fuel (tableC ds Cs Bs)) n
    let word := fun i (x : X i) => E2E.toPV (img (ev i x))
    ∃ g, (PureVeir.WeakForm.pureRun (progC ds) mainName).Res g ∧
      (∀ x, (pureStr (progC ds)).app g (word i x) (word j (f x))) ∧
      (∀ {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue}, w.b = costF (progC ds) mainName List.nil + k →
        K (sym (mangle (nameStr mainName))) #[] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal ds Cs w' g p) ∧
      ∀ (x : X i) {w : CW} {c y k : Nat} {Tx : List Nat} {r : MemoryState × Array RuntimeValue},
        CVal ds Cs w g c → CVal ds Cs w (word i x) y → w.T = c :: y :: Tx →
        w.b = PapBudget (arC ds) (costF (progC ds)) g (word i x) + k →
        K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal ds Cs w' (word j (f x)) p := by
  intro ds K word
  let A := dataCode.{0} fun x => rbE (ev i x)
  let B := dataCode.{0} fun x => rbE (ev j x)
  let F : AEl (api ρ A fun _ => B) := (elEquiv.{0} (ρ := ρ) hb (.arr (.data i) (.data j))).symm f
  have hC : NaturalModel.Asm.Comp ρ (api ρ A fun _ => B) F tb := (comp_code.{0} hb (σ := .arr (.data i) (.data j))).2 hx
  let dA := foData.{0} (out := out) (ev i) (hb i) (hf i) (ht i)
  let dB := foData.{0} (out := out) (ev j) (hb j) (hf j) (ht j)
  have hF : ∀ x : X i, dataEquiv (hb j) (RealCode.fn F ((dataEquiv (hb i)).symm x)) = f x := by
    intro x
    exact congrFun ((elEquiv.{0} (ρ := ρ) hb (.arr (.data i) (.data j))).apply_symm_apply f) x
  have eA : ∀ x : X i, dA.enc ((dataEquiv (hb i)).symm x) = word i x := fun x => by
    show E2E.toPV (img (ev i (dataEquiv (hb i) _))) = _
    rw [Equiv.apply_symm_apply]
  have eB : ∀ x : X i, dB.enc (RealCode.fn F ((dataEquiv (hb i)).symm x)) = word j (f x) := fun x => by
    show E2E.toPV (img (ev j (dataEquiv (hb j) _))) = _
    rw [hF]
  obtain ⟨g, h1, h2, h3, h4⟩ := RealCode.realizable_code_data hρ hcl hwl hc hw hout hin hC dA (fun _ => dB)
    (fun _ => foData_exact (hb j) (hf j) (ht j)) H fi fuel n
  refine ⟨g, h1, fun x => ?_, h3, fun x {w c y k Tx r} hg hy hT hbu hK => ?_⟩
  · have := h2 ((dataEquiv (hb i)).symm x)
    rwa [eA, eB] at this
  · have := h4 ((dataEquiv (hb i)).symm x) (w := w) (c := c) (y := y) (k := k) (Tx := Tx) (r := r) hg (by rw [eA]; exact hy) hT
      (by rw [eA]; exact hbu) hK
    rwa [eB] at this

/-! ## Functions on numbers -/

/-- **The emitted declarations `ds` compute `f : Nat → Nat`**, on the model `K` of the emitted code. There is a λpure closure `g`, the value of
`main`, such that

1. `g` maps the word of `x` to the word of `f x` (`natWord i`, a chain of the constructors of the emitted type `i`; no machine word);
2. each run of the emitted `main` that succeeds, from a world `w` with room for the counts, returns one reference to a representation of `g`;
3. each run that succeeds of an application of such a closure, by a client through `pg_apply_1`, to a representation of the word of `x` returns one
   reference to a representation of the word of `f x`.

The statement is about runs that succeed. That the runs return is a computation for each program and argument: `RealTypedRun.lean` for
`fun n => succ (succ n)`, `RealCodeAddReturns.lean` for the recursive `add 2`. -/
def Computes (T : MTy → TypeAttr) (ds : List (Decl .impure)) (Cs Bs : List Name) (i : InductiveId) (f : ℕ → ℕ) (fi fuel n : Nat) : Prop :=
  let K := knotRC T fi (fueled fuel (tableC ds Cs Bs)) n
  ∃ g, (PureVeir.WeakForm.pureRun (progC ds) mainName).Res g ∧
    (∀ x : ℕ, (pureStr (progC ds)).app g (natWord i x) (natWord i (f x))) ∧
    (∀ {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue}, w.b = costF (progC ds) mainName List.nil + k →
      K (sym (mangle (nameStr mainName))) #[] w.m = .ok r →
      ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
        Extends w.view w'.view ∧ CVal ds Cs w' g p) ∧
    ∀ (x : ℕ) {w : CW} {c y k : Nat} {Tx : List Nat} {r : MemoryState × Array RuntimeValue},
      CVal ds Cs w g c → CVal ds Cs w (natWord i x) y → w.T = c :: y :: Tx →
      w.b = PapBudget (arC ds) (costF (progC ds)) g (natWord i x) + k →
      K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] w.m = .ok r →
      ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
        Extends w.view w'.view ∧ CVal ds Cs w' (natWord i (f x)) p

/-- **The conditions of the passes** on the declarations `lenv` and the term `tb` of λ□: the constructors of `i` are those of `Nat`, the bodies are
closed and their fixpoints are well formed, and pass B returns `out`. -/
structure Passes (lenv : GlobalDeclarations) (tb : LBTerm) (i : InductiveId) (out : PassBOut) : Prop where
  nat : natCtorsB lenv i = true
  closedEnv : BodiesClosedL lenv
  wfixEnv : G0.LenvWfix lenv
  closed : closedn 0 tb = true
  wfix : G0.wfix tb = true
  out_eq : passBOut lenv tb = .ok out
  input : inputCheck lenv tb = true

/-- These conditions as one computation. -/
def passesB (lenv : GlobalDeclarations) (tb : LBTerm) (i : InductiveId) : Bool :=
  natCtorsB lenv i && AsmF.checkA lenv && closedn 0 tb && G0.wfix tb && inputCheck lenv tb && Instance3.isOkB (passBOut lenv tb)

omit [NumM] [LiveB] [NumRt] in
theorem Passes.of_check {lenv : GlobalDeclarations} {tb : LBTerm} {i : InductiveId} (h : passesB lenv tb i = true) :
    Passes lenv tb i (Instance3.outOf (passBOut lenv tb)) := by
  simp only [passesB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, (AsmF.checkA_spec h2).1, (AsmF.checkA_spec h2).2, h3, h4, Instance3.eq_ok_outOf h6, h5⟩

/-- **The end theorem with the general premise on the source.** `hd` says that each translation of the main term in an environment of the program is
the function `f` (`Denotes`); it is proved by the rules for `Denotes` or by `denotes_of_runs`. The other premises are those of `code_of_runs`. -/
theorem code_of_denotes {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {k₀ : Nat} {P : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : LBTerm} {i : InductiveId} {out : PassBOut} {f : ℕ → ℕ}
    (hacc : realAccept k₀ P view cfg e NTy.fn = .ok (lenv, tb, i))
    (hd : ∀ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (η : Head ζ (.inductive nSig)) (t : Expr ζ 0 0), ProgEnv P ζ E B → EnvWF E →
      B ``Nat = some (.ind η 0) → (E.get η).block = nBlock → TrM E B .nil .nil .nil e t →
      E[.nil] ⊢ t : tm (fun _ : Unit => mN η) NTy.fn → Denotes.{u} E (fun _ : Unit => natData η i) NTy.fn f t)
    (hp : Passes lenv tb i out) (H : CntLinked T out.decls.toList Cs Bs mainName) (fi fuel n : Nat) :
    Computes T out.decls.toList Cs Bs i f fi fuel n := by
  let ρ : RParams := ⟨defaultFlags, lenv, fun _ _ => .box, fun _ _ => .box⟩
  have hρ : AsmF.Std ρ := ⟨rfl, rfl⟩
  obtain ⟨-, ζ, E, B, η, t, h1, h2, h3, h4, h5, h6, -, h7⟩ := realizes_of_accept.{u} (ρ := ρ) hm hi rfl rfl hacc
  have hx := h7 f (hd ζ E B η t h1 h2 h3 h4 h5 h6)
  have e : natRe i = fun (_ : Unit) (x : ℕ) w => w = rbE (natEV i x) := by
    funext _ x w
    rw [rbE_natEV]
  rw [e] at hx
  have hb : ∀ (_ : Unit) (x y : ℕ), rbE (natEV i x) = rbE (natEV i y) → x = y := fun _ x y h => by
    rw [rbE_natEV, rbE_natEV] at h
    exact numLB_inj h
  have hT : ∀ (_ : Unit) x, Tree ρ.lenv (natEV i x) := fun _ => natTree hp.nat
  exact code_of_realizes (ρ := ρ) (ev := fun _ : Unit => natEV i) hb (fun u x => ((hT u x).val rfl).1) hT (i := ()) (j := ()) hx hρ hp.closedEnv
    hp.wfixEnv hp.closed hp.wfix hp.out_eq hp.input H fi fuel n

/-- **From a typed Lean program to the emitted code: the end theorem for a constant `c : Nat → Nat`.** The emitted code computes the Lean function `f`
that the source semantics computes.

Premises:
* `hm hi`: a tower of inaccessible cardinals, for the set model. The only premise that is an assumption on mathematics. The proof also uses the
  axiom `Cardinal.exists_inaccessibles`, from which `hm hi` follow.
* `hacc`: the check `realAccept` accepts `c` at the type `Nat → Nat`. It builds and type-checks the environment of the program `P`, runs the shipped
  eraser and checks its output, which it returns as `(lenv, tb, i)`. If the output does not declare `Nat`, as for the identity, `lenv` has the
  declaration of `Nat` in addition (`withNat`), and the theorem is about the code emitted for this `lenv`. A computation.
* `hrun`: the source semantics takes `c k` to the numeral `f k`, for each `k` (`RunsTo`).
* `hp`: the conditions of the passes, and `out` is the output of pass B. A computation (`Passes.of_check`).
* `H`: the checks on the declarations of `out`, and the runtime.

**What is trusted about `P`.** `P` is a list of declarations, and the theorem is about this list. That it holds the declarations of Lean's
environment, with `Quot` at the level of the model (`modelDecl`), is not part of the statement. The command `#realize` (`RealTypedCmd.lean`) writes `P` and the view of the eraser from the
environment; its code that reads the environment (`GenWalkBuildTest.progOf`), the instances of `ToExpr` for declarations and `modelDecl` are trusted for this. If `P` and the view both
have another body for `c`, the theorem is about that body. -/
theorem code_of_runs {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {k₀ : Nat} {P : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {c : Name} {lenv : GlobalDeclarations} {tb : LBTerm} {i : InductiveId} {out : PassBOut} {f : ℕ → ℕ}
    (hacc : realAccept k₀ P view cfg (.const c .nil) NTy.fn = .ok (lenv, tb, i)) (hrun : RunsTo P c f) (hp : Passes lenv tb i out)
    (H : CntLinked T out.decls.toList Cs Bs mainName) (fi fuel n : Nat) : Computes T out.decls.toList Cs Bs i f fi fuel n :=
  code_of_denotes hm hi hacc (denotes_of_runs hrun i) hp H fi fuel n

end KleeneReal
