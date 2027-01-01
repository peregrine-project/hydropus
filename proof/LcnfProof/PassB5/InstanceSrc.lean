import LcnfProof.PassB5.Compose
import LcnfProof.PassB3.Instance
import EraseProof.Test.NVLRun
import EraseProof.Test.Run
import Mathlib.Tactic.ToExpr

/-!
# `double 3` and `add 2 1` from Lean source

    def double (n : Nat) : Nat :=
      Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.succ (Nat.succ ih)) n
    def add (m n : Nat) : Nat :=
      Nat.rec (motive := fun _ => Nat → Nat) (fun n => n) (fun _ ih n => Nat.succ (ih n)) m n

the two programs are elaborated in this file. `#lb5_defn` reads the elaborated declaration from the environment and defines its
`DefinitionVal` as a literal (`Mathlib`'s `ToExpr Expr`), so the programs below are the elaborated
definitions, binder names included. With `Init`'s `Nat`, `Nat.zero`, `Nat.succ` and `Nat.rec` as
written out in `EraseProof/Test/NVLData.lean` (checked against the kernel's by
`tools/NVEmit.lean`), each program `P` is the dependency closure of its term, the view is `P` as a
list, and the configuration is `nat := .peano` (Nat literals as constructor trees). The terms are
`double 3` with the raw literal `3` and `add 2 1` with the numerals as constructor terms (with
raw literals `add 2 1` evaluates to `Nat.succ (Nat.succ 1)`, which is not a first-order value).

Kernel runs: the fragment test (`collectDeps`), the erasure entry point (through
`erasePure`), `passBOut`, and the λpure program. Proved:
`hview`, `hpre` (no compiled pre-definition), `hfo` (the value `succ^k zero` is first-order).

The remaining hypotheses (`SrcModel`: the Metalean model of `P` and of the term, `henv`, `hwf`,
`he`, `hty`, and the source evaluation `hev`) are stated here as a structure;
`PassB5/ModelDouble.lean` and `PassB5/ModelAdd.lean` discharge them for the programs
`.defnInfo double_def :: NVL.P` and `.defnInfo add_def :: NVL.P` (the same definitions on that
model of `Nat`, whose program holds `B` as well) and prove `double_correct_full` and
`add_correct_full` with no open hypothesis.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Elab Command
open Metalean (Defeq)

namespace LcnfProof.PassB5.InstanceSrc

/-! ## The Lean definitions -/

def double (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.succ (Nat.succ ih)) n

def add (m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun n => n) (fun _ ih n => Nat.succ (ih n)) m n

/-! ## Their declarations as literals -/

private def hintsExpr : ReducibilityHints → Lean.Expr
  | .opaque => mkConst ``ReducibilityHints.opaque
  | .abbrev => mkConst ``ReducibilityHints.abbrev
  | .regular h => mkApp (mkConst ``ReducibilityHints.regular) (mkApp (mkConst ``UInt32.ofNat)
      (mkNatLit h.toNat))

private def safetyExpr : DefinitionSafety → Lean.Expr
  | .safe => mkConst ``DefinitionSafety.safe
  | .unsafe => mkConst ``DefinitionSafety.unsafe
  | .partial => mkConst ``DefinitionSafety.partial

/-- `#lb5_defn x := c` defines `x : DefinitionVal` as the literal of the definition `c` of the
environment. -/
elab "#lb5_defn " x:ident " := " c:ident : command => do
  let env ← getEnv
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  let some (.defnInfo d) := env.find? cn | throwError "not a definition: {cn}"
  let cv := mkAppN (mkConst ``ConstantVal.mk)
    #[toExpr d.name, toExpr d.levelParams, toExpr d.type]
  let val := mkAppN (mkConst ``DefinitionVal.mk)
    #[cv, toExpr d.value, hintsExpr d.hints, safetyExpr d.safety, toExpr d.all]
  let n := (← getCurrNamespace) ++ x.getId
  liftCoreM <| addAndCompile <| .defnDecl
    { name := n, levelParams := [], type := mkConst ``DefinitionVal, value := val,
      hints := .abbrev, safety := .safe }

#lb5_defn double_def := double
#lb5_defn add_def := add

open EraseProof.Test.NVL (Nat_rec Zero_ctor Succ_ctor Nat_ind iidN)
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.Impure LcnfProof.PassB.Instance3
  LcnfProof.PassB.Example

/-! ## Common parts -/

/-- `Init`'s `Nat` block, newest first. -/
def natDecls : List ConstantInfo :=
  List.cons (.recInfo Nat_rec) (List.cons (.ctorInfo Zero_ctor) (List.cons (.ctorInfo Succ_ctor)
    (List.cons (.inductInfo Nat_ind) List.nil)))

def viewOf (P : List ConstantInfo) : EnvView where
  find? := findConst P
  isExtern _ := false
  inlineAttr? _ := none
  implementedBy? _ := none

def cfg : ErasureConfig := { nat := .peano }

/-- `succ^k zero`. -/
def natE : Nat → Lean.Expr
  | 0 => .const `Nat.zero List.nil
  | k + 1 => .app (.const `Nat.succ List.nil) (natE k)

/-- The λ□env value of `k` in the λ□ inductive of `Nat`. -/
def natEV : Nat → EVal
  | 0 => .con iidN 0 List.nil
  | k + 1 => .con iidN 1 (List.cons (natEV k) List.nil)

theorem natEV_fo : ∀ k, FOVal (natEV k)
  | 0 => .con fun w hw => by simp at hw
  | k + 1 => .con fun w hw => by
    simp only [List.mem_singleton] at hw
    subst hw
    exact natEV_fo k

/-- The output program's parts. -/
def lenvOf : Program → GlobalDeclarations
  | .untyped l _ => l

def tbOf : Program → LBTerm
  | .untyped _ (some t) => t
  | _ => .box

/-- The result of a successful run of the pure path. -/
def resOf : Except EraseError (Program × List Kername) → Program × List Kername
  | .ok r => r
  | .error _ => (.untyped List.nil none, List.nil)

/-- The open hypotheses of `erase_correct` for these programs: a Metalean model of `P` and of the
term, and the source evaluation of `e` to `v`. -/
structure SrcModel (P : List ConstantInfo) (e v : Lean.Expr) : Prop where
  model : ∃ (ζ : Metalean.Sigs) (E : Metalean.Env ζ) (B : Binds ζ)
      (t : Metalean.Expr ζ (List.length (List.nil : List Name)) 0),
    ProgEnv P ζ E B ∧ Metalean.EnvWF E ∧ TrM E B List.nil .nil List.nil e t ∧
      (∃ T, E[.nil] ⊢ t : T) ∧
      SrcEval (evalEnvOf (viewOf P) cfg P) (SrcConv E B List.nil) e v

/-- `hpre` for a program without compiled pre-definitions, for every model. -/
theorem hpre_of {P : List ConstantInfo}
    (hn : P.all (fun ci => (preDef? (viewOf P) cfg ci).isNone) = true) (hs : singleBlocksC P = true)
    {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} : PreDefsOK E B (viewOf P) cfg P := by
  refine ⟨singleBlocks_of_C hs, ?_⟩
  intro _ ci _ _ hP h
  rw [Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hn ci (by rw [hP]; simp))] at h
  cases h

/-- `succ^k zero` is a first-order value of a program holding `Nat`'s block. -/
theorem natE_fo {P : List ConstantInfo}
    (hS : findDecl (evalEnvOf (viewOf P) cfg P).decls `Nat.succ = some (.ctorInfo Succ_ctor))
    (hZ : findDecl (evalEnvOf (viewOf P) cfg P).decls `Nat.zero = some (.ctorInfo Zero_ctor))
    (hN : findDecl (evalEnvOf (viewOf P) cfg P).decls `Nat = some (.inductInfo Nat_ind)) :
    ∀ k, FirstOrderValue (evalEnvOf (viewOf P) cfg P) (natE k)
  | 0 => by
    have := FirstOrderValue.ctor (σ := evalEnvOf (viewOf P) cfg P) (c := `Nat.zero)
      (us := List.nil) (as := List.nil) (n := 0) (u := .succ .zero) hZ hN rfl rfl rfl
      (fun _ h => nomatch h)
    exact this
  | k + 1 => by
    have := FirstOrderValue.ctor (σ := evalEnvOf (viewOf P) cfg P) (c := `Nat.succ)
      (us := List.nil) (as := List.cons (natE k) List.nil) (n := 0) (u := .succ .zero) hS hN rfl
      rfl rfl (fun a ha => by
        simp only [List.mem_singleton] at ha
        subst ha
        exact natE_fo hS hZ hN k)
    exact this

/-! ## `double 3` -/

section Double

def PD : List ConstantInfo := List.cons (.defnInfo double_def) natDecls

def eD : Lean.Expr := .app (.const ``double List.nil) (.lit (.natVal 3))

@[irreducible] def DD : List ConstantInfo := (match collectDeps (viewOf PD) cfg eD with
  | .ok d => d
  | .error _ => List.nil)

theorem double_frag : collectDeps (viewOf PD) cfg eD = .ok DD := by krfl

@[irreducible] def rD : Program × List Kername := resOf (erasePure (viewOf PD) cfg DD eD)

theorem double_pure : erasePure (viewOf PD) cfg DD eD = .ok rD := by krfl

theorem double_hrun : eraseEntry (viewOf PD) cfg eD = pure (rD.1, rD.2) := by
  simp only [eraseEntry, route, double_frag, double_pure]

theorem double_hp : rD.1 = .untyped (lenvOf rD.1) (some (tbOf rD.1)) := by krfl

theorem double_hview : ViewAgrees (viewOf PD) PD := by
  intro ci h
  simp only [PD, natDecls, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem double_nopre : PD.all (fun ci => (preDef? (viewOf PD) cfg ci).isNone) = true := by krfl

theorem double_fo : FirstOrderValue (evalEnvOf (viewOf PD) cfg PD) (natE 6) :=
  natE_fo (by krfl) (by krfl) (by krfl) 6

@[irreducible] def outD : PassBOut := outOf (passBOut (lenvOf rD.1) (tbOf rD.1))

theorem double_out : passBOut (lenvOf rD.1) (tbOf rD.1) = .ok outD := by
  unfold outD
  exact eq_ok_outOf (by decide +kernel)

/-- `lean_pure_correct_fo` on `double 3`, with the open hypotheses `SrcModel`. -/
theorem double_correct (H : SrcModel PD eD (natE 6)) :
    ∃ n w, Impure.evalDecl (progOfDecls outD.decls) n mainName = .ok w ∧
      FOPure (lenvOf rD.1) (foErase (evalEnvOf (viewOf PD) cfg PD) (natE 6) List.nil) w := by
  obtain ⟨ζ, E, B, t, henv, hwf, he, hty, hev⟩ := H.model
  exact lean_pure_correct_fo henv hwf double_hview ((hpre_of double_nopre (by decide)).toB henv) he hty double_frag
    double_hrun hev double_fo double_hp double_out

theorem double_foErase :
    foErase (evalEnvOf (viewOf PD) cfg PD) (natE 6) List.nil = rbE (natEV 6) := by krfl

/-- The λpure run (kernel): the result is the representation of `6`, the `w` of
`double_correct`. -/
theorem double_run : ∃ w, Impure.evalDecl (progOfDecls outD.decls) 1000 mainName = .ok w ∧
    FOPure (lenvOf rD.1) (foErase (evalEnvOf (viewOf PD) cfg PD) (natE 6) List.nil) w ∧
    ∀ n w', Impure.evalDecl (progOfDecls outD.decls) n mainName = .ok w' →
      FOPure (lenvOf rD.1) (foErase (evalEnvOf (viewOf PD) cfg PD) (natE 6) List.nil) w' →
        w' = w := by
  obtain ⟨out, w, hout, hw, hW⟩ := checkB_sound (lenv := lenvOf rD.1) (t := tbOf rD.1)
    (v := natEV 6) (fuel := 1000) (by decide +kernel)
  have h3 : outD = out := Except.ok.inj (double_out.symm.trans hout)
  subst h3
  have hF : FOPure (lenvOf rD.1) (foErase (evalEnvOf (viewOf PD) cfg PD) (natE 6) List.nil) w :=
    ⟨natEV 6, _, natEV_fo 6, double_foErase.symm, hW⟩
  exact ⟨w, hw, hF, fun _ w' _ h' => h'.unique hF⟩

end Double

/-! ## `add 2 1` -/

section Add

def PA : List ConstantInfo := List.cons (.defnInfo add_def) natDecls

/-- `add 2 1` with the numerals as constructor terms: with raw literals the source value would
keep the literal of the second argument (`Nat.succ (Nat.succ 1)`), which is not a first-order
value (`FirstOrderValue` has no literal leaves). -/
def eA : Lean.Expr := .app (.app (.const ``add List.nil) (natE 2)) (natE 1)

@[irreducible] def DA : List ConstantInfo := (match collectDeps (viewOf PA) cfg eA with
  | .ok d => d
  | .error _ => List.nil)

theorem add_frag : collectDeps (viewOf PA) cfg eA = .ok DA := by krfl

@[irreducible] def rA : Program × List Kername := resOf (erasePure (viewOf PA) cfg DA eA)

theorem add_pure : erasePure (viewOf PA) cfg DA eA = .ok rA := by krfl

theorem add_hrun : eraseEntry (viewOf PA) cfg eA = pure (rA.1, rA.2) := by
  simp only [eraseEntry, route, add_frag, add_pure]

theorem add_hp : rA.1 = .untyped (lenvOf rA.1) (some (tbOf rA.1)) := by krfl

theorem add_hview : ViewAgrees (viewOf PA) PA := by
  intro ci h
  simp only [PA, natDecls, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem add_nopre : PA.all (fun ci => (preDef? (viewOf PA) cfg ci).isNone) = true := by krfl

theorem add_fo : FirstOrderValue (evalEnvOf (viewOf PA) cfg PA) (natE 3) :=
  natE_fo (by krfl) (by krfl) (by krfl) 3

@[irreducible] def outA : PassBOut := outOf (passBOut (lenvOf rA.1) (tbOf rA.1))

theorem add_out : passBOut (lenvOf rA.1) (tbOf rA.1) = .ok outA := by
  unfold outA
  exact eq_ok_outOf (by decide +kernel)

/-- `lean_pure_correct_fo` on `add 2 1`, with the open hypotheses `SrcModel`. -/
theorem add_correct (H : SrcModel PA eA (natE 3)) :
    ∃ n w, Impure.evalDecl (progOfDecls outA.decls) n mainName = .ok w ∧
      FOPure (lenvOf rA.1) (foErase (evalEnvOf (viewOf PA) cfg PA) (natE 3) List.nil) w := by
  obtain ⟨ζ, E, B, t, henv, hwf, he, hty, hev⟩ := H.model
  exact lean_pure_correct_fo henv hwf add_hview ((hpre_of add_nopre (by decide)).toB henv) he hty add_frag
    add_hrun hev add_fo add_hp add_out

theorem add_foErase :
    foErase (evalEnvOf (viewOf PA) cfg PA) (natE 3) List.nil = rbE (natEV 3) := by krfl

/-- The λpure run (kernel): the result is the representation of `3`, the `w` of `add_correct`. -/
theorem add_run : ∃ w, Impure.evalDecl (progOfDecls outA.decls) 1000 mainName = .ok w ∧
    FOPure (lenvOf rA.1) (foErase (evalEnvOf (viewOf PA) cfg PA) (natE 3) List.nil) w ∧
    ∀ n w', Impure.evalDecl (progOfDecls outA.decls) n mainName = .ok w' →
      FOPure (lenvOf rA.1) (foErase (evalEnvOf (viewOf PA) cfg PA) (natE 3) List.nil) w' →
        w' = w := by
  obtain ⟨out, w, hout, hw, hW⟩ := checkB_sound (lenv := lenvOf rA.1) (t := tbOf rA.1)
    (v := natEV 3) (fuel := 1000) (by decide +kernel)
  have h3 : outA = out := Except.ok.inj (add_out.symm.trans hout)
  subst h3
  have hF : FOPure (lenvOf rA.1) (foErase (evalEnvOf (viewOf PA) cfg PA) (natE 3) List.nil) w :=
    ⟨natEV 3, _, natEV_fo 3, add_foErase.symm, hW⟩
  exact ⟨w, hw, hF, fun _ w' _ h' => h'.unique hF⟩

end Add

end LcnfProof.PassB5.InstanceSrc
