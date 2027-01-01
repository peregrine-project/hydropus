import NaturalModel.Er.Gen.WalkFix

/-!
# The value theorem for a run of the shipped eraser

`acceptRun` runs the shipped functions (`collectDeps`, `erasePure`) on a closed Lean term, finds the constants with
their zero patterns and the unfolding equations of the recursive definitions, and runs the checks. `program_value_run`: if
it accepts, then the emitted program runs to the numeral that the kernel computes.

**These two theorems are not the final ones.** For the environment of Lean 4.37 their premises contradict each other
(`premises_false` in `WalkFull.lean`: the level of `Quot`), and they exclude mutual definitions. The final theorem is
`value_of_acceptAll` in `WalkFull.lean`: it has no premise on the view, and it computes the premises on the environment.

`collectDeps_subEnv`: the declarations of a run are declarations of the program.

* `structural := .unsafeRec`, the default: the emitted fixpoints are checked against the theorems `f.eq_def`. `runEqs`
  computes the list of these theorems. The premise `hEqs` says that they are theorems of the program.
* `structural := .kernel`: no constant has a pre-definition, and `runEqs` is empty, so there is no premise on either
  (`program_value_kernel`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Ctx Head Defeq)
open EraseProof.CollectSub (NamesIn TrM.namesIn findDecl_of_view)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (mapLenvA)
open EraseProof.Test.NVL (nSig nBlock mN)

universe u

variable {ζ : Sigs} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ}

/-- The pre-definitions of the program mention only names of the program. -/
def PreNames (view : EnvView) (cfg : ErasureConfig) (P : List ConstantInfo) : Prop :=
  ∀ ci ∈ P, ∀ p, preDef? view cfg ci = some p → NamesIn P p

theorem preDef?_kernel {view : EnvView} {cfg : ErasureConfig} (hk : cfg.structural = .kernel) (ci : ConstantInfo) :
    preDef? view cfg ci = none := by
  unfold preDef?
  split
  · split
    · have : (Config.Structural.kernel == Config.Structural.unsafeRec) = false := rfl
      rw [hk, this]; simp
    · rfl
  · rfl

theorem preNames_kernel {view : EnvView} {cfg : ErasureConfig} (hk : cfg.structural = .kernel) :
    PreNames view cfg P := fun ci _ p h => by rw [preDef?_kernel hk] at h; cases h

/-- **The declarations of a run are declarations of the program**, for a program without blocks of several definitions (`hs`). -/
theorem collectDeps_subEnv (henv : ProgEnv P ζ E B) (hs : SingleBlocks P) {view : EnvView} (hview : ViewAgrees view P)
    {cfg : ErasureConfig} (hpre : PreNames view cfg P) {lps : List Name} {e : Expr} {t : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil .nil e t) {decls : List ConstantInfo} (h : collectDeps view cfg e = .ok decls) :
    SubEnv decls P := by
  obtain ⟨cs, cases, skip, hcs, hcl, -⟩ := CollectSpec.collectDeps_ok h
  obtain ⟨hsub, -⟩ := CollectSpec.closure_ok henv hview ⟨hpre, fun d hd n hn => by
    rw [hs d hd, List.mem_singleton] at hn
    exact hn ▸ List.mem_map_of_mem hd⟩ hcl nofun ((TrM.namesIn henv he).exprConsts hcs)
    List.nodup_nil nofun
  exact fun ci hci => findDecl_of_view hview (hsub ci hci)

/-- The declarations with a name in `todo` that `decls` does not have, and those that their types mention. `collectDeps`
leaves out what occurs only in proofs, but the statement of an unfolding equation may have a lemma there, and the check
that a term is a proof reads the type of this lemma. -/
def missing (view : EnvView) (decls : List ConstantInfo) : Nat → List Name → List ConstantInfo → List ConstantInfo
  | 0, _, acc | _, .nil, acc => acc
  | f + 1, c :: todo, acc =>
    if (findConst decls c).isSome || (findConst acc c).isSome then missing view decls f todo acc else
    match view.find? c with
    | some ci => missing view decls f (constsOf ci.type todo) (ci :: acc)
    | none => missing view decls f todo acc

/-- The equations `eqs` with the declarations that their statements mention. -/
def withMissing (view : EnvView) (decls eqs : List ConstantInfo) : List ConstantInfo :=
  eqs ++ missing view (decls ++ eqs) (2 ^ 12) (eqs.foldr (fun ci acc => constsOf ci.type acc) .nil) .nil

/-- The unfolding equations for the check with the declarations that they mention, and the proposals for the recursive
definitions. Under `.kernel` the values of the kernel are erased, and there are none. -/
def eqnsOf (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (lenv : GlobalDeclarations) :
    List ConstantInfo × List SelfW :=
  match cfg.structural with
  | .kernel => (.nil, .nil)
  | .unsafeRec => match findSelf view decls lenv with
    | (.nil, _) => (.nil, .nil)
    | (eq :: eqs, sws) => (withMissing view decls (eq :: eqs), sws)

theorem eqnsOf_nil {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {lenv : GlobalDeclarations}
    (h : (eqnsOf view cfg decls lenv).1 = .nil) : (eqnsOf view cfg decls lenv).2 = .nil := by
  unfold eqnsOf at h ⊢
  split at h
  · rfl
  · split at h
    · rfl
    · simp [withMissing] at h

/-- The declarations, the equations, the proposals and the emitted program of a run. -/
def runData (view : EnvView) (cfg : ErasureConfig) (e : Expr) :
    Option (List ConstantInfo × List ConstantInfo × List SelfW × GlobalDeclarations × LBTerm) :=
  match collectDeps view cfg e with
  | .ok decls => match erasePure view cfg decls e with
    | .ok (.untyped lenv (some tb), _) =>
      some (decls, (eqnsOf view cfg decls lenv).1, (eqnsOf view cfg decls lenv).2, lenv, tb)
    | _ => none
  | .error _ => none

/-- **What the check of a run reads besides the declarations of the run**, a computation: the unfolding equations
`f.eq_def` of the recursive definitions, and the declarations that their statements mention. -/
def runEqs (view : EnvView) (cfg : ErasureConfig) (e : Expr) : List ConstantInfo :=
  match runData view cfg e with
  | some (_, eqs, _) => eqs
  | none => .nil

/-- **A run of the shipped eraser with all checks**: the emitted declarations and term, and the emitted type `Nat`. -/
def acceptRun (view : EnvView) (cfg : ErasureConfig) (e : Expr) : Option (GlobalDeclarations × LBTerm × InductiveId) :=
  match runData view cfg e with
  | some (decls, eqs, sws, lenv, tb) => match natId? (decls ++ eqs) lenv with
    | some i =>
      if acceptNat (decls ++ eqs) lenv (findS (decls ++ eqs) lenv sws e tb) sws e tb i then some (lenv, tb, i) else none
    | none => none
  | none => none

theorem runData_ok {view : EnvView} {cfg : ErasureConfig} {e : Expr} {decls eqs : List ConstantInfo} {sws : List SelfW}
    {lenv : GlobalDeclarations} {tb : LBTerm} (h : runData view cfg e = some (decls, eqs, sws, lenv, tb)) :
    collectDeps view cfg e = .ok decls ∧ (∃ inl, erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) ∧
      (eqs = .nil → sws = .nil) := by
  unfold runData at h
  split at h
  · rename_i ds hd
    split at h
    · rename_i lenv' tb' inl hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨hd, ⟨_, hr⟩, eqnsOf_nil⟩
    · cases h
  · cases h

/-- What an accepted run says: the emitted program is the output of the shipped functions, and the checks hold. -/
theorem acceptRun_ok {view : EnvView} {cfg : ErasureConfig} {e : Expr} {lenv : GlobalDeclarations} {tb : LBTerm}
    {i : InductiveId} (h : acceptRun view cfg e = some (lenv, tb, i)) : ∃ decls sws,
      collectDeps view cfg e = .ok decls ∧ (∃ inl, erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) ∧
      (runEqs view cfg e = .nil → sws = .nil) ∧
      acceptNat (decls ++ runEqs view cfg e) lenv (findS (decls ++ runEqs view cfg e) lenv sws e tb) sws e tb i = true := by
  unfold acceptRun at h
  split at h
  · rename_i decls eqs sws lenv' tb' hd
    have he : runEqs view cfg e = eqs := by unfold runEqs; rw [hd]
    split at h
    · split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := runData_ok hd
        rw [he]
        exact ⟨decls, sws, h1, h2, h3, hc⟩
      · cases h
    · cases h
  · cases h

theorem runEqs_kernel {view : EnvView} {cfg : ErasureConfig} (hk : cfg.structural = .kernel) (e : Expr) :
    runEqs view cfg e = .nil := by
  unfold runEqs runData eqnsOf
  rw [hk]
  split
  · rename_i h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.1.symm
      · cases h
    · cases h
  · rfl

section value

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- **The value theorem for a run of the shipped eraser, where the view agrees with the program**, for both settings of
`structural`. No environment of Lean 4.37 meets the premises (`premises_false`); use `value_of_acceptAll`. Premises on the
environment: `P` is a Lean program with the Metalean environment `E` (`henv`, `hE`), without blocks of several definitions (`hs`), which has no axiom beyond those of
`ClassicalEnv.E` (`hax`) and has `Nat` (`hNat`, `hn`); the eraser reads `P` (`hview`), and the pre-definitions mention only
names of `P` (`hpre`); if the check reads unfolding equations, then they are theorems of `P` (`hEqs`); if `P` declares
`Eq`, then it is the equality of the kernel (`hEq`); `e` is a closed term of type `Nat` (`he`, `ht`). The other premise is a computation
(`hrun`). -/
theorem program_value_run (henv : ProgEnv P ζ E B) (hs : SingleBlocks P) (hE : EnvWF E) (pre : Metalean.ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ Metalean.StructSemantics.IsAxiom entry)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    {view : EnvView} (hview : ViewAgrees view P) {cfg : ErasureConfig} (hpre : PreNames view cfg P)
    {e : Expr} (hEqs : ∀ ci ∈ runEqs view cfg e, ci ∈ P)
    (hEq : EqOK E B)
    {t : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : mN ηN)
    {lenv : GlobalDeclarations} {tb : LBTerm} {i : InductiveId}
    (hrun : acceptRun view cfg e = some (lenv, tb, i)) :
    ∃ k : ℕ, (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i k) ∧
      (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = k) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = k := by
  obtain ⟨decls, sws, hd, -, -, hck⟩ := acceptRun_ok hrun
  have hs := collectDeps_subEnv henv hs hview hpre (lps := .nil) he hd
  have hsub : SubEnv (decls ++ runEqs view cfg e) P := fun ci hci => by
    rcases List.mem_append.1 hci with h | h
    · exact hs ci h
    · exact findDecl_of_view hview (hEqs ci h)
  exact program_value_of hm hi henv hE hEq pre hax hNat hn hsub he ht
    (fun hN hcl a ha => tied_of_check henv hE hEq hN hsub hcl ha) hck

/-- **The same for `structural := .kernel`**, with the same limit (`premises_false`): there is no
premise on pre-definitions or on equations. -/
theorem program_value_kernel (henv : ProgEnv P ζ E B) (hs : SingleBlocks P) (hE : EnvWF E) (pre : Metalean.ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ Metalean.StructSemantics.IsAxiom entry)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    {view : EnvView} (hview : ViewAgrees view P) {cfg : ErasureConfig} (hker : cfg.structural = .kernel)
    (hEq : EqOK E B) {e : Expr} {t : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : mN ηN)
    {lenv : GlobalDeclarations} {tb : LBTerm} {i : InductiveId}
    (hrun : acceptRun view cfg e = some (lenv, tb, i)) :
    ∃ k : ℕ, (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i k) ∧
      (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = k) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = k :=
  program_value_run hm hi henv hs hE pre hax hNat hn hview (preNames_kernel hker)
    (by rw [runEqs_kernel hker]; simp) hEq he ht hrun

end value

end NaturalModel.E4.Gen
