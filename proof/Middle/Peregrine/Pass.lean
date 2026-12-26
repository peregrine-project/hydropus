import Middle.Peregrine.Lift
import Middle.Peregrine.CaseId
import Middle.Peregrine.AppLet
import Middle.Peregrine.Dearg
import Middle.Peregrine.CaseFun
import Middle.Peregrine.Cse
import Middle.Shrink.Pass

/-!
# Peregrine's λ□ passes as passes `LBoxFO → LBoxFO`

`psPass f`: a program transformation `f` whose output is related to its input by `PS` in a related
environment (`PEnv`) is a pass on λ□ with first-order results whose relation is the identity
(`psT_correct`), with the check that the input and the output are closed with closed stored
bodies (`psCheck`). Instances:
`liftPass` (constant lifting), `cidPass` (identity cases), `alPass` (applied lets), `deargPass`
(dead parameters of constants), `cfPass` (case/function permutation),
`csePass` (common subexpressions at application arguments).
-/

open Lean EraseProof EraseProof.Boundary IRSem.LBox Pipeline

namespace Middle.PG

variable {lenv lenv' : GlobalDeclarations}

theorem PEnv.foArity (hE : PEnv lenv lenv') (i : InductiveId) (c : Nat) :
    Boundary.foArity lenv' i c = Boundary.foArity lenv i c := by
  simp only [Boundary.foArity, hE.ctor]

theorem PEnv.foSat (hE : PEnv lenv lenv') {w : LBTerm} (h : FoSat lenv w) : FoSat lenv' w := by
  induction h with
  | box => exact .box
  | prim => exact .prim
  | construct hl _ ih =>
    exact .construct (by rw [hE.foArity]; exact hl) ih

/-- **A `PS`-transformation preserves first-order results.** -/
theorem ps_correct {t t' v : LBTerm} (hcl : BodiesClosed lenv) (hcl' : BodiesClosed lenv')
    (hE : PEnv lenv lenv') (hr : PS lenv lenv' t t') (ht : closedn 0 t = true)
    (ht' : closedn 0 t' = true) (hv : Ref lenv t v) (hs : FoSat lenv v) :
    Ref lenv' t' v ∧ FoSat lenv' v := by
  obtain ⟨v', ev, sv, -⟩ := ps_eval hcl hcl' hE hv ht hr ht'
  rw [PS.eq_of_foSat hs ⟨_, hv⟩ ⟨_, ev⟩ sv] at ev
  exact ⟨ev, hE.foSat hs⟩

/-- A transformation of λ□ programs whose output is related by `PS`. -/
structure PSTrans where
  /-- The transformation. -/
  f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm
  /-- The environments are related. -/
  env : ∀ p, PEnv p.1 (f p).1
  /-- The main terms are related. -/
  rel : ∀ p, PS p.1 (f p).1 p.2 (f p).2

/-- The check of a `PS`-transformation: its input and its output are closed, with closed stored
bodies. -/
def psCheck (T : PSTrans) (p : GlobalDeclarations × LBTerm) : Bool :=
  shrinkCheck p && shrinkCheck (T.f p)

/-- **A `PS`-transformation whose check holds preserves first-order results.** -/
theorem psT_correct (T : PSTrans) {p : GlobalDeclarations × LBTerm} {v : LBTerm}
    (hk : psCheck T p = true) (hv : Ref p.1 p.2 v) (hs : FoSat p.1 v) :
    Ref (T.f p).1 (T.f p).2 v ∧ FoSat (T.f p).1 v := by
  simp only [psCheck, shrinkCheck, Bool.and_eq_true] at hk
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
  exact ps_correct (NaturalModel.LBEvalFuel.bodiesClosed_of_B h2)
    (NaturalModel.LBEvalFuel.bodiesClosed_of_B h4) (T.env p) (T.rel p) h1 h3 hv hs

/-- The pass of a `PS`-transformation. -/
def psPass (T : PSTrans) : Pass LBoxFO LBoxFO where
  Err := Empty
  compile p := .ok (T.f p)
  check := psCheck T
  Rel _ v w := w = v
  correct := by
    rintro p q v hk hq ⟨hv, hs⟩
    cases hq
    exact ⟨v, psT_correct T hk hv hs, rfl⟩

/-- Constant lifting. -/
def liftT' : PSTrans := ⟨liftProg, liftProg_env, liftProg_rel⟩

/-- Identity cases. -/
def cidT' : PSTrans := ⟨cidProg, cidProg_env, cidProg_rel⟩

/-- Applied lets. -/
def alT' : PSTrans := ⟨alProg, alProg_env, alProg_rel⟩

/-- **Applied lets as a pass** (`let_fun`). -/
def alPass : Pass LBoxFO LBoxFO := psPass alT'

/-- Dead first parameters of constants. -/
def deargT' : PSTrans := ⟨deargProg, deargProg_env, deargProg_rel⟩

/-- **Dead-argument elimination for constants as a pass** (`dearg_consts`). -/
def deargPass : Pass LBoxFO LBoxFO := psPass deargT'

/-- Case/function permutation. -/
def cfT' : PSTrans := ⟨cfProg, cfProg_env, cfProg_rel⟩

/-- **Case/function permutation as a pass** (`case_fun`). -/
def cfPass : Pass LBoxFO LBoxFO := psPass cfT'

/-- Common subexpressions at application arguments. -/
def cseT' : PSTrans := ⟨cseProg, cseProg_env, cseProg_rel⟩

/-- **Common subexpression elimination as a pass** (`ECommonSubexpr`, at application
arguments). -/
def csePass : Pass LBoxFO LBoxFO := psPass cseT'

/-- **Constant lifting as a pass** (`ELiftConstants`). -/
def liftPass : Pass LBoxFO LBoxFO := psPass liftT'

/-- **Identity cases as a pass** (`case_id`). -/
def cidPass : Pass LBoxFO LBoxFO := psPass cidT'

end Middle.PG
