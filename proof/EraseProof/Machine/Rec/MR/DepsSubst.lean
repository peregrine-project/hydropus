import EraseProof.Machine.Rec.DepsSubst
import EraseProof.Machine.Iota.MR.Transfer7
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.SimMACases
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.EtaAlt
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.CasesQuot

/-!
# Erased dependencies under substitution

`ErasesDepsMR E B σ lenv t`: the constants and inductives that occur in the λ□ term `t` are declared
in `lenv`, as erasures of their source declarations. If this holds for `t` with a term substituted,
it holds for `t` (`ErasesDepsMR.of_csubst`, `ErasesDepsMR.of_substl`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.MachineMR.Rec
open EraseProof.Machine
open EraseProof.Machine.Rec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

mutual
/-- **The closed substitution reflects erased dependencies.** -/
theorem ErasesDepsMR.of_csubst {u : LBTerm} : ∀ {k : Nat} (t : LBTerm),
    ErasesDepsMR E B σ lenv (csubst u k t) → ErasesDepsMR E B σ lenv t
  | _, .box, _ => .box
  | _, .bvar _, _ => .bvar
  | _, .fvar _, _ => .fvar
  | _, .lambda _ b, h => by
    cases h with
    | lambda h => exact .lambda (ErasesDepsMR.of_csubst b h)
  | _, .letIn _ b b', h => by
    cases h with
    | letIn h1 h2 => exact .letIn (ErasesDepsMR.of_csubst b h1) (ErasesDepsMR.of_csubst b' h2)
  | _, .app f a, h => by
    cases h with
    | app h1 h2 => exact .app (ErasesDepsMR.of_csubst f h1) (ErasesDepsMR.of_csubst a h2)
  | _, .const _, h => h
  | _, .construct _ _ args, h => by
    cases h with
    | construct hid hind hargs => exact .construct hid hind (ErasesDepsMR.of_csubstL args hargs)
  | _, .case ⟨_, _⟩ c brs, h => by
    cases h with
    | case hid hind hd hbrs =>
      exact .case hid hind (ErasesDepsMR.of_csubst c hd) (ErasesDepsMR.of_csubstB brs hbrs)
  | _, .proj _ c, h => by
    cases h with
    | proj hid hind hd => exact .proj hid hind (ErasesDepsMR.of_csubst c hd)
  | _, .fix defs _, h => by
    cases h with
    | fix hd => exact .fix (ErasesDepsMR.of_csubstD defs hd)
  | _, .prim _, _ => .prim

/-- `ErasesDepsMR.of_csubst` on argument lists. -/
theorem ErasesDepsMR.of_csubstL {u : LBTerm} : ∀ {k : Nat} (as : List LBTerm),
    (∀ a ∈ csubstL u k as, ErasesDepsMR E B σ lenv a) → ∀ a ∈ as, ErasesDepsMR E B σ lenv a
  | _, [], _ => fun _ h => by cases h
  | _, a :: as, h => by
    have h1 := ErasesDepsMR.of_csubst a (h _ (by rw [csubstL]; exact List.mem_cons_self))
    have h2 := ErasesDepsMR.of_csubstL as
      (fun y hy => h y (by rw [csubstL]; exact List.mem_cons_of_mem _ hy))
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

/-- `ErasesDepsMR.of_csubst` on case branches. -/
theorem ErasesDepsMR.of_csubstB {u : LBTerm} : ∀ {k : Nat} (bs : List (List BinderName × LBTerm)),
    (∀ br ∈ csubstB u k bs, ErasesDepsMR E B σ lenv br.2) →
      ∀ br ∈ bs, ErasesDepsMR E B σ lenv br.2
  | _, [], _ => fun _ h => by cases h
  | _, (ns, b) :: bs, h => by
    have h1 := ErasesDepsMR.of_csubst b (h _ (by rw [csubstB]; exact List.mem_cons_self))
    have h2 := ErasesDepsMR.of_csubstB bs
      (fun y hy => h y (by rw [csubstB]; exact List.mem_cons_of_mem _ hy))
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

/-- `ErasesDepsMR.of_csubst` on fixpoint bodies. -/
theorem ErasesDepsMR.of_csubstD {u : LBTerm} : ∀ {k : Nat} (ds : List (@FixDef LBTerm)),
    (∀ d ∈ csubstD u k ds, ErasesDepsMR E B σ lenv d.body) →
      ∀ d ∈ ds, ErasesDepsMR E B σ lenv d.body
  | _, [], _ => fun _ h => by cases h
  | _, ⟨nm, b, r⟩ :: ds, h => by
    have h1 := ErasesDepsMR.of_csubst b (h _ (by rw [csubstD]; exact List.mem_cons_self))
    have h2 := ErasesDepsMR.of_csubstD ds
      (fun y hy => h y (by rw [csubstD]; exact List.mem_cons_of_mem _ hy))
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx
end

/-- **The closed substitutions reflect erased dependencies.** -/
theorem ErasesDepsMR.of_substl : ∀ {us : List LBTerm} {t : LBTerm},
    ErasesDepsMR E B σ lenv (substl us t) → ErasesDepsMR E B σ lenv t
  | [], _, h => h
  | u :: us, t, h => by
    have h' : ErasesDepsMR E B σ lenv (substl us (csubst u 0 t)) := h
    exact ErasesDepsMR.of_csubst t (ErasesDepsMR.of_substl h')

end EraseProof.MachineMR.Rec
