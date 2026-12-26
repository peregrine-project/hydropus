import EraseProof.Machine.DepsEval

/-!
# Erased dependencies under a closed substitution, inverted

`ErasesDepsM.of_csubst`, `ErasesDepsM.of_substl`: a term whose closed substitution instance has
erased dependencies has them itself (`csubst` changes only bound variables, which have none). This
is the converse of closure under substitution. Used for the fixpoint of a recursor before its minors are
substituted. Counterpart: none (MetaRocq's `erases_deps` is closed under substitution in one
direction, `erases_deps_subst`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Rec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

mutual
/-- **The closed substitution reflects erased dependencies.** -/
theorem ErasesDepsM.of_csubst {u : LBTerm} : ∀ {k : Nat} (t : LBTerm),
    ErasesDepsM E B σ lenv (csubst u k t) → ErasesDepsM E B σ lenv t
  | _, .box, _ => .box
  | _, .bvar _, _ => .bvar
  | _, .fvar _, _ => .fvar
  | _, .lambda _ b, h => by
    cases h with
    | lambda h => exact .lambda (ErasesDepsM.of_csubst b h)
  | _, .letIn _ b b', h => by
    cases h with
    | letIn h1 h2 => exact .letIn (ErasesDepsM.of_csubst b h1) (ErasesDepsM.of_csubst b' h2)
  | _, .app f a, h => by
    cases h with
    | app h1 h2 => exact .app (ErasesDepsM.of_csubst f h1) (ErasesDepsM.of_csubst a h2)
  | _, .const _, h => h
  | _, .construct _ _ args, h => by
    cases h with
    | construct hid hind hargs => exact .construct hid hind (ErasesDepsM.of_csubstL args hargs)
  | _, .case ⟨_, _⟩ c brs, h => by
    cases h with
    | case hid hind hd hbrs =>
      exact .case hid hind (ErasesDepsM.of_csubst c hd) (ErasesDepsM.of_csubstB brs hbrs)
  | _, .proj _ c, h => by
    cases h with
    | proj hid hind hd => exact .proj hid hind (ErasesDepsM.of_csubst c hd)
  | _, .fix defs _, h => by
    cases h with
    | fix hd => exact .fix (ErasesDepsM.of_csubstD defs hd)
  | _, .prim _, _ => .prim

/-- `ErasesDepsM.of_csubst` on argument lists. -/
theorem ErasesDepsM.of_csubstL {u : LBTerm} : ∀ {k : Nat} (as : List LBTerm),
    (∀ a ∈ csubstL u k as, ErasesDepsM E B σ lenv a) → ∀ a ∈ as, ErasesDepsM E B σ lenv a
  | _, [], _ => fun _ h => by cases h
  | _, a :: as, h => by
    have h1 := ErasesDepsM.of_csubst a (h _ (by rw [csubstL]; exact List.mem_cons_self))
    have h2 := ErasesDepsM.of_csubstL as
      (fun y hy => h y (by rw [csubstL]; exact List.mem_cons_of_mem _ hy))
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

/-- `ErasesDepsM.of_csubst` on case branches. -/
theorem ErasesDepsM.of_csubstB {u : LBTerm} : ∀ {k : Nat} (bs : List (List BinderName × LBTerm)),
    (∀ br ∈ csubstB u k bs, ErasesDepsM E B σ lenv br.2) →
      ∀ br ∈ bs, ErasesDepsM E B σ lenv br.2
  | _, [], _ => fun _ h => by cases h
  | _, (ns, b) :: bs, h => by
    have h1 := ErasesDepsM.of_csubst b (h _ (by rw [csubstB]; exact List.mem_cons_self))
    have h2 := ErasesDepsM.of_csubstB bs
      (fun y hy => h y (by rw [csubstB]; exact List.mem_cons_of_mem _ hy))
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

/-- `ErasesDepsM.of_csubst` on fixpoint bodies. -/
theorem ErasesDepsM.of_csubstD {u : LBTerm} : ∀ {k : Nat} (ds : List (@FixDef LBTerm)),
    (∀ d ∈ csubstD u k ds, ErasesDepsM E B σ lenv d.body) →
      ∀ d ∈ ds, ErasesDepsM E B σ lenv d.body
  | _, [], _ => fun _ h => by cases h
  | _, ⟨nm, b, r⟩ :: ds, h => by
    have h1 := ErasesDepsM.of_csubst b (h _ (by rw [csubstD]; exact List.mem_cons_self))
    have h2 := ErasesDepsM.of_csubstD ds
      (fun y hy => h y (by rw [csubstD]; exact List.mem_cons_of_mem _ hy))
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx
end

/-- **The closed substitutions reflect erased dependencies.** -/
theorem ErasesDepsM.of_substl : ∀ {us : List LBTerm} {t : LBTerm},
    ErasesDepsM E B σ lenv (substl us t) → ErasesDepsM E B σ lenv t
  | [], _, h => h
  | u :: us, t, h => by
    have h' : ErasesDepsM E B σ lenv (substl us (csubst u 0 t)) := h
    exact ErasesDepsM.of_csubst t (ErasesDepsM.of_substl h')

end EraseProof.Machine.Rec
