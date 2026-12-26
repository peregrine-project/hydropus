import PureVeir.Compiler.Emit

/-!
# Invariants of the emitter's module state

`Pres Q m`: the generator `m : GenM α` of pure-veir's emitter (`PureVeir/Compiler/Emit.lean`)
carries the predicate `Q` of the module state `ModState` from its start to every successful end.
The combinators below compose it through the generator's monad (reader, two states, `Except`).

Counterpart: none in CertiRocq (its code generator is a function of Coq, not a state monad); the
lemmas play the role of the invariants of CertiRocq's code generator `LambdaANF_to_Clight`, proved in
CertiRocq's `LambdaANF_to_Clight_proofs.v`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Compiler

namespace Middle.EmitWf

/-- `m` carries `Q` of the module state. -/
def Pres (Q : ModState → Prop) {α : Type} (m : GenM α) : Prop :=
  ∀ (ctx : FnCtx) (fs : FnState) (ms : ModState) r, Q ms → m ctx fs ms = .ok r → Q r.2

variable {Q : ModState → Prop}

theorem Pres.pure {α : Type} (a : α) : Pres Q (Pure.pure a : GenM α) := by
  intro ctx fs ms r hq h
  cases h
  exact hq

theorem Pres.bind {α β : Type} {m : GenM α} {f : α → GenM β} (hm : Pres Q m)
    (hf : ∀ a, Pres Q (f a)) : Pres Q (m >>= f) := by
  intro ctx fs ms r hq h
  have e : (m >>= f) ctx fs ms = (m ctx fs ms >>= fun p => f p.1.1 ctx p.1.2 p.2) := rfl
  rw [e] at h
  rcases hm' : m ctx fs ms with err | p
  · rw [hm'] at h
    cases h
  · rw [hm'] at h
    exact hf p.1.1 ctx p.1.2 p.2 r (hm ctx fs ms p hq hm') h

/-- A generator that leaves the module state unchanged carries every predicate. -/
theorem Pres.of_eq {α : Type} {m : GenM α}
    (h : ∀ ctx fs ms r, m ctx fs ms = .ok r → r.2 = ms) : Pres Q m := by
  intro ctx fs ms r hq hr
  rw [h ctx fs ms r hr]
  exact hq

theorem Pres.throw {α : Type} (e : CompileError) : Pres Q (MonadExcept.throw e : GenM α) := by
  intro ctx fs ms r hq h
  cases h

theorem Pres.throwU {α : Type} (w : String) : Pres Q (PureVeir.Compiler.throwU w : GenM α) := by
  intro ctx fs ms r hq h
  cases h

theorem Pres.throwM {α : Type} (w : String) : Pres Q (PureVeir.Compiler.throwM w : GenM α) := by
  intro ctx fs ms r hq h
  cases h

theorem Pres.read : Pres Q (MonadReader.read : GenM FnCtx) := by
  intro ctx fs ms r hq h
  cases h
  exact hq

theorem Pres.fresh (pfx : String) : Pres Q (PureVeir.Compiler.fresh pfx) := by
  intro ctx fs ms r hq h
  cases h
  exact hq

theorem Pres.emit (o : MOp) : Pres Q (PureVeir.Compiler.emit o) := by
  intro ctx fs ms r hq h
  cases h
  exact hq

theorem Pres.terminate (t : MTerm) : Pres Q (PureVeir.Compiler.terminate t) := by
  intro ctx fs ms r hq h
  cases h
  exact hq

theorem Pres.startBlock (l : String) (args : List MArg) :
    Pres Q (PureVeir.Compiler.startBlock l args) := by
  intro ctx fs ms r hq h
  cases h
  exact hq

theorem Pres.forIn'_list {α β : Type} (l : List α) (init : β)
    (f : (a : α) → a ∈ l → β → GenM (ForInStep β)) (hf : ∀ a h b, Pres Q (f a h b)) :
    Pres Q (forIn' l init f) := by
  induction l generalizing init with
  | nil => exact Pres.pure _
  | cons a l ih =>
    rw [List.forIn'_cons]
    refine Pres.bind (hf _ _ _) fun s => ?_
    split
    · exact Pres.pure _
    · exact ih _ _ fun a h b => hf a (List.mem_cons_of_mem _ h) b

theorem Pres.forIn_list {α β : Type} (l : List α) (init : β)
    (f : α → β → GenM (ForInStep β)) (hf : ∀ a b, Pres Q (f a b)) :
    Pres Q (forIn l init f) := by
  rw [forIn_eq_forIn']
  exact Pres.forIn'_list l init _ fun a _ b => hf a b

theorem Pres.forIn'_range {β : Type} (r : Std.Legacy.Range) (init : β)
    (f : (a : Nat) → a ∈ r → β → GenM (ForInStep β)) (hf : ∀ a h b, Pres Q (f a h b)) :
    Pres Q (forIn' r init f) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact Pres.forIn'_list _ _ _ fun a h b => hf _ _ b

theorem Pres.forIn_range {β : Type} (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → GenM (ForInStep β)) (hf : ∀ a b, Pres Q (f a b)) :
    Pres Q (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Pres.forIn_list _ _ _ hf

theorem Pres.forIn_array {α β : Type} (l : Array α) (init : β)
    (f : α → β → GenM (ForInStep β)) (hf : ∀ a b, Pres Q (f a b)) :
    Pres Q (forIn l init f) := by
  rw [← Array.forIn_toList]
  exact Pres.forIn_list _ _ _ hf

theorem Pres.mapM_list {α β : Type} (l : List α) (f : α → GenM β) (hf : ∀ a, Pres Q (f a)) :
    Pres Q (l.mapM f) := by
  induction l with
  | nil => exact Pres.pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact Pres.bind (hf a) fun b => Pres.bind ih fun bs => Pres.pure _

end Middle.EmitWf
