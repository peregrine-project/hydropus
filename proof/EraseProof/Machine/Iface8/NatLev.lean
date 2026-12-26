import EraseProof.Machine.Pass
import EraseProof.Machine.Trav.M.NatI
import EraseProof.Oracle.Infer

/-!
# The level of `Nat`'s block from `MachineSrc`

`NatEnvM` asks the level of the Metalean block of `Nat` not zero at every number of
universe variables (`lev`). `MachineSrc` asks the Nat literals not erasable (`natNE`). If the level
were zero, the literal `0`, typed at `Nat` (`natLitM_typed`), would be a proof (its type a
proposition, `.indDF`), hence erasable. The level is closed (`natSig` has no universe parameter),
so its being zero does not depend on the number of universe variables (`Level.inst_inst`,
`Level.inst_zero`). `natLev_of_src`: the field `lev` from `MachineSrc` and `EnvWF`;
`natEnvM_of_src`: `NatEnvM` from `MachineSrc` and `EnvWF`.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq EnvWF)

namespace EraseProof.Machine.Iface8

open EraseProof.Machine EraseProof.Machine.Trav.M

/-- **The level of `Nat`'s block is not zero**, from `MachineSrc` (the literal `0` is not
erasable). Counterpart: none. -/
theorem natLev_of_src {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {σ : EvalEnv} (hM : MachineSrc E B lps σ) :
    ∀ {lps' : List Name} (ηNat : Metalean.Head ζ (.inductive natSig)),
      B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps'.length)} ≠
        Metalean.Level.zero := by
  intro lps' ηNat hB h0
  have h1 : (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} =
      Metalean.Level.zero := by
    have h := congrArg
      (fun x : Metalean.Level lps'.length =>
        x{(fun _ => Metalean.Level.zero : Fin lps'.length → Metalean.Level lps.length)}) h0
    simp only [Metalean.Level.inst_inst, Metalean.Level.inst_zero] at h
    rw [← h]
    congr 1
    funext i
    exact i.elim0
  obtain ⟨η', o₀, o₁, hB', hz, hs⟩ := hM.natBinds
  rw [hB] at hB'
  cases hB'
  apply hM.natNE (.lit (.natVal 0)) (.lit 0)
  refine ⟨_, .lit hB hz hs, ?_⟩
  have hind : E[(.nil : Metalean.Ctx ζ lps.length 0 0)] ⊢
      (.ind ηNat 0 ![] ![] ![] : Metalean.Expr ζ lps.length 0) :
        .sort ((E.get ηNat).block.level{![]}) :=
    .indDF (fun p => p.elim0) (fun i => i.elim0)
  rw [h1] at hind
  exact ⟨_, OracleInfer.natLitM_typed ηNat 0, .inr hind⟩

/-- **`NatEnvM` from `MachineSrc`**: the bindings are `MachineSrc.natBinds`, the level is
`natLev_of_src`. Counterpart: none. -/
theorem natEnvM_of_src {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    {σ : EvalEnv} (hM : MachineSrc E B lps σ) : NatEnvM E B :=
  ⟨hM.natBinds, natLev_of_src hM⟩

end EraseProof.Machine.Iface8
