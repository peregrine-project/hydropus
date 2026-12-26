import EraseProof.Machine.Trav.M.Ctor
import EraseProof.Relation.Inst

/-!
# A typed constructor spine has at most its arity of arguments

`ctor_spine_len`: a constructor spine `c.{us} as` of the program whose translation is typed has at
most `numParams + numFields` arguments: the translation of a longer spine applies a constructor
node to an argument, and a constructor node is never a function (`RelInst.HB.false`). Used by the
`Nat.zero` step at `.machine`, whose erasure `primN 0` is that of `Nat.zero` alone.

Counterpart: none (MetaRocq's constructors are not applied beyond their arity in a well-typed
term by the inversion of MetaRocq's `tApp`).
-/

open Lean Erasure EraseProof
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- The head of a typed application spine is a function. -/
theorem typed_appList_head {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} :
    ∀ (rest : List (Metalean.Expr ζ lps.length n)) (x a : Metalean.Expr ζ lps.length n)
      {U : Metalean.Expr ζ lps.length n}, E[Γ] ⊢ x.appList (a :: rest) : U →
      ∃ X Y, E[Γ] ⊢ x : .forallE X Y
  | [], x, a, _, h => by
    obtain ⟨X, Y, hx, -, -⟩ := Metalean.Defeq.app_inv (by simpa [Metalean.Expr.appList] using h)
    exact ⟨X, Y, hx⟩
  | b :: rest, x, a, _, h => by
    obtain ⟨X, Y, hx⟩ := typed_appList_head rest (.app x a) b
      (by simpa [Metalean.Expr.appList] using h)
    obtain ⟨X', Y', hx', -, -⟩ := Metalean.Defeq.app_inv hx
    exact ⟨X', Y', hx'⟩

/-- **A typed constructor spine has at most its arity of arguments.** -/
theorem ctor_spine_len {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B)
    (hE : EnvWF E) (hsub : SubEnv σ.decls P) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {c : Name} {us : List Level} {as : List Lean.Expr}
    {cv : ConstructorVal} {t U : Metalean.Expr ζ lps.length n}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hΓ : E[Γ] ⊢ ok)
    (htr : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : E[Γ] ⊢ t : U) :
    as.length ≤ cv.numParams + cv.numFields := by
  obtain ⟨ι, η, s, k, o, hB, -, hnp, hnf, -, -⟩ :=
    ProgEnv.lookup_ctor henv (Extend.findDecl_sub hsub hc)
  obtain ⟨bs', hlen', -, hsat⟩ := TrM.special_inv hB rfl htr
  cases hsat with
  | ctorSat ps fs rest fds recFds _ hfs _ _ =>
    cases rest with
    | nil =>
      simp only [List.length_append, List.length_ofFn, List.length_nil, Nat.add_zero] at hlen'
      omega
    | cons a rest =>
      exfalso
      obtain ⟨X, Y, hx⟩ := typed_appList_head rest _ a ht
      exact RelInst.HB.false hE hΓ (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)) hx
  | ctorEta _ hlt _ => omega

end

end EraseProof.Machine.Trav.M
