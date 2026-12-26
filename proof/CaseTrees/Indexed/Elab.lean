import CaseTrees.Indexed.Syntax

/-!
# Elaboration of indexed case trees

A split of `x : D ps is` over `Γ₀` becomes

  `D.rec (motive := M) (minor c ↦ fun fields ihs => fun (e : tᵢ(c) = is) => elim_c T b_c) is x
     (refl is)`

where `M` is the node's motive (canonically `fun j y => Π (e : j = is), T`, `imotive`), `b_c` the
elaboration of the branch over the unified context `Δ'_c`, and `elim_c` the eliminator of the
branch's unifier, which transports `b_c : T[g]` to `T` over `Δ_c = Γ₀, fields, e`. The recursor's
result `Π (e : is = is), T` is applied to `refl is`. An absurd branch elaborates to its inhabitant
(`noConfusion` applied to the equation, `Conflict.absurd`).
-/

namespace CaseTrees.Indexed

open Metalean

variable {ζ : Sigs} {ℓ : Nat}

/-- The minor premise of constructor `c` (over `Γ₀`), from the elaborated, transported branch
`body` over `Δ_c`. -/
def iminor (E : Env ζ) (Q : EqPkg E ℓ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (hidx : ∀ s', ι.nindices s' = 1) (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (i A M : Expr ζ ℓ n) (s' : Fin ι.nsorts)
    (c : Fin (ι.nctors s'))
    (body : Expr ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields + 1)) :
    Expr ζ ℓ n :=
  Ctx.lam ((Expr.lam (branchEq E Q η s' hidx c ls u ps i A) body).wkN (ι.ctors s' c).nrecFields)
    ((E.get η).block.caseTele η ls ps (fun _ => M) s' c)

/-- Elaboration of an indexed case tree. -/
def ielab (E : Env ζ) (Q : EqPkg E ℓ) : {n : Nat} → ICT ζ ℓ n → Expr ζ ℓ n
  | _, .leaf rhs => rhs
  | _, .absurd t => t
  | _, .split η s hidx ls l u lT ps is A M T _ _ U br =>
    .app
      (.recr η s ls l (fun p => (ps p).wk) (fun _ => M.wk)
        (fun s' c => (iminor E Q η hidx ls u ps (ICT.splitIdx hidx is) A M s' c
          ((U s' c).elim lT (branchType _ _ T) (ielab E Q (br s' c)))).wk)
        (fun i => (is i).wk) (.var (Fin.last _)))
      (Q.refl u A.wk (ICT.splitIdx hidx is).wk)

end CaseTrees.Indexed
