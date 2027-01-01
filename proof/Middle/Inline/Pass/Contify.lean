import Middle.Inline.Hyd.Contify
import Middle.Inline.Hyd.Fast.Passes
import Middle.Inline.Pass.Basic

/-!
# The pass `contify`

A function `f` that ends a branch of `g` with a call of itself becomes a join point of `g`, and these calls become jumps (`Hyd/Contify.lean`). The pass is on only with `Opts.joinCall`,
and it takes `f` only if the code of `f` has a call that belongs to the recursion of `g` and comes back to the code after it (`Hyd.Opt.deepCall`, the test that `inline` and `joins` ask
too). `inline` leaves the calls of such a function in tail position (`Opts.tailCall`), since it would make a copy of the recursive call for each of them; then `g` has one copy for all.

The compiler front makes such functions: a join point of Lean's compiler is a function in λ□, so where three branches end with `v :: loop …`, each of them calls a function
`v ↦ v :: loop …`. By the kernel front the same code is a join point from the beginning, and `joins` leaves it.

**Which `f`** (`pick`, not trusted): `inline` would copy it by its size, or `g` has all of its calls. A function with one call is the work of `inline`, and a loop breaker is not taken by its size.

**The parameters**: a parameter that gets the same variable at every jump is no parameter of the join point (`Hyd.Contify.maskOf`): a parameter of a join point owns its argument, so a list that `g` only reads
would be counted at each step.

**This pass can make a program longer**: a function that other functions call too stays, and `g` gets a copy of it, of `Opts.small` operations at most. The pass has a simulation of its own, for
every choice.

**The functions that stay** (`K`): none of them gets a join point (`ctDecl_keep`), and none of them is copied into another function.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (progP natPrimsB_num PB)
open LcnfProof.PassB (mainName)
open Middle.Inline.Hyd.Contify (ctDs ctC)

namespace Middle.Inline.Passes

/-! ## The theorem -/

theorem keeps_ct (s : Name → Option Name) (j : FVarId) (ds : Ds) : Keeps ds (ctDs s j ds) :=
  SimBy.keeps (R := Hyd.Contify.W ds) {
    main := fun _ _ h => Hyd.Contify.evalDecl_ct natPrimsB_num h
    app := fun k _ _ _ _ _ hf hx h => by
      obtain ⟨v', ⟨m, h1⟩, h2⟩ := (Hyd.Contify.ct_all natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h
      exact ⟨m, v', h1, h2⟩
    num := .num
    only := fun _ _ h => by cases h; rfl }

/-! ## The choice -/

/-- The function whose calls in `d` become jumps. -/
def pick (g : Hyd.Opt.G) (d : Decl .impure) : Option Name := match d.value with
  | .code b =>
    let calls := Hyd.Opt.callees b
    calls.eraseDups.find? fun f => f != d.name && f != g.root && 1 < g.occ.getD f 0 && match Hyd.Opt.bodyOf g f with
      | some (_, bf) =>
        Hyd.Opt.deepCall g d.name true (fun _ => false) bf &&
        -- the calls in tail position: those that `ctC` replaces
        let n := calls.count f - (Hyd.Opt.callees (ctC (some (f, ⟨`_cj⟩, List.nil)) List.nil b)).count f
        0 < n && (!g.recs.contains f && g.wt.getD f (Hyd.Opt.size bf) ≤ g.o.small || n == g.occ.getD f 0)
      | none => false
  | .extern _ => none

/-- The choices for the functions that `main` needs. The functions of `K` have no code here: none of them is taken into another one. -/
def picks (o : Hyd.Opt.Opts) (K : Keep) (ds : Ds) : Std.HashMap Name Name :=
  let ds := Hyd.Opt.prune mainName (others K ds)
  let g := Hyd.Opt.mkG { o with inl := true, cse := false, tailCall := true } mainName (progP PB ds) ds
  ds.foldl (fun m d => match pick g d with
    | some f => m.insert d.name f
    | none => m) {}

/-- The choices of a table, for the functions outside of `K`. -/
def pickO (K : Keep) (T : Std.HashMap Name Name) (g : Name) : Option Name := if K.contains g then none else T[g]?

/-- The functions of `K` stay. -/
theorem ctDecl_keep {K : Keep} {T : Std.HashMap Name Name} {j : FVarId} {ds : Ds} {d : Decl .impure} (h : K.contains d.name = true) :
    Hyd.Contify.ctDecl (pickO K T) j ds d = d := Hyd.Contify.ctDecl_off (by simp [pickO, h])

/-- `r` steps at most: the code of a function that has become a join point can end with a call of the next one. Each step has a name of its own for the join points. -/
def contifyN (o : Hyd.Opt.Opts) (K : Keep) : Nat → Ds → Ds
  | 0, ds => ds
  | r + 1, ds =>
    let T := picks o K ds
    if T.isEmpty then ds else contifyN o K r (ctDs (pickO K T) ⟨.num `_cj r⟩ ds)

theorem keeps_contifyN (o : Hyd.Opt.Opts) (K : Keep) : ∀ (r : Nat) (ds : Ds), Keeps ds (contifyN o K r ds)
  | 0, ds => .refl ds
  | r + 1, ds => by
    unfold contifyN
    dsimp only
    split
    · exact .refl ds
    · exact (keeps_ct _ _ ds).trans (keeps_contifyN o K r _)

theorem contifyN_size (o : Hyd.Opt.Opts) (K : Keep) : ∀ (r : Nat) (ds : Ds), (contifyN o K r ds).size = ds.size
  | 0, _ => rfl
  | r + 1, ds => by
    unfold contifyN
    dsimp only
    split
    · rfl
    · exact (contifyN_size o K r _).trans (by simp [ctDs])

/-- **The pass `contify`.** -/
def contify (o : Hyd.Opt.Opts) : Pass :=
  .pure "contify" "A function with a recursive call that another function only calls at its ends becomes a join point there." (contifyN o · 4) (keeps_contifyN o · 4)
    (size := fun K ds => by simp [contifyN_size, Grow.at])

end Middle.Inline.Passes
