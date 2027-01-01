import Middle.Inline.Hyd.Fast.Passes
import Middle.Inline.Pass.Basic

/-!
# Passes that the checker justifies

`Hyd.acceptDs` takes a proposal for each declaration, from anywhere, and keeps those that `Hyd.chkDecl` accepts. The values are the same (`keeps_accept`), and so are the
names and the number of declarations (`accept_size`).

`tabO K T`: the proposals of a table for the functions outside of the set `K`. A pass of this kind makes its table from the program without the functions of `K` and leaves them as they
are. With the empty set they are the proposals themselves (`tabO_empty`).

`Pass.walk`: the pass of the walk `Hyd.Opt.simp` with the rules of some options (`inline`, `joins`, `shrink`, `cse`). With the empty set it is `Hyd.optStep` (`walkRun_empty`).
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open LcnfProof.PassB (mainName)
open Middle.M4 (progP PB)

namespace Middle.Inline.Passes

/-- One checked round: the values are the same. -/
theorem keeps_accept (g : Nat) (prop : Name → Option (Decl .impure)) (ds : Ds) : Keeps ds (Hyd.acceptDs PB g prop ds) :=
  SimBy.keeps (R := Eq) {
    main := fun _ v h => by
      obtain ⟨m, e⟩ := Hyd.evalDecl_ok (Hyd.acceptDs_ok PB g prop ds) h
      exact ⟨m, v, e, rfl⟩
    app := fun k f _ x _ v hf hx h => by
      subst hf hx
      obtain ⟨m, e⟩ := (Hyd.sim_all (Hyd.acceptDs_ok PB g prop ds) k).2.2.1 _ _ _ h
      exact ⟨m, v, e, rfl⟩
    num := fun _ => rfl
    only := fun _ _ h => h.symm }

theorem accept_size (pr : Middle.M4.Prims) (g : Nat) (prop : Name → Option (Decl .impure)) (ds : Ds) : (Hyd.acceptDs pr g prop ds).size = ds.size := by
  simp [Hyd.acceptDs]

/-- The same number of declarations is inside of every bound. -/
theorem Grow.of_eq {g : Grow} {m n : Nat} (h : m = n) : m ≤ g.at n := h ▸ g.le_at _

/-! ## The functions that stay -/

/-- The proposals of a table, for the functions outside of `K`. -/
def tabO (K : Keep) (T : Std.HashMap Name (Decl .impure)) (f : Name) : Option (Decl .impure) := if K.contains f then none else T[f]?

theorem tabO_empty (T : Std.HashMap Name (Decl .impure)) : tabO {} T = fun f => T[f]? := by
  funext f; simp [tabO]

/-- Without a proposal a function stays. -/
theorem accept_keep {K : Keep} {pr : Middle.M4.Prims} {g : Nat} {prop : Name → Option (Decl .impure)} (hp : ∀ f, K.contains f = true → prop f = none)
    {ds : Ds} {f : Name} {d : Decl .impure} (hf : K.contains f = true) (h : (progP pr ds).decl? f = some d) :
    (progP pr (Hyd.acceptDs pr g prop ds)).decl? f = some d := by
  have hn : d.name = f := by simpa using Array.find?_some h
  have e : (progP pr (Hyd.acceptDs pr g prop ds)).decl? f = ((progP pr ds).decl? f).map fun d => Hyd.accept (progP pr ds) (Hyd.fuelOf g d) (prop d.name) d := by
    simp only [progP, Hyd.acceptDs, Array.find?_map]
    congr 1
    congr 1
    funext d
    simp only [Function.comp, Hyd.accept_name]
  rw [e, h, Option.map_some, hn, hp f hf]
  rfl

/-! ## The walk with some of its rules -/

/-- The walk with the rules `o`, checked, for the functions outside of `K`. -/
def walkRun (o : Hyd.Opt.Opts) (K : Keep) (ds : Ds) : Ds :=
  let T := Hyd.optTab o mainName PB (others K ds)
  Hyd.acceptDs PB Hyd.fuelG (tabO K T) ds

theorem walkRun_empty (o : Hyd.Opt.Opts) (ds : Ds) : walkRun o {} ds = Hyd.optStep PB mainName o ds := by
  simp only [walkRun, tabO_empty, others_empty]; rfl

/-- **The pass of the walk `Hyd.Opt.simp` with the rules `o`** (`inline`, `joins`, `shrink`, `cse`), for every `o`. -/
def Pass.walk (name doc : String) (o : Hyd.Opt.Opts) : Pass :=
  .pure name doc (walkRun o) (fun _ ds => keeps_accept _ _ ds) (size := fun _ _ => Grow.of_eq (accept_size _ _ _ _))

end Middle.Inline.Passes
