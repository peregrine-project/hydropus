import NaturalModel.Er.Gen.RecCert

/-!
# The class over a table with shared intermediate data

`inClassC` computes the declarations of the run twice, the entries twice, and the table of the ranks (`rankL`) at each use when
Lean's kernel evaluates it, since the kernel does not share the value of a `let`. `classAt` is the same check, but it takes these data
as arguments. `inClassC_eq` proves that the two are equal if the data are the computed ones. So the kernel can check each datum
once, as an equation with a literal, and then `classAt` on the literals.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof NaturalModel.LBEvalFuel

/-- `constructsV` with the table `tab` of the ranks, its bound `top` and the entries `S` as arguments. -/
def constructsAt (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (S : List At) (tab : List (Name × Nat))
    (top : Nat) : Except String Unit :=
  match decls.find? fun ci => !declOK view cfg decls (rankOf tab top) ci with
  | some ci => .error s!"declaration ({ci.name})"
  | none => do
    Src.need (S.contains (``Nat, .nil)) "no constructor or literal of Nat is kept"
    Src.need (natCtorsB decls) "Nat.zero or Nat.succ is no constructor of Nat"
    match findConst decls ``Nat with
    | some (.inductInfo iv) => Src.ind (sAt decls .nil .nil) iv false
    | _ => .error "no Nat"

/-- `inClassC` with the declarations of the run, the entries and the table of the ranks as arguments. -/
def classAt (T : List RecCert) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Expr)
    (decls : List ConstantInfo) (S : List At) (tab : List (Name × Nat)) (top : Nat) : Except String Unit := do
  Src.need (cfg.nat matches .peano) "nat is not .peano"
  Src.need (cfg.extern matches .preferLogical) "extern is not .preferLogical"
  constructsAt view cfg decls S tab top
  Src.need (decls.all fun ci => (findDecl P ci.name).isSome) "a declaration that P does not have"
  Src.need (quotOK P view cfg decls S e) "quotient: refused over the declarations of the model"
  match (keptS decls S).find? fun a => !(match findConst decls a.1 with
      | some (.defnInfo d) => (preDef? view cfg (.defnInfo d)).isNone || T.any fun r => r.a == a && r.fits P decls S
      | _ => false) with
  | some a => .error s!"the table has no entry for ({a.1})"
  | none => .ok ()

variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {e : Expr} {S : List At}
  {deps : List (Name × List Name)} {tab : List (Name × Nat)}

theorem constructsV_eq (hS : srcSV view cfg decls e = .ok S) (hdeps : defDeps view cfg decls = deps)
    (htab : rankL (deps.length + 1) deps .nil = tab) :
    constructsV view cfg decls e = constructsAt view cfg decls S tab (deps.length + 1) := by
  subst hdeps htab
  unfold constructsV constructsAt
  dsimp only
  rw [hS]
  generalize List.find? _ decls = o
  cases o <;> rfl

/-- **`classAt` on the computed data is `inClassC`.** -/
theorem inClassC_eq {T : List RecCert} {P : List ConstantInfo} (hd : collectDeps view cfg e = .ok decls)
    (hS : srcSV view cfg decls e = .ok S) (hdeps : defDeps view cfg decls = deps)
    (htab : rankL (deps.length + 1) deps .nil = tab) :
    inClassC T P view cfg e = classAt T P view cfg e decls S tab (deps.length + 1) := by
  unfold inClassC inClassV classAt
  rw [hd]
  dsimp only
  rw [constructsV_eq hS hdeps htab, hS]
  simp only [bind_assoc]
  rfl

/-- **An entry from its parts.** The unfolding equations may be any theorems of the view, not only those that Lean generates. -/
theorem RecCert.ok_of {P : List ConstantInfo} (hP : FromView view P) {r : RecCert}
    (hd : collectDeps view cfg (.const r.a.1 .nil) = .ok r.decls) (hds : Gen.declsIn P r.ds = r.ds)
    (h : r.check view cfg = true) : r.OK view cfg :=
  ⟨collectDeps_view hd, hds ▸ hP.declsIn r.ds, h⟩

end NaturalModel.E4.Gen
