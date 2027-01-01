import EraseProof.Machine.FrontD

/-!
# The front end as a function of the view, the configuration and the main term

The front end `frontM p` maps a program `p` to a λ□ program. It reads only the view, the
configuration and the main term of `p`: `frontMDOf` is the same function of these three arguments,
and `frontM_eq` states the equality. So the kernel can evaluate the front end without the other
fields of `p`. `frontMOf` is the variant with the eraser `erasePure` in place of `erasePureD`.
The evaluations at concrete programs are in `Front.lean`.

Counterpart: none.
-/

open Lean Erasure EraseProof
open EraseProof.Machine
open Pipeline Pipeline.Spec

namespace EraseProof.Machine.NV

/-- The front end with the eraser `erasePure`, as a function of the view, the configuration and the
main term. -/
def frontMOf (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Except EraseError LProg :=
  match collectDepsMachine view cfg e with
  | .error err => .error err
  | .ok decls => match erasePure view cfg decls e with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

theorem frontMP_eq (p : FrontProg) : frontMP p = frontMOf p.view p.cfg p.e := rfl

/-- The front end with the eraser `erasePureD`, as a function of the view, the configuration and the
main term. -/
def frontMDOf (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Except EraseError LProg :=
  match collectDepsMachine view cfg e with
  | .error err => .error err
  | .ok decls => match erasePureD view cfg decls e with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

theorem frontMD_eq (p : FrontProg) : frontMD p = frontMDOf p.view p.cfg p.e := rfl

/-- `frontM` is `frontMDOf` at the program's view,
configuration and main term. -/
theorem frontM_eq (p : FrontProg) : frontM p = frontMDOf p.view p.cfg p.e := rfl

end EraseProof.Machine.NV
