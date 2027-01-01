import Hydropus.IO.ReturnsTyLoop

/-!
# Tests: the premises of the theorems of `ReturnsTySrc.lean` that the kernel does not evaluate, for the stored sources

The equation `hcl` is evaluated with the derived `==` of programs, for which there is no theorem that it is equality. The sources of `mapC` and
`twoN` have the recursor of `Nat`.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF

namespace Hydropus.IO.Test.ReturnsTySrc

/-- `hcl`, `hp` with `ho` and `hb`, `hio` and `hc`, at the default options with `io`. The class accepts the source, so `hcl` is no equation of two refusals. -/
def premises (a b : Ty) (ha : a.kB = true) (hb : b.kB = true) (u : Middle.Inline.Hyd.Prep.UserSource) (D : List ConstantInfo) : List Bool :=
  let c : Config := { io := .function }
  match kernelPure c.route.box u.src with
  | .ok ds => .cons (dataSrc 300 (Data.names D) (Data.view D) c.route u.src a b ha hb == some (srcOf (c.route.dsBig ds))) <|
      .cons (match emit c ds with | .ok o => o.whole | .error _ => false) <| .cons (ioShapeB a b (c.route.dsBig ds)) <|
      .cons (oneRunB c.route.kind (c.route.dsBig ds)) .nil
  | .error _ => .nil

def sumP := premises (.list .nat) .nat rfl rfl
/-- The premises for `twoN`. The list is empty if `hs` of `two_bound` fails. -/
def twoP (u : Middle.Inline.Hyd.Prep.UserSource) (D : List ConstantInfo) : List Bool :=
  let r := Config.route { io := .function }
  if (kernelPure r.box u.src).toOption.any fun ds => srcOf (r.dsBig ds) == Data.loopDs 2 then premises .nat .nat rfl rfl u D else .nil
def downP := premises .nat (.list .nat) rfl rfl
def mapP := premises (.list .nat) (.list .nat) rfl rfl
def fstP := premises (.prod .nat (.list .nat)) .nat rfl rfl

-- as in `TestReturns.lean`: the stored data are compiled here
run_elab for (x, t) in #[(`Hydropus.IO.Data.sum, ``sumP), (`Hydropus.IO.Data.dwn, ``downP), (`Hydropus.IO.Data.ads, ``mapP),
    (`Hydropus.IO.Data.idl, ``mapP), (`Hydropus.IO.Data.fsp, ``fstP), (`Hydropus.IO.Data.mpc, ``mapP), (`Hydropus.IO.Data.two, ``twoP)] do
  let env ← getEnv
  let c := fun s => mkConst (x ++ s)
  let value ← Core.transform (mkApp2 (mkConst t) (mkApp3 (mkConst ``Instance.userOf) (c `source) (c `new) (c `main)) (c `model)) (pre := fun
    | e@(.const n _) => match if x.isPrefixOf n then (env.find? n).bind (·.value?) else none with
      | some v => return .visit v
      | none => return .continue e
    | _ => return .continue)
  let type := toTypeExpr (List Bool)
  addAndCompile <| .defnDecl { name := x ++ `premises, levelParams := .nil, type, value, hints := .abbrev, safety := .safe }
  let r ← Meta.evalExpr (List Bool) type (c `premises)
  unless r == [true, true, true, true] do throwError "{x}: the premises are {r}"
  logInfo m!"{x}: all premises hold"

end Hydropus.IO.Test.ReturnsTySrc
