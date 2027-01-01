import PureVeir.Compiler.LlvmIR

/-!
# LLVM IR without `mlir-translate`

`llvmText` prints a module as LLVM IR, for `Config.translator := .builtin`. It is pure-veir's test printer
(`PureVeir/Compiler/LlvmIR.lean`) except for four things: `intr.umulh`, the high word of a product, is here a product of double width,
`load` and `store` have `align 1`, the number functions are `noinline` (`llAttr`), and labels are printed as they are (`llTerm`). Operations on
`i128` (constants, `zext`, `trunc`, `mul`, `shl`, `lshr`) are printed as at every other width. For a module that passes `printableB`, the reader `readLlvm` gives the module of the text back
(`Hydropus.Print.readLlvm_llvmText`, `Hydropus/Print/LlvmModule.lean`).
-/

open PureVeir.Compiler

namespace Hydropus

/-- An operation that is one line. `load` and `store` say `align 1`, as the MLIR text does: without it LLVM assumes that an address is a
multiple of the alignment of the type. -/
def llLine : MOp → String
  | .load r ty p => s!"{llv r} = load {ty.ll}, ptr {llv p}, align 1"
  | .store v ty p => s!"store {ty.ll} {llv v}, ptr {llv p}, align 1"
  | op => op.ll

/-- One operation. -/
def llOp : MOp → String
  | .binop r "intr.umulh" ty a b =>
    let w := match ty with | .i w => w | .ptr => 64
    let d := s!"i{2 * w}"
    let v := fun (s : String) => llv (r ++ ".h." ++ s)
    "\n  ".intercalate [s!"{v "a"} = zext i{w} {llv a} to {d}", s!"{v "b"} = zext i{w} {llv b} to {d}",
      s!"{v "p"} = mul {d} {v "a"}, {v "b"}", s!"{v "s"} = lshr {d} {v "p"}, {w}",
      s!"{llv r} = trunc {d} {v "s"} to i{w}"]
  | op => llLine op

/-- The last operation of a block, with the labels as they are in the module. pure-veir's test printer puts the suffix `.bb` on every label;
here `llvmModule` (`Hydropus/Print/Labels.lean`) renames the labels before the module is printed, and the renaming can be undone. -/
def llTerm : MTerm → String
  | .ret (v, t) => s!"ret {t.ll} {llv v}"
  | .br d _ => s!"br label {llv d}"
  | .condBr c t _ f _ => s!"br i1 {llv c}, label {llv t}, label {llv f}"
  | .switch v ty d cases =>
    let w := match ty with | .i w => w | .ptr => 64
    let cs := " ".intercalate (cases.map fun (k, l) => s!"{ty.ll} {signedOf w k}, label {llv l}")
    s!"switch {ty.ll} {llv v}, label {llv d} [ {cs} ]"
  | .unreachable => "unreachable"

/-- What a definition says after its parameters: the number functions of the run-time system (`lean_…`) are `noinline`. They run only for large
numbers. LLVM would take the body of `lean_nat_big_add` into `Nat.add`, and then keep `Nat.add` out of its callers: programs with small numbers
took up to 1.6 times as long. The attribute changes no result. -/
def llAttr (name : String) : String := if "lean_".toList.isPrefixOf name.toList then " noinline" else ""

/-- One function. The arguments of a block are `phi` nodes. -/
def llFunc (f : MFunc) : String :=
  match f.blocks with
  | .nil => f.ll
  | .cons entry _ =>
    let es := edges f.blocks
    let block := fun (b : MBlock) =>
      let phis := if b.label == entry.label then List.nil else b.args.zipIdx.map fun ((v, t), k) =>
        let ins := (es.filter (·.1 == b.label)).map fun e => s!"[ {llv (e.2.2[k]!).1}, {llv e.2.1} ]"
        s!"{llv v} = phi {t.ll} {", ".intercalate ins}"
      s!"{b.label}:\n" ++ String.join ((phis ++ b.ops.toList.map llOp ++ [llTerm b.term]).map fun l => s!"  {l}\n")
    s!"define {f.ret.ll} {llg f.name}({llArgs entry.args}){llAttr f.name} \{\n" ++ String.join (f.blocks.map block) ++ "}\n"

/-- The module as LLVM IR. -/
def llvmText (m : MModule) : String :=
  "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)\n" ++ String.join (m.funcs.map llFunc)

end Hydropus
