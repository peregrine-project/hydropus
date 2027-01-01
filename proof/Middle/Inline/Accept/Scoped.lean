import Middle.RouteRR.RcM.Ref
import PureVeir.Proof.RcLink.Typed

/-!
# When `buildModule` gives a module: a check of the text alone

`buildModule` (`RouteRR/RcM/Build.lean`) makes VeIR's module of an emitted module. It gives none if a name is bound twice, or is used before the text defines it or with
another type, if a label is unknown or doubled, or if an operation is outside the fragment. **`fnW`** is this condition on one function, without VeIR.

* `opW`, `termW`: the condition on an operation and on a terminator, for the names `G` that the text has defined so far with their types.
* `fnW`: the arguments of all blocks are bound first, then the results in the order of the text, as `buildFunc` does it.
* `modW`: the functions have different names and each has `fnW`. The condition holds of every part of a module (`modW_sub`).
-/

open PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam)

namespace Middle.Inline.Accept

/-- Names with their types. -/
abbrev Tys := List (String × MTy)

/-- The name of the operand is defined and has the declared type. -/
def tyIs (G : Tys) (a : MArg) : Bool := decide (G.lookup a.1 = some a.2)

/-- The symbol has no backslash, so VeIR reads it back (`refOf_eq`). -/
def symW (f : String) : Bool := !f.toList.contains '\\'

/-- The operation of LLVM has a form without flags. -/
def binW (op : String) : Bool :=
  match binopCode op with
  | some c => (Middle.RouteRR.RcM.binopProps c).isSome
  | none => false

/-- The operation can be built after the names `G`. -/
def opW (G : Tys) : MOp → Bool
  | .const _ (.i _) _ => true
  | .const _ .ptr _ => false
  | .binop _ op (.i w) a b => binW op && tyIs G (a, .i w) && tyIs G (b, .i w)
  | .binop _ _ .ptr _ _ => false
  | .icmp _ p (.i w) a b => (Veir.Data.LLVM.IntPred.fromNat p).isSome && tyIs G (a, .i w) && tyIs G (b, .i w)
  | .icmp _ _ .ptr _ _ => false
  | .cast _ op src dst a => tyIs G (a, src) && match src, dst with
    | .i _, .i _ => op == "zext" || op == "trunc"
    | .i w, .ptr => op == "inttoptr" && w == 64
    | .ptr, .i w => op == "ptrtoint" && w == 64
    | .ptr, .ptr => false
  | .gep _ b off => tyIs G (b, .ptr) && decide (-2147483648 < off) && decide (off < 2147483648)
  | .gepDyn _ b i => tyIs G (b, .ptr) && tyIs G (i, .i 64)
  | .load _ _ p => tyIs G (p, .ptr)
  | .store v t p => tyIs G (v, t) && tyIs G (p, .ptr)
  | .call _ _ f args => args.all (tyIs G) && symW f
  | .callInd _ _ fp args => tyIs G (fp, .ptr) && args.all (tyIs G)
  | .addressof _ s => symW s
  | .alloca _ n => tyIs G (n, .i 64)
  | .memcpy d s n => tyIs G (d, .ptr) && tyIs G (s, .ptr) && tyIs G (n, .i 64)

/-- The labels with the types of their arguments. -/
abbrev Labs := List (String × List MTy)

def labIs (P : Labs) (l : String) (ts : List MTy) : Bool := decide (P.lookup l = some ts)

/-- The terminator can be built after the names `G`, with the labels `P`. -/
def termW (G : Tys) (P : Labs) : MTerm → Bool
  | .ret v => tyIs G v
  | .br l args => args.all (tyIs G) && labIs P l (args.map (·.2))
  | .condBr c t [] f [] => tyIs G (c, .i 1) && labIs P t [] && labIs P f []
  | .condBr _ _ (_ :: _) _ _ => false
  | .condBr _ _ [] _ (_ :: _) => false
  | .switch v (.i w) d cs => tyIs G (v, .i w) && labIs P d [] && cs.all fun q => labIs P q.2 [] && decide (q.1 < 2 ^ w)
  | .switch _ .ptr _ _ => false
  | .unreachable => true

/-- The names after an operation. -/
def opG (G : Tys) (o : MOp) : Tys := (opDef o).toList ++ G

/-- The operations and the terminator of a block. -/
def opsW (P : Labs) (t : MTerm) : List MOp → Tys → Bool
  | [], G => termW G P t
  | o :: os, G => opW G o && opsW P t os (opG G o)

/-- The blocks, in the order of the text. -/
def blksW (P : Labs) : List MBlock → Tys → Bool
  | [], _ => true
  | b :: bs, G => opsW P b.term b.ops.toList G && blksW P bs (b.ops.toList.foldl opG G)

/-- The arguments of all blocks. -/
def argsG (bs : List MBlock) : Tys := bs.flatMap (·.args)

/-- The labels of a function. -/
def labsOf (bs : List MBlock) : Labs := bs.map fun b => (b.label, b.args.map (·.2))

/-- **The condition on one function.** -/
def fnW (fn : MFunc) : Bool :=
  Middle.RouteRR.RcM.entryOK fn && decide ((fn.blocks.map (·.label)).Nodup) && decide (((gam fn).map (·.1)).Nodup) &&
    blksW (labsOf fn.blocks) fn.blocks (argsG fn.blocks)

/-- **The condition on a module.** -/
def modW (m : MModule) : Bool := decide ((m.funcs.map (·.name)).Nodup) && m.funcs.all fnW

/-- It holds of each part of the module. -/
theorem modW_sub {m m' : MModule} (h : modW m = true) (hs : m'.funcs.Sublist m.funcs) : modW m' = true := by
  simp only [modW, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  exact ⟨h.1.sublist (hs.map _), fun f hf => h.2 f (hs.subset hf)⟩

/-- A declaration without a body. -/
theorem fnW_decl {fn : MFunc} (h : fn.blocks = List.nil) : fnW fn = true := by
  simp [fnW, h, Middle.RouteRR.RcM.entryOK, gam, blksW]

end Middle.Inline.Accept
