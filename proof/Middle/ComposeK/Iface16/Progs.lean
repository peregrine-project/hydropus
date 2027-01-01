import EraseProof.Machine.NV.OpsRoot
import Middle.FrontProg.Closed.FrontCheck
import Middle.FrontProg.Closed.InstData
import Middle.FrontProg.Own.Prog

/-!
# Small recursive programs on `Nat`, as a user writes them

Test programs with Lean's usual notation (`+`, `*`, `-`, `<`, `==`, `if`), so instances, `OfNat` literals,
matchers and `Decidable` values are part of them. `#k16 f N` declares the front source `fS` of the main
term `f N` over the declarations of a root that also mentions the operations of `natMachineDeps`.

Counterpart: none (test programs).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
  Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Machine.NV

namespace Middle.ComposeK.Iface16

open Lean.Elab.Command in
/-- `#k16 f N`: the root `fRoot`, its declarations `fP_*` (`#fh_prog`) and the front source `fS` of the
main term `f N`.

The η step runs first (`Own.etaProg`): where a definition of the closure of `f` uses a
function with a compiled body at too few arguments (Lean's instance `⟨List.append⟩` of `++`), the main term
is `f_own N`, for the copy `f_own` with the kernel-checked theorem `f_own_eq : @f = @f_own`. Where nothing
changes, the main term is `f N`. -/
elab "#k16 " f:ident n:num : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverload f
  let (copy?, s) ← liftTermElabM <| Middle.FrontProg.Own.etaProg false "_own" c
  let main := copy?.getD c
  if copy?.isSome then
    logInfo m!"η step: the main term is `{main}`, with `{main}_eq : @{c} = @{main}`; {s.message}"
  let b := f.getId
  let i := fun s => mkIdentFrom f (b.appendAfter s)
  let root := i "Root"
  let prog := i "P"
  let src := i "S"
  let names := i "P_names"
  let decls := i "P_decls"
  let ext := i "P_ext"
  let inl := i "P_inl"
  let full : TSyntax `term := quote main
  let mainId := mkIdentFrom f (`_root_ ++ main)
  let arg := mkIdent `n
  elabCommand (← `(def $root:ident ($arg : Nat) : Bool := Nat.beq ($mainId $arg) (k1nvOps $arg)))
  elabCommand (← `(#fh_prog $prog:ident := $root:ident $n:num))
  elabCommand (← `(def $src:ident : FrontSrc := ⟨$names, viewOf $decls $ext $inl, cfgK,
      .app (.const $full List.nil) (.lit (.natVal $n))⟩))

/-! ## Comparison by Lean's own operations -/

/-- 14. `if` on `<` (`Nat.decLt`). -/
def ltIf (n : Nat) : Nat := if n < 3 then n else 3

/-- 15. `if` on `==` (`instBEqOfDecidableEq`). -/
def beqIf (n : Nat) : Nat := if n == 3 then 1 else 0

end Middle.ComposeK.Iface16
