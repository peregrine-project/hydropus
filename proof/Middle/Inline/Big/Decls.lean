import PureVeir.Proof.Prim.NumStub
import PureVeir.Semantics.WordArr

/-!
# The declarations of the linked functions

One list for the module of the route (`Big/Route.lean`) and for that of programs with arrays (`Arr/Text.lean`). A primitive on arrays of words comes in through its
record in `PureVeir.arrCalls`.
-/

open PureVeir PureVeir.Compiler

namespace Middle.Inline.Big

/-- The declarations of the linked functions that the own number functions call: the allocator of the numbers, the seven kernels, and the kernels on arrays
of words. LLVM needs them; VeIR does not. -/
def ownDecls : List MFunc :=
  let binary : List String :=
    ["mpn_add_n_loop_owned", "mpn_sub_n_loop_owned", "mpn_and_n_loop_owned", "mpn_ior_n_loop_owned", "mpn_xor_n_loop_owned"]
  { name := "pg_num_alloc", params := [.i 64], ret := .ptr, blocks := List.nil } ::
  { name := "pg_num_free", params := [.ptr], ret := .ptr, blocks := List.nil } ::
  { name := "mpn_mul_basecase_rt", params := [.ptr, .ptr, .ptr, .i 64, .i 64], ret := .i 64, blocks := List.nil } ::
  { name := "mpn_shift_rt", params := [.ptr, .ptr, .i 64, .i 64], ret := .i 64, blocks := List.nil } ::
  (arrCalls.map Proof.Prim.Arr.kernelDecl ++
    binary.map fun n => { name := n, params := [.ptr, .ptr, .ptr, .i 64], ret := .i 64, blocks := List.nil })

/-- The declaration that the record of the block step of SHA-256 gives. -/
example : arrCalls.map Proof.Prim.Arr.kernelDecl =
    [{ name := "catcrypt_sha256_absorb_block", params := [.ptr, .ptr], ret := .i 64, blocks := List.nil }] := rfl

end Middle.Inline.Big
