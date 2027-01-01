import EraseProof.Spec

/-!
# The check for the recursors in the simple shape: the functions

`recSimpleB` is a Boolean check of `RecSimple` (`FragR.lean` has the description and the soundness). The functions are in a file
of their own, so that a module that evaluates them in the kernel does not import the proofs.

Counterpart: the fragment test of the eraser (`Erasure.declExclusion`); none in CertiRocq or
MetaRocq.
-/

open Lean Erasure EraseProof

namespace EraseProof.Machine.Iface10

/-- **The check of `RecSimple1`**: its conditions evaluated on the recursor's block and shape.
Counterpart: none. -/
def recSimple1B (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Bool :=
  match rv.all with
  | [T] =>
    match (evalEnvOf view cfg decls).recBlock? rv with
    | some ([iv], cvs) =>
      match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
      | some (_, minors) =>
        decide (c = mkRecName T) && decide (T ≠ ``Nat) &&
          decide (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
            (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) &&
          !recStaysConstant cfg.nat rv ([iv]) cvs &&
          decide (rv.levelParams.length ≠ iv.levelParams.length)
      | none => false
    | _ => false
  | _ => false

/-- `T` is a member of the block named by the recursor `c`, other than `Nat`, whose levels differ
from the recursor's. -/
def recMutMemberB (decls : List ConstantInfo) (c : Name) (rv : RecursorVal) (T : Name) : Bool :=
  decide (c = mkRecName T) && decide (T ≠ ``Nat) &&
    match findDecl decls T with
    | some (.inductInfo iv) => decide (rv.levelParams.length ≠ iv.levelParams.length)
    | _ => false

/-- **The check of `RecMutS`**: its conditions evaluated on the recursor's block and shape.
Counterpart: none. -/
def recMutB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Bool :=
  match (evalEnvOf view cfg decls).recBlock? rv with
  | some (ivs, cvs) =>
    match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
    | some (_, minors) =>
      rv.all.any (recMutMemberB decls c rv) && ivs.all (fun iv' => iv'.numIndices == 0) &&
        rv.numIndices == 0 &&
        decide (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) &&
        !recStaysConstant cfg.nat rv ivs cvs
    | none => false
  | none => false

/-- **The check of `RecSimple`**: `recSimple1B` or `recMutB`. Counterpart: none. -/
def recSimpleB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Bool :=
  recSimple1B view cfg decls c rv || recMutB view cfg decls c rv

end EraseProof.Machine.Iface10
