import Metalean.Syntax.Inductive.Basic

/-!
# The entries of a constructor's ordinary-field telescope

`Ctor.ordinaryTeleAux_entry`: the entry at position `nparams + f` of the telescope of the
first `count` ordinary fields of a Metalean constructor is the type of field `f`. Metalean defines
the telescope by `Ctx.ofEntries`, so the lemma is an instance of `Ctx.entry_ofEntries`.
-/

namespace Metalean

variable {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts}

@[simp] theorem Ctor.ordinaryTeleAux_entry (ctor : Ctor ζ ι s csig)
    (count : Nat) (hcount : count ≤ csig.nfields) (f : Fin count) :
    Ctx.entry (p := ι.nparams + f.val)
        (ctor.ordinaryTeleAux count hcount) (by omega) (by omega) =
      (ctor.ordinary (f.castLE hcount)).type := by
  exact Ctx.entry_ofEntries (fun f : Fin count => (ctor.ordinary (f.castLE hcount)).type) f

end Metalean
