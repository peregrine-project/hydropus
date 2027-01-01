import Middle.Inline.Arr.PrimType
import Middle.Inline.Arr.Table
import Middle.Inline.Arr.Eqs

/-!
# The record of `Array`

The equations of its functions are in `Eqs.lean`, which a user's environment contains.
-/

open Lean

namespace Middle.Inline.Arr

/-- **Arrays.** -/
def arrT : PrimType where
  type := ``Array
  ctor := ``Array.mk
  contents := ``Array.toList
  pars := 1
  make := ``ImplO.consA
  rep := arrR
  ops := [pPush [``Impl.push, ``ImplK.push], pSize [``Impl.size, ``ImplK.size, ``Array.size], pGetD [``Impl.getB], pGetV [``Impl.getB],
    pGetI [``Impl.getI], pGetK [``ImplK.getI], pSet [``Impl.set, ``ImplK.set], pSetB [``Impl.setB, ``ImplK.setB], pPop [``Impl.pop, ``ImplK.pop],
    pRep [``Impl.rep], pEmpty [``Impl.empty]]
  swaps := [(``Array.push, ``Impl.push), (``Array.size, ``Impl.size), (``Array.get!Internal, ``Impl.getB), (``Array.getInternal, ``Impl.getI),
    (``Array.set, ``Impl.set), (``Array.set!, ``Impl.setB), (``Array.pop, ``Impl.pop), (``Array.replicate, ``Impl.rep),
    (``Array.mkEmpty, ``Impl.empty), (``Array.emptyWithCapacity, ``Impl.empty),
    (``Array.uget, ``Impl.getI), (``Array.uset, ``Impl.set), (``Array.usize, ``Impl.usize)]

end Middle.Inline.Arr
