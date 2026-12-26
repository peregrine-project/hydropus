import CLAccept.TransLemmas
import CLAccept.Carve.FvTys

/-!
# The `fvar` annotations under the term operations

`FvTys tys d e` (every `fvar i ty` in `e` has `i < d` and `ty = tys i`) is preserved by
`instantiate1` with an annotated term, by opening with `.fvar d ty` at the extension
`extendTys tys d ty`, and by closing that variable again (`abstract1`).
-/
