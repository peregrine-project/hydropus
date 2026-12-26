import CLAccept.Carve.LeanTr
import CLAccept.Carve.MathlibBase

/-!
# Definitions accepted by con-leche: auxiliary lemmas

The declarations of this module are stated in con-leche's and Metalean's terms: `convHintK`,
`nodup_of_nodup`.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)

/-! ## Lean definitions as con-leche reads them -/

/-- A Lean reducibility hint as con-leche's kernel stores it. -/
def convHintK : Lean.ReducibilityHints → ConLeche.ReducibilityHint
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular n => .regular n.toNat

/-! ## The bindings after a definition -/

/-! ## The chain -/

theorem nodup_of_nodup : ∀ {l : List CName}, ConLeche.Name.nodup l = true → l.Nodup
  | [], _ => .nil
  | n :: ns, h => by
    simp only [ConLeche.Name.nodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_of_nodup h.2⟩
    have := List.contains_iff_mem.mpr hm
    rw [h.1] at this; cases this

/-! ## From the checker's verdict -/

end CLAccept
