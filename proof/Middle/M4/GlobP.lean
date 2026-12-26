import Middle.Glob.Defs
import Middle.M4.Prims

/-!
# Constants as shared values with builtins: the pass

`globDsP pr ds` selects constants among the declarations `ds` by evaluating them in `progP pr ds`,
the program with builtins `pr` (`kOfP`), and passes them as leading parameters to the declarations
listed in `eOfP`. A selected constant is static (literals, `□`, constructors and earlier
constants, no call), so its value does not depend on the builtins.

`extE_of_decl_none`: a name without declaration (a builtin) never gets the leading parameters,
since the declarations that get them (`eOfP`) are names of declarations (`eOfP_names`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Glob

open LcnfProof.Impure Middle.Glob Middle.M4

/-- The names of the constants selected in the program with builtins. -/
def kOfP (pr : Prims) (ds : Array (Decl .impure)) : List Name :=
  selK (progP pr ds) (ds.toList.map (·.name))

/-- The names of the declarations that get the constants as leading parameters: the iterate of
`eIter` if it is closed (`eClosed`), all declarations otherwise. -/
def eOfP (pr : Prims) (ds : Array (Decl .impure)) : List Name :=
  let E := eIter ds (kOfP pr ds) (ds.size + 1)
  if eClosed ds (kOfP pr ds) E then E else ds.toList.map (·.name)

/-- **The pass with builtins.** -/
def globDsP (pr : Prims) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  if okB ds then ds.map (gDecl (kOfP pr ds) (eOfP pr ds)) else ds

theorem kOfP_none (ds : Array (Decl .impure)) : kOfP (fun _ => none) ds = kOf ds := rfl

theorem eOfP_none (ds : Array (Decl .impure)) : eOfP (fun _ => none) ds = eOf ds := rfl

theorem globDsP_none (ds : Array (Decl .impure)) : globDsP (fun _ => none) ds = globDs ds := rfl

variable {pr : Prims} {ds : Array (Decl .impure)}

theorem eIter_names {K : List Name} : ∀ (n : Nat) {x : Name}, x ∈ eIter ds K n →
    ∃ d ∈ ds.toList, d.name = x
  | 0, x, h => by simp [eIter] at h
  | n + 1, x, h => by
    simp only [eIter, eStep, List.mem_filterMap] at h
    obtain ⟨d, hd, he⟩ := h
    split at he
    · cases he; exact ⟨d, hd, rfl⟩
    · cases he

theorem eOfP_names {x : Name} (h : x ∈ eOfP pr ds) : ∃ d ∈ ds.toList, d.name = x := by
  unfold eOfP at h
  simp only at h
  split at h
  · exact eIter_names _ h
  · simpa only [List.mem_map] using h

/-- A name without declaration does not get the leading parameters. -/
theorem extE_of_decl_none {f : Name} (hd : (progP pr ds).decl? f = none) :
    extE (kOfP pr ds) (eOfP pr ds) f = false := by
  have hn : ds.find? (fun x => x.name == f) = none := hd
  have hc : (eOfP pr ds).contains f = false := by
    cases e : (eOfP pr ds).contains f with
    | false => rfl
    | true =>
      obtain ⟨d, hd', rfl⟩ := eOfP_names (List.contains_iff_mem.mp e)
      have := Array.find?_eq_none.mp hn d (Array.mem_toList_iff.mp hd')
      simp at this
  unfold extE
  rw [hc]
  rfl

end Middle.M4.Glob
