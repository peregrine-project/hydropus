/-!
# Values from their contents, for a driver

A driver reads the argument of a program from its input and writes the result. For a type of the interface it needs two functions: from the contents, a list,
to the value, and back. `Contents` has them with the proof that they are inverse. They are ordinary Lean functions, and both fronts compile them: the
constructors and the fields of arrays and byte arrays have equations (`ImplO.lean`). So a driver has no code that knows the object of the run-time system.

A string is given by its bytes. Not every list of bytes is a string, so `make` has a result in `Option`.
-/

namespace Middle.Inline.Arr

universe u v

/-- **The values of `α` by their contents of type `β`.** -/
class Contents (α : Type u) (β : outParam (Type v)) where
  make : β → Option α
  contents : α → β
  make_contents : ∀ a, make (contents a) = some a
  contents_make : ∀ {b a}, make b = some a → contents a = b

instance {α : Type u} : Contents (Array α) (List α) where
  make l := some ⟨l⟩
  contents a := a.toList
  make_contents _ := rfl
  contents_make h := by cases h; rfl

instance : Contents ByteArray (List UInt8) where
  make l := some ⟨⟨l⟩⟩
  contents b := b.data.toList
  make_contents _ := rfl
  contents_make h := by cases h; rfl

instance : Contents String (List UInt8) where
  make l := String.fromUTF8? ⟨⟨l⟩⟩
  contents s := s.toByteArray.data.toList
  make_contents s := by
    have h : (⟨⟨s.toByteArray.data.toList⟩⟩ : ByteArray) = s.toByteArray := rfl
    rw [h, String.fromUTF8?, dite_eq_left s.isValidUTF8]
    rfl
  contents_make {b a} h := by
    unfold String.fromUTF8? at h
    split at h
    · cases h; rfl
    · cases h

end Middle.Inline.Arr
