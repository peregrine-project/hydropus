import E2E.NatWrap

/-!
# The functions that a program names, and the kernels without a model

`namesC p c`: each function that the code `c` calls or makes a closure of satisfies `p`. The recursion is structural, so the check runs in Lean's kernel too.

`freeDs ds`: no code of the program names one of the two kernels `Prim.subShift` and `Prim.subMulAddShift`, for which the model of the correctness theorem has no function, or the
wrapper of one (`E2E.NatW.wname`), the function that `wrapDs` adds for a partial application. **Every pass keeps `freeDs`** (the field `free` of `Passes.Pass`), so after the pass
`kernels` no later pass brings a kernel back.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Passes

/-- The function that a value names satisfies `p`. -/
def namesV (p : Name → Bool) : LetValue .impure → Bool
  | .fap f _ _ => p f
  | .pap f _ _ => p f
  | _ => true

mutual
/-- **Each function that the code calls or makes a closure of satisfies `p`.** -/
def namesC (p : Name → Bool) : Code .impure → Bool
  | .let d k => namesV p d.value && namesC p k
  | .jp (.mk _ _ _ _ v) k => namesC p v && namesC p k
  | .cases (.mk _ _ _ alts) => namesAs p alts
  | .uset _ _ _ k _ => namesC p k
  | .sset _ _ _ _ _ k _ => namesC p k
  | .inc _ _ _ _ k _ => namesC p k
  | .dec _ _ _ _ _ k _ => namesC p k
  | _ => true

def namesAs (p : Name → Bool) : Array (Alt .impure) → Bool
  | ⟨l⟩ => namesAl p l

def namesAl (p : Name → Bool) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => namesA p a && namesAl p l

def namesA (p : Name → Bool) : Alt .impure → Bool
  | .alt _ _ c _ => namesC p c
  | .ctorAlt _ c _ => namesC p c
  | .default c => namesC p c
end

/-- The code of the function satisfies `namesC`. -/
def namesD (p : Name → Bool) (d : Decl .impure) : Bool := match d.value with
  | .code b => namesC p b
  | .extern _ => true

/-- The names of the two kernels without a model. -/
def isKern (f : Name) : Bool := f == ``Prim.subShift || f == ``Prim.subMulAddShift

/-- The names of their wrappers. -/
def isKernW (f : Name) : Bool := f == E2E.NatW.wname ``Prim.subShift || f == E2E.NatW.wname ``Prim.subMulAddShift

/-- Neither a kernel nor the wrapper of one. -/
def okKern (f : Name) : Bool := !isKern f && !isKernW f

/-- **No code of the program names a kernel without a model, or the wrapper of one.** -/
def freeDs (ds : Array (Decl .impure)) : Bool := ds.all (namesD okKern)

theorem freeDs_iff {ds : Array (Decl .impure)} : freeDs ds = true ↔ ∀ d ∈ ds, namesD okKern d = true := Array.all_eq_true_iff_forall_mem

/-- A pass that rewrites each function by itself. -/
theorem freeDs_map {ds : Array (Decl .impure)} {g : Decl .impure → Decl .impure} (hg : ∀ d, namesD okKern d = true → namesD okKern (g d) = true)
    (h : freeDs ds = true) : freeDs (ds.map g) = true := by
  rw [freeDs_iff] at h ⊢
  intro d hd
  obtain ⟨d0, h0, rfl⟩ := Array.mem_map.1 hd
  exact hg d0 (h d0 h0)

end Middle.Inline.Passes
