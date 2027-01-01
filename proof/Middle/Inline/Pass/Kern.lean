import Middle.Inline.Hyd.Kern
import Middle.Inline.Pass.Basic

/-!
# The pass `kernels`

A call or a partial application of `Prim.subShift` or `Prim.subMulAddShift` goes to a function of the program that computes the same number with the operations of `Nat`
(`Hyd/Kern.lean`). Then the program has no call that the model of the correctness theorem does not answer, so it can get the module for numbers of any size.

**The place in the list**: at the head, so that the optimiser puts the two short functions in the place of their calls (`Accept/KernTest.lean`). No later pass brings a kernel
back (`Passes.runPasses_free`), so after the list the program reaches no kernel (`Accept/KernOK.lean`, `noKernels_route`). A second run changes nothing (`kernW_of_free`).
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure

namespace Middle.Inline.Passes

theorem keeps_kernDs (K : Keep) {ds : Ds} (h : Hyd.Kern.fresh ds = true) : Keeps ds (Hyd.Kern.kernDs K ds) :=
  SimBy.keeps (R := Hyd.Kern.WK) {
    main := fun _ _ e => Hyd.Kern.entry_ok h e
    app := fun k _ _ _ _ _ hf hx e => (Hyd.Kern.stmt_all h k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) e
    num := .num
    only := fun _ _ e => e.num_inv Hyd.Kern.kr_onlyPap }

/-- **The numbers of all observations stay**, for every set `K`. -/
theorem keeps_kern (K : Keep) (ds : Ds) : Keeps ds (Hyd.Kern.kernW K ds) := by
  unfold Hyd.Kern.kernW
  split
  · rename_i h
    exact keeps_kernDs K (Bool.and_eq_true _ _ ▸ h).2
  · exact .refl ds

/-! ## The names in the code -/

theorem isK_of_ok {f : Name} (h : okKern f = true) : Hyd.Kern.isK f = false := by
  simp only [okKern, Bool.and_eq_true, Bool.not_eq_true'] at h
  show (isKern f || isKernW f) = false
  rw [h.1, h.2]
  rfl

theorem hasV_of_names {v : LetValue .impure} (h : namesV okKern v = true) : Hyd.Kern.hasV v = false := by
  cases v <;> first | rfl | exact isK_of_ok h

mutual
/-- Code with `okKern` names no kernel. -/
theorem hasK_of_names : ∀ c : Code .impure, namesC okKern c = true → Hyd.Kern.hasK c = false
  | .let d k, h => by
    simp only [namesC, Bool.and_eq_true] at h
    simp only [Hyd.Kern.hasK, hasV_of_names h.1, hasK_of_names k h.2, Bool.or_false]
  | .jp (.mk _ _ _ _ v) k, h => by
    simp only [namesC, Bool.and_eq_true] at h
    simp only [Hyd.Kern.hasK, hasK_of_names v h.1, hasK_of_names k h.2, Bool.or_false]
  | .cases (.mk _ _ _ ⟨l⟩), h => by
    simp only [namesC, namesAs] at h
    simp only [Hyd.Kern.hasK, Hyd.Kern.hasKAs, hasKAl_of_names l h]
  | .uset _ _ _ k _, h => by simp only [namesC] at h; simp only [Hyd.Kern.hasK, hasK_of_names k h]
  | .sset _ _ _ _ _ k _, h => by simp only [namesC] at h; simp only [Hyd.Kern.hasK, hasK_of_names k h]
  | .inc _ _ _ _ k _, h => by simp only [namesC] at h; simp only [Hyd.Kern.hasK, hasK_of_names k h]
  | .dec _ _ _ _ _ k _, h => by simp only [namesC] at h; simp only [Hyd.Kern.hasK, hasK_of_names k h]
  | .jmp .., _ => rfl
  | .return _, _ => rfl
  | .unreach _, _ => rfl
  | .oset .., _ => rfl
  | .setTag .., _ => rfl
  | .del .., _ => rfl

theorem hasKAl_of_names : ∀ l : List (Alt .impure), namesAl okKern l = true → Hyd.Kern.hasKAl l = false
  | [], _ => rfl
  | a :: l, h => by
    simp only [namesAl, Bool.and_eq_true] at h
    simp only [Hyd.Kern.hasKAl, hasKA_of_names a h.1, hasKAl_of_names l h.2, Bool.or_false]

theorem hasKA_of_names : ∀ a : Alt .impure, namesA okKern a = true → Hyd.Kern.hasKA a = false
  | .alt _ _ c _, h => by simp only [namesA] at h; simp only [Hyd.Kern.hasKA, hasK_of_names c h]
  | .ctorAlt _ c _, h => by simp only [namesA] at h; simp only [Hyd.Kern.hasKA, hasK_of_names c h]
  | .default c, h => by simp only [namesA] at h; simp only [Hyd.Kern.hasKA, hasK_of_names c h]
end

/-- **For a program that names no kernel the pass does nothing.** -/
theorem kernW_of_free (K : Keep) {ds : Ds} (h : freeDs ds = true) : Hyd.Kern.kernW K ds = ds := by
  have h0 : (ds.any fun d => Hyd.Kern.hasD d && !K.contains d.name) = false := by
    rw [← Bool.not_eq_true, Array.any_eq_true']
    rintro ⟨d, hd, h1⟩
    have h2 := freeDs_iff.1 h d hd
    unfold Hyd.Kern.hasD at h1
    unfold namesD at h2
    split at h1
    · rename_i b hb
      rw [hb] at h2
      rw [hasK_of_names b h2] at h1
      cases h1
    · cases h1
  unfold Hyd.Kern.kernW
  rw [h0]
  rfl

/-- **The pass `kernels`.** -/
def kernels : Pass where
  name := "kernels"
  doc := "A kernel on numbers for which the model has no function becomes a function of the program."
  run K s ds := (Hyd.Kern.kernW K ds, s)
  keeps K _ := keeps_kern K
  wcheck _ _ _ := Hyd.Kern.kernW_wcheck
  free K _ _ h := by rw [kernW_of_free K h]; exact h
  grow := { extra := 2 }
  size K _ ds := by simpa [Grow.at] using Hyd.Kern.kernW_size K ds

theorem runList_append (K : Keep) : ∀ (ps qs : List Pass) (s : Mem) (ds : Ds),
    runList K (ps ++ qs) s ds = runList K qs (runList K ps s ds).2 (runList K ps s ds).1
  | .nil, _, _, _ => rfl
  | .cons p ps, qs, s, ds => by
    rw [List.cons_append, runList_cons, runList_cons, runList_append K ps qs]

/-- A list with the pass at its end. -/
theorem runPasses_kern (K : Keep) (ps : List Pass) (ds : Ds) : runPasses K (ps ++ .cons kernels .nil) ds = Hyd.Kern.kernW K (runPasses K ps ds) := by
  unfold runPasses
  rw [runList_append]
  rfl

end Middle.Inline.Passes
