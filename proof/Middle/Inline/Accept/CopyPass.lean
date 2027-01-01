import Middle.Inline.Arr.Copy
import Middle.Inline.Pass.Basic

/-!
# The pass `copyprop`

The last pass of the front writes `let x := c` for a use of a shared constant `c`, and the emitter has no code for a copy. `copyprop` reads the variable instead. It is `cpDs`
with the three theorems of a pass: the numbers of all observations stay (`keeps_cp`), `wcheck` stays (`cpDs_wcheck`), and the number of declarations stays (`cpDs_size`).

It is the first pass of every route, also without the optimiser: `class_of_front` (`Main.lean`) is about `cpDs ds`. This file imports nothing of the route, since
`Hyd/Route.lean` imports it.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open E2E.NatW
open Middle.M4 (natPrimsB_num PB progP)
open Middle.Inline.Arr.Copy
open Middle.Inline.Passes (Ds Keeps SimBy Grow.at runPasses)

namespace Middle.Inline.Accept

/-! ## The check on calls -/

theorem letOK_cp (σ : Su) (v : LetValue .impure) : letOK (cpLV σ v) = letOK v := by cases v <;> rfl

mutual
theorem codeOK_cp : ∀ (c : Code .impure) (σ : Su), codeOK c = true → codeOK (cpC σ c) = true
  | .let d k, σ, h => by
    rw [codeOK, Bool.and_eq_true] at h
    rw [cpC]
    cases isCopy d.value with
    | some y => exact codeOK_cp k _ h.2
    | none =>
      show codeOK (.let { d with value := cpLV σ d.value } (cpC (del d.fvarId σ) k)) = true
      rw [codeOK, Bool.and_eq_true]
      exact ⟨by rw [letOK_cp]; exact h.1, codeOK_cp k _ h.2⟩
  | .jp (.mk j b ps t v) k, σ, h => by
    rw [codeOK, Bool.and_eq_true] at h
    rw [cpC, codeOK, Bool.and_eq_true]
    exact ⟨codeOK_cp v _ h.1, codeOK_cp k _ h.2⟩
  | .cases (.mk tn t x ⟨l⟩), σ, h => by
    rw [codeOK, altsOK] at h
    rw [cpC, cpAs, codeOK, altsOK]
    exact altlOK_cp l σ h
  | .uset _ _ _ k _, σ, h => by
    rw [codeOK] at h
    rw [cpC, codeOK]; exact codeOK_cp k _ h
  | .sset _ _ _ _ _ k _, σ, h => by
    rw [codeOK] at h
    rw [cpC, codeOK]; exact codeOK_cp k _ h
  | .inc _ _ _ _ _ _, _, h => by simp [cpC, codeOK]
  | .dec _ _ _ _ _ _ _, _, h => by simp [cpC, codeOK]
  | .jmp _ _, _, _ => by simp [cpC, codeOK]
  | .return _, _, _ => by simp [cpC, codeOK]
  | .unreach _, _, _ => by simp [cpC, codeOK]
  | .fun _ _ h, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _ => by simp [cpC, codeOK]
  | .setTag _ _ _ _, _, _ => by simp [cpC, codeOK]
  | .del _ _ _, _, _ => by simp [cpC, codeOK]

theorem altlOK_cp : ∀ (l : List (Alt .impure)) (σ : Su), altlOK l = true → altlOK (cpAl σ l) = true
  | .nil, _, _ => by rw [cpAl, altlOK]
  | .cons a l, σ, h => by
    rw [altlOK, Bool.and_eq_true] at h
    rw [cpAl, altlOK, Bool.and_eq_true]
    exact ⟨altOK_cp a σ h.1, altlOK_cp l σ h.2⟩

theorem altOK_cp : ∀ (a : Alt .impure) (σ : Su), altOK a = true → altOK (cpA σ a) = true
  | .ctorAlt _ c _, σ, h => codeOK_cp c σ h
  | .default c, σ, h => codeOK_cp c σ h
  | .alt _ _ _ h, _, _ => nomatch h
end

theorem cpDs_wcheck {ds : Array (Decl .impure)} (h : wcheck ds = true) : wcheck (cpDs ds) = true := by
  unfold cpDs
  split
  · unfold wcheck at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨List.all_eq_true.2 fun d' hd' => ?_, List.all_eq_true.2 fun d' hd' => ?_⟩ <;> rw [Array.toList_map] at hd' <;>
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    · have h1 := List.all_eq_true.1 h.1 d hd
      unfold cpDecl
      cases hv : d.value with
      | code b => rw [hv] at h1; exact codeOK_cp b _ h1
      | extern e => rfl
    · exact List.all_eq_true.1 h.2 d hd
  · exact h

/-! ## The names in the code -/

open Middle.Inline.Passes (namesV namesC namesAs namesAl namesA namesD freeDs freeDs_map)

theorem namesV_cp (p : Name → Bool) (σ : Su) (v : LetValue .impure) : namesV p (cpLV σ v) = namesV p v := by cases v <;> rfl

mutual
theorem namesC_cp (p : Name → Bool) : ∀ (c : Code .impure) (σ : Su), namesC p c = true → namesC p (cpC σ c) = true
  | .let d k, σ, h => by
    rw [namesC, Bool.and_eq_true] at h
    rw [cpC]
    cases isCopy d.value with
    | some y => exact namesC_cp p k _ h.2
    | none =>
      show namesC p (.let { d with value := cpLV σ d.value } (cpC (del d.fvarId σ) k)) = true
      rw [namesC, Bool.and_eq_true]
      exact ⟨by rw [namesV_cp]; exact h.1, namesC_cp p k _ h.2⟩
  | .jp (.mk j b ps t v) k, σ, h => by
    rw [namesC, Bool.and_eq_true] at h
    rw [cpC, namesC, Bool.and_eq_true]
    exact ⟨namesC_cp p v _ h.1, namesC_cp p k _ h.2⟩
  | .cases (.mk tn t x ⟨l⟩), σ, h => by
    rw [namesC, namesAs] at h
    rw [cpC, cpAs, namesC, namesAs]
    exact namesAl_cp p l σ h
  | .uset _ _ _ k _, σ, h => by rw [namesC] at h; rw [cpC, namesC]; exact namesC_cp p k _ h
  | .sset _ _ _ _ _ k _, σ, h => by rw [namesC] at h; rw [cpC, namesC]; exact namesC_cp p k _ h
  | .inc _ _ _ _ _ _, _, h => by simpa only [cpC] using h
  | .dec _ _ _ _ _ _ _, _, h => by simpa only [cpC] using h
  | .jmp _ _, _, _ => by simp only [cpC, namesC]
  | .return _, _, _ => by simp only [cpC, namesC]
  | .unreach _, _, _ => by simp only [cpC, namesC]
  | .fun _ _ h, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _ => by simp only [cpC, namesC]
  | .setTag _ _ _ _, _, _ => by simp only [cpC, namesC]
  | .del _ _ _, _, _ => by simp only [cpC, namesC]

theorem namesAl_cp (p : Name → Bool) : ∀ (l : List (Alt .impure)) (σ : Su), namesAl p l = true → namesAl p (cpAl σ l) = true
  | .nil, _, _ => by rw [cpAl, namesAl]
  | .cons a l, σ, h => by
    rw [namesAl, Bool.and_eq_true] at h
    rw [cpAl, namesAl, Bool.and_eq_true]
    exact ⟨namesA_cp p a σ h.1, namesAl_cp p l σ h.2⟩

theorem namesA_cp (p : Name → Bool) : ∀ (a : Alt .impure) (σ : Su), namesA p a = true → namesA p (cpA σ a) = true
  | .ctorAlt _ c _, σ, h => namesC_cp p c σ h
  | .default c, σ, h => namesC_cp p c σ h
  | .alt _ _ _ h, _, _ => nomatch h
end

theorem cpDs_names {p : Name → Bool} {ds : Array (Decl .impure)} (h : ds.all (namesD p) = true) : (cpDs ds).all (namesD p) = true := by
  unfold cpDs
  split
  · rw [Array.all_eq_true_iff_forall_mem] at h ⊢
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Array.mem_map.1 hd'
    have h1 := h d hd
    cases hv : d.value with
    | code b => simp only [namesD, hv] at h1; simp only [namesD, cpDecl, hv, namesC_cp p b _ h1]
    | extern _ => simp only [namesD, cpDecl, hv]
  · exact h

/-! ## The numbers of observations -/

/-- The value of a global after the pass. -/
theorem cp_entry {ds : Array (Decl .impure)} (hok : ds.all okDecl = true) {k : Nat} {f : Name} {v : IVal} (h : evalDecl (progP PB ds) k f = .ok v) :
    ∃ m v', evalDecl (progP PB (ds.map cpDecl)) m f = .ok v' ∧ W v v' := by
  unfold evalDecl at h
  split at h
  · rename_i d hd
    have hd' : (progP PB (ds.map cpDecl)).decl? f = some (cpDecl d) := by rw [decl?_cp, hd]; rfl
    split at h
    · rename_i b hb
      have hb' : (cpDecl d).value = .code (cpC List.nil b) := by simp [cpDecl, hb]
      split at h
      · rename_i hp
        have hb1 : okC List.nil b = true := by simpa only [okDecl, hb] using ok_decl hok hd
        obtain ⟨v', ⟨m, h1⟩, h2⟩ := (cp_all natPrimsB_num hok k).1 List.nil b _ _ _ h WE.nil hb1
        have hp' : (cpDecl d).params.isEmpty = true := hp
        exact ⟨m, v', by simp only [evalDecl, hd', hb', hp', ite_true]; exact h1, h2⟩
      · rename_i hp
        cases h
        have hp' : ¬ (cpDecl d).params.isEmpty = true := hp
        exact ⟨0, .pap f List.nil, by simp only [evalDecl, hd', hb']; rw [ite_eq_right hp'], .pap .nil⟩
    · cases h
  · cases h

/-- **The numbers of all observations stay.** -/
theorem keeps_cp (ds : Ds) : Keeps ds (cpDs ds) := by
  unfold cpDs
  split
  · rename_i hok
    exact SimBy.keeps (R := W) {
      main := fun k v h => cp_entry hok h
      app := fun k f f' x x' v hf hx h => by
        obtain ⟨v', ⟨m, h1⟩, h2⟩ := (cp_all natPrimsB_num hok k).2.2.2 _ _ _ _ _ h hf (.cons hx .nil)
        exact ⟨m, v', h1, h2⟩
      num := fun n => .num n
      only := fun _ _ h => by cases h; rfl }
  · exact .refl ds

theorem cpDs_size (ds : Ds) : (cpDs ds).size = ds.size := by unfold cpDs; split <;> simp

/-- The program without copies. With a set `K` of functions that stay nothing changes: a program with built-in data comes here without copies already (`Arr/Front.lean`). -/
def cpK (K : Passes.Keep) (ds : Ds) : Ds := if K.isEmpty then cpDs ds else ds

theorem cpK_empty (ds : Ds) : cpK {} ds = cpDs ds := by unfold cpK; exact ite_eq_left (by simp)

/-- `cpK` has what `cpDs` has. -/
theorem cpK_ind {K : Passes.Keep} {ds : Ds} {M : Ds → Prop} (h : M ds) (h' : M (cpDs ds)) : M (cpK K ds) := by
  unfold cpK; split
  · exact h'
  · exact h

/-- **The pass `copyprop`**, the first of every route (`Hyd.Route.allItems`). -/
def copyprop : Passes.Pass where
  name := "copyprop"
  doc := "A copy of a variable goes, and the variable is read instead."
  run K s ds := (cpK K ds, s)
  keeps _ _ ds := cpK_ind (.refl ds) (keeps_cp ds)
  wcheck _ _ _ h := cpK_ind (M := fun d => wcheck d = true) h (cpDs_wcheck h)
  free _ _ _ h := cpK_ind (M := fun d => freeDs d = true) h (cpDs_names h)
  size _ _ ds := cpK_ind (M := fun d => d.size ≤ _) (Passes.Grow.le_at _ _) (Nat.le_trans (Nat.le_of_eq (cpDs_size ds)) (Passes.Grow.le_at _ _))

/-- As the first pass it is `cpDs` before the others. -/
theorem runPasses_copyprop (ps : List Passes.Pass) (ds : Ds) : runPasses {} (.cons copyprop ps) ds = runPasses {} ps (cpDs ds) := by
  show runPasses {} ps (cpK {} ds) = _
  rw [cpK_empty]

end Middle.Inline.Accept
