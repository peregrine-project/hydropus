import EraseProof.Source.ProofSound
import EraseProof.Bridge.LargeElim
import EraseProof.Machine.DepClosedA
import EraseProof.Simulation.Ind
import EraseProof.Oracle.Sound

/-!
# The fragment's sort condition and the fields of a large-eliminating block

Under the renovated Lean kernel (lean4#14977, lean4#13851) a large-eliminating block may be a
subsingleton whose ordinary fields live at the block's level, as in `Box (α : Sort u) : Sort u`;
its fields are proofs at `u := 0` and not at `u := 1`. The fragment test admits an eliminated inductive only if its
Lean sort is `Prop` or never `Prop` (`PhaseIDecl`, `Eliminated`): `SortZeroOrPos`. Under that
condition a large-eliminating block whose level is zero at some instance is in `Prop` at every
instance, and its constructors satisfy the field condition `Ctor.Eligible`
(`eligible_of_sortZeroOrPos`).
-/

namespace EraseProof

open Lean Erasure

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- The fragment test's condition on an eliminated inductive (`PhaseIDecl`): its Lean sort
(`arityShape`) is `Prop` or never `Prop`. -/
theorem sortZeroOrPos_of_phase {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {iv : InductiveVal} (hph : PhaseIDecl view cfg decls (.inductInfo iv))
    (hel : Eliminated decls iv) : SortZeroOrPos iv := by
  obtain ⟨-, -, ⟨k, u, har, hu⟩, -⟩ := hph
  rcases hu with hu | hu | ⟨-, hne⟩
  · exact ⟨k, u, har, .inl hu⟩
  · exact ⟨k, u, har, .inr hu⟩
  · exact absurd hel hne

/-- **The constructors of a large-eliminating block of the program are eligible**, when its Lean
sort is `Prop` or never `Prop` (`SortZeroOrPos`) and its level is zero at some instance: the sort is
then `Prop` (`SrcProof.ind_level`), the block is a subsingleton (`LeanLargeElim`), and an ordinary
field's level is bounded by the block's level `0` (`Inductive.Subsingleton.ordinary`).
Counterpart: the renovated Lean kernel's large elimination rule (lean4#14977, lean4#13851); the
v4.36 kernel's C++ function `elim_only_at_universe_zero` (`src/kernel/inductive.cpp`). -/
theorem eligible_of_sortZeroOrPos (henv : ProgEnv P ζ E B) (hE : Metalean.EnvWF E)
    {iv : InductiveVal} (hiv : findDecl P iv.name = some (.inductInfo iv)) {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} (hB : B iv.name = some (.ind η s))
    (hsp : SortZeroOrPos iv) (hLE : LeanLargeElim (E.get η).block) {ℓ : Nat}
    (L : Fin ι.nlevels → Metalean.Level ℓ) {ν : Metalean.Param ℓ → Nat}
    (hν : ((E.get η).block.level{L}).eval ν = 0) (c : Fin (ι.nctors s)) :
    ((E.get η).block.ctors s c).Eligible (E.get η).block.level := by
  obtain ⟨k, u, har, hu⟩ := hsp
  obtain ⟨a, hk, ha, -, hlv⟩ := SrcProof.ind_level henv hE hiv hB har
  have hsub := hLE.toLargeElim.subsingleton (ls := L) hν
  rcases hu with rfl | hnz
  · have ha0 : a = .zero := by
      simp only [TrLevel, Option.some.injEq] at ha
      exact ha.symm
    have hlev0 : (E.get η).block.level = .zero := by
      have h := hlv (Metalean.Level.param : Metalean.Param ι.nlevels → Metalean.Level ι.nlevels)
      rw [Metalean.Level.inst_id, ha0] at h
      rw [h]
      rfl
    refine ⟨fun f => .inl ?_, fun f => (Fin.cast (hsub.no_recursive s c) f).elim0⟩
    exact Metalean.Level.ext fun ν' => Nat.eq_zero_of_le_zero (by
      have h := hsub.ordinary s c f ν'
      rw [hlev0] at h
      simpa using h)
  · exfalso
    rw [hlv L, Metalean.Level.eval_inst] at hν
    exact (TrLevel.isNeverZero_iff ha).1 hnz _ hν

/-- If the level of a block is zero at some instance, the eraser's test does not say that the sort of its
inductive types is never zero. -/
theorem sortNeverZero_of_eval (henv : ProgEnv P ζ E B) (hE : Metalean.EnvWF E)
    {iv : InductiveVal} (hiv : findDecl P iv.name = some (.inductInfo iv)) {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} (hB : B iv.name = some (.ind η s)) {ℓ : Nat}
    (L : Fin ι.nlevels → Metalean.Level ℓ) {ν : Metalean.Param ℓ → Nat}
    (hν : ((E.get η).block.level{L}).eval ν = 0) : sortNeverZero iv.type = false := by
  unfold sortNeverZero
  split
  · rename_i k u har
    obtain ⟨a, hk, ha, -, hlv⟩ := SrcProof.ind_level henv hE hiv hB har
    rw [hlv L, Metalean.Level.eval_inst] at hν
    exact Bool.eq_false_iff.2 fun h => (TrLevel.isNeverZero_iff ha).1 h _ hν
  · rfl

/-- If the sort may be zero, the substituted fields are the index fields. -/
theorem substFields_eq {T : Expr} (h : sortNeverZero T = false) (n : Nat) (C : Expr) :
    substFields T n C = indexFields n C := by
  simp [substFields, h]

/-- **The fields of an inductive of the fragment with one constructor are erasable** when they are
erasable for a sort that is `Prop` or never `Prop` (`hFE`): an eliminated inductive has such a sort
(`PhaseIDecl`); one that is not eliminated has a single constructor without fields
(`Eliminated`), so there is nothing to erase. The constructor is declared in the closure (`hdc`). -/
theorem fieldsErasable_of_ctors {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (henv : ProgEnv P ζ E B) (hsub : SubEnv decls P) {iv : InductiveVal}
    (hivd : .inductInfo iv ∈ decls) (hdc : ∀ cn ∈ iv.ctors, (findDecl decls cn).isSome)
    (hph : PhaseIDecl view cfg decls (.inductInfo iv)) (h1 : iv.ctors.length = 1)
    (hFE : SortZeroOrPos iv → FieldsErasable E B iv.name) : FieldsErasable E B iv.name := by
  by_cases hel : Eliminated decls iv
  · exact hFE (sortZeroOrPos_of_phase hph hel)
  obtain ⟨cn, hcs⟩ : ∃ cn, iv.ctors = [cn] := by
    match h : iv.ctors, h1 with
    | [cn], _ => exact ⟨cn, rfl⟩
  have hivP : findDecl P iv.name = some (.inductInfo iv) := hsub _ hivd
  intro ι η s hB ℓ n Γ c ls ps fds recFds _ _ _
  obtain ⟨cv, hcn, hcv, hnf, -⟩ := SimInd.ind_ctor henv hB hivP c
  rw [hcs] at hcn
  have hc0 : c.val = 0 := by
    rcases hk : c.val with _ | k
    · rfl
    · rw [hk] at hcn; simp at hcn
  rw [hc0] at hcn
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hcn
  subst hcn
  obtain ⟨ci₀, hci₀⟩ := Option.isSome_iff_exists.1
    (hdc _ (by rw [hcs]; exact List.mem_singleton_self _))
  have hcP := hsub _ (findDecl_eq_some hci₀).1
  rw [(findDecl_eq_some hci₀).2, hcv] at hcP
  cases hcP
  have hz : cv.numFields = 0 := by
    by_contra hpos
    exact hel ⟨.inr ⟨cv.name, hcs⟩, cv.name, by rw [hcs]; exact List.mem_singleton_self _, cv, hci₀,
      Nat.pos_of_ne_zero hpos⟩
  rw [hz] at hnf
  exact ⟨fun f => (Fin.cast (by omega) f).elim0, fun f => (Fin.cast (by omega) f).elim0⟩

/-- `fieldsErasable_of_ctors` in a closure that satisfies `Machine.DepClosedA`. -/
theorem fieldsErasable_of_phase {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {ax : ConstantInfo → Bool}
    (henv : ProgEnv P ζ E B) (hsub : SubEnv decls P) (hdc : Machine.DepClosedA decls ax) {iv : InductiveVal}
    (hivd : findDecl decls iv.name = some (.inductInfo iv))
    (hph : PhaseIDecl view cfg decls (.inductInfo iv)) (h1 : iv.ctors.length = 1)
    (hFE : SortZeroOrPos iv → FieldsErasable E B iv.name) : FieldsErasable E B iv.name :=
  fieldsErasable_of_ctors henv hsub (findDecl_eq_some hivd).1
    (fun cn hcn => (hdc _ (findDecl_eq_some hivd).1).2.2.1 _ rfl cn hcn) hph h1 hFE

/-- The inductives of a recursor's block are declarations of the environment. -/
theorem recBlock?_found {σ : EvalEnv} {rv : RecursorVal} {ivs : List InductiveVal}
    {cvs : List ConstructorVal} (h : σ.recBlock? rv = some (ivs, cvs)) :
    ∀ iv ∈ ivs, findDecl σ.decls iv.name = some (.inductInfo iv) := by
  intro iv hiv
  unfold EvalEnv.recBlock? at h
  cases hm : rv.all.mapM σ.indOf? with
  | none => simp [hm] at h
  | some ivs' =>
    cases hc : (ivs'.flatMap (·.ctors)).mapM σ.ctorOf? with
    | none => simp [hm, hc] at h
    | some cvs' =>
      simp only [hm, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨hlen, hget⟩ := RecWhred.mapM_get hm
      obtain ⟨i, hi, hiv'⟩ := List.getElem_of_mem hiv
      obtain ⟨t, ht⟩ : ∃ t, rv.all[i]? = some t :=
        ⟨rv.all[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y, hy, hfy⟩ := hget i t ht
      rw [List.getElem?_eq_getElem hi, hiv', Option.some.injEq] at hy
      subst hy
      unfold EvalEnv.indOf? at hfy
      split at hfy
      · next iv₀ hfd =>
        cases hfy
        rw [(findDecl_eq_some hfd).2.symm] at hfd
        exact hfd
      · cases hfy

end EraseProof
