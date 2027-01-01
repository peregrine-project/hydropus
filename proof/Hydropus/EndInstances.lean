import Hydropus.EndTheorems

/-!
# The other theorems of the command are instances of the four end theorems

Each `example` has the statement of a theorem (`type_of%`) and a proof from `kernel_correct`, `compiler_correct`, `file_correct` or `class_correct` (`EndTheorems.lean`), and
from lemmas about their conclusions. So no statement got weaker with the four.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF Erasure EraseProof
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Middle.Inline.Hyd
open Hydropus.IO Hydropus.Entry
open NaturalModel.E4.Gen.Mach

namespace Hydropus.EndInstances

universe u

/-! ## `kernel_correct` -/

example : type_of% @compile_correct := by
  intro c fuel u ds o hcfg h hp ho
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) hcfg h hp ho
  exact ⟨p, p', H.programs.1, H.programs.2.1, H.programs.2.2.1, H.own, H.value⟩

example : type_of% @compile_correct_replaced := by
  intro c fuel u e₀ pf hr ds o hcfg h hp ho
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) hcfg h hp ho
  obtain ⟨t₀, ht, hR, hv⟩ := H.replaced e₀ pf hr
  exact ⟨p, p', H.programs.1, H.programs.2.1, H.programs.2.2.1, t₀, ht, hR, fun m hm => ⟨⟨(hv m hm).1, (hv m hm).2, (H.value m hm).1⟩, (H.value m hm).2⟩⟩

example : type_of% @compile_correct_words := by
  intro c fuel u s ops hu ds o hcfg hw h hp ho
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) (by rw [KernelSource.cfg, hu]; exact hcfg) h hp ho
  obtain ⟨hT, hN, -⟩ := H.names ops s hu hw
  exact ⟨p, p', _, hT, H.programs.1.2.2.2.2.2, H.programs.2.1, H.programs.2.2.1, fun n hn => (hN n).2 (H.own n hn),
    fun m hm => ⟨⟨(hN m).2 (H.value m hm).1.1, fun n hn => (H.value m hm).1.2 n ((hN n).1 hn)⟩, (H.value m hm).2⟩⟩

example : type_of% @compile_correct_words_replaced := by
  intro c fuel u s ops e₀ pf hu hr ds o hcfg hw h hp ho
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) (by rw [KernelSource.cfg, hu]; exact hcfg) h hp ho
  obtain ⟨hT, hN, hb⟩ := H.names ops s hu hw
  obtain ⟨t₀, ht, hR, hv⟩ := H.replaced _ pf hr
  exact ⟨p, p', _, hT, H.programs.1.2.2.2.2.2, H.programs.2.1, H.programs.2.2.1, t₀, hb _ _ ht, hR,
    fun m hm => ⟨⟨(hv m hm).1, (hv m hm).2, (hN m).2 (H.value m hm).1.1, fun n hn => (H.value m hm).1.2 n ((hN n).1 hn)⟩, (H.value m hm).2⟩⟩

example : type_of% @compile_correct_nested := by
  intro c fuel s t ds o hcfg h hp ho
  exact kernel_correct (k := .nested s t) hcfg h hp ho

example : type_of% @compile_correct_nested_run := by
  intro c fuel s t ds o hcfg h hp ho k n hn
  have hv := Middle.NestFront.takes_of_value hn
  obtain ⟨h1, h2, h3⟩ := kernel_correct (k := .nested s t) hcfg h hp ho
  exact ⟨h1, h2, hv, h3 n hv⟩

example : type_of% @Compiled.correct := by
  intro c p s hs hcfg h o ho
  have ho' := (p.linkedK s hs).symm.trans ho
  rcases hk : kernelPure c.route.box s.src with r | ds
  · rw [hk] at ho'
    cases ho'
  · rw [hk] at ho'
    obtain ⟨p, p', H⟩ := kernel_correct (k := .user s.toUserSource) hcfg h hk ho'
    exact ⟨p, p', H.programs.1, H.programs.2.1, H.programs.2.2.1, H.own, H.value⟩

example : type_of% @Compiled.correct_nested := by
  intro c p s hs t hcfg h o ho
  have ho' := (p.linkedN s hs).symm.trans ho
  rcases hk : nestedPure c.route.box s with r | ds
  · rw [hk] at ho'
    cases ho'
  · rw [hk] at ho'
    exact (kernel_correct (k := .nested s t) hcfg h hk ho').2.2

example : type_of% @obs_correct := by
  intro c fuel u ds o hcfg h hpl hp ho hb
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) hcfg h hp ho
  exact ⟨p, p', H.programs, H.uses hpl hb⟩

example : type_of% @input_correct := by
  intro c fuel u ds o hcfg _ h hpl hp ho hb
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) hcfg h hp ho
  exact ⟨p, p', H.programs, fun m hm n hn => H.uses hpl hb (.app .main (.num m)) ⟨trivial, hm⟩ n hn⟩

example : type_of% @closed_correct := by
  intro c fuel u ds o hcfg h hpl hp ho hb
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) hcfg h hp ho
  exact ⟨p, p', H.programs, fun n hn => H.uses hpl hb .main trivial n hn⟩

example : type_of% @tree_correct := by
  intro c fuel u ds o t hcfg _ h hpl hp ho hb
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) hcfg h hp ho
  exact ⟨p, p', H.programs, fun rs ops res hT hs => ⟨(H.driver hpl hb rs ops res hT hs).1, (H.driver hpl hb rs ops res hT hs).2.1⟩⟩

example : type_of% @tree_log := by
  intro c fuel u ds o t hcfg _ h hpl hp ho hb
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) hcfg h hp ho
  exact ⟨p, p', H.programs, fun rs ops res hT hs => (H.driver hpl hb rs ops res hT hs).2.2⟩

example : type_of% @tree_correct_env := by
  intro c fuel u ds o t hcfg _ h hpl hp ho hb
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) hcfg h hp ho
  refine ⟨p, p', H.programs, fun T hT σ e s hs => ?_⟩
  have := H.driver hpl hb _ _ _ (T.forall_env (fun rs out => Trace (SrcNum p') .start rs out.1 out.2) hT e s) hs
  exact ⟨this.1, this.2.1⟩

example : type_of% @entry_correct := by
  intro c fuel u ds o t hcfg _ h hpl hp ho hb
  obtain ⟨p, p', H⟩ := kernel_correct (k := .user u) hcfg h hp ho
  exact ⟨p, p', H.programs, fun a r hs hr => ⟨(H.driver hpl hb _ _ _ hr (small_trace hs)).1, (H.driver hpl hb _ _ _ hr (small_trace hs)).2.1⟩⟩

/-! ## `compiler_correct` -/

example : type_of% @compile_correct_compiler := by
  intro c p P hP r o ho
  exact (compiler_correct hP (.term P.x.s r) ho).1

example : type_of% @compile_correct_compiler_assumed := by
  intro c p P hP l plain r o ho
  exact (compiler_correct hP (.term (withoutProofs P.x.s l plain) r) ho).1

example : type_of% @compile_correct_compiler_nested := by
  intro c p P hP r o ho
  exact compiler_correct hP (.nested r) ho

example : type_of% @compile_correct_compiler_nested_run := by
  intro c p P hP r o ho k n hn
  obtain ⟨v, hev, hv⟩ := Middle.NestFront.takes_of_unary hn
  obtain ⟨h1, h2, h3⟩ := compiler_correct hP (.nested r) ho
  exact ⟨h1, h2, ⟨v, hev, hv⟩, h3 v n hev hv⟩

example : type_of% @compile_correct_compiler_replaced := by
  intro c p P hP fuel u e₀ pf r hr hcfg h o ho
  have H := compiler_correct hP (.term (replacedSource u) r) ho
  exact ⟨H.2 fuel u e₀ pf rfl hr hcfg h, H.1⟩

/-! ## `file_correct` -/

example : type_of% @pure_file_correct := by
  intro c text ds o hp ho
  obtain ⟨⟨p, h⟩, H⟩ := file_correct (f := .lpure text) hp ho
  exact ⟨p, h, fun n hn => H n ⟨p, h, hn⟩⟩

example : type_of% @lbox_file_correct := by
  intro c r text p ds b o hp ho
  obtain ⟨⟨p', h, h'⟩, H⟩ := file_correct (r := r) (f := .lbox text b) (by rw [ProgFile.compile, hp]; rfl) ho
  cases hp.symm.trans h
  exact ⟨h', fun n hn => H n ⟨p, h', hn⟩⟩

/-! ## `class_correct`, for a number -/

example : type_of% @compile_correct_total.{u} := by
  intro κ hm hi c fuel u ds o hcfg h k ns v hcl hp ho
  obtain ⟨n, h1, h2⟩ := (class_correct hm hi ho).1 (inValue_of_inClass hcl) (.checked fuel u rfl hcfg h hp)
  exact ⟨n, h1, h2.toKernelNat⟩

example : type_of% @compile_correct_total_box.{u} := by
  intro κ hm hi c s ds o hbox k ns v hcl hp ho
  obtain ⟨n, h1, h2⟩ := (class_correct hm hi ho).1 (inValue_of_inClass hcl) (.box hbox hp)
  exact ⟨n, h1, h2.toKernelNat⟩

example : type_of% @compile_correct_total_rn.{u} := by
  intro κ hm hi c s ds o hbox k ns v hcl hp ho
  exact (class_correct hm hi ho).1 (inValue_of_inClass hcl) (.renamed hbox hp)

example : type_of% @compile_correct_num.{u} := by
  intro κ hm hi c s ds o k d ns v hbox hcl hnum hp ho
  obtain ⟨n, h1, h2⟩ := (class_correct hm hi ho).1 (inValue_of_inClass hcl) (.box hbox hp)
  exact ⟨n, h1, kernelNum_of_B hnum h2⟩

example : type_of% @compile_correct_num_rn.{u} := by
  intro κ hm hi c s ds o k d ns v hbox hcl hnum hp ho
  obtain ⟨n, h1, h2⟩ := (class_correct hm hi ho).1 (inValue_of_inClass hcl) (.renamed hbox hp)
  exact ⟨n, h1, kernelNum_of_B hnum h2⟩

example : type_of% @compile_correct_num_prf.{u} := by
  intro κ hm hi c s ds o k k' n prf ns v hbox hcl hnum hp ho
  obtain ⟨m, h1, h2⟩ := (class_correct hm hi ho).1 (inValue_of_inClass hcl) (.box hbox hp)
  have h3 := hasNum_of_prfB hnum
  obtain rfl := h2.eq_of_hasNum h3
  exact ⟨h1, h3, h2⟩

theorem guaranteed_correct : type_of% @Guaranteed.correct.{u} := by
  intro c p
  obtain ⟨κ, hm, hi⟩ := Cardinal.exists_inaccessibles.{u}
  exact (class_correct hm hi p.emits).1 (.inl ⟨p.g, p.m, p.k, p.q, p.cls⟩) (.renamed p.box p.lpure)

theorem compileChecked_correct : type_of% @Hydropus.compileChecked_correct.{u} := by
  intro c a s o h
  obtain ⟨p, h1, rfl, rfl⟩ := Guaranteed.of_checked h
  exact h1 ▸ guaranteed_correct p

example : type_of% @compileLean_correct.{u} := by
  intro base c s o h
  exact compileChecked_correct h

example : type_of% @compileOwn_correct.{u} := by
  intro base c x s o h
  unfold compileOwn at h
  split at h
  · rename_i hx
    have := compileChecked_correct.{u} h
    rwa [isConst0_eq hx] at this
  · cases h

/-! ## `class_correct`, for input and output -/

/-- The second part has the statement of `kit_total`. The theorems `entry_correct_total`, `entry_result_unique`, `tree_correct_env_total`, `entry_correct_one`,
`tree_correct_env_one`, `entry_correct_checked`, `tree_correct_env_checked` and those of `Proved` use only `kit_total`. -/
theorem kit_total : type_of% @Hydropus.IO.kit_total.{u} := by
  intro κ hm hi c s ds o hbox P hcl hp ho hb
  exact (class_correct hm hi ho).2 hcl hbox hp hb

example : type_of% @entry_total.{u} := by
  intro κ hm hi c s ds o hbox P hcl hp ho hb vs rs
  obtain ⟨ops, res, h, -, R⟩ := kit_total.{u} hm hi hbox hcl hp ho hb ((wordsOf vs).length :: wordsOf vs ++ rs)
  exact ⟨ops, res, h, R⟩

example : type_of% @tree_correct_env_one.{u} := by
  intro κ hm hi c src ds o hbox P hcl hP hp ho hb ζ E B ηN S T e₀ σ e st hT hs
  have shape := shape_tree (T.play e st).responses T .start
  rw [T.trace_play e st] at shape
  obtain ⟨ops, res, -, H, R⟩ := kit_total.{u} hm hi hbox hcl hp ho hb (T.play e st).responses
  obtain ⟨rfl, rfl⟩ := H S e₀ _ _ (hT.trace S hP shape)
  exact R hs

end Hydropus.EndInstances
