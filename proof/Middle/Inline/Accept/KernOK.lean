import Middle.Inline.Accept.AnswerOK
import Middle.Inline.Accept.Calls
import Middle.Inline.Accept.Names
import Middle.Inline.Hyd.Route
import Middle.Inline.Pass.Kern

/-!
# After the pass `kernels` the program reaches no kernel

* **`noKernels_of_free`**: a program whose code names no kernel and no wrapper of one (`Passes.freeDs`) reaches no kernel (`noKernels`).
* **`kernW_free`**: the pass gives such a program, if the names that it needs are free (`fresh`) or it has nothing to do: `ready`, a check of the program before it. For a program
  with the names of the front and with `wcheck` it holds (`ready_of_root`), so **`noKernels_front`** (`BigFront.lean`) has no such premise.
* **`noKernels_route`**: every pass keeps `freeDs`, so **the program after the passes of a route with `kernels` in its list reaches no kernel**.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler hiding fresh
open PureVeir.Proof.RcMain hiding namesC
open PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcLink PureVeir.Proof.RcMain.Gate
open E2E.NatW
open LcnfProof.PassB (mainName)
open Middle.Inline.Hyd Middle.Inline.Hyd.Kern Middle.Inline.Big
open Middle.Inline.Passes (Ds Item Pass namesV namesC namesAs namesAl namesA namesD okKern isKern isKernW freeDs freeDs_iff itemsPasses runPasses runList)

namespace Middle.Inline.Accept

/-- **What the pass needs of the program**: the program names no kernel, so that there is nothing to do, or the names that the pass needs are free. For a program of the front this is
a theorem (`ready_of_root`). -/
def ready (ds : Array (Decl .impure)) : Bool := freeDs ds || fresh ds

/-- The removal of copies changes no name. -/
theorem ready_cp {ds : Array (Decl .impure)} (h : ready ds = true) : ready (Arr.Copy.cpDs ds) = true := by
  have hf : fresh (Arr.Copy.cpDs ds) = fresh ds := by
    unfold Arr.Copy.cpDs
    split
    · unfold fresh
      refine congrArg (fun p => names.all p) (funext fun f => ?_)
      rw [Array.find?_map, Option.isNone_map]
      rfl
    · rfl
  unfold ready at h ⊢
  rw [hf]
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [show freeDs (Arr.Copy.cpDs ds) = true from cpDs_names h, Bool.true_or]
  · rw [h, Bool.or_true]

/-! ## The pass gives a program that names no kernel -/

theorem okKern_of {f : Name} (h : isK f = false) : okKern f = true := by
  have h1 : (isKern f || isKernW f) = false := h
  unfold okKern
  rw [Bool.or_eq_false_iff] at h1
  rw [h1.1, h1.2]
  rfl

theorem okKern_rk (f : Name) : okKern (rk f) = true := okKern_of (isK_rk f)

theorem namesV_knV (v : LetValue .impure) : namesV okKern (knV true v) = true := by
  cases v <;> first | rfl | exact okKern_rk _

mutual
/-- The new code names neither a kernel nor the wrapper of one. -/
theorem namesC_knC : ∀ c : Code .impure, namesC okKern (knC true c) = true
  | .let d k => by simp only [knC, namesC, namesV_knV, namesC_knC k, Bool.and_true]
  | .jp (.mk _ _ _ _ v) k => by simp only [knC, namesC, namesC_knC v, namesC_knC k, Bool.and_true]
  | .cases (.mk _ _ _ ⟨l⟩) => by simp only [knC, knAs, namesC, namesAs, namesAl_knAl l]
  | .uset _ _ _ k _ => by simp only [knC, namesC, namesC_knC k]
  | .sset _ _ _ _ _ k _ => by simp only [knC, namesC, namesC_knC k]
  | .inc _ _ _ _ k _ => by simp only [knC, namesC, namesC_knC k]
  | .dec _ _ _ _ _ k _ => by simp only [knC, namesC, namesC_knC k]
  | .jmp .. => rfl
  | .return _ => rfl
  | .unreach _ => rfl
  | .oset .. => rfl
  | .setTag .. => rfl
  | .del .. => rfl

theorem namesAl_knAl : ∀ l : List (Alt .impure), namesAl okKern (knAl true l) = true
  | [] => rfl
  | a :: l => by simp only [knAl, namesAl, namesA_knA a, namesAl_knAl l, Bool.and_true]

theorem namesA_knA : ∀ a : Alt .impure, namesA okKern (knA true a) = true
  | .alt _ _ c _ => by simp only [knA, namesA, namesC_knC c]
  | .ctorAlt _ c _ => by simp only [knA, namesA, namesC_knC c]
  | .default c => by simp only [knA, namesA, namesC_knC c]
end

/-- **After the pass no code names a kernel**, or the wrapper of one. -/
theorem kernW_free {ds : Array (Decl .impure)} (hR : ready ds = true) : freeDs (kernW {} ds) = true := by
  rcases Bool.or_eq_true_iff.1 hR with hR | hR
  · rw [Passes.kernW_of_free {} hR]; exact hR
  rw [freeDs_iff]
  intro d hd
  unfold kernW at hd
  split at hd
  · simp only [kernDs, Array.mem_append, Array.mem_map] at hd
    rcases hd with ⟨d0, h0, rfl⟩ | hd
    · have hK : (({} : Std.HashSet Name).contains d0.name) = false := by simp
      cases hv : d0.value with
      | code b0 => simp only [namesD, knDecl, hv, hK, Bool.not_false, namesC_knC b0]
      | extern _ => simp only [namesD, knDecl, hv]
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide +kernel
  · rename_i hn
    have hk : hasD d = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      refine hn ?_
      rw [hR, Bool.and_true]
      refine Array.any_eq_true'.2 ⟨d, hd, ?_⟩
      simp [hc]
    cases hv : d.value with
    | code b =>
      simp only [hasD, hv] at hk
      have := namesC_knC b
      rw [knC_id true b hk] at this
      simpa only [namesD, hv] using this
    | extern _ => simp only [namesD, hv]

/-! ## A program that names no kernel reaches none -/

mutual
/-- `namesC` holds of every target. -/
theorem refs_of_names (p : Name → Bool) : ∀ c : Code .impure, namesC p c = true → ∀ f, MEff.ref f ∈ effC c → p f = true
  | .let d k, h, f, hf => by
    simp only [namesC, Bool.and_eq_true] at h
    rw [effC] at hf
    rcases List.mem_append.1 hf with hf | hf
    · have h1 := h.1
      cases hv : d.value with
      | fap g args hh =>
        rw [hv] at hf h1
        have e : f = g := by simpa [effL] using hf
        rw [e]; exact h1
      | pap g args hh =>
        rw [hv] at hf h1
        have e : f = g := by simpa [effL] using hf
        rw [e]; exact h1
      | _ => rw [hv] at hf; simp [effL] at hf
    · exact refs_of_names p k h.2 f hf
  | .jp (.mk x nm ps t v) k, h, f, hf => by
    simp only [namesC, Bool.and_eq_true] at h
    rw [effC] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact refs_of_names p k h.2 f hf
    · exact refs_of_names p v h.1 f hf
  | .cases (.mk tn rt d ⟨l⟩), h, f, hf => by
    simp only [namesC, namesAs] at h
    rw [effC_cases_eq] at hf
    exact refs_of_namesAl p l h f hf
  | .uset _ _ _ k _, h, f, hf => by
    simp only [namesC] at h; rw [effC] at hf
    exact refs_of_names p k h f hf
  | .sset _ _ _ _ _ k _, h, f, hf => by
    simp only [namesC] at h; rw [effC] at hf
    exact refs_of_names p k h f hf
  | .inc _ _ _ _ k _, h, f, hf => by
    simp only [namesC] at h; rw [effC] at hf
    exact refs_of_names p k h f hf
  | .dec _ _ _ _ _ k _, h, f, hf => by
    simp only [namesC] at h; rw [effC] at hf
    exact refs_of_names p k h f hf
  | .jmp _ _, _, f, hf => by rw [effC_jmp] at hf; cases hf
  | .return _, _, f, hf => by rw [effC_ret] at hf; cases hf
  | .unreach _, _, f, hf => by rw [effC_unr] at hf; cases hf
  | .oset _ _ _ _ _, _, f, hf => by rw [effC_oset] at hf; cases hf
  | .setTag _ _ _ _, _, f, hf => by rw [effC_setTag] at hf; cases hf
  | .del _ _ _, _, f, hf => by rw [effC_del] at hf; cases hf

theorem refs_of_namesAl (p : Name → Bool) : ∀ l : List (Alt .impure), namesAl p l = true → ∀ f, MEff.ref f ∈ l.flatMap (fun a => effC a.getCode) → p f = true
  | .nil, _, f, hf => by cases hf
  | .cons a l, h, f, hf => by
    simp only [namesAl, Bool.and_eq_true] at h
    rw [List.flatMap_cons] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact refs_of_namesA p a h.1 f hf
    · exact refs_of_namesAl p l h.2 f hf

theorem refs_of_namesA (p : Name → Bool) : ∀ a : Alt .impure, namesA p a = true → ∀ f, MEff.ref f ∈ effC a.getCode → p f = true
  | .ctorAlt _ c _, h, f, hf => refs_of_names p c h f hf
  | .default c, h, f, hf => refs_of_names p c h f hf
  | .alt _ _ _ h, _, _, _ => nomatch h
end

theorem okKern_wname : ∀ g ∈ goodW, okKern (wname g) = okKern g := by decide +kernel

theorem okKern_rn (f : Name) (h : okKern f = true) : okKern (rn f) = true := by
  unfold rn
  split
  · rename_i hg
    rw [okKern_wname f (List.contains_iff_mem.1 hg)]; exact h
  · exact h

mutual
/-- `wrapDs` renames the target of a partial application. -/
theorem namesC_wrapC {p : Name → Bool} (hp : ∀ f, p f = true → p (rn f) = true) : ∀ c : Code .impure, namesC p c = true → namesC p (wrapC c) = true
  | .let d k, h => by
    simp only [namesC, Bool.and_eq_true] at h
    have h1 : namesV p (wrapLV d.value) = true := by
      have h1 := h.1
      cases hv : d.value with
      | pap f as hh => rw [hv] at h1; exact hp f h1
      | fap f as hh => rw [hv] at h1; exact h1
      | _ => rfl
    simp only [wrapC, namesC, h1, namesC_wrapC hp k h.2, Bool.and_true]
  | .jp (.mk _ _ _ _ v) k, h => by
    simp only [namesC, Bool.and_eq_true] at h
    simp only [wrapC, namesC, namesC_wrapC hp v h.1, namesC_wrapC hp k h.2, Bool.and_true]
  | .cases (.mk _ _ _ ⟨l⟩), h => by
    simp only [namesC, namesAs] at h
    simp only [wrapC, wrapAs, namesC, namesAs, namesAl_wrapAl hp l h]
  | .uset _ _ _ k _, h => by simp only [namesC] at h; simp only [wrapC, namesC, namesC_wrapC hp k h]
  | .sset _ _ _ _ _ k _, h => by simp only [namesC] at h; simp only [wrapC, namesC, namesC_wrapC hp k h]
  | .inc .., h => h
  | .dec .., h => h
  | .jmp .., _ => rfl
  | .return _, _ => rfl
  | .unreach _, _ => rfl
  | .oset .., _ => rfl
  | .setTag .., _ => rfl
  | .del .., _ => rfl

theorem namesAl_wrapAl {p : Name → Bool} (hp : ∀ f, p f = true → p (rn f) = true) : ∀ l : List (Alt .impure), namesAl p l = true → namesAl p (wrapAl l) = true
  | [], _ => rfl
  | a :: l, h => by
    simp only [namesAl, Bool.and_eq_true] at h
    simp only [wrapAl, namesAl, namesA_wrapA hp a h.1, namesAl_wrapAl hp l h.2, Bool.and_true]

theorem namesA_wrapA {p : Name → Bool} (hp : ∀ f, p f = true → p (rn f) = true) : ∀ a : Alt .impure, namesA p a = true → namesA p (wrapA a) = true
  | .alt _ _ c _, h => by simp only [namesA] at h; simp only [wrapA, namesA, namesC_wrapC hp c h]
  | .ctorAlt _ c _, h => by simp only [namesA] at h; simp only [wrapA, namesA, namesC_wrapC hp c h]
  | .default c, h => by simp only [namesA] at h; simp only [wrapA, namesA, namesC_wrapC hp c h]
end

/-- The wrapper of `g` calls `g`. -/
theorem wrapper_calls {g : Name} {b : Code .impure} (hb : (wrapper g).value = .code b) : namesC (fun f => f == g) b = true := by
  simp only [wrapper, LcnfProof.PassB.mkDecl] at hb
  split at hb <;> (simp only [DeclValue.code.injEq] at hb; subst hb) <;>
    simp [wrapBody, wrapBodyB, boolAlt, namesC, namesAs, namesAl, namesA, namesV]

/-- **A program whose code names no kernel reaches none.** -/
theorem noKernels_of_free {ds : Array (Decl .impure)} (h : freeDs ds = true) : noKernels ds = true := by
  have hM : ∀ f ∈ reachD mainName (srcA ds), okKern f = true := by
    refine reachD_sound (M := fun f => okKern f = true) (by decide) fun f hf g hg => ?_
    have hg' : g ∈ (match (srcA ds).find? fun d => d.name == f with | some d => refsD d | none => List.nil) := hg
    split at hg'
    · rename_i d hd
      have hn : d.name = f := by simpa using List.find?_some hd
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hd)
      rw [apD_name] at hn
      cases hv : d'.value with
      | extern _ => simp [refsD, Uniq.apD, hv] at hg'
      | code b =>
        have hg2 := (mem_refsD (b := Uniq.apC b) (by unfold Uniq.apD; rw [hv])).1 hg'
        rw [effC_apC] at hg2
        simp only [wrapDs, List.mem_append, List.mem_map] at hd'
        rcases hd' with ⟨d0, h0, rfl⟩ | ⟨k, hk, rfl⟩
        · have h1 := freeDs_iff.1 h d0 (Array.mem_toList_iff.1 h0)
          cases hv0 : d0.value with
          | code b0 =>
            simp only [wrapDecl, hv0, DeclValue.code.injEq] at hv
            subst hv
            simp only [namesD, hv0] at h1
            exact refs_of_names _ _ (namesC_wrapC okKern_rn b0 h1) g hg2
          | extern e => simp [wrapDecl, hv0] at hv
        · have e : g = k := by simpa using refs_of_names _ _ (wrapper_calls hv) g hg2
          have hn' : wname k = f := hn
          rw [e, ← okKern_wname k hk, hn']
          exact hf
    · cases hg'
  refine List.all_eq_true.2 fun k hk => ?_
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  intro hc
  have h1 := hM k (List.contains_iff_mem.1 hc)
  have h2 : ∀ k ∈ kernels, okKern k = false := by decide
  rw [h2 k hk] at h1
  cases h1

/-- **After the pass `kernels` the program reaches no kernel.** -/
theorem noKernels_kern {ds : Array (Decl .impure)} (hR : ready ds = true) : noKernels (kernW {} ds) = true := noKernels_of_free (kernW_free hR)

/-! ## Lists of passes -/

/-- **For a list with `kernels`, whatever comes after it.** The premise is a check of the program before the pass. -/
theorem noKernels_list {ps qs : List Passes.Pass} {ds : Array (Decl .impure)} (hR : ready (runPasses {} ps ds) = true) :
    noKernels (runPasses {} (ps ++ List.cons Passes.kernels qs) ds) = true := by
  refine noKernels_of_free ?_
  unfold runPasses at hR ⊢
  rw [Passes.runList_append, Passes.runList_cons]
  exact Passes.runList_free _ qs _ _ (kernW_free hR)

/-- **`noKernels` for each list of passes that ends with `kernels`.** The premise is a check of the program before the last pass. -/
theorem noKernels_last {ps : List Passes.Pass} {ds : Array (Decl .impure)} (hR : ready (runPasses {} ps ds) = true) :
    noKernels (runPasses {} (ps ++ List.cons Passes.kernels List.nil) ds) = true := noKernels_list hR

/-- The route has the pass `kernels`: the optimiser is on, and the pass is not left out. -/
def hasKernels (r : Route) : Bool := r.inl.isSome && !r.without.contains Passes.kernels.name

/-- The place of the pass: only `copyprop` and `unread` come before it. -/
theorem kernels_place {r : Route} (h : hasKernels r = true) :
    ∃ ps qs, itemsPasses r.items = ps ++ List.cons Passes.kernels qs ∧ ∀ p ∈ ps, p = copyprop ∨ p = Passes.unread := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 h1
  have h2 : r.without.contains Passes.kernels.name = false := by simpa using h2
  have hm : ∃ is, Passes.mainItems r.spec o = List.cons (.one Passes.kernels) is := by
    unfold Passes.mainItems
    split <;> exact ⟨_, rfl⟩
  obtain ⟨is, e⟩ := hm
  have e1 : r.allItems = List.cons (.one copyprop) (List.cons (.one Passes.unread) (List.cons (.one Passes.kernels) (is ++ Passes.backItems r.trap r.cut))) := by
    simp only [Route.allItems, ho, Passes.items, e, List.cons_append]
  -- one pass at the head stays or goes
  have step : ∀ (p : Passes.Pass) (l : List Item), itemsPasses (Passes.without r.without (List.cons (.one p) l)) =
      (if r.without.contains p.name then List.nil else List.cons p List.nil) ++ itemsPasses (Passes.without r.without l) := by
    intro p l
    unfold itemsPasses Passes.without
    rw [List.filterMap_cons]
    by_cases hu : r.without.contains p.name = true
    · simp only [hu, ite_true, List.nil_append]
    · simp only [hu, ite_false, List.map_cons, Bool.false_eq_true]
      rfl
  unfold Route.items
  rw [e1, step, step, step, h2, ← List.append_assoc]
  refine ⟨_, _, rfl, fun p hp => ?_⟩
  rcases List.mem_append.1 hp with hp | hp <;> split at hp
  · cases hp
  · exact .inl (List.mem_singleton.1 hp)
  · cases hp
  · exact .inr (List.mem_singleton.1 hp)

/-- The two passes before `kernels` keep `ready`. -/
theorem ready_before {ps : List Passes.Pass} (hp : ∀ p ∈ ps, p = copyprop ∨ p = Passes.unread) {s : Passes.Mem} {ds : Array (Decl .impure)} (h : ready ds = true) :
    ready (runList {} ps s ds).1 = true := by
  induction ps generalizing s ds with
  | nil => exact h
  | cons p ps ih =>
    rw [Passes.runList_cons]
    refine ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) ?_
    rcases hp p List.mem_cons_self with rfl | rfl
    · show ready (cpK {} ds) = true
      rw [cpK_empty]
      exact ready_cp h
    · rw [Passes.unread_empty]
      exact h

/-- **After the passes of a route with `kernels` the program reaches no kernel.** The premise `ready` is a check of the program before the passes. -/
theorem noKernels_route {r : Route} {ds : Array (Decl .impure)} (h : hasKernels r = true) (hR : ready ds = true) : noKernels (r.pureDs ds) = true := by
  obtain ⟨ps, qs, e, hp⟩ := kernels_place h
  unfold Route.pureDs
  rw [e]
  exact noKernels_list (ready_before hp hR)

/-- The names of the operations and of the wrappers are excluded by `wcheck`, and those of the two new functions are no names of the front. -/
theorem ready_of_root {ds : Array (Decl .impure)} (h : RootDs ds) (hw : wcheck ds = true) : ready ds = true := by
  have hF : fresh ds = true := by
    refine List.all_eq_true.2 fun f hf => ?_
    rw [Option.isNone_iff_eq_none, Array.find?_eq_none]
    intro d hd e
    obtain rfl : d.name = f := by simpa using e
    have hd := Array.mem_toList_iff.2 hd
    unfold wcheck at hw
    have h1 := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hw).2 d hd
    have h2 := h d hd
    have key : ∀ f ∈ names, (rootOK f && (!(AsmNat.natOps.any fun op => op.name == f) && !(goodW.any fun g => wname g == f))) = false := by decide +kernel
    have h3 := key _ hf
    rw [h2, h1] at h3
    cases h3
  unfold ready
  rw [hF, Bool.or_true]

/-- **Without the pass too, if the program names no kernel.** -/
theorem noKernels_route_free {r : Route} {ds : Array (Decl .impure)} (h : freeDs ds = true) : noKernels (r.pureDs ds) = true :=
  noKernels_of_free (Passes.runPasses_free _ _ h)

/-- **The model answers each call of the program after the passes** that a run can reach, if that program is of the class: the theorem without `noKernels`. -/
theorem unanswered_route {r : Route} {ds : Array (Decl .impure)} (hp : r.kind.projB = true) (hr : hasKernels r = true) (h : classB r.natTag (r.pureDs ds) = true)
    (hR : ready ds = true) (C : Compiled) : unansweredOn r (r.pureDs ds) C = List.nil := unanswered_class hp h (noKernels_route hr hR) C

end Middle.Inline.Accept
