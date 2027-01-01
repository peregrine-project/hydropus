import Hydropus.IO.Link

/-!
# From the model of the module to the model of the table before the passes, for a driver

The passes on the module (`natTag`, the inlined `pg_dec`, the jumps) and the module's own run-time functions keep the results of a call. pure-veir
says this for one call from a memory; a driver makes several calls.

* `Over M E' E`: a call of `E` at a memory gives what the same call of `E'` gives, with memories related by `M` before and after.
* `Carries M m₀`: the relation holds at the start, and what a driver says of the last memory goes over.
* `knot_loop`: the jumps and the run-time functions together (pure-veir has the jumps for one oracle of run-time functions).
* `model_over`: the model of the module is `Over` the model of the table `tableB`, whose run-time functions meet their contracts.
* `runObs_over`, `drive_over`: a driver keeps `Over`.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.Inline.Big (NumLink tableB)

namespace Hydropus.IO

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode

/-! ## The jumps and the run-time functions -/

section
variable {T : MTy → TypeAttr} {rt rt' : CallOracle} {fi : Nat}

theorem find_fueled {fuel : Nat} {s : ByteArray} : ∀ {t : List (ByteArray × MFunc)},
    (fueled fuel t).find? (fun q => q.1 == s) = (t.find? fun q => q.1 == s).map fun q => (q.1, fuel, q.2)
  | List.nil => rfl
  | q :: t => by
    have e : fueled fuel (q :: t) = (q.1, fuel, q.2) :: fueled fuel t := rfl
    rw [e, List.find?_cons, List.find?_cons]
    cases h : q.1 == s with
    | true => simp only; rfl
    | false => simp only; exact find_fueled

theorem find_loopT {lp : Bool} {s : ByteArray} : ∀ {t : List (ByteArray × MFunc)},
    (loopT lp t).find? (fun q => q.1 == s) = (t.find? fun q => q.1 == s).map fun q => (q.1, loopFnIf lp q.2)
  | List.nil => rfl
  | q :: t => by
    have e : loopT lp (q :: t) = (q.1, loopFnIf lp q.2) :: loopT lp t := rfl
    rw [e, List.find?_cons, List.find?_cons]
    cases h : q.1 == s with
    | true => simp only; rfl
    | false => simp only; exact find_loopT

theorem knotP_eq (rt : CallOracle) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    RcNumR.knotP rt T fi fns n = Ren.limF (Arena.rcGR pgAlloc pgFreeModel T fi (Arena.extR pgAlloc pgFreeModel rt (fun _ g => g) T fi fns n)) :=
  Arena.knotR_eq n

/-- **The model with other run-time functions.** -/
theorem knot_rt (h : RespO rt rt') (fns : List (ByteArray × Nat × MFunc)) : ∀ n, RespO (RcNumR.knotP rt T fi fns n) (RcNumR.knotP rt' T fi fns n) := by
  intro n
  induction n with
  | zero => rw [knotP_eq, knotP_eq]; exact limR_resp pgAlloc_resp pgFreeModel_resp fun s _ _ _ _ => resp_fail _
  | succ n ih =>
    rw [knotP_eq, knotP_eq]
    refine limR_resp pgAlloc_resp pgFreeModel_resp fun s _ _ _ _ => ?_
    show Resp (Arena.tabR T rt (fun _ g => g) fns (RcNumR.knotP rt T fi fns n) s) (Arena.tabR T rt' (fun _ g => g) fns (RcNumR.knotP rt' T fi fns n) s)
    cases hf : fns.find? (fun q => q.1 == s) with
    | none => rw [tabRL_none _ hf, tabRL_none _ hf]; exact h s
    | some q => rw [tabRL_some _ hf, tabRL_some _ hf]; exact runFunc_same ih (Nat.le_refl _) _

/-- **The model with the jumps inside a function and other run-time functions**, for `Loop.knotR_loop`. -/
theorem knot_loop (h : RespO rt rt') {t : List (ByteArray × MFunc)} (ht : loopOKT true t = true) {g fu : Nat} (hB : g + maxBlocks t ≤ fu) :
    ∀ n N, n * (g + 1) ≤ N → RespO (RcNumR.knotP rt T fi (fueled g (loopT true t)) n) (RcNumR.knotP rt' T fi (fueled fu t) N) := by
  intro n
  induction n with
  | zero => intro N _; rw [knotP_eq, knotP_eq]; exact limR_resp pgAlloc_resp pgFreeModel_resp fun s _ _ _ _ => resp_fail _
  | succ n ih =>
    intro N hN
    rw [Nat.succ_mul] at hN
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [knotP_eq, knotP_eq]
    refine limR_resp pgAlloc_resp pgFreeModel_resp fun s h1 h2 h3 h4 => ?_
    show Resp (Arena.tabR T rt (fun _ g => g) _ (RcNumR.knotP rt T fi _ n) s) (Arena.tabR T rt' (fun _ g => g) _ (RcNumR.knotP rt' T fi _ N) s)
    have e1 := find_fueled (fuel := g) (s := s) (t := loopT true t)
    have e2 := find_fueled (fuel := fu) (s := s) (t := t)
    rw [find_loopT] at e1
    cases hf : t.find? (fun q => q.1 == s) with
    | none =>
      rw [hf] at e1 e2
      rw [tabRL_none _ e1, tabRL_none _ e2]
      exact h s
    | some q =>
      rw [hf] at e1 e2
      rw [tabRL_some _ e1, tabRL_some _ e2]
      have hq := List.mem_of_find?_eq_some hf
      have hs : q.1 = s := beq_iff_eq.1 (List.find?_some (p := fun q : ByteArray × MFunc => q.1 == s) hf)
      have hb := le_maxBlocks q hq
      obtain ⟨hn, hok⟩ : q.1 = sym q.2.name ∧ loopOK q.2 = true := by
        simp only [loopOKT, Bool.not_true, Bool.false_or, List.all_eq_true] at ht
        simpa using ht q hq
      show Resp (runFuncCFG T _ g (loopFn q.2)) (runFuncCFG T _ fu q.2)
      refine loop_resp (lev := n * (g + 1)) (fu := fu) (O := fun L => RcNumR.knotP rt' T fi (fueled fu t) L) hok (fun L hL => ih L hL) (fun _ L _ a m => ?_)
        (by omega) (by omega) (by omega)
      rw [← hn, hs]
      refine (knotRL_ext (L + 1) h1 h2 h3 h4 a m).trans ?_
      show Arena.tabR T rt' (fun _ g => g) _ (RcNumR.knotP rt' T fi _ L) s a m = _
      rw [tabRL_some _ e2]
end

/-! ## One relation for all calls -/

/-- A call of `E` gives what the same call of `E'` gives, with memories related by `M`. -/
def Over (M : MemoryState → MemoryState → Prop) (E' E : CallOracle) : Prop :=
  ∀ s a m₁ m₂, M m₁ m₂ → ∀ Q : MemoryState × Array RuntimeValue → Prop, OkOrFail (E s a m₂) Q →
    OkOrFail (E' s a m₁) fun r₁ => ∃ r₂, Q r₂ ∧ r₁.2 = r₂.2 ∧ M r₁.1 r₂.1

/-- What a driver needs of the relation: it holds at the start, and gives the statements on the last memory. -/
structure Carries (M : MemoryState → MemoryState → Prop) (m₀ : MemoryState) : Prop where
  start : M m₀ m₀
  kept : ∀ {m₁ m₂}, M m₁ m₂ → Kept m₀ m₁
  freed : ∀ {m₁ m₂}, M m₁ m₂ → AllFreed m₀ m₂ → AllFreed m₀ m₁
  num : ∀ {m₁ m₂ n v}, M m₁ m₂ → RcMain.Free.RunFreed m₀.objects.size n (m₂, #[v]) → RcMain.Free.RunFreed m₀.objects.size n (m₁, #[v])

/-- The relation of the jumps: equal up to the memory of ended frames. -/
def MJ (d : Nat) (m₁ m₂ : MemoryState) : Prop := MR id m₁ m₂ ∧ m₁.depth = d
/-- The relation without the jumps. -/
def ME (d : Nat) (m₁ m₂ : MemoryState) : Prop := m₁ = m₂ ∧ NLA m₁ ∧ m₁.depth = d

theorem keeps_MJ {m₀ : MemoryState} (h : NLA m₀) : Carries (MJ m₀.depth) m₀ where
  start := ⟨.start h, rfl⟩
  kept h := ⟨h.1.nla, h.2⟩
  freed h hf i o ho hi hfr := by
    cases hl : o.live with
    | false => rfl
    | true =>
      obtain ⟨o', h1, h2, h3⟩ := h.1.live₂ ho hfr hl
      rw [hf i o' h1 hi h2] at h3
      cases h3
  num {m₁ m₂ n v} h hr := runFreed_mr (r₁ := (m₁, #[v])) (r₂ := (m₂, #[v])) rfl h.1 hr

theorem keeps_ME {m₀ : MemoryState} (h : NLA m₀) : Carries (ME m₀.depth) m₀ where
  start := ⟨rfl, h, rfl⟩
  kept h := ⟨h.2.1, h.2.2⟩
  freed h := by cases h.1; exact id
  num h := by cases h.1; exact id

theorem over_resp {E' E : CallOracle} {d : Nat} (h : RespO E' E) : Over (MJ d) E' E := by
  intro s a m₁ m₂ hm Q hQ
  have hid : SMono id := fun _ _ h => h
  rcases h s id hid a m₁ m₂ hm.1 with ⟨e, h1⟩ | ⟨e, h1⟩ | ⟨r₁, r₂, h1, h2, h3, h4⟩
  · exact .inl ⟨e, h1⟩
  · rcases hQ with ⟨_, h2⟩ | ⟨_, h2, _⟩ <;> rw [h1] at h2 <;> cases h2
  · rcases hQ with ⟨_, h5⟩ | ⟨r, h5, hQ⟩
    · rw [h2] at h5; cases h5
    · rw [h2] at h5; cases h5
      exact .inr ⟨r₁, h1, r₂, hQ, h3, h4.mr, h4.dep.trans hm.2⟩

theorem over_eqNLA {E' E : CallOracle} {d : Nat} (hn : OracleNLA E') (h : Mpn.EqNLA E' E) : Over (ME d) E' E := by
  rintro s a m₁ m₂ ⟨rfl, h1, h2⟩ Q hQ
  rw [← h s a m₁ h1] at hQ
  rcases hQ with hQ | ⟨r, h3, hQ⟩
  · exact .inl hQ
  · obtain ⟨h4, h5⟩ := hn _ _ _ _ h3 h1
    exact .inr ⟨r, h3, r, hQ, rfl, rfl, h4, h5.trans h2⟩

/-- A step that keeps every statement on one call. -/
theorem Over.step {M : MemoryState → MemoryState → Prop} {E'' E' E : CallOracle} (h : Over M E' E)
    (hs : ∀ s a m₁ m₂, M m₁ m₂ → ∀ Q : MemoryState × Array RuntimeValue → Prop, OkOrFail (E' s a m₁) Q → OkOrFail (E'' s a m₁) Q) : Over M E'' E :=
  fun s a m₁ m₂ hm Q hQ => hs s a m₁ m₂ hm _ (h s a m₁ m₂ hm Q hQ)

/-! ## The model of the module -/

/-- **The model of the module is over the model of the table before the passes**, with run-time functions that meet their contracts. -/
theorem model_over {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : Middle.Inline.Checks.gateT r ds C = true) (hnb : ((tableB r ds C).all fun q => q.1 != sym "pg_free_big") = true)
    (L : NumLink) {μ : MemoryState} (hμ : Middle.Inline.FromStart (q.M L.rt) μ) (F fi fuel lv : Nat) :
    ∃ M rt' fuel' N, Carries M μ ∧ RcMain.Free.RtCnt RcMain.Free.cntRep rt' ∧ RcMain.Free.FreeBigOK (rt' (sym "pg_free_big")) ∧
      Over M (model r ds C q L F fi fuel lv) (RcNumR.knotP rt' E2E.Tm fi (fueled (fuel' + 4) (tableB r ds C)) N) := by
  have P := Middle.Inline.Big.facts hq hl (Middle.Inline.Checks.gateT_linked hq hg) 0 L
  obtain ⟨hC, hb⟩ := Middle.Inline.Checks.emitBig_built hq
  rw [hC] at hb
  have g2 : Middle.Inline.Checks.OwnShapedT (q.M L.rt) E2E.Tm := Middle.Inline.Checks.own_shaped hb rfl
  simp only [Middle.Inline.Checks.gateT, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨-, g3⟩, g4⟩, -⟩, -⟩ := hg
  have hT : TOK E2E.Tm := ⟨E2E.tm_ptr, E2E.tm_int⟩
  have hrt := Middle.Inline.Checks.linked_numRtA' (lp := r.loops) hT P.numHandlers g2 P.kernels F
  have hnla : NLA μ := (Middle.Inline.Big.start_facts hq hl L hμ).2.2
  have hlo : loopOKT r.loops (tableB r ds C) = true := (Bool.and_eq_true_iff.1 g3).1
  simp only [rcOutL, Bool.and_eq_true] at g4
  obtain ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, h5⟩ := g4
  -- the last two passes, on one call
  have hstep : ∀ M : MemoryState → MemoryState → Prop, (∀ {m₁ m₂}, M m₁ m₂ → NLA m₁) → ∀ E,
      Over M (RcNumR.knotP (Middle.Inline.Big.numRtA (q.M L.rt) E2E.Tm F) E2E.Tm fi (fueled (fuel + 4) (loopT r.loops (tableB r ds C))) lv) E →
      Over M (model r ds C q L F fi fuel lv) E := by
    intro M hM E h
    refine h.step fun s a m₁ m₂ hm Q hQ => ?_
    refine Arena.knotR_tag_okOrFail h5 ?_
    have hbig : ((loopT r.loops (tableB r ds C)).all fun q => q.1 != sym "pg_free_big") = true := by
      refine List.all_eq_true.2 fun p hp => ?_
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact List.all_eq_true.1 hnb p' hp'
    have hinl : ∀ p ∈ fueled (fuel + 4) (loopT r.loops (tableB r ds C)), inlOK p.2.2 = true := by
      intro p hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact List.all_eq_true.1 h1 p' hp'
    have e : fueled (fuel + 4) (tableLA false r.loops (tableB r ds C)) = inlFns (fueled (fuel + 4) (loopT r.loops (tableB r ds C))) := by
      unfold fueled tableLA inlFns
      rw [List.map_map, List.map_map]
      rfl
    rw [e]
    exact Arena.knotR_okOrFailD (fun n => RcNumR.knotP_nla hrt.nla _ n) hinl (RcNumR.noBig_fueled hbig _) (hM hm) hQ
  obtain ⟨rt', h, hc, hb⟩ := hrt.model
  rcases h with h | ⟨h0, h⟩
  · cases hlp : r.loops with
    | true =>
      refine ⟨MJ μ.depth, rt', fuel + maxBlocks (tableB r ds C), lv * (fuel + 4 + 1), keeps_MJ hnla, hc, hb, hstep _ (fun h => h.1.nla) _ ?_⟩
      rw [hlp] at hlo ⊢
      exact over_resp (knot_loop h hlo (by omega) _ _ (Nat.le_refl _))
    | false =>
      refine ⟨MJ μ.depth, rt', fuel, lv, keeps_MJ hnla, hc, hb, hstep _ (fun h => h.1.nla) _ ?_⟩
      rw [hlp, loopT_false]
      exact over_resp (knot_rt h _ _)
  · refine ⟨ME μ.depth, rt', fuel, lv, keeps_ME hnla, hc, hb, hstep _ (fun h => h.2.1) _ ?_⟩
    rw [h0, loopT_false]
    exact over_eqNLA (RcNumR.knotP_nla hrt.nla _ _) (RcNumR.knotP_eqNLA hrt.nla h _ _)

/-! ## A driver -/

variable {M : MemoryState → MemoryState → Prop} {E' E : CallOracle}

theorem okOrFail_bind {α β : Type} {x : Interp α} {f : α → Interp β} {P : α → Prop} {Q : β → Prop} (h : OkOrFail x P)
    (hf : ∀ a, P a → OkOrFail (f a) Q) : OkOrFail (x >>= f) Q := by
  rcases h with ⟨op, rfl⟩ | ⟨a, rfl, h⟩
  · exact .inl ⟨op, rfl⟩
  · exact hf a h

theorem okOrFail_mono {α : Type} {x : Interp α} {P Q : α → Prop} (h : OkOrFail x P) (hf : ∀ a, P a → Q a) : OkOrFail x Q := by
  rcases h with h | ⟨a, e, h⟩
  · exact .inl h
  · exact .inr ⟨a, e, hf a h⟩

/-- `x'` gives what `x` gives, with memories related by `M`. -/
def OverI {β : Type} (M : MemoryState → MemoryState → Prop) (x' x : Interp (MemoryState × β)) : Prop :=
  ∀ Q : MemoryState × β → Prop, OkOrFail x Q → OkOrFail x' fun r₁ => ∃ r₂, Q r₂ ∧ r₁.2 = r₂.2 ∧ M r₁.1 r₂.1

theorem OverI.ok {β : Type} {m₁ m₂ : MemoryState} (h : M m₁ m₂) (b : β) : OverI M (.ok (m₁, b)) (.ok (m₂, b)) := by
  rintro Q (⟨_, e⟩ | ⟨_, e, hQ⟩) <;> cases e
  exact .inr ⟨_, rfl, _, hQ, rfl, h⟩

theorem OverI.ub {β : Type} {x : Interp (MemoryState × β)} : OverI M x (.ub none) := by
  rintro Q (⟨_, e⟩ | ⟨_, e, hQ⟩) <;> cases e

/-- A bind that returns or fails. -/
theorem okOrFail_bind_iff {α β : Type} {x : Interp α} {f : α → Interp β} {Q : β → Prop} (hQ : OkOrFail (x >>= f) Q) :
    OkOrFail x fun r => OkOrFail (f r) Q :=
  match x with
  | .ok r => .inr ⟨r, rfl, hQ⟩
  | .ub _ => by rcases hQ with ⟨_, e⟩ | ⟨_, e, _⟩ <;> cases e
  | .fail op => .inl ⟨op, rfl⟩

theorem OverI.bind {β γ : Type} {x' x : Interp (MemoryState × β)} {f' f : MemoryState × β → Interp (MemoryState × γ)} (h : OverI M x' x)
    (hf : ∀ m₁ m₂ b, M m₁ m₂ → OverI M (f' (m₁, b)) (f (m₂, b))) : OverI M (x' >>= f') (x >>= f) := by
  intro Q hQ
  refine okOrFail_bind (h _ (okOrFail_bind_iff hQ)) ?_
  rintro ⟨m₁, b⟩ ⟨⟨m₂, b'⟩, h2, rfl, hm⟩
  exact hf _ _ _ hm Q h2

theorem call1_over (h : Over M E' E) {f : ByteArray} {a : Array RuntimeValue} {m₁ m₂ : MemoryState} (hm : M m₁ m₂) :
    OverI M (call1 E' f a m₁) (call1 E f a m₂) := by
  unfold call1
  refine OverI.bind (h f a m₁ m₂ hm) fun m₁ m₂ b hm => ?_
  dsimp only
  split
  · exact .ok hm _
  · exact .ub

/-- The driver of one observation. -/
theorem runObs_over (h : Over M E' E) : ∀ (a : Obs) {m₁ m₂ : MemoryState}, M m₁ m₂ → OverI M (runObs E' a m₁) (runObs E a m₂)
  | .main, _, _, hm => call1_over h hm
  | .num n, _, _, hm => by
    unfold runObs
    split
    · exact .ok hm _
    · exact .ub
  | .app f x, _, _, hm => by
    unfold runObs
    exact .bind (runObs_over h f hm) fun _ _ _ hm => .bind (runObs_over h x hm) fun _ _ _ hm => call1_over h hm

/-- As `OverI`, for a step whose result is a memory. -/
def OverM (M : MemoryState → MemoryState → Prop) (x' x : Interp MemoryState) : Prop :=
  ∀ Q : MemoryState → Prop, OkOrFail x Q → OkOrFail x' fun m₁ => ∃ m₂, Q m₂ ∧ M m₁ m₂

theorem OverM.bind {γ : Type} {x' x : Interp MemoryState} {f' f : MemoryState → Interp (MemoryState × γ)} (h : OverM M x' x)
    (hf : ∀ m₁ m₂, M m₁ m₂ → OverI M (f' m₁) (f m₂)) : OverI M (x' >>= f') (x >>= f) := by
  intro Q hQ
  refine okOrFail_bind (h _ (okOrFail_bind_iff hQ)) ?_
  rintro m₁ ⟨m₂, h2, hm⟩
  exact hf _ _ hm Q h2

theorem mem_over (h : Over M E' E) {f : ByteArray} {a : Array RuntimeValue} {m₁ m₂ : MemoryState} (hm : M m₁ m₂) :
    OverM M (E' f a m₁ >>= fun r => .ok r.1) (E f a m₂ >>= fun r => .ok r.1) := by
  intro Q hQ
  have h1 : OkOrFail (E f a m₂) fun r => Q r.1 := by
    refine okOrFail_mono (okOrFail_bind_iff hQ) fun r hr => ?_
    rcases hr with ⟨_, e⟩ | ⟨_, e, hQ⟩ <;> cases e
    exact hQ
  refine okOrFail_bind (h f a m₁ m₂ hm _ h1) ?_
  rintro r ⟨r', h2, -, hm⟩
  exact .inr ⟨_, rfl, _, h2, hm⟩

theorem retain_over (h : Over M E' E) {v : RuntimeValue} {m₁ m₂ : MemoryState} (hm : M m₁ m₂) : OverM M (retain E' v m₁) (retain E v m₂) :=
  mem_over h hm

theorem release_over (h : Over M E' E) {v : RuntimeValue} {m₁ m₂ : MemoryState} (hm : M m₁ m₂) : OverM M (release E' v m₁) (release E v m₂) :=
  mem_over h hm

theorem askNode_over (h : Over M E' E) {ask t : RuntimeValue} {i : Nat} {m₁ m₂ : MemoryState} (hm : M m₁ m₂) :
    OverI M (askNode E' ask t i m₁) (askNode E ask t i m₂) := by
  unfold askNode
  refine (retain_over h hm).bind fun _ _ hm => (retain_over h hm).bind fun _ _ hm => .bind (call1_over h hm) fun _ _ _ hm =>
    .bind (call1_over h hm) fun _ _ v hm => ?_
  dsimp only
  split
  · exact .ok hm _
  · exact .ub

theorem driveFrom_over (h : Over M E' E) {k ask : RuntimeValue} : ∀ (rs : List Nat) (t : RuntimeValue) {m₁ m₂ : MemoryState}, M m₁ m₂ →
    OverI M (driveFrom E' k ask rs t m₁) (driveFrom E k ask rs t m₂) := by
  intro rs
  induction rs with
  | nil =>
    intro t m₁ m₂ hm
    unfold driveFrom
    refine .bind (askNode_over h hm) fun _ _ kind hm => .bind (askNode_over h hm) fun _ _ a hm => ?_
    cases kind with
    | zero => exact (release_over h hm).bind fun _ _ hm => .ok hm _
    | succ c => exact (release_over h hm).bind fun _ _ hm => .ok hm _
  | cons r rs ih =>
    intro t m₁ m₂ hm
    unfold driveFrom
    refine .bind (askNode_over h hm) fun _ _ kind hm => .bind (askNode_over h hm) fun _ _ a hm => ?_
    cases kind with
    | zero => exact (release_over h hm).bind fun _ _ hm => .ok hm _
    | succ c =>
      dsimp only
      split
      · exact .ub
      · exact (retain_over h hm).bind fun _ _ hm => .bind (call1_over h hm) fun _ _ _ hm => .bind (call1_over h hm) fun _ _ _ hm =>
          .bind (call1_over h hm) fun _ _ _ hm => .bind (call1_over h hm) fun _ _ _ hm => .bind (ih _ hm) fun _ _ _ hm => .ok hm _

/-- The driver of a kit. -/
theorem drive_over (h : Over M E' E) {rs : List Nat} {m₁ m₂ : MemoryState} (hm : M m₁ m₂) : OverI M (drive E' rs m₁) (drive E rs m₂) := by
  unfold drive
  exact .bind (call1_over h hm) fun _ _ _ hm => (retain_over h hm).bind fun _ _ hm => (retain_over h hm).bind fun _ _ hm =>
    .bind (call1_over h hm) fun _ _ _ hm => .bind (call1_over h hm) fun _ _ _ hm => .bind (driveFrom_over h _ _ hm) fun _ _ _ hm =>
      (release_over h hm).bind fun _ _ hm => (release_over h hm).bind fun _ _ hm => .ok hm _

end Hydropus.IO
