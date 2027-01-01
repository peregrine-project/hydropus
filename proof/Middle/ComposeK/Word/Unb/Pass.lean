import Middle.ComposeK.Word.Unb.Sim
import Middle.ComposeK.Word.Stage
import Middle.SatLBInst.Eta

/-!
# The pass keeps the number of a program

* `unbT_ok`: the function gives a related term (for a term without the binder `limbs`).
* `unbAll_env`: the environments are related.
* `unb_sim`: **the pass keeps the number**, and `unbStage`: the pass as a stage of the kernel front's compiler.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.PassB.N (LBEvalS RNatS)
open AsmNat (enc)
open Pipeline Pipeline.Spec
open Middle (noOcc mkApps_snoc')
open Middle.SatLBInst (mapBodiesE lookupConst_mapBodiesE lookupInd_mapBodiesE)

namespace Middle.Word

open Middle.LBoxNat

variable {T : TySet}

/-! ## The function -/

/-- What the function promises: a related term, or a constructor application with its field so far. -/
def UTOk (T : TySet) (t : LBTerm) : UT → Prop
  | .tm t' => UB T t t'
  | .part np nf n v => ∃ (i : InductiveId) (as : List LBTerm), T i = some (np, nf) ∧ t = mkApps (.construct i 0 List.nil) as ∧
      as.length = n ∧ n < np + nf ∧ (v = none → n ≤ np) ∧ ∀ x, v = some x → ∃ a, as[np]? = some a ∧ UB T a x

theorem UTOk.get {t t' : LBTerm} {u : UT} (h : UTOk T t u) (e : u.get = some t') : UB T t t' := by
  cases u with
  | tm => cases e; exact h
  | part => cases e

theorem UTOk.app {f a a' : LBTerm} {u r : UT} (h : UTOk T f u) (ha : UB T a a') (e : u.app a' = some r) : UTOk T (.app f a) r := by
  cases u with
  | tm f' => cases e; exact UB.app h ha
  | part np nf n v =>
    obtain ⟨i, as, hi, rfl, hl, hlt, hv0, hv⟩ := h
    have h0 : (if n = np then some a' else v) = none → n + 1 ≤ np := by
      by_cases hn : n = np
      · simp [hn]
      · simp only [hn, ↓reduceIte]; intro e'; have := hv0 e'; omega
    have h1 : ∀ x, (if n = np then some a' else v) = some x → ∃ b, (as ++ List.cons a List.nil)[np]? = some b ∧ UB T b x := by
      by_cases hn : n = np
      · simp only [hn, ↓reduceIte, Option.some.injEq]
        rintro x rfl
        exact ⟨a, by rw [List.getElem?_append_right (by omega)]; simp [hl, hn], ha⟩
      · simp only [hn, ↓reduceIte]
        intro x hx
        obtain ⟨b, hb, hw⟩ := hv x hx
        have hlt' : np < as.length := (List.getElem?_eq_some_iff.mp hb).1
        exact ⟨b, by rw [List.getElem?_append_left hlt']; exact hb, hw⟩
    unfold UT.app at e
    simp only at e
    generalize (if n = np then some a' else v) = v' at e h0 h1
    split at e
    · rename_i hn
      cases v' with
      | none => cases e
      | some w =>
        cases e
        obtain ⟨b, hb, hw⟩ := h1 w rfl
        show UB T _ w
        rw [← mkApps_snoc']
        exact .field hi (by simp; omega) hb hw
    · cases e
      exact ⟨i, as ++ List.cons a List.nil, hi, by rw [mkApps_snoc'], by simp [hl], by omega, h0, h1⟩

theorem readsFirst_spec {nf : Nat} {b : LBTerm} (h : readsFirst nf b = true) : ∀ j, j + 1 < nf → noOcc j b = true :=
  fun j hj => List.all_eq_true.mp h j (List.mem_range.mpr (by omega))

mutual
/-- **The function gives a related term.** -/
theorem unbT_ok (hp : Pos T) : ∀ (t : LBTerm) {u : UT}, noLimbs t = true → unbT T t = some u → UTOk T t u
  | .box, _, _, h => by cases h; exact UB.box
  | .bvar i, _, _, h => by cases h; exact UB.bvar i
  | .fvar x, _, _, h => by cases h; exact UB.fvar x
  | .lambda na b, _, hl, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hl
    simp only [unbT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, b', hb, rfl⟩ := h
    exact UB.lambda ((unbT_ok hp b hl.2 hu).get hb) hl.1
  | .letIn na b c, _, hl, h => by
    simp only [noLimbs, Bool.and_eq_true] at hl
    simp only [unbT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, b', hb, w, hw, c', hc, rfl⟩ := h
    exact UB.letIn ((unbT_ok hp b hl.1 hu).get hb) ((unbT_ok hp c hl.2 hw).get hc)
  | .app f a, _, hl, h => by
    simp only [noLimbs, Bool.and_eq_true] at hl
    simp only [unbT, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hf, w, hw, a', ha, h⟩ := h
    exact (unbT_ok hp f hl.1 hf).app ((unbT_ok hp a hl.2 hw).get ha) h
  | .const k, _, _, h => by cases h; exact UB.const k
  | .construct i c as, _, hl, h => by
    simp only [unbT] at h
    cases hi : T i with
    | some n =>
      obtain ⟨np, nf⟩ := n
      simp only [hi] at h
      split at h
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        cases h
        have := hp _ _ _ hi
        exact ⟨i, List.nil, hi, rfl, rfl, by omega, fun _ => Nat.zero_le _, fun _ e => by cases e⟩
      · cases h
    | none =>
      simp only [hi, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨as', has, rfl⟩ := h
      exact UB.construct hi (unbL_ok hp as hl has)
  | .case (i, np) d bs, _, hl, h => by
    simp only [noLimbs, Bool.and_eq_true] at hl
    simp only [unbT] at h
    cases hi : T i with
    | some n =>
      obtain ⟨np', nf⟩ := n
      simp only [hi, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, d', hd, bs', hbs, h⟩ := h
      have hB := unbB_ok hp bs hl.2 hbs
      split at h
      · split at h
        · rename_i hc
          obtain ⟨rfl, hn, hr⟩ := hc
          cases h
          cases hB with
          | cons hb _ => exact UB.caseF hi ((unbT_ok hp d hl.1 hu).get hd) hn (readsFirst_spec hr) hb
        · cases h
      · cases h
    | none =>
      simp only [hi, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, d', hd, bs', hbs, rfl⟩ := h
      exact UB.case hi ((unbT_ok hp d hl.1 hu).get hd) (unbB_ok hp bs hl.2 hbs)
  | .proj p d, _, hl, h => by
    simp only [noLimbs] at hl
    simp only [unbT] at h
    cases hi : T p.indType with
    | some n =>
      obtain ⟨np, nf⟩ := n
      simp only [hi, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, d', hd, h⟩ := h
      split at h
      · rename_i hc
        obtain ⟨rfl, h0⟩ := hc
        cases h
        exact UB.projF hi h0 ((unbT_ok hp d hl hu).get hd)
      · cases h
    | none =>
      simp only [hi, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, d', hd, rfl⟩ := h
      exact UB.proj hi ((unbT_ok hp d hl hu).get hd)
  | .fix ds i, _, hl, h => by
    simp only [noLimbs] at hl
    simp only [unbT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ds', hd, rfl⟩ := h
    exact UB.fix (unbD_ok hp ds hl hd)
  | .prim p, _, _, h => by cases h; exact UB.prim p
theorem unbL_ok (hp : Pos T) : ∀ (as : List LBTerm) {as' : List LBTerm}, noLimbsL as = true → unbL T as = some as' → UBL T as as'
  | [], _, _, h => by cases h; exact .nil
  | a :: as, _, hl, h => by
    simp only [noLimbsL, Bool.and_eq_true] at hl
    simp only [unbL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, a', ha, as', has, rfl⟩ := h
    exact .cons ((unbT_ok hp a hl.1 hu).get ha) (unbL_ok hp as hl.2 has)
theorem unbB_ok (hp : Pos T) : ∀ (bs : List (List BinderName × LBTerm)) {bs' : List (List BinderName × LBTerm)},
    noLimbsB bs = true → unbB T bs = some bs' → UBB T bs bs'
  | [], _, _, h => by cases h; exact .nil
  | (ns, b) :: bs, _, hl, h => by
    simp only [noLimbsB, Bool.and_eq_true] at hl
    simp only [unbB, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, b', hb, bs', hbs, rfl⟩ := h
    exact .cons ((unbT_ok hp b hl.1 hu).get hb) (unbB_ok hp bs hl.2 hbs)
theorem unbD_ok (hp : Pos T) : ∀ (ds : List (@FixDef LBTerm)) {ds' : List (@FixDef LBTerm)},
    noLimbsD ds = true → unbD T ds = some ds' → UBD T ds ds'
  | [], _, _, h => by cases h; exact .nil
  | ⟨nm, b, r⟩ :: ds, _, hl, h => by
    simp only [noLimbsD, Bool.and_eq_true] at hl
    simp only [unbD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, b', hb, ds', hds, rfl⟩ := h
    exact .cons ((unbT_ok hp b hl.1 hu).get hb) (unbD_ok hp ds hl.2 hds)
end

theorem unb_ub (hp : Pos T) {t t' : LBTerm} (hl : noLimbs t = true) (h : unb T t = some t') : UB T t t' := by
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  exact (unbT_ok hp t hl hu).get h

/-! ## The environment -/

/-- A successful run on the declarations changes each body to its represented form. -/
theorem unbEnv_eq : ∀ {l l' : GlobalDeclarations}, l.mapM (unbDecl T) = some l' →
    l' = mapBodiesE (fun b => (unb T b).getD b) l ∧ ∀ d ∈ l, ∀ b, d.2 = .constantDecl ⟨some b⟩ → (unb T b).isSome = true
  | [], _, h => by cases h; exact ⟨rfl, fun _ hd => by cases hd⟩
  | d :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨d', hd, l'', hl, rfl⟩ := h
    obtain ⟨rfl, hs⟩ := unbEnv_eq hl
    obtain ⟨k, d⟩ := d
    cases d with
    | inductiveDecl m =>
      cases hd
      refine ⟨rfl, fun e he b hb => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · cases hb
      · exact hs e he b hb
    | constantDecl cb =>
      obtain ⟨body⟩ := cb
      cases body with
      | none =>
        cases hd
        refine ⟨rfl, fun e he b hb => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · cases hb
        · exact hs e he b hb
      | some b₀ =>
        simp only [unbDecl, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hd
        obtain ⟨b', hb', rfl⟩ := hd
        refine ⟨?_, fun e he b hb => ?_⟩
        · show _ = (k, GlobalDecl.constantDecl ⟨some ((unb T b₀).getD b₀)⟩) :: _
          rw [hb']; rfl
        · rcases List.mem_cons.mp he with rfl | he
          · cases hb; rw [hb']; rfl
          · exact hs e he b hb

theorem mem_of_lookupConst {L : GlobalDeclarations} {c : Kername} {cb : ConstantBody} (h : lookupConst L c = some cb) :
    ∃ k, (k, GlobalDecl.constantDecl cb) ∈ L := by
  unfold lookupConst at h
  split at h
  · rename_i k cb' hf; cases h; exact ⟨k, List.mem_of_find?_eq_some hf⟩
  · cases h

theorem unbAll_env (hp : Pos T) {L L' : GlobalDeclarations} (hl : EnvNoLimbs L) (h : L.mapM (unbDecl T) = some L') : EnvUB T L L' := by
  obtain ⟨rfl, hs⟩ := unbEnv_eq h
  refine ⟨fun c cb b hc hb => ?_, lookupInd_mapBodiesE _ L, fun c => ?_⟩
  · obtain ⟨body⟩ := cb
    simp only at hb; subst hb
    obtain ⟨k, hk⟩ := mem_of_lookupConst hc
    have := hs _ hk b rfl
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp this
    refine ⟨⟨some b'⟩, b', ?_, rfl, unb_ub hp (hl _ _ _ hc rfl) hb'⟩
    rw [lookupConst_mapBodiesE, hc]
    simp [hb']
  · rw [lookupConst_mapBodiesE]
    cases lookupConst L c with
    | none => rfl
    | some cb => obtain ⟨body⟩ := cb; cases body <;> rfl

/-! ## The types -/

theorem tysOK_of_B {L : GlobalDeclarations} {l : List (InductiveId × Nat × Nat)} (h : tysOkB L l = true) : TysOK L (setOf l) := by
  have key : ∀ i np nf, setOf l i = some (np, nf) → tyOkB L i np nf = true := by
    intro i np nf hi
    simp only [setOf, Option.map_eq_some_iff] at hi
    obtain ⟨⟨j, n⟩, hf, rfl⟩ := hi
    have hj := List.find?_some hf
    simp only [beq_iff_eq] at hj
    subst hj
    exact List.all_eq_true.mp h _ (List.mem_of_find?_eq_some hf)
  have hne : ∀ i, (∀ np nf, tyOkB L i np nf = false) → setOf l i = none := by
    intro i hi
    cases e : setOf l i with
    | none => rfl
    | some n => obtain ⟨np, nf⟩ := n; have := key i np nf e; rw [hi] at this; cases this
  refine ⟨hne _ fun _ _ => by simp [tyOkB], hne _ fun _ _ => by simp [tyOkB], fun i np nf hi => ?_⟩
  have := key i np nf hi
  simp only [tyOkB, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨-, hn⟩, hd⟩ := this
  split at hd
  · rename_i np' cd hcd
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact ⟨hn, cd, hcd, rfl⟩
  · cases hd

/-! ## The pass -/

/-- **The representation of structures by their field keeps the number of a program.** -/
theorem unb_sim (p : LProg) (w : LBTerm) (hp : WfLB p) (h : LBEvalS RNatS defaultFlags p.1 p.2 w) :
    ∃ w', LBEvalS RNatS defaultFlags (unbProg p).1 (unbProg p).2 w' ∧ ∀ n, w = enc n → w' = enc n := by
  unfold unbProg
  dsimp only
  split
  · rename_i ht
    have hT := tysOK_of_B ht
    cases hu : unbAll (setOf (tyList p)) p with
    | none => exact ⟨w, h, fun _ e => e⟩
    | some q =>
      simp only [unbAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hu
      obtain ⟨L', hL, t', ht', rfl⟩ := hu
      have hn := hp.noLimbs
      simp only [noLimbsProg, Bool.and_eq_true] at hn
      obtain ⟨w', hw, sw⟩ := ub_eval hp.bodies hT (unbAll_env hT.pos (envNoLimbs_of_B hn.2) hL) h hp.closed (unb_ub hT.pos hn.1 ht')
      exact ⟨w', hw, fun n e => by subst e; exact UB.decS_eq hT.pos sw (LcnfProof.PassB.N.decS_enc n)⟩
  · exact ⟨w, h, fun _ e => e⟩

/-- **The stage**: the pass where its result passes the checks of `WfLB`. -/
def unbStage : Stage := ⟨checkedStage unbProg, checkedStage_ok fun p w hp _ h => unb_sim p w hp h⟩

end Middle.Word
