import Middle.Known.WfBase

/-!
# Preservation of the emitter's code check by the known-call pass

`chk_known`: if the translated code `wrapC c` passes the check `chkB false R Pg sl Δ rt Γ`
(the body check of `declB`), then so does `wrapC (knownC ar K c)` in the program `Pg'` of the
translated declarations, for the same runtime context `R` (in particular the same widths), the
same typings `Γ`, `Δ` and the same self-loop signature `sl`, provided

* every entry `(y, f, zs)` of `K` came from a checked partial application `let y := pap f zs`
  (`KOK`: the arguments are objects, `f` has an object signature);
* the translation creates no call of the declaration of the self loop `self` (`selfHitC`);
* `Pg'` has the signatures of `Pg` (`PgRel`), and a name with an arity under `ar` is the name of a
  declaration whose object signature has that many parameters (`hrn`).

A known call `let r := fvar y args` (`y` bound to `pap f zs`, saturated) becomes
`let r := fap f (zs ++ args)`: `fapB` holds since `f`'s signature is all objects and the
arguments were checked to be objects at the partial application and at the application. The
partial application's facts hold at the application because `Γ` is the typing of the whole
declaration. `f ≠ self` (`selfHitC`) keeps the call out of the self-loop case of `chkB`.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW

namespace Middle.Known.Wf

/-! ## The check on the source -/

/-- The value is a known call of `self`: the application of an entry for `self` that the
translation turns into `fap self`. -/
def selfHitLV (ar : Name → Option Nat) (self : Name) (K : KEnv) : LetValue .impure → Bool
  | .fvar y args =>
    match lookupK K y with
    | some (f, zs) => 0 < args.size && ar f == some (zs.size + args.size) && f == self
    | none => false
  | _ => false

mutual
/-- The translation of the code (with the entries `K`) creates a call of `self`. -/
def selfHitC (ar : Name → Option Nat) (self : Name) (K : KEnv) : Code .impure → Bool
  | .let d k => selfHitLV ar self K d.value || selfHitC ar self (extendK K d.fvarId d.value) k
  | .jp (.mk x _ ps _ v) k =>
    selfHitC ar self (Known.killAll (ps.toList.map (·.fvarId)) K) v ||
      selfHitC ar self (Known.kill x K) k
  | .cases (.mk _ _ _ alts) => selfHitAs ar self K alts
  | .uset x _ _ k _ => selfHitC ar self (Known.kill x K) k
  | .sset x _ _ _ _ k _ => selfHitC ar self (Known.kill x K) k
  | _ => false

def selfHitAs (ar : Name → Option Nat) (self : Name) (K : KEnv) : Array (Alt .impure) → Bool
  | ⟨l⟩ => selfHitAl ar self K l

def selfHitAl (ar : Name → Option Nat) (self : Name) (K : KEnv) : List (Alt .impure) → Bool
  | [] => false
  | a :: l => selfHitA ar self K a || selfHitAl ar self K l

def selfHitA (ar : Name → Option Nat) (self : Name) (K : KEnv) : Alt .impure → Bool
  | .alt _ _ c _ => selfHitC ar self K c
  | .ctorAlt _ c _ => selfHitC ar self K c
  | .default c => selfHitC ar self K c
end

theorem selfHitA_eq (ar : Name → Option Nat) (self : Name) (K : KEnv) (a : Alt .impure) :
    selfHitA ar self K a = selfHitC ar self K a.getCode := by
  cases a <;> rfl

theorem selfHitAs_get {ar : Name → Option Nat} {self : Name} {K : KEnv}
    {alts : Array (Alt .impure)} (h : selfHitAs ar self K alts = false) :
    ∀ j (hj : j < alts.size), selfHitC ar self K alts[j].getCode = false := by
  rcases alts with ⟨l⟩
  simp only [selfHitAs] at h
  intro j hj
  simp only [List.getElem_toArray]
  simp only [List.size_toArray] at hj
  induction l generalizing j with
  | nil => cases hj
  | cons a l ih =>
    simp only [selfHitAl, Bool.or_eq_false_iff] at h
    cases j with
    | zero => simpa [selfHitA_eq] using h.1
    | succ j => exact ih h.2 j (by simp at hj; omega) (by simp at hj; omega)

/-! ## The known entries -/

/-- The facts the check gave at the partial applications of the entries. -/
def KOK (Pg : IProg) (Γ : Ctx) (K : KEnv) : Prop :=
  ∀ e ∈ K, (∀ a ∈ e.2.2.toList, argObjB Γ a = true) ∧
    ∃ dd, objSigB Pg (rn e.2.1) = some dd

theorem KOK.sub {Pg : IProg} {Γ : Ctx} {K K' : KEnv} (h : KOK Pg Γ K)
    (hs : ∀ e ∈ K', e ∈ K) : KOK Pg Γ K' := fun e he => h e (hs e he)

theorem KOK.kill {Pg : IProg} {Γ : Ctx} {K : KEnv} (h : KOK Pg Γ K)
    (x : FVarId) : KOK Pg Γ (Known.kill x K) :=
  h.sub fun _ he => (List.mem_filter.mp he).1

theorem KOK.killAll {Pg : IProg} {Γ : Ctx} :
    ∀ (xs : List FVarId) {K : KEnv}, KOK Pg Γ K → KOK Pg Γ (Known.killAll xs K)
  | [], _, h => h
  | x :: xs, _, h => KOK.killAll xs (h.kill x)

theorem lookupK_mem {K : KEnv} {y : FVarId} {f : Name} {zs : Array (Arg .impure)}
    (h : lookupK K y = some (f, zs)) : (y, f, zs) ∈ K := by
  unfold lookupK at h
  obtain ⟨e, he, he2⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some he
  have h2 := List.find?_some he
  simp only [beq_iff_eq] at h2
  obtain ⟨y', f', zs'⟩ := e
  simp only [Prod.mk.injEq] at h2 he2
  obtain ⟨rfl, rfl⟩ := he2
  subst h2
  exact h1

/-! ## Arguments -/

theorem mapM_length {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (ps : List β), l.mapM f = .ok ps → ps.length = l.length
  | [], ps, h => by simp only [List.mapM_nil] at h; cases h; rfl
  | q :: l, ps, h => by
    rw [List.mapM_cons] at h
    match hq : f q, hl : l.mapM f with
    | .error e, _ => rw [hq] at h; cases h
    | .ok t, .error e => rw [hq, hl] at h; cases h
    | .ok t, .ok ts =>
      rw [hq, hl] at h
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp [mapM_length f l ts hl]

theorem objSigB_some {Pg : IProg} {f : Name} {dd : Decl .impure} (h : objSigB Pg f = some dd) :
    ∃ ps, fsigB Pg f = some (dd, ps, .obj) ∧ (∀ t ∈ ps, t = .obj) ∧ ps.length = dd.params.size := by
  unfold objSigB at h
  split at h
  · rename_i dd0 ps rt hs
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      refine ⟨ps, ?_, hc.1, ?_⟩
      · unfold fsigB; rw [hs, hc.2]
      · unfold sigB at hs
        split at hs
        · split at hs
          · split at hs
            · rename_i ps' rt' hps hrt
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl, rfl⟩ := hs
              have := mapM_length _ _ _ hps
              simpa using this
            · cases hs
          · cases hs
        · cases hs
    · cases h
  · cases h

theorem argsTyB_obj {Γ : Ctx} {args : Array (Arg .impure)} {ps : List RTy}
    (ha : ∀ a ∈ args.toList, argObjB Γ a = true) (hp : ∀ t ∈ ps, t = .obj)
    (hl : args.size = ps.length) : argsTyB Γ args ps = true := by
  simp only [argsTyB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hl, fun p hp' => ?_⟩
  have h1 := ha p.1 (List.of_mem_zip hp').1
  have h2 := hp p.2 (List.of_mem_zip hp').2
  rw [h2]
  cases e : p.1 with
  | fvar x => rw [e] at h1; simpa [argObjB, argTyB] using h1
  | _ => simp [argTyB]

/-! ## The alternatives -/

theorem all_alts_map2 {f g : Alt .impure → Alt .impure} {p q : Code .impure → Bool}
    (alts : Array (Alt .impure))
    (hfg : ∀ j (hj : j < alts.size), p (f alts[j]).getCode = true → q (g alts[j]).getCode = true)
    (hp : (List.finRange (alts.map f).size).all (fun j => p (alts.map f)[j].getCode) = true) :
    (List.finRange (alts.map g).size).all (fun j => q (alts.map g)[j].getCode) = true := by
  rw [finRange_all_iff] at hp ⊢
  intro j
  have hj : j.1 < alts.size := by have := j.2; simpa using this
  have h1 := hp ⟨j.1, by simpa using hj⟩
  simp at h1 ⊢
  exact hfg j.1 hj h1

theorem wrapC_return {c : Code .impure} {y : FVarId} (h : wrapC c = .return y) : c = .return y := by
  cases c with
  | jp d k => obtain ⟨⟩ := d; simp [wrapC] at h
  | cases cs => obtain ⟨⟩ := cs; simp [wrapC] at h
  | _ => simp_all [wrapC]

/-! ## Initialisation chains -/

theorem chainB_known (ar : Name → Option Nat) (R : RtCtx) (Γ : Ctx) (x : FVarId) (i : CtorInfo) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (K : KEnv) (keys : List Nat)
      (k' : Code .impure), chainB R Γ x i keys (wrapC c) = some k' →
      ∃ c' K', k' = wrapC c' ∧ sizeOf c' ≤ sizeOf c ∧ (∀ e ∈ K', e ∈ K) ∧
        (∀ self, selfHitC ar self K c = false → selfHitC ar self K' c' = false) ∧
        chainB R Γ x i keys (wrapC (knownC ar K c)) = some (wrapC (knownC ar K' c')) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K keys k' h
  cases c with
  | sset y n off z ty rest hh =>
    simp only [wrapC, knownC] at h ⊢
    simp only [chainB] at h ⊢
    split at h
    · rename_i hy
      simp only [hy, ite_true]
      split at h
      · rename_i w hw
        split at h
        · rename_i hcond
          simp only [hcond, ↓reduceIte]
          have hlt : sizeOf rest < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
          obtain ⟨c', K', h1, h2, h3, h5, h4⟩ := ih rest hlt (Known.kill y K) _ k' h
          refine ⟨c', K', h1, by simp only [Code.sset.sizeOf_spec]; omega,
            fun e he => (List.mem_filter.mp (h3 e he)).1, fun sf hs => h5 sf (by simpa [selfHitC] using hs), h4⟩
        · cases h
      · cases h
    · rename_i hy
      simp only [hy]
      cases h
      exact ⟨.sset y n off z ty rest hh, K, rfl, Nat.le_refl _, fun e he => he, fun _ hs => hs, rfl⟩
  | uset y j z rest hh =>
    simp only [wrapC, knownC] at h ⊢
    simp only [chainB] at h ⊢
    split at h
    · rename_i hy
      simp only [hy, ite_true]
      split at h
      · rename_i hcond
        simp only [hcond, ↓reduceIte]
        have hlt : sizeOf rest < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
        obtain ⟨c', K', h1, h2, h3, h5, h4⟩ := ih rest hlt (Known.kill y K) _ k' h
        refine ⟨c', K', h1, by simp only [Code.uset.sizeOf_spec]; omega,
          fun e he => (List.mem_filter.mp (h3 e he)).1, fun sf hs => h5 sf (by simpa [selfHitC] using hs), h4⟩
      · cases h
    · rename_i hy
      simp only [hy]
      cases h
      exact ⟨.uset y j z rest hh, K, rfl, Nat.le_refl _, fun e he => he, fun _ hs => hs, rfl⟩
  | jp d k =>
    obtain ⟨⟩ := d
    simp only [wrapC, knownC, chainB] at h ⊢; cases h
    exact ⟨_, K, rfl, Nat.le_refl _, fun e he => he, fun _ hs => hs, rfl⟩
  | cases cs =>
    obtain ⟨⟩ := cs
    simp only [wrapC, knownC, chainB] at h ⊢; cases h
    exact ⟨_, K, rfl, Nat.le_refl _, fun e he => he, fun _ hs => hs, rfl⟩
  | _ =>
    simp only [wrapC, knownC, chainB] at h ⊢; cases h
    exact ⟨_, K, rfl, Nat.le_refl _, fun e he => he, fun _ hs => hs, rfl⟩

/-! ## A `let` with the same value -/

theorem objSigB_rel_some {Pg Pg' : IProg} (h : PgRel Pg Pg') {f : Name} {dd : Decl .impure}
    (hs : objSigB Pg f = some dd) : ∃ dd', objSigB Pg' f = some dd' ∧ dd'.params.size = dd.params.size := by
  have := objSigB_rel h f
  rw [hs] at this
  cases e : objSigB Pg' f with
  | none => rw [e] at this; cases this
  | some dd' => rw [e] at this; simp only [Option.map_some, Option.some.injEq] at this; exact ⟨dd', rfl, this⟩

/-- The check of `let d k` from the check of `let d k'`: the same value, the rest related by the
check (`hrec`), by the initialisation chains (`hch`) and by the shape `return` (`hret`). -/
theorem chk_let_same {R : RtCtx} {Pg Pg' : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} (hPg : PgRel Pg Pg')
    (d : LetDecl .impure) (k k' : Code .impure)
    (hrec : chkB false R Pg sl Δ rt Γ k = true → chkB false R Pg' sl Δ rt Γ k' = true)
    (hch : ∀ x i k1, chainB R Γ x i List.nil k = some k1 → chkB false R Pg sl Δ rt Γ k1 = true →
      ∃ k2, chainB R Γ x i List.nil k' = some k2 ∧ chkB false R Pg' sl Δ rt Γ k2 = true)
    (hret : ∀ y, k = .return y → k' = .return y)
    (h : chkB false R Pg sl Δ rt Γ (.let d k) = true) :
    chkB false R Pg' sl Δ rt Γ (.let d k') = true := by
  unfold chkB at h ⊢
  split at h
  · rename_i f args hh heq
    rcases sl with _ | ⟨s, ps⟩
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨by rw [fapB_rel hPg]; exact h.1, hrec h.2⟩
    · simp only at h ⊢
      by_cases hfs : f = s
      · simp only [hfs, ↓reduceIte, Bool.and_eq_true] at h ⊢
        refine ⟨?_, h.2⟩
        have h1 := h.1
        split at h1
        · rename_i y
          rw [hret y rfl]
          exact h1
        · cases h1
      · simp only [hfs, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨by rw [fapB_rel hPg]; exact h.1, hrec h.2⟩
  · rename_i i args hh heq
    split
    · rename_i hc
      simp only [hc, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hrec h.2⟩
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      split at h2
      · rename_i k1 hk1
        obtain ⟨k2, e2, c2⟩ := hch _ _ _ hk1 h2
        split
        · rename_i k3 hk3
          rw [hk3] at e2; cases e2; exact c2
        · rename_i hk3
          rw [hk3] at e2; cases e2
      · cases h2
  · rename_i l heq
    split at h
    · rename_i a w hl
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hrec h.2⟩
    · split at h
      · simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, hrec h.2⟩
      · cases h
  · rename_i heq
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hrec h.2⟩
  · rename_i heq
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hrec h.2⟩
  · rename_i heq
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hrec h.2⟩
  · rename_i heq
    split at h
    · rename_i w hw
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hrec h.2⟩
    · cases h
  · rename_i heq
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hrec h.2⟩
  · rename_i f args hh heq
    split at h
    · rename_i dd hdd
      obtain ⟨dd', e', hsz⟩ := objSigB_rel_some hPg hdd
      rw [e']; simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨by rw [hsz]; exact h.1.1.1, h.1.1.2⟩, h.1.2⟩, hrec h.2⟩
    · cases h
  · cases h


/-! ## The code check -/

theorem knownLV_same (ar : Name → Option Nat) (K : KEnv) {v : LetValue .impure}
    (hv : ∀ y args, v ≠ .fvar y args) : knownLV ar K v = v := by
  cases v <;> simp_all [knownLV]

theorem extendK_same (K : KEnv) (x : FVarId) {v : LetValue .impure}
    (hv : ∀ f zs hh, v ≠ .pap f zs hh) : extendK K x v = Known.kill x K := by
  cases v <;> simp_all [extendK]

/-- **The known-call translation keeps the emitter's code check** (same runtime context). -/
theorem chk_known {R : RtCtx} {Pg Pg' : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} {self : Name} (ar : Name → Option Nat)
    (hsl : ∀ s ps, sl = some (s, ps) → s = self) (hPg : PgRel Pg Pg')
    (hrn : ∀ f n, ar f = some n → rn f = f ∧ ∀ dd, objSigB Pg f = some dd → dd.params.size = n) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K, KOK Pg Γ K →
      selfHitC ar self K c = false → chkB false R Pg sl Δ rt Γ (wrapC c) = true →
      chkB false R Pg' sl Δ rt Γ (wrapC (knownC ar K c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K hK hn h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [selfHitC, Bool.or_eq_false_iff] at hn
    simp only [wrapC, knownC] at h ⊢
    have same : KOK Pg Γ (extendK K d.fvarId d.value) →
        chkB false R Pg' sl Δ rt Γ (.let { d with value := wrapLV d.value }
          (wrapC (knownC ar (extendK K d.fvarId d.value) k))) = true := by
      intro hK'
      refine chk_let_same hPg _ _ _ (ih k hk _ hK' hn.2) ?_ ?_ h
      · intro x i k1 hc1 hk1
        obtain ⟨c', K'', rfl, hsz, hsub, hns, hc2⟩ :=
          chainB_known ar R Γ x i (sizeOf k + 1) k (Nat.lt_succ_self _) _ _ _ hc1
        exact ⟨_, hc2, ih c' (by omega) K'' (hK'.sub hsub) (hns _ hn.2) hk1⟩
      · intro y hy
        rw [wrapC_return hy]; rfl
    by_cases hfv : ∃ y args, d.value = .fvar y args
    · obtain ⟨y, args, hv⟩ := hfv
      have hext : extendK K d.fvarId d.value = Known.kill d.fvarId K := by rw [hv]; rfl
      have hKe : KOK Pg Γ (extendK K d.fvarId d.value) := by rw [hext]; exact hK.kill _
      cases hl : lookupK K y with
      | none =>
        have e : knownLV ar K d.value = d.value := by rw [hv]; simp [knownLV, hl]
        rw [e]; exact same hKe
      | some p =>
        obtain ⟨f, zs⟩ := p
        by_cases hc : (0 < args.size && ar f == some (zs.size + args.size)) = true
        · have hkv : knownLV ar K d.value = .fap f (zs ++ args) := by
            rw [hv]; simp only [knownLV, hl, hc, ↓reduceIte]
          rw [hkv]
          have hmem := lookupK_mem hl
          have hfself : f ≠ self := by
            intro e; subst e
            have h1 := hn.1
            rw [hv] at h1
            simp only [selfHitLV, hl, hc, beq_self_eq_true, Bool.true_and] at h1
            cases h1
          obtain ⟨hzs, dd, hdd⟩ := hK _ hmem
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨hrnf, hsz⟩ := hrn f _ hc.2
          simp only at hdd hzs
          rw [hrnf] at hdd
          have hsz' := hsz dd hdd
          obtain ⟨dd', hdd', hsz2⟩ := objSigB_rel_some hPg hdd
          obtain ⟨ps, hfs, hps, hlen⟩ := objSigB_some hdd'
          rw [hv] at h
          unfold chkB at h
          simp only [wrapLV, Bool.and_eq_true] at h
          obtain ⟨⟨⟨hb, -⟩, hargs⟩, hkc⟩ := h
          have hb' : rtyIs d.type .obj = true ∧ Γ d.fvarId = some .obj := by
            simpa [objBinderB] using hb
          have hfap : ∀ d' : LetDecl .impure, d'.type = d.type → d'.fvarId = d.fvarId →
              fapB Pg' Γ d' f (zs ++ args) = true := by
            intro d' ht hx
            unfold fapB; rw [hfs]
            simp only [Bool.and_eq_true, decide_eq_true_eq, ht, hx]
            refine ⟨⟨argsTyB_obj ?_ hps ?_, hb'.1⟩, hb'.2⟩
            · intro a ha
              simp only [Array.toList_append, List.mem_append] at ha
              rcases ha with ha | ha
              · exact hzs a ha
              · exact List.all_eq_true.mp hargs a ha
            · simp only [Array.size_append]; omega
          have hrec := ih k hk _ hKe hn.2 hkc
          unfold chkB
          simp only [wrapLV]
          rcases sl with _ | ⟨s, ps'⟩
          · simp only [Bool.and_eq_true]
            exact ⟨hfap _ rfl rfl, hrec⟩
          · have hfs' : f ≠ s := fun e => hfself (e ▸ hsl s ps' rfl)
            simp only [hfs', ↓reduceIte, Bool.and_eq_true]
            exact ⟨hfap _ rfl rfl, hrec⟩
        · have e : knownLV ar K d.value = d.value := by rw [hv]; simp [knownLV, hl, hc]
          rw [e]; exact same hKe
    · have hkv : knownLV ar K d.value = d.value :=
        knownLV_same ar K (fun y args e => hfv ⟨y, args, e⟩)
      rw [hkv]
      by_cases hp : ∃ f zs hh, d.value = .pap f zs hh
      · obtain ⟨f, zs, hh, hv⟩ := hp
        have h' := h
        rw [hv] at h'
        unfold chkB at h'
        simp only [wrapLV] at h'
        split at h'
        · rename_i dd hdd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          have hnew : KOK Pg Γ (extendK K d.fvarId d.value) := by
            rw [hv]
            simp only [extendK]
            by_cases hm : argsMention d.fvarId zs = true
            · simp only [hm, ↓reduceIte]; exact hK.kill _
            · simp only [hm, Bool.false_eq_true, ↓reduceIte]
              intro e he
              rcases List.mem_cons.mp he with rfl | he
              · exact ⟨fun a ha => List.all_eq_true.mp h'.1.2 a ha, dd, hdd⟩
              · exact hK.kill _ e he
          exact same hnew
        · cases h'
      · exact same (by rw [extendK_same K _ (fun f zs hh e => hp ⟨f, zs, hh, e⟩)]; exact hK.kill _)
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [selfHitC, Bool.or_eq_false_iff] at hn
    simp only [wrapC, knownC] at h ⊢
    unfold chkB at h ⊢
    simp only [FunDecl.params, FunDecl.fvarId, FunDecl.value] at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ih v hv _ (hK.killAll _) hn.1 h.1.2⟩, ih k hk _ (hK.kill _) hn.2 h.2⟩
    · cases h
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [selfHitC] at hn
    simp only [wrapC, knownC] at h ⊢
    rw [knownAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [wrapAs_eq_map] at h
    unfold chkB at h ⊢
    simp only [Cases.discr, Cases.alts, Cases.typeName] at h ⊢
    have halts : ∀ j (hj : j < alts.size),
        chkB false R Pg sl Δ rt Γ (wrapA alts[j]).getCode = true →
        chkB false R Pg' sl Δ rt Γ ((wrapA ∘ knownA ar K) alts[j]).getCode = true := by
      intro j hj hc
      simp only [Function.comp, getCode_wrapA, getCode_knownA] at hc ⊢
      have hs := sizeOf_alt_lt ⟨tn, rty, dsc, alts⟩ ⟨j, hj⟩
      simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN
      exact ih _ (by simp [Cases.alts] at hs; omega) K hK (selfHitAs_get hn j hj) hc
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, all_alts_map2 alts halts h.2⟩
      rw [tagsBelow_map (fun a => by simp [ctorTag_wrapA, ctorTag_knownA])]
      rw [tagsBelow_map (fun a => by simp [ctorTag_wrapA])] at h
      exact h.1.2
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, all_alts_map2 alts halts h.2⟩
      rw [tagsB_map (fun a => by simp [ctorTag_wrapA, ctorTag_knownA])]
      rw [tagsB_map (fun a => by simp [ctorTag_wrapA])] at h
      exact h.1.2
    · cases h
  | _ =>
    simp only [wrapC, knownC] at h ⊢
    unfold chkB at h ⊢
    exact h

end Middle.Known.Wf
