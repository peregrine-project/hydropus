import Middle.Known.Wf
import Middle.M4.UncurryP

/-!
# Preservation of the emitter's code check by uncurrying (P2, `spec = false`)

`badHitC` excludes the known calls that the code generator's check would refuse or that create a self
tail call: a known call of the declaration itself, of a builtin (`Nat.beq` returns a `UInt8`,
which the check refuses at an object binder), and a wrapper call of the declaration itself. It is the instance of
`WfC.badHitC` with the empty table (`Uncurry.Wf.badHitC_nil`), and the preservation of the check
is the instance of `WfC.chk_trC`. The file also holds the lemmas about `trC P S K` that hold for
any table.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (PgRel KOK finRange_all_iff all_alts_map2 wrapC_return chk_let_same
  objSigB_rel_some objSigB_some argsTyB_obj fapB_rel getCode_wrapA ctorTag_wrapA tagsBelow_map
  tagsB_map wrapAs_eq_map)

namespace Middle.Uncurry.Wf

open Middle.Uncurry

/-! ## The condition -/

/-- The value is a call that the translation creates and the check refuses or that names
`self`: a known call of `self` or of a builtin, or a wrapper call of `self`. -/
def badHitLV (P : LcnfProof.Impure.IProg) (self : Name) (K : KEnv) : LetValue .impure → Bool
  | .fvar y args =>
    match lookupK K y with
    | some e => 0 < args.size && P.arity? e.f == some (e.zs.size + args.size) &&
        (e.f == self || (P.decl? e.f).isNone)
    | none => false
  | .fap g _ _ => g == self && (wrapOf P List.nil g).isSome
  | _ => false

mutual
/-- The translation of the code creates a call refused by `badHitLV`. -/
def badHitC (P : LcnfProof.Impure.IProg) (self : Name) (K : KEnv) : Code .impure → Bool
  | .let d k => badHitLV P self K d.value || badHitC P self (extendK P List.nil K d.fvarId d.value) k
  | .jp (.mk x _ ps _ v) k =>
    badHitC P self (Uncurry.killAll (ps.toList.map (·.fvarId)) K) v ||
      badHitC P self (Uncurry.kill x K) k
  | .cases (.mk _ _ _ alts) => badHitAs P self K alts
  | .uset x _ _ k _ => badHitC P self (Uncurry.kill x K) k
  | .sset x _ _ _ _ k _ => badHitC P self (Uncurry.kill x K) k
  | _ => false

def badHitAs (P : LcnfProof.Impure.IProg) (self : Name) (K : KEnv) : Array (Alt .impure) → Bool
  | ⟨l⟩ => badHitAl P self K l

def badHitAl (P : LcnfProof.Impure.IProg) (self : Name) (K : KEnv) : List (Alt .impure) → Bool
  | [] => false
  | a :: l => badHitA P self K a || badHitAl P self K l

def badHitA (P : LcnfProof.Impure.IProg) (self : Name) (K : KEnv) : Alt .impure → Bool
  | .alt _ _ c _ => badHitC P self K c
  | .ctorAlt _ c _ => badHitC P self K c
  | .default c => badHitC P self K c
end

theorem badHitA_eq (P : LcnfProof.Impure.IProg) (self : Name) (K : KEnv) (a : Alt .impure) :
    badHitA P self K a = badHitC P self K a.getCode := by
  cases a <;> rfl

theorem badHitAs_get {P : LcnfProof.Impure.IProg} {self : Name} {K : KEnv}
    {alts : Array (Alt .impure)} (h : badHitAs P self K alts = false) :
    ∀ j (hj : j < alts.size), badHitC P self K alts[j].getCode = false := by
  rcases alts with ⟨l⟩
  simp only [badHitAs] at h
  intro j hj
  simp only [List.getElem_toArray]
  simp only [List.size_toArray] at hj
  induction l generalizing j with
  | nil => cases hj
  | cons a l ih =>
    simp only [badHitAl, Bool.or_eq_false_iff] at h
    cases j with
    | zero => simpa [badHitA_eq] using h.1
    | succ j => exact ih h.2 j (by simp at hj; omega) (by simp at hj; omega)

/-! ## Alternatives -/

theorem trAl_eq_map (P : LcnfProof.Impure.IProg) (S : STab) (K : KEnv) :
    ∀ l : List (Alt .impure), trAl P S K l = l.map (trA P S K)
  | [] => by simp [trAl]
  | a :: l => by simp [trAl, trAl_eq_map P S K l]

theorem trAs_eq_map (P : LcnfProof.Impure.IProg) (S : STab) (K : KEnv)
    (alts : Array (Alt .impure)) : trAs P S K alts = alts.map (trA P S K) := by
  rcases alts with ⟨l⟩
  simp [trAs, trAl_eq_map]

theorem getCode_trA (P : LcnfProof.Impure.IProg) (S : STab) (K : KEnv) (a : Alt .impure) :
    (trA P S K a).getCode = trC P S K a.getCode := by
  cases a <;> rfl

theorem ctorTag_trA (P : LcnfProof.Impure.IProg) (S : STab) (K : KEnv) (a : Alt .impure) :
    ctorTag? (trA P S K a) = ctorTag? a := by
  cases a <;> rfl

/-! ## The entries -/

/-- The facts of the entries: no specialization, object arguments, an object signature. -/
def UOK (Pg : IProg) (Γ : Ctx) (K : KEnv) : Prop :=
  ∀ e ∈ K, e.sp = none ∧ (∀ a ∈ e.zs.toList, argObjB Γ a = true) ∧
    ∃ dd, objSigB Pg (rn e.f) = some dd

theorem UOK.sub {Pg : IProg} {Γ : Ctx} {K K' : KEnv} (h : UOK Pg Γ K)
    (hs : ∀ e ∈ K', e ∈ K) : UOK Pg Γ K' := fun e he => h e (hs e he)

theorem UOK.kill {Pg : IProg} {Γ : Ctx} {K : KEnv} (h : UOK Pg Γ K) (x : FVarId) :
    UOK Pg Γ (Uncurry.kill x K) :=
  h.sub fun _ he => (Uncurry.mem_kill.mp he).1

theorem UOK.killAll {Pg : IProg} {Γ : Ctx} :
    ∀ (xs : List FVarId) {K : KEnv}, UOK Pg Γ K → UOK Pg Γ (Uncurry.killAll xs K)
  | [], _, h => h
  | x :: xs, _, h => UOK.killAll xs (h.kill x)

theorem lookupK_mem {K : KEnv} {y : FVarId} {e : KE} (h : lookupK K y = some e) : e ∈ K :=
  List.mem_of_find?_eq_some h

theorem wrapOf_sp {P : LcnfProof.Impure.IProg} {g : Name} {w : Wrap}
    (h : wrapOf P List.nil g = some w) : w.sp = none := by
  unfold wrapOf at h
  split at h
  · split at h
    · unfold wrapOfBody at h
      split at h
      · split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h
      · split at h
        · split at h
          · simp at h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem substArg_obj {Γ : Ctx} {ps : List FVarId} {act : List (Arg .impure)}
    (h : ∀ a ∈ act, argObjB Γ a = true) (a : Arg .impure) :
    argObjB Γ (substArg ps act a) = true := by
  unfold substArg
  split
  · rename_i p
    cases e : symFind (ps.zip act).reverse p with
    | none => rfl
    | some b =>
      simp only [Option.getD_some]
      unfold symFind at e
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp e
      have hm := List.mem_of_find?_eq_some hx
      rw [List.mem_reverse] at hm
      exact h _ (List.of_mem_zip hm).2
  · rfl

/-! ## Initialisation chains -/

theorem chainB_tr (P : LcnfProof.Impure.IProg) (R : RtCtx) (Γ : Ctx) (x : FVarId) (i : CtorInfo) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (K : KEnv) (keys : List Nat)
      (k' : Code .impure), chainB R Γ x i keys (wrapC c) = some k' →
      ∃ c' K', k' = wrapC c' ∧ sizeOf c' ≤ sizeOf c ∧ (∀ e ∈ K', e ∈ K) ∧
        (∀ self, badHitC P self K c = false → badHitC P self K' c' = false) ∧
        chainB R Γ x i keys (wrapC (trC P List.nil K c)) = some (wrapC (trC P List.nil K' c')) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K keys k' h
  cases c with
  | sset y n off z ty rest hh =>
    simp only [wrapC, trC] at h ⊢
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
          obtain ⟨c', K', h1, h2, h3, h5, h4⟩ := ih rest hlt (Uncurry.kill y K) _ k' h
          refine ⟨c', K', h1, by simp only [Code.sset.sizeOf_spec]; omega,
            fun e he => (Uncurry.mem_kill.mp (h3 e he)).1, fun sf hs => h5 sf (by simpa [badHitC] using hs), h4⟩
        · cases h
      · cases h
    · rename_i hy
      simp only [hy]
      cases h
      exact ⟨.sset y n off z ty rest hh, K, rfl, Nat.le_refl _, fun e he => he, fun _ hs => hs, rfl⟩
  | uset y j z rest hh =>
    simp only [wrapC, trC] at h ⊢
    simp only [chainB] at h ⊢
    split at h
    · rename_i hy
      simp only [hy, ite_true]
      split at h
      · rename_i hcond
        simp only [hcond, ↓reduceIte]
        have hlt : sizeOf rest < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
        obtain ⟨c', K', h1, h2, h3, h5, h4⟩ := ih rest hlt (Uncurry.kill y K) _ k' h
        refine ⟨c', K', h1, by simp only [Code.uset.sizeOf_spec]; omega,
          fun e he => (Uncurry.mem_kill.mp (h3 e he)).1, fun sf hs => h5 sf (by simpa [badHitC] using hs), h4⟩
      · cases h
    · rename_i hy
      simp only [hy]
      cases h
      exact ⟨.uset y j z rest hh, K, rfl, Nat.le_refl _, fun e he => he, fun _ hs => hs, rfl⟩
  | jp d k =>
    obtain ⟨⟩ := d
    simp only [wrapC, trC, chainB] at h ⊢; cases h
    exact ⟨_, K, rfl, Nat.le_refl _, fun e he => he, fun _ hs => hs, rfl⟩
  | cases cs =>
    obtain ⟨⟩ := cs
    simp only [wrapC, trC, chainB] at h ⊢; cases h
    exact ⟨_, K, rfl, Nat.le_refl _, fun e he => he, fun _ hs => hs, rfl⟩
  | _ =>
    simp only [wrapC, trC, chainB] at h ⊢; cases h
    exact ⟨_, K, rfl, Nat.le_refl _, fun e he => he, fun _ hs => hs, rfl⟩


/-! ## The code check -/

theorem trLV_same (P : LcnfProof.Impure.IProg) (K : KEnv) {v : LetValue .impure}
    (hv : ∀ y args, v ≠ .fvar y args) : trLV P K v = v := by
  cases v <;> simp_all [trLV]

/-- The entries after a checked `let`. -/
theorem uok_extend {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} {self : Name}
    (P : LcnfProof.Impure.IProg) (hsl : ∀ s ps, sl = some (s, ps) → s = self)
    (hW1 : ∀ g w, wrapOf P List.nil g = some w → ∃ dd, objSigB Pg (rn w.g₂) = some dd)
    (hW2 : ∀ g w (d : LetDecl .impure) act, wrapOf P List.nil g = some w →
      fapB Pg Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true)
    {K : KEnv} (hK : UOK Pg Γ K) (d : LetDecl .impure) (k : Code .impure)
    (hb : badHitLV P self K d.value = false)
    (h : chkB false R Pg sl Δ rt Γ (.let { d with value := wrapLV d.value } k) = true) :
    UOK Pg Γ (extendK P List.nil K d.fvarId d.value) := by
  have hentry : ∀ f zs sp, entryOf P List.nil K d.value = some (f, zs, sp) →
      sp = none ∧ (∀ a ∈ zs.toList, argObjB Γ a = true) ∧ ∃ dd, objSigB Pg (rn f) = some dd := by
    intro f zs sp he
    unfold chkB at h
    cases hv : d.value with
    | pap g zs0 hh =>
      rw [hv] at he h
      simp only [entryOf, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [wrapLV] at h
      split at h
      · rename_i dd hdd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨rfl, fun a ha => List.all_eq_true.mp h.1.2 a ha, dd, hdd⟩
      · cases h
    | fap g act hh =>
      rw [hv] at he h hb
      simp only [entryOf] at he
      split at he
      · rename_i w hw
        split at he
        · simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          refine ⟨wrapOf_sp hw, ?_, hW1 g w hw⟩
          have hf : fapB Pg Γ { d with value := wrapLV (.fap g act hh) } g act = true := by
            simp only [wrapLV] at h
            rcases sl with _ | ⟨s, ps⟩
            · simp only [Bool.and_eq_true] at h; exact h.1
            · by_cases hgs : g = s
              · subst hgs
                have := hsl _ ps rfl
                subst this
                simp [badHitLV, hw] at hb
              · simp only [hgs, ↓reduceIte, Bool.and_eq_true] at h
                exact h.1
          exact hW2 g w _ act hw hf
        · cases he
      · cases he
    | fvar x args =>
      rw [hv] at he h
      simp only [wrapLV, Bool.and_eq_true] at h
      simp only [entryOf] at he
      split at he
      · rename_i y f0 zs0 hl
        split at he
        · split at he
          · rename_i w hw
            split at he
            · simp only [Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl, rfl⟩ := he
              refine ⟨wrapOf_sp hw, ?_, hW1 f0 w hw⟩
              obtain ⟨-, hz, -⟩ := hK _ (lookupK_mem hl)
              intro a ha
              simp only [Array.toList_map, List.mem_map] at ha
              obtain ⟨b, -, rfl⟩ := ha
              apply substArg_obj
              intro c hc
              simp only [Array.toList_append, List.mem_append] at hc
              rcases hc with hc | hc
              · exact hz c hc
              · exact List.all_eq_true.mp h.1.2 c hc
            · cases he
          · cases he
        · cases he
      · rename_i y f0 zs0 i0 h0 hl
        obtain ⟨hsp, -, -⟩ := hK _ (lookupK_mem hl)
        cases hsp
      · cases he
    | _ => rw [hv] at he; simp [entryOf] at he
  unfold extendK
  split
  · rename_i f zs sp he
    obtain ⟨h1, h2, h3⟩ := hentry f zs sp he
    split
    · exact hK.kill _
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨h1, h2, h3⟩
      · exact hK.kill _ e he'
  · exact hK.kill _

/-- **Uncurrying (`spec = false`) keeps the emitter's code check** (same runtime context). -/
theorem chk_tr {R : RtCtx} {Pg Pg' : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} {self : Name}
    (P : LcnfProof.Impure.IProg) (hsl : ∀ s ps, sl = some (s, ps) → s = self)
    (hPg : PgRel Pg Pg')
    (hrn : ∀ f n, (P.decl? f).isSome → P.arity? f = some n →
      rn f = f ∧ ∀ dd, objSigB Pg f = some dd → dd.params.size = n)
    (hW1 : ∀ g w, wrapOf P List.nil g = some w → ∃ dd, objSigB Pg (rn w.g₂) = some dd)
    (hW2 : ∀ g w (d : LetDecl .impure) act, wrapOf P List.nil g = some w →
      fapB Pg Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K, UOK Pg Γ K →
      badHitC P self K c = false → chkB false R Pg sl Δ rt Γ (wrapC c) = true →
      chkB false R Pg' sl Δ rt Γ (wrapC (trC P List.nil K c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN K hK hn h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [badHitC, Bool.or_eq_false_iff] at hn
    simp only [wrapC, trC] at h ⊢
    have hK' := uok_extend P hsl hW1 hW2 hK d _ hn.1 h
    have same : chkB false R Pg' sl Δ rt Γ (.let { d with value := wrapLV d.value }
        (wrapC (trC P List.nil (extendK P List.nil K d.fvarId d.value) k))) = true := by
      refine chk_let_same hPg _ _ _ (ih k hk _ hK' hn.2) ?_ ?_ h
      · intro x i k1 hc1 hk1
        obtain ⟨c', K'', rfl, hsz, hsub, hns, hc2⟩ :=
          chainB_tr P R Γ x i (sizeOf k + 1) k (Nat.lt_succ_self _) _ _ _ hc1
        exact ⟨_, hc2, ih c' (by omega) K'' (hK'.sub hsub) (hns _ hn.2) hk1⟩
      · intro y hy
        rw [wrapC_return hy]; rfl
    by_cases hfv : ∃ y args, d.value = .fvar y args
    · obtain ⟨y, args, hv⟩ := hfv
      cases hl : lookupK K y with
      | none =>
        have e : trLV P K d.value = d.value := by rw [hv]; simp [trLV, hl]
        rw [e]; exact same
      | some e0 =>
        by_cases hc : (0 < args.size && P.arity? e0.f == some (e0.zs.size + args.size)) = true
        · obtain ⟨hsp, hzs, dd, hdd⟩ := hK _ (lookupK_mem hl)
          have hkv : trLV P K d.value = .fap e0.f (e0.zs ++ args) := by
            rw [hv]; simp only [trLV, hl, hc, ↓reduceIte, hsp, callee]
          rw [hkv]
          have hb := hn.1
          rw [hv] at hb
          simp only [badHitLV, hl, hc, Bool.true_and, Bool.or_eq_false_iff,
            beq_eq_false_iff_ne] at hb
          have hfself : e0.f ≠ self := hb.1
          have hdecl : (P.decl? e0.f).isSome = true := by
            cases e1 : P.decl? e0.f with
            | none => rw [e1] at hb; simp at hb
            | some _ => rfl
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨hrnf, hsz⟩ := hrn _ _ hdecl hc.2
          rw [hrnf] at hdd
          have hsz' := hsz dd hdd
          obtain ⟨dd', hdd', hsz2⟩ := objSigB_rel_some hPg hdd
          obtain ⟨ps, hfs, hps, hlen⟩ := objSigB_some hdd'
          rw [hv] at h
          unfold chkB at h
          simp only [wrapLV, Bool.and_eq_true] at h
          obtain ⟨⟨⟨hb', -⟩, hargs⟩, hkc⟩ := h
          have hb'' : rtyIs d.type .obj = true ∧ Γ d.fvarId = some .obj := by
            simpa [objBinderB] using hb'
          have hfap : ∀ d' : LetDecl .impure, d'.type = d.type → d'.fvarId = d.fvarId →
              fapB Pg' Γ d' e0.f (e0.zs ++ args) = true := by
            intro d' ht hx
            unfold fapB; rw [hfs]
            simp only [Bool.and_eq_true, decide_eq_true_eq, ht, hx]
            refine ⟨⟨argsTyB_obj ?_ hps ?_, hb''.1⟩, hb''.2⟩
            · intro a ha
              simp only [Array.toList_append, List.mem_append] at ha
              rcases ha with ha | ha
              · exact hzs a ha
              · exact List.all_eq_true.mp hargs a ha
            · simp only [Array.size_append]; omega
          have hrec := ih k hk _ hK' hn.2 hkc
          unfold chkB
          simp only [wrapLV]
          rcases sl with _ | ⟨s, ps'⟩
          · simp only [Bool.and_eq_true]
            exact ⟨hfap _ rfl rfl, hrec⟩
          · have hfs' : e0.f ≠ s := fun e => hfself (e ▸ hsl s ps' rfl)
            simp only [hfs', ↓reduceIte, Bool.and_eq_true]
            exact ⟨hfap _ rfl rfl, hrec⟩
        · have e : trLV P K d.value = d.value := by rw [hv]; simp [trLV, hl, hc]
          rw [e]; exact same
    · rw [trLV_same P K (fun y args e => hfv ⟨y, args, e⟩)]
      exact same
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [badHitC, Bool.or_eq_false_iff] at hn
    simp only [wrapC, trC] at h ⊢
    unfold chkB at h ⊢
    simp only [FunDecl.params, FunDecl.fvarId, FunDecl.value] at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ih v hv _ (hK.killAll _) hn.1 h.1.2⟩, ih k hk _ (hK.kill _) hn.2 h.2⟩
    · cases h
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [badHitC] at hn
    simp only [wrapC, trC] at h ⊢
    rw [trAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [wrapAs_eq_map] at h
    unfold chkB at h ⊢
    simp only [Cases.discr, Cases.alts, Cases.typeName] at h ⊢
    have halts : ∀ j (hj : j < alts.size),
        chkB false R Pg sl Δ rt Γ (wrapA alts[j]).getCode = true →
        chkB false R Pg' sl Δ rt Γ ((wrapA ∘ trA P List.nil K) alts[j]).getCode = true := by
      intro j hj hc
      simp only [Function.comp, getCode_wrapA, getCode_trA] at hc ⊢
      have hs := sizeOf_alt_lt ⟨tn, rty, dsc, alts⟩ ⟨j, hj⟩
      simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN
      exact ih _ (by simp [Cases.alts] at hs; omega) K hK (badHitAs_get hn j hj) hc
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, all_alts_map2 alts halts h.2⟩
      rw [tagsBelow_map (fun a => by simp [ctorTag_wrapA, ctorTag_trA])]
      rw [tagsBelow_map (fun a => by simp [ctorTag_wrapA])] at h
      exact h.1.2
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, all_alts_map2 alts halts h.2⟩
      rw [tagsB_map (fun a => by simp [ctorTag_wrapA, ctorTag_trA])]
      rw [tagsB_map (fun a => by simp [ctorTag_wrapA])] at h
      exact h.1.2
    · cases h
  | _ =>
    simp only [wrapC, trC] at h ⊢
    unfold chkB at h ⊢
    exact h

end Middle.Uncurry.Wf
