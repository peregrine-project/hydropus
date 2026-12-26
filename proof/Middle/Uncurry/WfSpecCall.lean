import Middle.Uncurry.WfSpecChk

/-!
# The code generator's check through uncurrying, with calls of specialized globals (P3)

`chk_trC`: the translation `trC P S K` with a specialization table `S` keeps the check `chkB`, on
code where it creates no refused call (`badHitC`). A saturated application of an entry with
`sp = some _` becomes `fap (specName g₂) (zs ++ args)`; the check needs an object signature of
`specName g₂` in the target program with the arity of `g₂`, a hypothesis for each entry of the
table. The entry facts `UOKC`: object arguments (an erased argument is an
object for the check, `argObjB`), the source signature of `g₂` for entries without specialization
and the target signature of `specName g₂` for the others. The facts about the
table's wrappers are hypotheses: an object signature of `g₂` for the wrappers without
specialization, object arguments for every wrapper. The condition `badHitC` flags the known calls
of `self` through `callee`, so a call of `specName g₂` inside the declaration `specName g₂` is
flagged.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (PgRel KOK finRange_all_iff all_alts_map2 wrapC_return chk_let_same
  objSigB_rel_some objSigB_some argsTyB_obj fapB_rel getCode_wrapA ctorTag_wrapA tagsBelow_map
  tagsB_map wrapAs_eq_map)
open Middle.Uncurry.Wf (trAs_eq_map getCode_trA ctorTag_trA lookupK_mem substArg_obj trLV_same
  wrapOf_sp)

namespace Middle.Uncurry.WfC

open Middle.Uncurry

/-! ## The condition -/

/-- The value is a call that the translation (with the table `S`) creates and that the check
refuses or that names `self`: a known call of `self` (of the declaration or of the specialized
global), of a builtin, or a wrapper call of `self`. -/
def badHitLV (P : LcnfProof.Impure.IProg) (S : STab) (self : Name) (K : KEnv) : LetValue .impure → Bool
  | .fvar y args =>
    match lookupK K y with
    | some e => 0 < args.size && P.arity? e.f == some (e.zs.size + args.size) &&
        (callee e.f e.sp == self || (e.sp.isNone && (P.decl? e.f).isNone))
    | none => false
  | .fap g _ _ => g == self && (wrapOf P S g).isSome
  | _ => false

mutual
/-- The translation of the code creates a call refused by `badHitLV`. -/
def badHitC (P : LcnfProof.Impure.IProg) (S : STab) (self : Name) (K : KEnv) : Code .impure → Bool
  | .let d k => badHitLV P S self K d.value || badHitC P S self (extendK P S K d.fvarId d.value) k
  | .jp (.mk x _ ps _ v) k =>
    badHitC P S self (Uncurry.killAll (ps.toList.map (·.fvarId)) K) v ||
      badHitC P S self (Uncurry.kill x K) k
  | .cases (.mk _ _ _ alts) => badHitAs P S self K alts
  | .uset x _ _ k _ => badHitC P S self (Uncurry.kill x K) k
  | .sset x _ _ _ _ k _ => badHitC P S self (Uncurry.kill x K) k
  | _ => false

def badHitAs (P : LcnfProof.Impure.IProg) (S : STab) (self : Name) (K : KEnv) : Array (Alt .impure) → Bool
  | ⟨l⟩ => badHitAl P S self K l

def badHitAl (P : LcnfProof.Impure.IProg) (S : STab) (self : Name) (K : KEnv) : List (Alt .impure) → Bool
  | [] => false
  | a :: l => badHitA P S self K a || badHitAl P S self K l

def badHitA (P : LcnfProof.Impure.IProg) (S : STab) (self : Name) (K : KEnv) : Alt .impure → Bool
  | .alt _ _ c _ => badHitC P S self K c
  | .ctorAlt _ c _ => badHitC P S self K c
  | .default c => badHitC P S self K c
end

theorem badHitA_eq (P : LcnfProof.Impure.IProg) (S : STab) (self : Name) (K : KEnv) (a : Alt .impure) :
    badHitA P S self K a = badHitC P S self K a.getCode := by
  cases a <;> rfl

theorem badHitAs_get {P : LcnfProof.Impure.IProg} {S : STab} {self : Name} {K : KEnv}
    {alts : Array (Alt .impure)} (h : badHitAs P S self K alts = false) :
    ∀ j (hj : j < alts.size), badHitC P S self K alts[j].getCode = false := by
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

/-! ## The entries -/

/-- The facts of the entries: object arguments; for an entry without specialization an object
signature of `g₂` in the source program, for the others an object signature of `specName g₂`
in the target program with the arity of `g₂`. -/
def UOKC (P : LcnfProof.Impure.IProg) (Pg Pg' : IProg) (Γ : Ctx) (K : KEnv) : Prop :=
  ∀ e ∈ K, (∀ a ∈ e.zs.toList, argObjB Γ a = true) ∧
    (e.sp = none → ∃ dd, objSigB Pg (rn e.f) = some dd) ∧
    (e.sp ≠ none → ∃ dd, objSigB Pg' (specName e.f) = some dd ∧
      ∀ n, P.arity? e.f = some n → dd.params.size = n)

theorem UOKC.sub {P : LcnfProof.Impure.IProg} {Pg Pg' : IProg} {Γ : Ctx} {K K' : KEnv}
    (h : UOKC P Pg Pg' Γ K) (hs : ∀ e ∈ K', e ∈ K) : UOKC P Pg Pg' Γ K' :=
  fun e he => h e (hs e he)

theorem UOKC.kill {P : LcnfProof.Impure.IProg} {Pg Pg' : IProg} {Γ : Ctx} {K : KEnv}
    (h : UOKC P Pg Pg' Γ K) (x : FVarId) : UOKC P Pg Pg' Γ (Uncurry.kill x K) :=
  h.sub fun _ he => (Uncurry.mem_kill.mp he).1

theorem UOKC.killAll {P : LcnfProof.Impure.IProg} {Pg Pg' : IProg} {Γ : Ctx} :
    ∀ (xs : List FVarId) {K : KEnv}, UOKC P Pg Pg' Γ K → UOKC P Pg Pg' Γ (Uncurry.killAll xs K)
  | [], _, h => h
  | x :: xs, _, h => UOKC.killAll xs (h.kill x)

/-- A wrapper with specialization names an entry of the table. -/
theorem wrapOf_mem {P : LcnfProof.Impure.IProg} {S : STab} {g : Name} {w : Wrap}
    (h : wrapOf P S g = some w) (hsp : w.sp ≠ none) : ∃ e ∈ S, e.1 = w.g₂ := by
  unfold wrapOf at h
  split at h
  · split at h
    · unfold wrapOfBody at h
      split at h
      · split at h
        · split at h
          · cases h; exact absurd rfl hsp
          · cases h
        · cases h
      · split at h
        · split at h
          · split at h
            · rename_i hf
              simp only at h
              split at h
              · cases h
                have hm := List.mem_of_find?_eq_some hf
                have hp := List.find?_some hf
                simp only [beq_iff_eq] at hp
                exact ⟨_, hm, hp⟩
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Initialisation chains -/

theorem chainB_tr (P : LcnfProof.Impure.IProg) (S : STab) (R : RtCtx) (Γ : Ctx) (x : FVarId) (i : CtorInfo) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (K : KEnv) (keys : List Nat)
      (k' : Code .impure), chainB R Γ x i keys (wrapC c) = some k' →
      ∃ c' K', k' = wrapC c' ∧ sizeOf c' ≤ sizeOf c ∧ (∀ e ∈ K', e ∈ K) ∧
        (∀ self, badHitC P S self K c = false → badHitC P S self K' c' = false) ∧
        chainB R Γ x i keys (wrapC (trC P S K c)) = some (wrapC (trC P S K' c')) := by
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


/-! ## Programs with more declarations -/

/-- The target program `Pg'` has the calls and signatures of `Pg` (it may declare more names,
such as the specialized globals; `PgRel` asks the same names). -/
structure PgSub (Pg Pg' : IProg) : Prop where
  fap : ∀ Γ d f args, fapB Pg Γ d f args = true → fapB Pg' Γ d f args = true
  obj : ∀ f dd, objSigB Pg f = some dd →
    ∃ dd', objSigB Pg' f = some dd' ∧ dd'.params.size = dd.params.size

theorem pgSub_of_rel {Pg Pg' : IProg} (h : PgRel Pg Pg') : PgSub Pg Pg' where
  fap Γ d f args hf := by rw [fapB_rel h]; exact hf
  obj _ _ hd := objSigB_rel_some h hd

/-- The check of `let d k` from the check of `let d k'`: the same value, the rest related by the
check (`hrec`), by the initialisation chains (`hch`) and by the shape `return` (`hret`). -/
theorem chk_let_sameS {R : RtCtx} {Pg Pg' : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} (hPg : PgSub Pg Pg')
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
      exact ⟨hPg.fap _ _ _ _ h.1, hrec h.2⟩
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
        exact ⟨hPg.fap _ _ _ _ h.1, hrec h.2⟩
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
      obtain ⟨dd', e', hsz⟩ := hPg.obj _ _ hdd
      rw [e']; simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨by rw [hsz]; exact h.1.1.1, h.1.1.2⟩, h.1.2⟩, hrec h.2⟩
    · cases h
  · cases h

/-! ## The code check -/

/-- The entries after a checked `let`. -/
theorem uok_extend {R : RtCtx} {Pg Pg' : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} {self : Name}
    (P : LcnfProof.Impure.IProg) (S : STab) (hsl : ∀ s ps, sl = some (s, ps) → s = self)
    (hW1 : ∀ g w, wrapOf P S g = some w → w.sp = none → ∃ dd, objSigB Pg (rn w.g₂) = some dd)
    (hW2 : ∀ g w (d : LetDecl .impure) act, wrapOf P S g = some w →
      fapB Pg Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true)
    (hS : ∀ e ∈ S, ∃ dd, objSigB Pg' (specName e.1) = some dd ∧
      ∀ n, P.arity? e.1 = some n → dd.params.size = n)
    {K : KEnv} (hK : UOKC P Pg Pg' Γ K) (d : LetDecl .impure) (k : Code .impure)
    (hb : badHitLV P S self K d.value = false)
    (h : chkB false R Pg sl Δ rt Γ (.let { d with value := wrapLV d.value } k) = true) :
    UOKC P Pg Pg' Γ (extendK P S K d.fvarId d.value) := by
  have hspec : ∀ g₂, (∃ e ∈ S, e.1 = g₂) → ∃ dd, objSigB Pg' (specName g₂) = some dd ∧
      ∀ n, P.arity? g₂ = some n → dd.params.size = n := by
    rintro g₂ ⟨e, he, rfl⟩
    exact hS e he
  have hentry : ∀ f zs sp, entryOf P S K d.value = some (f, zs, sp) →
      (∀ a ∈ zs.toList, argObjB Γ a = true) ∧ (sp = none → ∃ dd, objSigB Pg (rn f) = some dd) ∧
      (sp ≠ none → ∃ dd, objSigB Pg' (specName f) = some dd ∧
        ∀ n, P.arity? f = some n → dd.params.size = n) := by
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
        exact ⟨fun a ha => List.all_eq_true.mp h.1.2 a ha, fun _ => ⟨dd, hdd⟩,
          fun hn => absurd rfl hn⟩
      · cases h
    | fap g act hh =>
      rw [hv] at he h hb
      simp only [entryOf] at he
      split at he
      · rename_i w hw
        split at he
        · simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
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
          exact ⟨hW2 g w _ act hw hf, hW1 g w hw, fun hn => hspec _ (wrapOf_mem hw hn)⟩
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
              obtain ⟨hz, -, -⟩ := hK _ (lookupK_mem hl)
              refine ⟨?_, hW1 f0 w hw, fun hn => hspec _ (wrapOf_mem hw hn)⟩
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
        obtain ⟨hz, -, -⟩ := hK _ (lookupK_mem hl)
        split at he
        · split at he
          · split at he
            · split at he
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at he
                obtain ⟨rfl, rfl, rfl⟩ := he
                refine ⟨?_, fun hn => absurd hn (by simp), fun _ => hspec _ ?_⟩
                · intro a ha
                  simp only [Array.toList_map, List.mem_map] at ha
                  obtain ⟨b, -, rfl⟩ := ha
                  apply substArg_obj
                  intro c hc
                  simp only [Array.toList_append, List.mem_append] at hc
                  rcases hc with hc | hc
                  · exact hz c hc
                  · exact List.all_eq_true.mp h.1.2 c hc
                · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  exact ⟨_, List.mem_of_find?_eq_some hcond.2, rfl⟩
              · cases he
            · cases he
          · cases he
        · cases he
      · cases he
    | _ => rw [hv] at he; simp [entryOf] at he
  unfold extendK
  split
  · rename_i f zs sp he
    split
    · exact hK.kill _
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hentry f zs sp he
      · exact hK.kill _ e he'
  · exact hK.kill _

/-- **Uncurrying with a specialization table keeps the check `chkB`** (same runtime
context), given target signatures of the specialized globals, for a target program that
may declare more names than the source (`PgSub`). -/
theorem chk_trC {R : RtCtx} {Pg Pg' : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} {self : Name}
    (P : LcnfProof.Impure.IProg) (S : STab) (hsl : ∀ s ps, sl = some (s, ps) → s = self)
    (hPg : PgSub Pg Pg')
    (hrn : ∀ f n, (P.decl? f).isSome → P.arity? f = some n →
      rn f = f ∧ ∀ dd, objSigB Pg f = some dd → dd.params.size = n)
    (hW1 : ∀ g w, wrapOf P S g = some w → w.sp = none → ∃ dd, objSigB Pg (rn w.g₂) = some dd)
    (hW2 : ∀ g w (d : LetDecl .impure) act, wrapOf P S g = some w →
      fapB Pg Γ d g act = true →
      ∀ a ∈ (w.zs.map (substArg w.ps act.toList)).toList, argObjB Γ a = true)
    (hS : ∀ e ∈ S, ∃ dd, objSigB Pg' (specName e.1) = some dd ∧
      ∀ n, P.arity? e.1 = some n → dd.params.size = n) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ K, UOKC P Pg Pg' Γ K →
      badHitC P S self K c = false → chkB false R Pg sl Δ rt Γ (wrapC c) = true →
      chkB false R Pg' sl Δ rt Γ (wrapC (trC P S K c)) = true := by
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
    have hK' := uok_extend P S hsl hW1 hW2 hS hK d _ hn.1 h
    have same : chkB false R Pg' sl Δ rt Γ (.let { d with value := wrapLV d.value }
        (wrapC (trC P S (extendK P S K d.fvarId d.value) k))) = true := by
      refine chk_let_sameS hPg _ _ _ (ih k hk _ hK' hn.2) ?_ ?_ h
      · intro x i k1 hc1 hk1
        obtain ⟨c', K'', rfl, hsz, hsub, hns, hc2⟩ :=
          chainB_tr P S R Γ x i (sizeOf k + 1) k (Nat.lt_succ_self _) _ _ _ hc1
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
        · have hb := hn.1
          rw [hv] at hb
          simp only [badHitLV, hl, hc, Bool.true_and, Bool.or_eq_false_iff,
            beq_eq_false_iff_ne] at hb
          have hkv : trLV P K d.value = .fap (callee e0.f e0.sp) (e0.zs ++ args) := by
            rw [hv]; simp only [trLV, hl, hc, ↓reduceIte]
          rw [hkv]
          obtain ⟨hzs, hsN, hsS⟩ := hK _ (lookupK_mem hl)
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          have hsig : ∃ dd', objSigB Pg' (callee e0.f e0.sp) = some dd' ∧
              dd'.params.size = e0.zs.size + args.size := by
            cases hsp : e0.sp with
            | none =>
              obtain ⟨dd, hdd⟩ := hsN hsp
              have hdecl : (P.decl? e0.f).isSome = true := by
                cases e1 : P.decl? e0.f with
                | none => simp [hsp, e1] at hb
                | some _ => rfl
              obtain ⟨hrnf, hsz⟩ := hrn _ _ hdecl hc.2
              rw [hrnf] at hdd
              have hsz' := hsz dd hdd
              obtain ⟨dd', hdd', hsz2⟩ := hPg.obj _ _ hdd
              refine ⟨dd', by simpa [callee] using hdd', ?_⟩
              omega
            | some p =>
              obtain ⟨dd, hdd, hn'⟩ := hsS (by simp [hsp])
              exact ⟨dd, by simpa [callee] using hdd, hn' _ hc.2⟩
          obtain ⟨dd', hdd', hsz2⟩ := hsig
          obtain ⟨ps, hfs, hps, hlen⟩ := objSigB_some hdd'
          have hfself : callee e0.f e0.sp ≠ self := hb.1
          rw [hv] at h
          unfold chkB at h
          simp only [wrapLV, Bool.and_eq_true] at h
          obtain ⟨⟨⟨hb', -⟩, hargs⟩, hkc⟩ := h
          have hb'' : rtyIs d.type .obj = true ∧ Γ d.fvarId = some .obj := by
            simpa [objBinderB] using hb'
          have hfap : ∀ d' : LetDecl .impure, d'.type = d.type → d'.fvarId = d.fvarId →
              fapB Pg' Γ d' (callee e0.f e0.sp) (e0.zs ++ args) = true := by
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
          · have hfs' : callee e0.f e0.sp ≠ s := fun e => hfself (e ▸ hsl s ps' rfl)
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
        chkB false R Pg' sl Δ rt Γ ((wrapA ∘ trA P S K) alts[j]).getCode = true := by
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

end Middle.Uncurry.WfC
