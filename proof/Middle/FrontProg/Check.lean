import Middle.FrontProg.Sim
import NaturalModel.LBEvalFuel.MachineSound
import Middle.LBoxNat.PSPasses

/-!
# The decision of `NR` and `EnvR`

`nrB k p m` decides `NR p m` on the shapes the two erasures emit (sound: `nrB_sound`; `k` bounds
the depth of the recursion). `envRB k LP LM` decides `EnvR LP LM` (`envRB_sound`): every constant
body of `LM` has an `nrB`-related body in `LP`, the inductive blocks other than `Nat` agree, the
unary `Nat` has its two constructors, `Nat.add`, `Nat.sub`, `Nat.beq` are axioms of `LM`, the bodies
are closed (`bodiesClosedB`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg

open Middle (BodiesClosed)

deriving instance DecidableEq for ConstructorBody
deriving instance DecidableEq for ProjectionBody
deriving instance DecidableEq for AllowedEliminations
deriving instance DecidableEq for OneInductiveBody
deriving instance DecidableEq for RecursivityKind
deriving instance DecidableEq for MutualInductiveBody

/-! ## Recognisers -/

def indEqB (i j : InductiveId) : Bool := i.mutualBlockName == j.mutualBlockName && i.idx == j.idx

theorem indEqB_eq {i j : InductiveId} (h : indEqB i j = true) : i = j := by
  simp only [indEqB, Bool.and_eq_true, beq_iff_eq] at h
  cases i; cases j
  simp only at h
  rw [h.1, h.2]

/-- The value of a `primInt`. -/
def primNat : PrimVal → Nat
  | ⟨.primInt, b⟩ => b.toNat

theorem prim_of_primNat {pr : PrimVal} {n : Nat} (h : primNat pr = n) :
    LBTerm.prim pr = primN n := by
  obtain ⟨t, b⟩ := pr
  cases t
  simp only [primNat] at h
  subst h
  simp [primN]

/-- The number of a unary numeral. -/
def numOf? : LBTerm → Option Nat
  | .construct ind 0 List.nil => if indEqB ind natIndP then some 0 else none
  | .app (.construct ind 1 List.nil) a => if indEqB ind natIndP then (numOf? a).map (· + 1) else none
  | _ => none

theorem numOf?_spec : ∀ {p : LBTerm} {n : Nat}, numOf? p = some n → p = numP n
  | .construct ind 0 List.nil, n, h => by
    simp only [numOf?] at h
    split at h
    · rename_i hi; cases h; rw [indEqB_eq hi]; rfl
    · cases h
  | .app (.construct ind 1 List.nil) a, n, h => by
    simp only [numOf?] at h
    split at h
    · rename_i hi
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [indEqB_eq hi, numOf?_spec hk]; rfl
    · cases h
  | .box, _, h | .bvar _, _, h | .fvar _, _, h | .lambda _ _, _, h | .letIn _ _ _, _, h
  | .const _, _, h | .case _ _ _, _, h | .proj _ _, _, h | .fix _ _, _, h | .prim _, _, h => by
    simp [numOf?] at h
  | .construct _ (_ + 1) _, _, h | .construct _ 0 (_ :: _), _, h => by simp [numOf?] at h
  | .app .box _, _, h | .app (.bvar _) _, _, h | .app (.fvar _) _, _, h | .app (.lambda _ _) _, _, h
  | .app (.letIn _ _ _) _, _, h | .app (.app _ _) _, _, h | .app (.const _) _, _, h
  | .app (.case _ _ _) _, _, h | .app (.proj _ _) _, _, h | .app (.fix _ _) _, _, h
  | .app (.prim _) _, _, h | .app (.construct _ 0 _) _, _, h
  | .app (.construct _ (_ + 2) _) _, _, h | .app (.construct _ 1 (_ :: _)) _, _, h => by
    simp [numOf?] at h

/-- `m = Nat.add mm 1`. -/
def succM? : LBTerm → Option LBTerm
  | .app (.app (.const k) mm) (.prim pr) => if k == addK && primNat pr == 1 then some mm else none
  | _ => none

theorem succM?_spec {m mm : LBTerm} (h : succM? m = some mm) :
    m = app2 ``Nat.add mm (primN 1) := by
  unfold succM? at h
  split at h
  · rename_i k mm' pr
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases h
      rw [prim_of_primNat hc.2, hc.1]; rfl
    · cases h
  · cases h

/-- The body of the `let` of `casesM`. -/
def casesBody? : LBTerm → Option (BinderName × LBTerm × LBTerm)
  | .case (bi, 0) (.app (.app (.const kb) (.bvar 0)) (.prim p0))
      (List.cons (List.nil, .app (.lambda y mb) (.app (.app (.const ks) (.bvar 0)) (.prim p1)))
        (List.cons (List.nil, mz) List.nil)) =>
    if indEqB bi boolInd && kb == beqK && ks == subK && primNat p0 == 0 && primNat p1 == 1 then
      some (y, mz, mb) else none
  | _ => none

theorem casesBody?_spec {b mz mb : LBTerm} {y : BinderName} (h : casesBody? b = some (y, mz, mb)) :
    b = .case (boolInd, 0) (app2 ``Nat.beq (.bvar 0) (primN 0))
      (List.cons (List.nil, .app (.lambda y mb) (app2 ``Nat.sub (.bvar 0) (primN 1)))
        (List.cons (List.nil, mz) List.nil)) := by
  unfold casesBody? at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      cases h
      rw [indEqB_eq h1, h2, h3, prim_of_primNat h4, prim_of_primNat h5]; rfl
    · cases h
  · cases h

/-! ## The decision of `NR` -/

mutual
/-- **The check of `NR p m`**, by recursion on the binary term, at depth at most `k`. -/
def nrB : Nat → LBTerm → LBTerm → Bool
  | 0, _, _ => false
  | k + 1, p, m => match m with
    | .box => match p with
      | .box => true
      | _ => false
    | .bvar i => match p with
      | .bvar j => i == j
      | _ => false
    | .fvar _ => false
    | .lambda na' b' => match p with
      | .lambda _ b => notLimbs na' && nrB k b b'
      | _ => false
    | .letIn _ a' b' =>
      (match p with
        | .letIn _ a b => nrB k a a' && nrB k b b'
        | _ => false) ||
      (match p, casesBody? b' with
        | .case (ind, 0) pd (List.cons (List.nil, pz) (List.cons (List.cons _ List.nil, pb) List.nil)),
          some (y, mz, mb) =>
          indEqB ind natIndP && notLimbs y && nrB k pd a' && nrB k (lbLift 1 0 pz) mz &&
            nrB k (lbLift 1 1 pb) mb
        | _, _ => false)
    | .app f' a' =>
      (match p, succM? (.app f' a') with
        | .app (.construct ind 1 List.nil) pm, some mm => indEqB ind natIndP && nrB k pm mm
        | _, _ => false) ||
      (match p with
        | .app f a => nrB k f f' && nrB k a a'
        | _ => false)
    | .const c => match p with
      | .const c' => c' == c && (RNatS c).isNone
      | _ => false
    | .construct ind c args => match p, args with
      | .construct ind' c' List.nil, List.nil =>
        indEqB ind' ind && c' == c && !(ind.mutualBlockName == natK)
      | _, _ => false
    | .case (ind, n) d' brs' => match p with
      | .case (ind', n') d brs =>
        indEqB ind' ind && n' == n && !(ind.mutualBlockName == natK) && nrB k d d' &&
          nrBB k brs brs'
      | _ => false
    | .proj pr d' => match p with
      | .proj pr' d =>
        indEqB pr'.indType pr.indType && pr'.paramCount == pr.paramCount &&
          pr'.fieldIdx == pr.fieldIdx && !(pr.indType.mutualBlockName == natK) && nrB k d d'
      | _ => false
    | .fix defs' i => match p with
      | .fix defs i' => i' == i && nrBD k defs defs'
      | _ => false
    | .prim pr => match numOf? p with
      | some n => decide (n ≤ smallMax) && primNat pr == n
      | none => false
/-- `nrB` on case branches. -/
def nrBB : Nat → List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Bool
  | 0, _, _ => false
  | _ + 1, List.nil, List.nil => true
  | k + 1, List.cons (ns, b) bs, List.cons (ns', b') bs' =>
    ns.length == ns'.length && nrB k b b' && nrBB k bs bs'
  | _ + 1, _, _ => false
/-- `nrB` on fixpoint bodies. -/
def nrBD : Nat → List (@FixDef LBTerm) → List (@FixDef LBTerm) → Bool
  | 0, _, _ => false
  | _ + 1, List.nil, List.nil => true
  | k + 1, List.cons d ds, List.cons d' ds' =>
    d.principalArgIdx == d'.principalArgIdx && nrB k d.body d'.body && nrBD k ds ds'
  | _ + 1, _, _ => false
end

/-- The branch premises of the relation `NR` at a `case`. -/
def BrsR (brs brs' : List (List BinderName × LBTerm)) : Prop :=
  brs.length = brs'.length ∧
    (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' →
      b.1.length = b'.1.length) ∧
    (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' →
      NR b.2 b'.2)

/-- The premises of the relation `NR` at a fixpoint. -/
def DefsR (ds ds' : List (@FixDef LBTerm)) : Prop :=
  ds.length = ds'.length ∧
    (∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' →
      x.principalArgIdx = x'.principalArgIdx) ∧
    (∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' → NR x.body x'.body)

theorem BrsR.cons {ns ns' : List BinderName} {b b' : LBTerm}
    {bs bs' : List (List BinderName × LBTerm)} (hl : ns.length = ns'.length) (hb : NR b b')
    (h : BrsR bs bs') : BrsR (List.cons (ns, b) bs) (List.cons (ns', b') bs') := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], ?_, ?_⟩
  · intro i x x' hx hx'
    cases i with
    | zero => simp at hx hx'; subst hx hx'; exact hl
    | succ i => exact h2 i x x' hx hx'
  · intro i x x' hx hx'
    cases i with
    | zero => simp at hx hx'; subst hx hx'; exact hb
    | succ i => exact h3 i x x' hx hx'

theorem DefsR.cons {d d' : @FixDef LBTerm} {ds ds' : List (@FixDef LBTerm)}
    (hr : d.principalArgIdx = d'.principalArgIdx) (hb : NR d.body d'.body) (h : DefsR ds ds') :
    DefsR (List.cons d ds) (List.cons d' ds') := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], ?_, ?_⟩
  · intro i x x' hx hx'
    cases i with
    | zero => simp at hx hx'; subst hx hx'; exact hr
    | succ i => exact h2 i x x' hx hx'
  · intro i x x' hx hx'
    cases i with
    | zero => simp at hx hx'; subst hx hx'; exact hb
    | succ i => exact h3 i x x' hx hx'

theorem ne_natK {ind : InductiveId} (h : (!(ind.mutualBlockName == natK)) = true) :
    ind.mutualBlockName ≠ natK := by
  simpa using h

/-- **Soundness of the check.** -/
theorem nr_sound : ∀ k : Nat,
    (∀ p m, nrB k p m = true → NR p m) ∧
    (∀ brs brs', nrBB k brs brs' = true → BrsR brs brs') ∧
    (∀ ds ds', nrBD k ds ds' = true → DefsR ds ds')
  | 0 => ⟨fun _ _ h => by simp [nrB] at h, fun _ _ h => by simp [nrBB] at h,
      fun _ _ h => by simp [nrBD] at h⟩
  | k + 1 => by
    obtain ⟨ih, ihB, ihD⟩ := nr_sound k
    refine ⟨fun p m h => ?_, fun brs brs' h => ?_, fun ds ds' h => ?_⟩
    · cases m with
      | box => cases p <;> simp [nrB] at h; exact .box
      | bvar i => cases p <;> simp [nrB] at h; subst h; exact .bvar _
      | fvar _ => simp [nrB] at h
      | lambda na' b' =>
        cases p <;> simp only [nrB, Bool.and_eq_true, reduceCtorEq] at h
        · exact .lam h.1 (ih _ _ h.2)
      | letIn nn a' b' =>
        simp only [nrB, Bool.or_eq_true] at h
        rcases h with h | h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .letIn (ih _ _ h.1) (ih _ _ h.2)
          · cases h
        · split at h
          · rename_i ind pd pz x pb y mz mb hcb
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
            rw [casesBody?_spec hcb, indEqB_eq h1]
            exact .casesNat h2 (ih _ _ h3) (ih _ _ h4) (ih _ _ h5)
          · cases h
      | app f' a' =>
        simp only [nrB, Bool.or_eq_true] at h
        rcases h with h | h
        · split at h
          · rename_i ind pm mm hs
            simp only [Bool.and_eq_true] at h
            rw [succM?_spec hs, indEqB_eq h.1]
            exact .succ (ih _ _ h.2)
          · cases h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .app (ih _ _ h.1) (ih _ _ h.2)
          · cases h
      | const c =>
        cases p <;> simp [nrB] at h
        obtain ⟨rfl, h2⟩ := h
        exact .const h2
      | construct ind c args =>
        simp only [nrB] at h
        split at h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨h1, rfl⟩, h3⟩ := h
          rw [indEqB_eq h1]
          exact .construct (ne_natK h3)
        · cases h
      | case ip d' brs' =>
        obtain ⟨ind, n⟩ := ip
        simp only [nrB] at h
        split at h
        · rename_i ind' n' d brs
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨h1, rfl⟩, h3⟩, h4⟩, h5⟩ := h
          rw [indEqB_eq h1]
          obtain ⟨hl, hbl, hbb⟩ := ihB _ _ h5
          exact .case (ne_natK h3) (ih _ _ h4) hl hbl hbb
        · cases h
      | proj pr d' =>
        simp only [nrB] at h
        split at h
        · rename_i pr' d
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
          have e : pr' = pr := by
            cases pr; cases pr'
            simp only at h1 h2 h3
            simp only [ProjectionInfo.mk.injEq]
            exact ⟨indEqB_eq h1, h2, h3⟩
          rw [e]
          exact .proj (ne_natK h4) (ih _ _ h5)
        · cases h
      | fix defs' i =>
        simp only [nrB] at h
        split at h
        · rename_i defs i'
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h2⟩ := h
          obtain ⟨hl, hr, hb⟩ := ihD _ _ h2
          exact .fix hl hr hb
        · cases h
      | prim pr =>
        simp only [nrB] at h
        split at h
        · rename_i n hn
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          rw [numOf?_spec hn, prim_of_primNat h.2]
          have : enc n = primN n := by unfold enc; rw [if_pos h.1]
          rw [← this]
          exact .num n
        · cases h
    · match brs, brs', h with
      | List.nil, List.nil, _ => exact ⟨rfl, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      | List.cons (ns, b) bs, List.cons (ns', b') bs', h =>
        simp only [nrBB, Bool.and_eq_true, beq_iff_eq] at h
        exact BrsR.cons h.1.1 (ih _ _ h.1.2) (ihB _ _ h.2)
      | List.nil, List.cons _ _, h => simp [nrBB] at h
      | List.cons _ _, List.nil, h => simp [nrBB] at h
    · match ds, ds', h with
      | List.nil, List.nil, _ => exact ⟨rfl, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      | List.cons d ds, List.cons d' ds', h =>
        simp only [nrBD, Bool.and_eq_true, beq_iff_eq] at h
        exact DefsR.cons h.1.1 (ih _ _ h.1.2) (ihD _ _ h.2)
      | List.nil, List.cons _ _, h => simp [nrBD] at h
      | List.cons _ _, List.nil, h => simp [nrBD] at h

theorem nrB_sound {k : Nat} {p m : LBTerm} (h : nrB k p m = true) : NR p m := (nr_sound k).1 p m h

/-! ## The decision of `EnvR` -/

/-- The inductive block of a kername. -/
def indView (L : GlobalDeclarations) (kn : Kername) : Option MutualInductiveBody :=
  match L.find? (·.1 == kn) with
  | some (_, .inductiveDecl mib) => some mib
  | _ => none

theorem lookupInd_eq (L : GlobalDeclarations) (i : InductiveId) :
    lookupInd L i = (indView L i.mutualBlockName).bind fun mib => (mib.bodies[i.idx]?).map (mib, ·) := by
  unfold lookupInd indView
  split <;> simp_all

/-- A constant body of the binary environment has a related body in the unary one. -/
def bodyOkB (k : Nat) (LP : GlobalDeclarations) : Kername × GlobalDecl → Bool
  | (kn, .constantDecl ⟨some b⟩) => match lookupConst LP kn with
    | some ⟨some b'⟩ => nrB k b' b
    | _ => false
  | _ => true

/-- The axiom check: no constant body. -/
def axB (L : GlobalDeclarations) (c : Kername) : Bool :=
  match lookupConst L c with
  | some ⟨some _⟩ => false
  | _ => true

/-- The unary `Nat` constructors. -/
def natCtorsB (LP : GlobalDeclarations) : Bool :=
  match lookupCtor LP natIndP 0, lookupCtor LP natIndP 1 with
  | some (mb, ob, cb), some (mb', ob', cb') =>
    mb.npars == 0 && !ob.propositional && cb.nargs == 0 && mb'.npars == 0 && !ob'.propositional &&
      cb'.nargs == 1
  | _, _ => false

/-- **The check of `EnvR LP LM`.** -/
def envRB (k : Nat) (LP LM : GlobalDeclarations) : Bool :=
  LM.all (bodyOkB k LP) &&
    (LP ++ LM).all (fun e => e.1 == natK || decide (indView LP e.1 = indView LM e.1)) &&
    natCtorsB LP && axB LM addK && axB LM subK && axB LM beqK &&
    NaturalModel.LBEvalFuel.bodiesClosedB LP && NaturalModel.LBEvalFuel.bodiesClosedB LM

theorem axB_spec {L : GlobalDeclarations} {c : Kername} (h : axB L c = true) : NoBody L c := by
  intro d hd
  unfold axB at h
  rw [hd] at h
  obtain ⟨b⟩ := d
  cases b with
  | none => rfl
  | some _ => cases h

theorem find?_mem {L : GlobalDeclarations} {kn : Kername} {e : Kername × GlobalDecl}
    (h : L.find? (·.1 == kn) = some e) : e ∈ L ∧ e.1 = kn := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem indView_none {L : GlobalDeclarations} {kn : Kername} (h : ∀ e ∈ L, e.1 ≠ kn) :
    indView L kn = none := by
  unfold indView
  rw [List.find?_eq_none.mpr (fun e he => by simpa using h e he)]

/-- **Soundness of the environment check.** -/
theorem envRB_sound {k : Nat} {LP LM : GlobalDeclarations} (h : envRB k LP LM = true) :
    EnvR LP LM := by
  simp only [envRB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hb, hi⟩, hn⟩, ha⟩, hs⟩, hq⟩, hcp⟩, hcm⟩ := h
  refine ⟨?_, ?_, ?_, ?_, axB_spec ha, axB_spec hs, axB_spec hq,
    fun kn cb b h1 h2 => NaturalModel.LBEvalFuel.bodiesClosed_of_B hcp kn cb b h1 h2,
    fun kn cb b h1 h2 => NaturalModel.LBEvalFuel.bodiesClosed_of_B hcm kn cb b h1 h2⟩
  · intro c d b hl hbd
    unfold lookupConst at hl
    split at hl
    · rename_i kn cb hf
      cases hl
      obtain ⟨hmem, hkn⟩ := find?_mem hf
      have := hb _ hmem
      simp only at hkn
      subst hkn
      obtain ⟨b0⟩ := d
      simp only at hbd
      subst hbd
      simp only [bodyOkB] at this
      cases hl' : lookupConst LP kn with
      | none => simp [hl'] at this
      | some d' =>
        obtain ⟨ob⟩ := d'
        cases ob with
        | none => simp [hl'] at this
        | some b' =>
          simp only [hl'] at this
          exact ⟨_, b', rfl, rfl, nrB_sound this⟩
    · cases hl
  · intro i hni
    rw [lookupInd_eq, lookupInd_eq]
    congr 1
    by_cases hm : ∃ e ∈ LP ++ LM, e.1 = i.mutualBlockName
    · obtain ⟨e, he, hk⟩ := hm
      have := hi e he
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with h | h
      · exact absurd (hk ▸ h) hni
      · rw [← hk]; exact h
    · push_neg at hm
      rw [indView_none (fun e he => hm e (List.mem_append_left _ he)),
        indView_none (fun e he => hm e (List.mem_append_right _ he))]
  · unfold natCtorsB at hn
    split at hn
    · rename_i mb ob cb mb' ob' cb' h0 h1
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hn
      exact ⟨mb, ob, cb, h0, hn.1.1.1.1.1, hn.1.1.1.1.2, hn.1.1.1.2⟩
    · cases hn
  · unfold natCtorsB at hn
    split at hn
    · rename_i mb ob cb mb' ob' cb' h0 h1
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hn
      exact ⟨mb', ob', cb', h1, hn.1.1.2, hn.1.2, hn.2⟩
    · cases hn

end Middle.FrontProg
