import Middle.FrontProg.Closed.BAdd
import Middle.FrontProg.Check
import NaturalModel.Struct3.EmitTLP

/-!
# The checks of `NRB` and `EnvRB`

`nrbB T k p m` is the check `nrB` that also accepts a constant `c` of the table `T` on both sides
(the rule `bconst` of `NRB`). The table of a unary environment, `natTab LP`, holds `Nat.add` with its unary body
when `LP` declares it as `λ na. λ nb. b`. `envRBN k LP LM` checks `EnvRB (natTab LP) LP LM`:
the environment check with `nrbB`, and, when the table holds `Nat.add`, that the binary
environment declares `Nat.add` as an axiom, that the unary body is the eraser's (`AddU.addB`) and
that `LP` declares its helpers (`AddU.AddEnv`, decided by `addEnvB`). Soundness: `envRBN_sound`,
from `AddU.add_run`.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg.Closed

open Middle.FrontProg

variable {T : ImplTab} {LM : GlobalDeclarations}

open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)

/-! ## The shapes of the rules `recCase` and `recLet` of `NRB` -/

/-- The binary side of `NRB.recCase`: `case (Bool, 0) (Nat.beq md 0) [let y := Nat.sub md 1 in mb; mz]`. -/
def recCaseM? : LBTerm → Option (BinderName × LBTerm × LBTerm × LBTerm)
  | .case (bi, 0) (.app (.app (.const kb) md) (.prim p0))
      (List.cons (List.nil, .letIn y (.app (.app (.const ks) md2) (.prim p1)) mb)
        (List.cons (List.nil, mz) List.nil)) =>
    if indEqB bi boolInd && kb == beqK && ks == subK && primNat p0 == 0 && primNat p1 == 1 &&
      lbEqB md md2 then some (y, md, mz, mb) else none
  | _ => none

theorem recCaseM?_spec {m md mz mb : LBTerm} {y : BinderName} (h : recCaseM? m = some (y, md, mz, mb)) :
    m = .case (boolInd, 0) (app2 ``Nat.beq md (primN 0))
      (List.cons (List.nil, .letIn y (app2 ``Nat.sub md (primN 1)) mb) (List.cons (List.nil, mz) List.nil)) := by
  unfold recCaseM? at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
      cases h
      rw [indEqB_eq h1, h2, h3, prim_of_primNat h4, prim_of_primNat h5, ← lbEqB_sound h6]; rfl
    · cases h
  · cases h

/-- The unary fixpoint of `NRB.recLet` (`fixU`), with any binder names. -/
def fixUB : LBTerm → Bool
  | .fix (List.cons (FixDef.mk nr (.lambda nt (.case (ind, 0) (.bvar 0)
      (List.cons (List.nil, .bvar 3) (List.cons (List.cons nn List.nil,
        .app (.app (.bvar 3) (.bvar 0)) (.app (.bvar 2) (.bvar 0))) List.nil)))) 0) List.nil) 0 =>
    indEqB ind natIndP
  | _ => false

theorem fixUB_spec {F : LBTerm} (h : fixUB F = true) : ∃ nr nt nn, F = fixU nr nt nn := by
  unfold fixUB at h
  split at h
  · rename_i nr nt ind nn
    rw [indEqB_eq h]
    exact ⟨nr, nt, nn, rfl⟩
  · cases h

/-! ## The decision of `NRB` -/

mutual
/-- **The check of `NRB T LM p m`**, by recursion on the binary term, at depth at most `k`. -/
def nrbB (T : ImplTab) : Nat → LBTerm → LBTerm → Bool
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
      | .lambda _ b => notLimbs na' && nrbB T k b b'
      | _ => false
    | .letIn _ a' b' =>
      (match p with
        | .letIn _ a b => nrbB T k a a' && nrbB T k b b'
        | _ => false) ||
      (match p, casesBody? b' with
        | .case (ind, 0) pd (List.cons (List.nil, pz) (List.cons (List.cons _ List.nil, pb) List.nil)),
          some (y, mz, mb) =>
          indEqB ind natIndP && notLimbs y && nrbB T k pd a' && nrbB T k (lbLift 1 0 pz) mz &&
            nrbB T k (lbLift 1 1 pb) mb
        | _, _ => false)
    | .app f' a' =>
      (match p, succM? (.app f' a') with
        | .app (.construct ind 1 List.nil) pm, some mm => indEqB ind natIndP && nrbB T k pm mm
        | _, _ => false) ||
      (match p with
        | .app f a => nrbB T k f f' && nrbB T k a a'
        | _ => false) ||
      (match p, f' with
        | .letIn _ z (.letIn _ s1 (.app F t1)), .app (.app (.app (.const kr) .box) z') s' =>
          kr == natRecK && fixUB F && lbEqB (lbLift 1 0 (csubst .box 0 s1)) s1 &&
            lbEqB (lbLift 2 0 (csubst .box 0 (csubst .box 0 t1))) t1 && nrbB T k z z' &&
            nrbB T k (csubst .box 0 s1) s' && nrbB T k (csubst .box 0 (csubst .box 0 t1)) a'
        | _, _ => false)
    | .const c => match p with
      | .const c' => c' == c && ((RNatS c).isNone || (T c).isSome)
      | _ => false
    | .construct ind c args => match p, args with
      | .construct ind' c' List.nil, List.nil =>
        indEqB ind' ind && c' == c && !(ind.mutualBlockName == natK)
      | _, _ => false
    | .case (ind, n) d' brs' =>
      (match p with
        | .case (ind', n') d brs =>
          indEqB ind' ind && n' == n && !(ind.mutualBlockName == natK) && nrbB T k d d' &&
            nrbBB T k brs brs'
        | _ => false) ||
      (match p, recCaseM? (.case (ind, n) d' brs') with
        | .case (ind', 0) pd (List.cons (List.nil, pz) (List.cons (List.cons _ List.nil, pb) List.nil)),
          some (_, md, mz, mb) =>
          indEqB ind' natIndP && nrbB T k pd md && nrbB T k pz mz && nrbB T k pb mb
        | _, _ => false)
    | .proj pr d' => match p with
      | .proj pr' d =>
        indEqB pr'.indType pr.indType && pr'.paramCount == pr.paramCount &&
          pr'.fieldIdx == pr.fieldIdx && !(pr.indType.mutualBlockName == natK) && nrbB T k d d'
      | _ => false
    | .fix defs' i => match p with
      | .fix defs i' => i' == i && nrbBD T k defs defs'
      | _ => false
    | .prim pr => match numOf? p with
      | some n => decide (n ≤ smallMax) && primNat pr == n
      | none => false
/-- `nrB` on case branches. -/
def nrbBB (T : ImplTab) : Nat → List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Bool
  | 0, _, _ => false
  | _ + 1, List.nil, List.nil => true
  | k + 1, List.cons (ns, b) bs, List.cons (ns', b') bs' =>
    ns.length == ns'.length && nrbB T k b b' && nrbBB T k bs bs'
  | _ + 1, _, _ => false
/-- `nrB` on fixpoint bodies. -/
def nrbBD (T : ImplTab) : Nat → List (@FixDef LBTerm) → List (@FixDef LBTerm) → Bool
  | 0, _, _ => false
  | _ + 1, List.nil, List.nil => true
  | k + 1, List.cons d ds, List.cons d' ds' =>
    d.principalArgIdx == d'.principalArgIdx && nrbB T k d.body d'.body && nrbBD T k ds ds'
  | _ + 1, _, _ => false
end

/-- The branch premises of `NRB.case`. -/
def BrsRB (T : ImplTab) (LM : GlobalDeclarations) (brs brs' : List (List BinderName × LBTerm)) : Prop :=
  brs.length = brs'.length ∧
    (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' →
      b.1.length = b'.1.length) ∧
    (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' →
      NRB T LM b.2 b'.2)

/-- The fixpoint premises of `NRB.fix`. -/
def DefsRB (T : ImplTab) (LM : GlobalDeclarations) (ds ds' : List (@FixDef LBTerm)) : Prop :=
  ds.length = ds'.length ∧
    (∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' →
      x.principalArgIdx = x'.principalArgIdx) ∧
    (∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' → NRB T LM x.body x'.body)

theorem BrsRB.cons {ns ns' : List BinderName} {b b' : LBTerm}
    {bs bs' : List (List BinderName × LBTerm)} (hl : ns.length = ns'.length) (hb : NRB T LM b b')
    (h : BrsRB T LM bs bs') : BrsRB T LM (List.cons (ns, b) bs) (List.cons (ns', b') bs') := by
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

theorem DefsRB.cons {d d' : @FixDef LBTerm} {ds ds' : List (@FixDef LBTerm)}
    (hr : d.principalArgIdx = d'.principalArgIdx) (hb : NRB T LM d.body d'.body) (h : DefsRB T LM ds ds') :
    DefsRB T LM (List.cons d ds) (List.cons d' ds') := by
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

theorem ne_natKB {ind : InductiveId} (h : (!(ind.mutualBlockName == natK)) = true) :
    ind.mutualBlockName ≠ natK := by
  simpa using h

/-- **Soundness of the check.** -/
theorem nrb_sound : ∀ k : Nat,
    (∀ p m, nrbB T k p m = true → NRB T LM p m) ∧
    (∀ brs brs', nrbBB T k brs brs' = true → BrsRB T LM brs brs') ∧
    (∀ ds ds', nrbBD T k ds ds' = true → DefsRB T LM ds ds')
  | 0 => ⟨fun _ _ h => by simp [nrbB] at h, fun _ _ h => by simp [nrbBB] at h,
      fun _ _ h => by simp [nrbBD] at h⟩
  | k + 1 => by
    obtain ⟨ih, ihB, ihD⟩ := nrb_sound k
    refine ⟨fun p m h => ?_, fun brs brs' h => ?_, fun ds ds' h => ?_⟩
    · cases m with
      | box => cases p <;> simp [nrbB] at h; exact .box
      | bvar i => cases p <;> simp [nrbB] at h; subst h; exact .bvar _
      | fvar _ => simp [nrbB] at h
      | lambda na' b' =>
        cases p <;> simp only [nrbB, Bool.and_eq_true, reduceCtorEq] at h
        · exact .lam h.1 (ih _ _ h.2)
      | letIn nn a' b' =>
        simp only [nrbB, Bool.or_eq_true] at h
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
        simp only [nrbB, Bool.or_eq_true] at h
        rcases h with (h | h) | h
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
        · split at h
          · rename_i na z nb s1 F t1 kr z' s'
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
            obtain ⟨nr, nt, nn, rfl⟩ := fixUB_spec h2
            subst h1
            have e3 := lbEqB_sound h3
            have e4 := lbEqB_sound h4
            rw [← e3, ← e4]
            exact .recLet (ih _ _ h5) (ih _ _ h6) (ih _ _ h7)
          · cases h
      | const c =>
        cases p <;> simp [nrbB] at h
        obtain ⟨e, h2⟩ := h
        rw [e]
        cases hR : RNatS c with
        | none => exact .const hR
        | some _ =>
          rw [hR] at h2
          simp at h2
          exact .bconst (by rw [hR]; simp) (by simpa using h2)
      | construct ind c args =>
        simp only [nrbB] at h
        split at h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨h1, rfl⟩, h3⟩ := h
          rw [indEqB_eq h1]
          exact .construct (ne_natKB h3)
        · cases h
      | case ip d' brs' =>
        obtain ⟨ind, n⟩ := ip
        simp only [nrbB, Bool.or_eq_true] at h
        rcases h with h | h
        · split at h
          · rename_i ind' n' d brs
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨⟨h1, rfl⟩, h3⟩, h4⟩, h5⟩ := h
            rw [indEqB_eq h1]
            obtain ⟨hl, hbl, hbb⟩ := ihB _ _ h5
            exact .case (ne_natKB h3) (ih _ _ h4) hl hbl hbb
          · cases h
        · split at h
          · rename_i ind' pd pz x pb y md mz mb hrc
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
            rw [recCaseM?_spec hrc, indEqB_eq h1]
            exact .recCase (ih _ _ h2) (ih _ _ h3) (ih _ _ h4)
          · cases h
      | proj pr d' =>
        simp only [nrbB] at h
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
          exact .proj (ne_natKB h4) (ih _ _ h5)
        · cases h
      | fix defs' i =>
        simp only [nrbB] at h
        split at h
        · rename_i defs i'
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h2⟩ := h
          obtain ⟨hl, hr, hb⟩ := ihD _ _ h2
          exact .fix hl hr hb
        · cases h
      | prim pr =>
        simp only [nrbB] at h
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
        simp only [nrbBB, Bool.and_eq_true, beq_iff_eq] at h
        exact BrsRB.cons h.1.1 (ih _ _ h.1.2) (ihB _ _ h.2)
      | List.nil, List.cons _ _, h => simp [nrbBB] at h
      | List.cons _ _, List.nil, h => simp [nrbBB] at h
    · match ds, ds', h with
      | List.nil, List.nil, _ => exact ⟨rfl, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      | List.cons d ds, List.cons d' ds', h =>
        simp only [nrbBD, Bool.and_eq_true, beq_iff_eq] at h
        exact DefsRB.cons h.1.1 (ih _ _ h.1.2) (ihD _ _ h.2)
      | List.nil, List.cons _ _, h => simp [nrbBD] at h
      | List.cons _ _, List.nil, h => simp [nrbBD] at h

theorem nrbB_sound {k : Nat} {p m : LBTerm} (h : nrbB T k p m = true) : NRB T LM p m :=
  (nrb_sound k).1 p m h

/-! ## The table of the unary environment -/

/-- **The table of builtins of a unary environment**: `Nat.add` with its unary body, when `LP`
declares it under two binders. -/
def natTab (LP : GlobalDeclarations) : ImplTab := fun c =>
  if c == addK then
    match lookupConst LP addK with
    | some ⟨some (.lambda na (.lambda nb b))⟩ => some (na, nb, b)
    | _ => none
  else none

theorem natTab_some {LP : GlobalDeclarations} {c : Kername} {na nb : BinderName} {b : LBTerm}
    (h : natTab LP c = some (na, nb, b)) :
    c = addK ∧ lookupConst LP addK = some ⟨some (.lambda na (.lambda nb b))⟩ := by
  unfold natTab at h
  split at h
  · rename_i hc
    have e := NaturalModel.Struct3.ParBox.kername_eq_of_beq _ _ hc
    subst e
    refine ⟨rfl, ?_⟩
    split at h
    · rename_i na' nb' b' hl
      cases h
      exact hl
    · cases h
  · cases h

theorem natTab_isSome {LP : GlobalDeclarations} {c : Kername} (h : (natTab LP c).isSome = true) :
    ∃ na nb b, natTab LP c = some (na, nb, b) := by
  obtain ⟨⟨na, nb, b⟩, e⟩ := Option.isSome_iff_exists.mp h
  exact ⟨na, nb, b, e⟩

/-- A constant body of the binary environment has a related body in the unary one. -/
def bodyOkBB (T : ImplTab) (k : Nat) (LP : GlobalDeclarations) : Kername × GlobalDecl → Bool
  | (kn, .constantDecl ⟨some b⟩) => match lookupConst LP kn with
    | some ⟨some b'⟩ => nrbB T k b' b
    | _ => false
  | _ => true

/-- `L` declares `c` as an axiom. -/
def axDeclB (L : GlobalDeclarations) (c : Kername) : Bool :=
  match lookupConst L c with
  | some ⟨none⟩ => true
  | _ => false

theorem axDecl_of_B {L : GlobalDeclarations} {c : Kername} (h : axDeclB L c = true) :
    lookupConst L c = some ⟨none⟩ := by
  unfold axDeclB at h
  split at h
  · rename_i hl; exact hl
  · cases h

open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)

/-- A constant body, compared with an expected one. -/
def bodyEqB (L : GlobalDeclarations) (c : Kername) (b : LBTerm) : Bool :=
  match lookupConst L c with
  | some ⟨some b'⟩ => lbEqB b' b
  | _ => false

theorem bodyEq_of_B {L : GlobalDeclarations} {c : Kername} {b : LBTerm} (h : bodyEqB L c b = true) :
    lookupConst L c = some ⟨some b⟩ := by
  unfold bodyEqB at h
  split at h
  · rename_i b' hl
    rw [hl, lbEqB_sound h]
  · cases h

/-- `AddU.AddEnv`, decided. -/
def addEnvB (L : GlobalDeclarations) : Bool :=
  bodyEqB L AddU.kAddF AddU.fBody && bodyEqB L AddU.kAddM AddU.mBody &&
    bodyEqB L AddU.kBrecOn AddU.brecOnBody && bodyEqB L AddU.kGo AddU.goBody &&
    (match lookupCtor L AddU.ppInd 0 with
      | some (mb, ob, cb) => mb.npars == 2 && !ob.propositional && cb.nargs == 2
      | none => false) &&
    (lookupCtor L AddU.puInd 0).isSome && natCtorsB L

theorem addEnv_of_B {L : GlobalDeclarations} (h : addEnvB L = true) : AddU.AddEnv L := by
  simp only [addEnvB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hf, hm⟩, hb⟩, hg⟩, hpp⟩, hpu⟩, hn⟩ := h
  refine ⟨bodyEq_of_B hf, bodyEq_of_B hm, bodyEq_of_B hb, bodyEq_of_B hg, ?_, ?_, ?_, ?_⟩
  · split at hpp
    · rename_i mb ob cb hl
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpp
      exact ⟨mb, ob, cb, hl, hpp.1.1, hpp.1.2, hpp.2⟩
    · cases hpp
  · obtain ⟨⟨mb, ob, cb⟩, e⟩ := Option.isSome_iff_exists.mp hpu
    exact ⟨mb, ob, cb, e⟩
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

/-- The builtins of the table: `Nat.add` an axiom of `LM`, its unary body the eraser's, its helpers
declared. -/
def implB (LP LM : GlobalDeclarations) : Bool :=
  match natTab LP addK with
  | none => true
  | some (_, _, b) => axDeclB LM addK && lbEqB b AddU.addB && addEnvB LP

/-- `LP` declares `Nat.rec` with the body `uRecBody`. -/
def recUB (LP : GlobalDeclarations) : Bool :=
  match lookupConst LP natRecK with
  | some ⟨some b⟩ => lbEqB b uRecBody
  | _ => false

theorem recU_of_B {LP : GlobalDeclarations} (h : recUB LP = true) :
    lookupConst LP natRecK = some ⟨some uRecBody⟩ := by
  unfold recUB at h
  split at h
  · rename_i b hl; rw [hl, lbEqB_sound h]
  · cases h

/-- The declaration of the unary `Nat.rec` that the checks add to the unary environment. -/
def recExt : GlobalDeclarations := List.cons (natRecK, .constantDecl ⟨some uRecBody⟩) List.nil

/-- **The check of `EnvRB (natTab LP) LP LM`.** -/
def envRBN (k : Nat) (LP LM : GlobalDeclarations) : Bool :=
  LM.all (bodyOkBB (natTab LP) k LP) &&
    (LP ++ LM).all (fun e => e.1 == natK || decide (indView LP e.1 = indView LM e.1)) &&
    natCtorsB LP && axB LM addK && axB LM subK && axB LM beqK &&
    NaturalModel.LBEvalFuel.bodiesClosedB LP && NaturalModel.LBEvalFuel.bodiesClosedB LM &&
    implB LP LM && recUB LP

/-- **Soundness of the environment check.** -/
theorem envRBN_sound {k : Nat} {LP LM : GlobalDeclarations} (h : envRBN k LP LM = true) :
    EnvRB (natTab LP) LP LM := by
  simp only [envRBN, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hi⟩, hn⟩, ha⟩, hs⟩, hq⟩, hcp⟩, hcm⟩, himp⟩, hru⟩ := h
  have himpl : ∀ c, (natTab LP c).isSome = true →
      c = addK ∧ ∃ na nb b, natTab LP addK = some (na, nb, b) ∧ lookupConst LM addK = some ⟨none⟩ ∧
        b = AddU.addB ∧ AddU.AddEnv LP := by
    intro c hc
    obtain ⟨na, nb, b, e⟩ := natTab_isSome hc
    obtain ⟨rfl, -⟩ := natTab_some e
    refine ⟨rfl, na, nb, b, e, ?_⟩
    unfold implB at himp
    rw [e] at himp
    simp only [Bool.and_eq_true] at himp
    exact ⟨axDecl_of_B himp.1.1, lbEqB_sound himp.1.2, addEnv_of_B himp.2⟩
  refine ⟨?_, ?_, ?_, ?_, axB_spec ha, axB_spec hs, axB_spec hq,
    fun kn cb b h1 h2 => NaturalModel.LBEvalFuel.bodiesClosed_of_B hcp kn cb b h1 h2,
    fun kn cb b h1 h2 => NaturalModel.LBEvalFuel.bodiesClosed_of_B hcm kn cb b h1 h2, ?_, ?_, ?_,
    recU_of_B hru⟩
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
      simp only [bodyOkBB] at this
      cases hl' : lookupConst LP kn with
      | none => simp [hl'] at this
      | some d' =>
        obtain ⟨ob⟩ := d'
        cases ob with
        | none => simp [hl'] at this
        | some b' =>
          simp only [hl'] at this
          exact ⟨_, b', rfl, rfl, nrbB_sound this⟩
    · cases hl
  · intro i x hni hx
    have heq : lookupInd LP i = lookupInd LM i := by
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
    rw [heq]
    exact hx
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
  · intro c hc
    obtain ⟨rfl, -, -, -, -, hax, -, -⟩ := himpl c hc
    exact hax
  · intro c hc
    obtain ⟨rfl, na, nb, b, e, -, rfl, hA⟩ := himpl c hc
    refine ⟨opAdd, rfl, rnatS_add, ?_⟩
    intro na' nb' b' x y e'
    rw [e] at e'
    cases e'
    exact ⟨AddU.add_run hA x y, evS_enc_self (x + y)⟩
  · intro c na nb b e
    obtain ⟨rfl, hl⟩ := natTab_some e
    exact ⟨_, hl, .inl rfl⟩

end Middle.FrontProg.Closed
