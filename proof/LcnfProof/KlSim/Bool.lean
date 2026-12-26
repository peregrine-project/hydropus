import LcnfProof.KlSim.Builtin
import Asm.Nat.Enc

/-!
# `Bool` results of builtins and the check with `caseB`

The builtins with a `Bool` result (`boolOp`: `Nat.beq`, `Nat.ble`) and with a `Decidable` result
(`decOp`: `Nat.decEq`) compute, on unary numerals, the λ□ values `boolT b` and `decT b`
(`callOK_boolRes`): their `PrimRunV` gives a value related to LCNF's `boolV b` (`decV b`), and
the constructor table `BoolCn` (decided by `boolCnB` over the constructors of the λ□
environment) makes that value `boolT b` (`decT b`). These heads form the table `BH` of the rule
`caseB` (`Check.lean`); `klCheckNBool` is `klCheckN` with the entries and the root checked by
`chkG` with the rules of the `Bool` rules and that table.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof Erasure Erasure.FromLCNF LcnfProof.Sim AsmNat

/-! ## `==` on kernel names is equality -/

theorem modPath_eq_of_beq : ∀ {a b : ModPath}, instBEqModPath.beq a b = true → a = b := by
  intro a
  induction a with
  | MPfile d => intro b h; cases b <;> simp [instBEqModPath.beq] at h ⊢; exact h
  | MPdot m i ih => intro b h; cases b <;> simp [instBEqModPath.beq] at h ⊢; exact ⟨ih h.1, h.2⟩

theorem kername_eq_of_beq {a b : Kername} (h : (a == b) = true) : a = b := by
  obtain ⟨m, i⟩ := a
  obtain ⟨m', i'⟩ := b
  change instBEqKername.beq _ _ = true at h
  simp [instBEqKername.beq] at h
  obtain ⟨h1, h2⟩ := h
  rw [modPath_eq_of_beq h1, h2]

/-! ## The constructors of the λ□ environment -/

/-- The constructors `(ind, c)` of the inductives of `lenv`. -/
def ctorsOf (lenv : GlobalDeclarations) : List (InductiveId × Nat) :=
  lenv.flatMap fun e => match e.2 with
    | .inductiveDecl mib =>
      (List.range mib.bodies.length).flatMap fun i =>
        match mib.bodies[i]? with
        | some oib => (List.range oib.ctors.length).map fun c => (⟨e.1, i⟩, c)
        | none => List.nil
    | _ => List.nil

theorem mem_ctorsOf {lenv : GlobalDeclarations} {ind : InductiveId} {c : Nat}
    (h : (lookupCtor lenv ind c).isSome = true) : (ind, c) ∈ ctorsOf lenv := by
  unfold lookupCtor lookupInd at h
  split at h
  · rename_i kn mib hf
    have hm := List.mem_of_find?_eq_some hf
    have h0 := List.find?_some hf
    have hk : kn = ind.mutualBlockName := kername_eq_of_beq h0
    cases hb : mib.bodies[ind.idx]? with
    | none => simp [hb] at h
    | some oib =>
      cases hc : oib.ctors[c]? with
      | none => simp [hb, hc] at h
      | some cb =>
        unfold ctorsOf
        refine List.mem_flatMap.mpr ⟨_, hm, ?_⟩
        simp only
        refine List.mem_flatMap.mpr ⟨ind.idx, List.mem_range.mpr ?_, ?_⟩
        · exact (List.getElem?_eq_some_iff.mp hb).1
        · rw [hb]
          refine List.mem_map.mpr ⟨c, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hc).1, ?_⟩
          rw [hk]
  · simp at h

/-! ## The constructors of `Bool` and `Decidable` -/

/-- The two λ□ values of `Bool`. -/
def boolVals : List LBTerm := List.cons (boolT false) (List.cons (boolT true) List.nil)

/-- The two λ□ values of `Decidable` results. -/
def decVals : List LBTerm := List.cons (decT false) (List.cons (decT true) List.nil)

/-- The constructors of `Bool` and `Decidable` in the table of the two programs: a λ□
constructor of the environment named `Bool.false`, `Bool.true`, `Decidable.intro` is that of
`boolInd`, `decInd`, with LCNF arities `(0, 0)`, `(0, 0)`, `(1, 2)`. -/
def BoolCn (T : Tab) : Prop :=
  (∀ ind c, (lookupCtor T.lenv ind c).isSome = true → T.cn ind c = some ``Bool.false →
    ind = boolInd ∧ c = 0) ∧
  (∀ ind c, (lookupCtor T.lenv ind c).isSome = true → T.cn ind c = some ``Bool.true →
    ind = boolInd ∧ c = 1) ∧
  (∀ ind c, (lookupCtor T.lenv ind c).isSome = true → T.cn ind c = some ``Decidable.intro →
    ind = decInd ∧ c = 0) ∧
  T.P.ctor? ``Bool.false = some (0, 0) ∧ T.P.ctor? ``Bool.true = some (0, 0) ∧
  T.P.ctor? ``Decidable.intro = some (1, 2)

/-- The decision of `BoolCn`. -/
def boolCnB (T : Tab) : Bool :=
  (ctorsOf T.lenv).all (fun p =>
    (!(T.cn p.1 p.2 == some ``Bool.false) || (iidEq p.1 boolInd && p.2 == 0)) &&
    (!(T.cn p.1 p.2 == some ``Bool.true) || (iidEq p.1 boolInd && p.2 == 1)) &&
    (!(T.cn p.1 p.2 == some ``Decidable.intro) || (iidEq p.1 decInd && p.2 == 0))) &&
  T.P.ctor? ``Bool.false == some (0, 0) && T.P.ctor? ``Bool.true == some (0, 0) &&
  T.P.ctor? ``Decidable.intro == some (1, 2)

theorem boolCnB_sound {T : Tab} (h : boolCnB T = true) : BoolCn T := by
  unfold boolCnB at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have g : ∀ ind c, (lookupCtor T.lenv ind c).isSome = true → _ := fun ind c hl => h1 _ (mem_ctorsOf hl)
  refine ⟨fun ind c hl hc => ?_, fun ind c hl hc => ?_, fun ind c hl hc => ?_, h2, h3, h4⟩
  · have := (g ind c hl).1.1
    simp only [hc, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      beq_iff_eq] at this
    exact ⟨iidEq_sound this.1, this.2⟩
  · have := (g ind c hl).1.2
    simp only [hc, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      beq_iff_eq] at this
    exact ⟨iidEq_sound this.1, this.2⟩
  · have := (g ind c hl).2
    simp only [hc, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      beq_iff_eq] at this
    exact ⟨iidEq_sound this.1, this.2⟩

/-- A λ□ value related to LCNF's `◾` is `□`. -/
theorem vrel_erased {T : Tab} {v : LBTerm} (h : VRelE T v .erased) : v = .box := by
  cases h with
  | box => rfl

/-- **A λ□ value related to LCNF's `Bool` value `boolV b` is `boolT b`.** -/
theorem vrel_boolV {T : Tab} (hB : BoolCn T) {v : LBTerm} {b : Bool} (h : VRelE T v (boolV b)) :
    v = boolT b := by
  obtain ⟨hf, ht, -, hpf, hpt, -⟩ := hB
  cases b
  · unfold boolV at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h with
    | ctor _ hc _ _ hP hl _ _ _ hlen _ _ =>
      obtain ⟨rfl, rfl⟩ := hf _ _ (by rw [hl]; rfl) hc
      rw [hpf] at hP
      cases hP
      rw [List.length_eq_zero_iff.mp hlen]
      rfl
  · unfold boolV at h
    simp only [↓reduceIte] at h
    cases h with
    | ctor _ hc _ _ hP hl _ _ _ hlen _ _ =>
      obtain ⟨rfl, rfl⟩ := ht _ _ (by rw [hl]; rfl) hc
      rw [hpt] at hP
      cases hP
      rw [List.length_eq_zero_iff.mp hlen]
      rfl

/-- **A λ□ value related to LCNF's `decV b` is `decT b`.** -/
theorem vrel_decV {T : Tab} (hB : BoolCn T) {v : LBTerm} {b : Bool} (h : VRelE T v (decV b)) :
    v = decT b := by
  have hB' := hB
  obtain ⟨-, -, hd, -, -, hpd⟩ := hB
  unfold decV at h
  cases h with
  | ctor _ hc _ _ hP hl _ _ _ hlen hrel _ =>
    obtain ⟨rfl, rfl⟩ := hd _ _ (by rw [hl]; rfl) hc
    rw [hpd] at hP
    cases hP
    cases hrel with
    | cons h1 hrel =>
      cases hrel with
      | cons h2 hrel =>
        cases hrel with
        | cons h3 hrel =>
          cases hrel with
          | nil =>
            rw [vrel_erased h1, vrel_boolV hB' h2, vrel_erased h3]
            rfl

/-- **`callOK_boolRes`**: the constant of a `boolOp` builtin on numerals evaluates to `boolT b`
only, that of a `decOp` builtin to `decT b` only, from the hypothesis `PrimRunV` that gives the
builtin's `CallOK` (`callOK_primV`) and the constructor table `BoolCn`. -/
theorem callOK_boolRes {T : Tab} {kn : Kername} {op : Nat → Nat → Bool} (hB : BoolCn T) :
    (PrimRunV T kn (fun a b => boolV (op a b)) → HeadVals T kn boolVals) ∧
    (PrimRunV T kn (fun a b => decV (op a b)) → HeadVals T kn decVals) := by
  refine ⟨fun hr x y r hev => ?_, fun hr x y r hev => ?_⟩
  · obtain ⟨r', h1, h2⟩ := hr x y
    rw [Test.LBEval.deterministic hev h1, vrel_boolV hB h2]
    cases op x y <;> simp [boolVals]
  · obtain ⟨r', h1, h2⟩ := hr x y
    rw [Test.LBEval.deterministic hev h1, vrel_decV hB h2]
    cases op x y <;> simp [decVals]

/-! ## The check with the rules of the `Bool` rules -/

/-- The heads of the builtins with a `Bool` or `Decidable` result, with their values. -/
def boolHeads (bs : List BEntry) : List (Kername × List LBTerm) :=
  bs.filterMap fun e =>
    if (boolOp e.g).isSome then some (e.kn, boolVals)
    else if (decOp e.g).isSome then some (e.kn, decVals) else none

/-- The heads of the builtin `Nat.add` (the rule `natAddZero`). -/
def addHeads (bs : List BEntry) : List Kername :=
  bs.filterMap fun e => if e.g == ``Nat.add then some e.kn else none

theorem addHeads_sound {T : Tab} {pk : Kername → Name → Bool} {bs : List BEntry}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun T.lenv T.iid kn op)
    (hp : primsB T pk bs = true) : AddHeads T (addHeads bs) := by
  intro kn hkn x y
  unfold addHeads at hkn
  obtain ⟨b, hb, hbe⟩ := List.mem_filterMap.mp hkn
  have h1 := List.all_eq_true.mp hp b hb
  simp only [Bool.and_eq_true] at h1
  split at hbe
  · rename_i hg
    cases hbe
    have hg' : b.g = ``Nat.add := by simpa using hg
    have hop : binOp b.g = some (· + ·) := by rw [hg']; rfl
    exact hpk _ _ _ h1.2 hop x y
  · cases hbe

/-- `planRound` with `entryBG` (the rules of the `Bool` rules and the heads `BH`). -/
def planRoundG (T : Tab) (cinv : Name → Option (InductiveId × Nat))
    (BH : List (Kername × List LBTerm)) (AH : List Kername) (fuel : Nat) (C0 : List (LBTerm × Name × Bool × List Bool)) :
    List Entry → List Entry → List Entry → List Entry × List Entry
  | acc, rej, List.nil => (acc, rej.reverse)
  | acc, rej, e :: es =>
    if acc.any (·.g == e.g) then planRoundG T cinv BH AH fuel C0 acc rej es
    else if entryBG T cinv BH AH true fuel (C0 ++ acc.map Entry.call) e then
      planRoundG T cinv BH AH fuel C0 (acc ++ List.cons e List.nil) rej es
    else planRoundG T cinv BH AH fuel C0 acc (e :: rej) es

/-- `planEntries` with `planRoundG`. -/
def planEntriesG (T : Tab) (cinv : Name → Option (InductiveId × Nat))
    (BH : List (Kername × List LBTerm)) (AH : List Kername) (fuel : Nat) (C0 : List (LBTerm × Name × Bool × List Bool)) :
    Nat → List Entry → List Entry → Option (List Name) → List Entry × List Entry
  | 0, acc, rest, _ => (acc, rest)
  | r + 1, acc, rest, newN =>
    let (cand, wait) := rest.partition fun e => match newN with
      | none => true
      | some ns => (declCalls T.P e.g).any fun g => ns.contains g
    let (acc', rej) := planRoundG T cinv BH AH fuel C0 acc List.nil cand
    if acc'.length == acc.length then (acc', rej ++ wait)
    else planEntriesG T cinv BH AH fuel C0 r acc' (rej ++ wait) (some ((acc'.drop acc.length).map (·.g)))

/-- `mkPlanN` with the entries tested by `entryBG` with the heads `boolHeads bs` (the plan is a
search; `klCheckNBool` checks it). -/
def mkPlanNBool (lenv : GlobalDeclarations) (Q : Prog) (iid : InductiveId) (comps : List Component)
    (bs : List BEntry) (hs : List HEntry) (fuel : Nat) : Plan :=
  let cn := cnOf lenv
  let cinv := cinvOf lenv
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩
  let cands := candidates lenv comps
  let (es, rest) := planEntriesG T cinv (boolHeads bs) (addHeads bs) fuel (bs.map BEntry.call ++ hs.map HEntry.call)
    (cands.length + 1) List.nil cands none
  let rejected := (rest.map (·.g)).filter fun g => !(es.any (·.g == g))
  ⟨cn, cinv, es, rejected.eraseDups⟩

/-- `rootB` with `chkG`: the rules of the `Bool` rules and the heads `BH`. -/
def rootBG (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (BH : List (Kername × List LBTerm))
    (AH : List Kername) (fuel : Nat) (C : List (LBTerm × Name × Bool × List Bool)) (tb : LBTerm) (f : Name) : Bool :=
  match T.P.decl? f with
  | some d =>
    d.params.isEmpty &&
      match d.value with
      | .code body => chkG { T with ty := T.tyd f } C cinv BH AH true fuel true List.nil List.nil List.nil tb body
      | .extern _ => false
  | none => false

/-- **The root**, as `root_sim`, with the rules of the `Bool` rules. -/
theorem root_simG {T : Tab} (hN : NatOK T) {cinv : Name → Option (InductiveId × Nat)}
    {BH : List (Kername × List LBTerm)} (hBH : ∀ e ∈ BH, HeadVals T e.1 e.2) {AH : List Kername}
    (hAH : AddHeads T AH) {fuel : Nat}
    {C : List (LBTerm × Name × Bool × List Bool)} {tb : LBTerm} {f : Name}
    (h : rootBG T cinv BH AH fuel C tb f = true) (hC : ∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2)
    {n : Nat} (hev : LBEval defaultFlags T.lenv tb (LM.Init.numL T.iid n)) :
    ∃ k, evalDecl T.P k f = .ok (.nat n) := by
  unfold rootBG at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true] at h
    obtain ⟨hp, h⟩ := h
    split at h
    · rename_i body hv
      have hE := chkG_sound (T := { T with ty := T.tyd f }) hBH hAH _ _ _ _ _ _ _ h
      have hI : Inv { T with ty := T.tyd f } List.nil List.nil List.nil List.nil := ⟨by simp, by simp⟩
      have hθ : ClosedS List.nil := fun _ _ h => by simp [tfind] at h
      obtain ⟨k, w, h1, h2, -, -⟩ := ecode_sim (T := { T with ty := T.tyd f }) hN hE List.nil
        List.nil _ hI (fun _ h => by cases h) hθ
        (fun _ _ h => by cases h) (fun c hc => by rw [fsub_nil]; exact (hC c hc).toTy)
        (by rw [fsub_nil]; exact hev)
      refine ⟨k, ?_⟩
      unfold evalDecl
      simp only [hd, hv, hp, ite_true]
      rw [h1, VRelE.numL_inv h2 n rfl]
    · cases h
  · cases h

/-- **The check of a program with builtins and the rules of the `Bool` rules**: `klCheckN` with the entries
and the root checked by `entriesBG` and `rootBG` with the heads `boolHeads bs`, when the
constructor table passes `boolCnB`. -/
def klCheckNBool (pk : Kername → Name → Bool) (lenv : GlobalDeclarations) (Q : Prog)
    (iid : InductiveId) (cn : InductiveId → Nat → Option Name)
    (cinv : Name → Option (InductiveId × Nat)) (bs : List BEntry) (hs : List HEntry)
    (es : List Entry) (fuel : Nat) (tb : LBTerm) (f : Name) : Bool :=
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call
  natOKB T && lenvNoFVB lenv && primsB T pk bs && headsB T bs hs &&
    entriesBG T cinv (boolHeads bs) (addHeads bs) true fuel C0 es && boolCnB T && rootBG T cinv (boolHeads bs) (addHeads bs) fuel (C0 ++ es.map Entry.call) tb f

theorem boolHeads_sound {T : Tab} {pk : Kername → Name → Bool} {bs : List BEntry}
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV T kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV T kn fun a b => decV (op a b))
    (hB : BoolCn T) (hp : primsB T pk bs = true) : ∀ e ∈ boolHeads bs, HeadVals T e.1 e.2 := by
  intro e he
  unfold boolHeads at he
  obtain ⟨b, hb, hbe⟩ := List.mem_filterMap.mp he
  have h1 := List.all_eq_true.mp hp b hb
  simp only [Bool.and_eq_true] at h1
  have hk := h1.2
  split at hbe
  · rename_i hop
    obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp hop
    cases hbe
    exact (callOK_boolRes hB).1 (hpkB _ _ _ hk hop)
  · split at hbe
    · rename_i _ hop
      obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp hop
      cases hbe
      exact (callOK_boolRes (op := op) hB).2 (hpkD _ _ _ hk hop)
    · cases hbe

/-- **Soundness of the check with the rules of the `Bool` rules**, with the hypotheses of `klCheckN_sound`. -/
theorem klCheckNBool_sound {pk : Kername → Name → Bool} {lenv : GlobalDeclarations} {Q : Prog}
    {iid : InductiveId} {cn : InductiveId → Nat → Option Name}
    {cinv : Name → Option (InductiveId × Nat)} {bs : List BEntry} {hs : List HEntry}
    {es : List Entry} {fuel : Nat} {tb : LBTerm} {f : Name}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn fun a b => decV (op a b))
    (h : klCheckNBool pk lenv Q iid cn cinv bs hs es fuel tb f = true) {n : Nat}
    (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    ∃ k, evalDecl Q.withNat k f = .ok (.nat n) := by
  unfold klCheckNBool at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h6⟩, h4⟩, h7⟩, h5⟩ := h
  have hN := natOKB_sound (T := ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩) (withNat_succ Q) h1
  have hB := primsB_sound hpk hpkB hpkD h3
  have hH := headsB_sound hN hB h6
  have hBH : ∀ c ∈ bs.map BEntry.call ++ hs.map HEntry.call,
      CallOK ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩ c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hB c hc
    · exact hH c hc
  have hHV := boolHeads_sound hpkB hpkD (boolCnB_sound h7) h3
  have hAH := addHeads_sound hpk h3
  have hC := entriesBG_sound hN (lenvNoFVB_sound h2) hHV hAH es _ h4 hBH
  exact root_simG hN hHV hAH h5 hC hev

/-- **The root number from the check with the rules of the `Bool` rules**, as `rootNat?_of_klCheckN`. -/
theorem rootNat?_of_klCheckNBool {pk : Kername → Name → Bool} {p : Front.Lcnf.LcnfProg}
    {lenv : GlobalDeclarations} {iid : InductiveId} {cn : InductiveId → Nat → Option Name}
    {cinv : Name → Option (InductiveId × Nat)} {bs : List BEntry} {hs : List HEntry}
    {es : List Entry} {fuel : Nat} {tb : LBTerm}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, (progOfComps (findConst p.pc.decls) p.comps).withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn
        fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, (progOfComps (findConst p.pc.decls) p.comps).withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn
        fun a b => decV (op a b))
    (hk : Front.Lcnf.lcnfCheck p = true)
    (h : klCheckNBool pk lenv (progOfComps (findConst p.pc.decls) p.comps) iid cn cinv bs hs es fuel
      tb p.f = true)
    {n : Nat} (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    AllProg.rootNat? p = some n := by
  obtain ⟨k, hk'⟩ := klCheckNBool_sound hpk hpkB hpkD h hev
  simp only [Front.Lcnf.lcnfCheck, Front.Lcnf.lcnfCheckD, Bool.and_eq_true] at hk
  obtain ⟨v, hv⟩ := Front.Lcnf.typedRunOkD_spec hk.2
  have hv' := Keq.evalDecl_ext (Keq.withNat_ext _ _) (Keq.evalDeclT_evalDecl hv)
  have e1 := evalDecl_mono hv' (Nat.le_max_left p.fuel k)
  have e2 := evalDecl_mono hk' (Nat.le_max_right p.fuel k)
  rw [e1] at e2
  cases e2
  unfold AllProg.rootNat?
  rw [hv]

end LcnfProof.KlSim
