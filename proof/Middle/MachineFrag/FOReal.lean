import Middle.LBoxNat.RealizerInt

/-!
# Realizers of first-order operations

A well-formed realizer (`RealizerWF`, `proof/Middle/LBoxNat/Realizer.lean`) reads arguments of
the shape `RArg argInd` and returns values of the shape `RVal resInd`. This file gives one
construction that covers every operation on first-order values: an operation is a function
`List FV → Option FV` on a first-order value type `FV` (numbers, `□`, constructor applications),
and the realizer `RFO sig tbl` of a table `tbl` of such functions decodes its λ□ arguments into `FV`
(`decFV`, which reads a number with `decS` as `RNatS` does), applies the function, and encodes the
result (`FV.toLB`). The constructors that may occur are those of a signature `sig` (inductive,
constructor index, number of arguments); a value with another constructor is not decoded, and a
result with another constructor is not returned.

* `instRealizerWFRFO`: `RFO sig tbl` is well-formed for every `sig` and `tbl`
  (`resInd = argInd = sigInd sig`).
* `instRealizerCheckRFO`: its check `sigGood sig L`: each constructor of `sig` is declared in `L`
  with the number of arguments `sig` gives (parameters and fields); then every result evaluates to
  itself (`RGood`).

So the generic λ□ theorems (`m4ProgK_evalV`, `lboxHypV`) apply to `RFO sig tbl` and to its
alternatives with `RNatS` (`orR`), with a keep set that keeps the blocks of `sig` (`keepSig`).
The tables of `Array` and `Int` are in `Middle.MachineFrag.ArrayInt`.

Reference: MetaRocq's erasure has no realizers; the closest is the primitive-array support of
`EPrimitive.v` (`prim_val`), which this construction does not follow: arrays here are constructor
applications of the inductive `Array` over `List`, not primitive values.
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS decS evalS evalS_sound)

namespace Middle.MachineFrag

open Middle.LBoxNat
open Middle (mkApps_snoc')

/-! ## First-order values -/

/-- First-order values: a number, `□`, or a constructor applied to first-order values. -/
inductive FV where
  | nat (n : Nat)
  | box
  | ctor (i : InductiveId) (c : Nat) (xs : List FV)
  deriving Inhabited, Repr

mutual
/-- The λ□ value of a first-order value: `enc n`, `□`, a constructor spine. -/
def FV.toLB : FV → LBTerm
  | .nat n => AsmNat.enc n
  | .box => .box
  | .ctor i c xs => mkApps (.construct i c List.nil) (FV.toLBs xs)

def FV.toLBs : List FV → List LBTerm
  | List.nil => List.nil
  | x :: xs => x.toLB :: FV.toLBs xs
end

theorem FV.toLBs_eq : ∀ (xs : List FV), FV.toLBs xs = xs.map FV.toLB
  | List.nil => rfl
  | x :: xs => by simp [FV.toLBs, FV.toLBs_eq xs]

/-- The first-order value of a λ□ value: a primitive integer at most `smallMax` (the numbers whose
encoding `enc` is a primitive integer), `□`, or a constructor spine. A number in limbs is not read: the first-order values of the
realizer are those whose encoding is the term itself (`toLB_decFV`), which the definitions of the
operations need (`EnvElim.op`). -/
def decFV : LBTerm → Option FV
  | .prim ⟨.primInt, b⟩ => if b.toNat ≤ AsmNat.smallMax then some (.nat b.toNat) else none
  | .box => some .box
  | .construct i c List.nil => some (.ctor i c List.nil)
  | .app f a =>
    match decFV f, decFV a with
    | some (.ctor i c ys), some v => some (.ctor i c (ys ++ [v]))
    | _, _ => none
  | _ => none

/-! ## Signatures -/

/-- Equality of inductive identifiers. -/
def indEq (a b : InductiveId) : Bool := a.mutualBlockName == b.mutualBlockName && a.idx == b.idx

theorem indEq_eq {a b : InductiveId} (h : indEq a b = true) : a = b := by
  obtain ⟨ka, ia⟩ := a
  obtain ⟨kb, ib⟩ := b
  simp only [indEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- A signature: inductive, constructor index, number of arguments (parameters and fields). -/
abbrev Sig := List (InductiveId × Nat × Nat)

/-- The inductives of a signature. -/
def sigInd (sig : Sig) (i : InductiveId) : Bool := sig.any fun e => indEq e.1 i

/-- The constructor `c` of `i` with `n` arguments is in the signature. -/
def sigHas (sig : Sig) (i : InductiveId) (c n : Nat) : Bool :=
  sig.any fun e => indEq e.1 i && e.2.1 == c && e.2.2 == n

theorem sigHas_ind {sig : Sig} {i : InductiveId} {c n : Nat} (h : sigHas sig i c n = true) :
    sigInd sig i = true := by
  simp only [sigHas, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨e, he, ⟨h1, -⟩, -⟩ := h
  exact List.any_eq_true.mpr ⟨e, he, h1⟩

theorem sigHas_mem {sig : Sig} {i : InductiveId} {c n : Nat} (h : sigHas sig i c n = true) :
    (i, c, n) ∈ sig := by
  simp only [sigHas, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨i', c', n'⟩, he, ⟨h1, rfl⟩, rfl⟩ := h
  rw [← indEq_eq h1]
  exact he

mutual
/-- Every constructor of the value is in the signature, with its number of arguments. -/
def FV.ok (sig : Sig) : FV → Bool
  | .nat n => decide (n ≤ AsmNat.smallMax)
  | .box => true
  | .ctor i c xs => sigHas sig i c xs.length && FV.oks sig xs

def FV.oks (sig : Sig) : List FV → Bool
  | List.nil => true
  | x :: xs => x.ok sig && FV.oks sig xs
end

theorem FV.oks_iff (sig : Sig) : ∀ (xs : List FV), FV.oks sig xs = true ↔ ∀ x ∈ xs, x.ok sig = true
  | List.nil => by simp [FV.oks]
  | x :: xs => by simp [FV.oks, FV.oks_iff sig xs]

mutual
/-- The inductives of the value are those of `I` (no condition on the number of arguments). -/
def FV.inI (I : InductiveId → Bool) : FV → Bool
  | .nat _ => true
  | .box => true
  | .ctor i _ xs => I i && FV.inIs I xs

def FV.inIs (I : InductiveId → Bool) : List FV → Bool
  | List.nil => true
  | x :: xs => x.inI I && FV.inIs I xs
end

theorem FV.inIs_iff (I : InductiveId → Bool) : ∀ (xs : List FV),
    FV.inIs I xs = true ↔ ∀ x ∈ xs, x.inI I = true
  | List.nil => by simp [FV.inIs]
  | x :: xs => by simp [FV.inIs, FV.inIs_iff I xs]

theorem FV.inI_ctor {I : InductiveId → Bool} {i : InductiveId} {c : Nat} {xs : List FV} :
    (FV.ctor i c xs).inI I = true ↔ I i = true ∧ ∀ x ∈ xs, x.inI I = true := by
  simp only [FV.inI, Bool.and_eq_true, FV.inIs_iff]

theorem FV.ok_inI (sig : Sig) (v : FV) : v.ok sig = true → v.inI (sigInd sig) = true := by
  induction v using FV.rec (motive_2 := fun xs => FV.oks sig xs = true →
      FV.inIs (sigInd sig) xs = true) with
  | nat _ => intro _; simp [FV.inI]
  | box => intro _; simp [FV.inI]
  | ctor i c xs ih =>
    intro h
    simp only [FV.ok, Bool.and_eq_true] at h
    simp only [FV.inI, Bool.and_eq_true]
    exact ⟨sigHas_ind h.1, ih h.2⟩
  | nil => simp [FV.inIs]
  | cons x xs ihx ihxs =>
    rename_i h
    simp only [FV.oks, Bool.and_eq_true] at h
    simp only [FV.inIs, Bool.and_eq_true]
    exact ⟨ihx h.1, ihxs h.2⟩

/-! ## Decoded values are arguments, encoded values are realised values -/

/-- A λ□ term that `decFV` reads with inductives in `I` is an argument value `RArg I`, and if it
is read as a constructor value it is a constructor spine of arguments. -/
theorem decFV_rarg {I : InductiveId → Bool} : ∀ (t : LBTerm) {v : FV}, decFV t = some v →
    v.inI I = true → RArg I t ∧ ∀ i c ys, v = .ctor i c ys →
      ∃ xs, t = mkApps (.construct i c List.nil) xs ∧ ∀ x ∈ xs, RArg I x
  | .prim ⟨.primInt, b⟩, v, h, _ => by
    simp only [decFV] at h
    split at h
    · cases h
      exact ⟨.prim _, fun _ _ _ e => by cases e⟩
    · cases h
  | .box, v, h, _ => by
    simp only [decFV, Option.some.injEq] at h
    subst h
    exact ⟨.box, fun _ _ _ e => by cases e⟩
  | .construct i c List.nil, v, h, hI => by
    simp only [decFV, Option.some.injEq] at h
    subst h
    have hi : I i = true := (FV.inI_ctor.mp hI).1
    refine ⟨?_, ?_⟩
    · exact .ctor (xs := List.nil) hi (by simp)
    · intro i' c' ys e
      cases e
      exact ⟨List.nil, rfl, by simp⟩
  | .construct _ _ (_ :: _), v, h, _ => by simp [decFV] at h
  | .app f a, v, h, hI => by
    simp only [decFV] at h
    split at h
    · rename_i i c ys w hf ha
      cases h
      obtain ⟨hi, hall⟩ := FV.inI_ctor.mp hI
      have hfI : (FV.ctor i c ys).inI I = true :=
        FV.inI_ctor.mpr ⟨hi, fun x hx => hall x (List.mem_append_left _ hx)⟩
      have haI : w.inI I = true := hall w (by simp)
      obtain ⟨-, hsp⟩ := decFV_rarg f hf hfI
      obtain ⟨xs, rfl, hxs⟩ := hsp i c ys rfl
      have ha' := (decFV_rarg a ha haI).1
      have hall' : ∀ x ∈ xs ++ [a], RArg I x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hxs x hx
        · simp only [List.mem_singleton] at hx; subst hx; exact ha'
      refine ⟨?_, ?_⟩
      · rw [← mkApps_snoc']
        exact .ctor hi hall'
      · intro i' c' ys' e
        cases e
        exact ⟨xs ++ [a], (mkApps_snoc' _ _ _).symm, hall'⟩
    · cases h
  | .bvar _, v, h, _ | .fvar _, v, h, _ | .letIn _ _ _, v, h, _ | .const _, v, h, _
  | .case _ _ _, v, h, _ | .proj _ _, v, h, _ | .fix _ _, v, h, _ | .lambda _ _, v, h, _ => by
    simp [decFV] at h

theorem primInt_canon {b : BitVec 63} (h : b.toNat ≤ AsmNat.smallMax) :
    AsmNat.enc b.toNat = .prim ⟨.primInt, b⟩ := by
  simp only [AsmNat.enc, h, ↓reduceIte, AsmNat.primN, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A value that `decFV` reads is the encoding of what it reads.** -/
theorem toLB_decFV : ∀ (t : LBTerm) {v : FV}, decFV t = some v → v.toLB = t
  | .prim ⟨.primInt, b⟩, v, h => by
    simp only [decFV] at h
    split at h
    · rename_i hb
      cases h
      rw [FV.toLB]
      exact primInt_canon hb
    · cases h
  | .box, v, h => by simp only [decFV, Option.some.injEq] at h; subst h; rfl
  | .construct i c List.nil, v, h => by
    simp only [decFV, Option.some.injEq] at h; subst h; rfl
  | .construct _ _ (_ :: _), v, h => by simp [decFV] at h
  | .app f a, v, h => by
    simp only [decFV] at h
    split at h
    · rename_i i c ys w hf ha
      cases h
      have e1 := toLB_decFV f hf
      have e2 := toLB_decFV a ha
      rw [FV.toLB] at e1 ⊢
      rw [FV.toLBs_eq] at e1 ⊢
      rw [List.map_append, List.map_singleton, mkApps_snoc', e1, e2]
    · cases h
  | .bvar _, v, h | .fvar _, v, h | .letIn _ _ _, v, h | .const _, v, h
  | .case _ _ _, v, h | .proj _ _, v, h | .fix _ _, v, h | .lambda _ _, v, h => by
    simp [decFV] at h

theorem FV.toLB_rval {I : InductiveId → Bool} (v : FV) : v.inI I = true → RVal I v.toLB := by
  induction v using FV.rec (motive_2 := fun xs => FV.inIs I xs = true →
      ∀ t ∈ FV.toLBs xs, RVal I t) with
  | nat n => intro _; exact .enc n
  | box => intro _; exact .box
  | ctor i c xs ih =>
    intro h
    simp only [FV.inI, Bool.and_eq_true] at h
    rw [FV.toLB]
    exact .ctor h.1 (ih h.2)
  | nil => rename_i ht; cases ht
  | cons x xs ihx ihxs =>
    rename_i h t ht
    simp only [FV.inIs, Bool.and_eq_true] at h
    simp only [FV.toLBs, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ihx h.1
    · exact ihxs h.2 t ht

/-! ## The realizer of a table -/

/-- A table of first-order operations: arity and function. -/
abbrev FOTable := Kername → Option (Nat × (List FV → Option FV))

/-- The realizer function of a first-order operation `f`: decode, check the signature, apply,
check the signature of the result, encode. -/
def gFO (sig : Sig) (f : List FV → Option FV) (ws : List LBTerm) : Option LBTerm :=
  match ws.mapM decFV with
  | some vs =>
    if FV.oks sig vs then
      match f vs with
      | some r => if r.ok sig then some r.toLB else none
      | none => none
    else none
  | none => none

/-- **The realizer of a table of first-order operations.** -/
def RFO (sig : Sig) (tbl : FOTable) : Realizer := fun c => (tbl c).map fun p => (p.1, gFO sig p.2)

theorem mapM_decFV_mem : ∀ {ws : List LBTerm} {vs : List FV}, ws.mapM decFV = some vs →
    ∀ w ∈ ws, ∃ v ∈ vs, decFV w = some v
  | List.nil, _, _, _, hw => by cases hw
  | w :: ws, vs, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨v, by simp, hv⟩
    · obtain ⟨u, hu, e⟩ := mapM_decFV_mem hvs x hx
      exact ⟨u, by simp [hu], e⟩

theorem gFO_spec {sig : Sig} {f : List FV → Option FV} {ws : List LBTerm} {r : LBTerm}
    (h : gFO sig f ws = some r) :
    (∀ w ∈ ws, RArg (sigInd sig) w) ∧ ∃ v : FV, v.ok sig = true ∧ r = v.toLB := by
  unfold gFO at h
  split at h
  · rename_i vs hvs
    split at h
    · rename_i hok
      split at h
      · rename_i v hv
        split at h
        · rename_i hvok
          cases h
          refine ⟨fun w hw => ?_, v, hvok, rfl⟩
          obtain ⟨u, hu, e⟩ := mapM_decFV_mem hvs w hw
          exact (decFV_rarg w e (FV.ok_inI sig u ((FV.oks_iff sig vs).mp hok u hu))).1
        · cases h
      · cases h
    · cases h
  · cases h

theorem rFO_spec {sig : Sig} {tbl : FOTable} {c : Kername} {ar : Nat}
    {g : List LBTerm → Option LBTerm} {ws : List LBTerm} {r : LBTerm}
    (hc : RFO sig tbl c = some (ar, g)) (hg : g ws = some r) :
    (∀ w ∈ ws, RArg (sigInd sig) w) ∧ ∃ v : FV, v.ok sig = true ∧ r = v.toLB := by
  unfold RFO at hc
  cases ht : tbl c with
  | none => rw [ht] at hc; cases hc
  | some p =>
    rw [ht] at hc
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact gFO_spec hg

/-- **`RFO sig tbl` is well-formed** for every signature and table. -/
instance instRealizerWFRFO (sig : Sig) (tbl : FOTable) : RealizerWF (RFO sig tbl) where
  resInd := sigInd sig
  argInd := sigInd sig
  args hc hg := (rFO_spec hc hg).1
  res hc hg := by
    obtain ⟨-, v, hv, rfl⟩ := rFO_spec hc hg
    exact FV.toLB_rval v (FV.ok_inI sig v hv)

/-! ## The check -/

/-- Each constructor of the signature is declared with the number of arguments it gives. -/
def sigGood (sig : Sig) (L : GlobalDeclarations) : Bool :=
  sig.all fun e => match lookupCtor L e.1 e.2.1 with
    | some (m, _, cd) => e.2.2 == m.npars + cd.nargs
    | none => false

theorem sigGood_ctor {sig : Sig} {L : GlobalDeclarations} (h : sigGood sig L = true)
    {i : InductiveId} {c n : Nat} (hs : sigHas sig i c n = true) :
    ∃ m o cd, lookupCtor L i c = some (m, o, cd) ∧ n = m.npars + cd.nargs := by
  have hm := sigHas_mem hs
  simp only [sigGood, List.all_eq_true] at h
  have := h _ hm
  simp only at this
  split at this
  · rename_i m o cd hl
    exact ⟨m, o, cd, hl, by simpa using this⟩
  · cases this

/-- A constructor spine of at most `npars + nargs` self-evaluating arguments evaluates to itself. -/
theorem ctorSpine_self {R : Realizer} {L : GlobalDeclarations} {i : InductiveId} {c : Nat}
    {m : MutualInductiveBody} {o : OneInductiveBody} {cd : ConstructorBody}
    (hl : lookupCtor L i c = some (m, o, cd)) : ∀ (xs : List LBTerm),
    xs.length ≤ m.npars + cd.nargs → (∀ x ∈ xs, LBEvalS R defaultFlags L x x) →
    LBEvalS R defaultFlags L (mkApps (.construct i c List.nil) xs) (mkApps (.construct i c List.nil) xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro _ _
    show LBEvalS R defaultFlags L (.construct i c List.nil) (.construct i c List.nil)
    exact .atom (by simp [lbAtom, defaultFlags, hl])
  | append_singleton init x ih =>
    intro hlen hx
    rw [mkApps_snoc']
    simp only [List.length_append, List.length_singleton] at hlen
    exact .construct rfl hl (ih (by omega) fun y hy => hx y (List.mem_append_left _ hy)) (by omega)
      (hx x (by simp))

theorem FV.toLB_self {R : Realizer} {sig : Sig} {L : GlobalDeclarations} (h : sigGood sig L = true)
    (v : FV) : v.ok sig = true → LBEvalS R defaultFlags L v.toLB v.toLB := by
  induction v using FV.rec (motive_2 := fun xs => FV.oks sig xs = true →
      ∀ t ∈ FV.toLBs xs, LBEvalS R defaultFlags L t t) with
  | nat n => intro _; exact enc_selfR n
  | box => intro _; exact .atom rfl
  | ctor i c xs ih =>
    intro hv
    simp only [FV.ok, Bool.and_eq_true] at hv
    obtain ⟨m, o, cd, hl, hn⟩ := sigGood_ctor h hv.1
    have hlen : (FV.toLBs xs).length = xs.length := by simp [FV.toLBs_eq]
    rw [FV.toLB]
    exact ctorSpine_self hl _ (by omega) (ih hv.2)
  | nil => rename_i ht; cases ht
  | cons x xs ihx ihxs =>
    rename_i hv t ht
    simp only [FV.oks, Bool.and_eq_true] at hv
    simp only [FV.toLBs, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ihx hv.1
    · exact ihxs hv.2 t ht

/-- **`RFO sig tbl` has the check `sigGood sig`.** -/
instance instRealizerCheckRFO (sig : Sig) (tbl : FOTable) : RealizerCheck (RFO sig tbl) where
  good := sigGood sig
  good_sound {L} h := by
    intro c ar g vs r _ hc hg
    obtain ⟨-, v, hv, rfl⟩ := rFO_spec hc hg
    exact FV.toLB_self h v hv
  good_congr {L L'} hi _ := by
    have hc : ∀ i c, lookupCtor L' i c = lookupCtor L i c := fun i c => by
      simp only [lookupCtor, hi i]
    simp only [sigGood, hc]

/-! ## With `RNatS` -/

/-- `RFO sig tbl`, else `RNatS`. -/
def RFON (sig : Sig) (tbl : FOTable) : Realizer := orR (RFO sig tbl) RNatS

instance instRealizerCheckRFON (sig : Sig) (tbl : FOTable) : RealizerCheck (RFON sig tbl) :=
  instRealizerCheckOrR _ _

/-- The keep set of `RFON sig tbl`: `natKeep` and the blocks of the signature. -/
def keepSig (sig : Sig) : Keep := fun kn => natKeep kn || sig.any fun e => e.1.mutualBlockName == kn

theorem keepSig_sig {sig : Sig} {i : InductiveId} (h : sigInd sig i = true) :
    keepSig sig i.mutualBlockName = true := by
  simp only [sigInd, List.any_eq_true] at h
  obtain ⟨e, he, hi⟩ := h
  have := indEq_eq hi
  unfold keepSig
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  exact .inr ⟨e, he, by rw [this]⟩

theorem keepsRes_RFON (sig : Sig) (tbl : FOTable) : KeepsRes (RFON sig tbl) (keepSig sig) := by
  intro i h
  change ((sigInd sig i || natRInd i) || (sigInd sig i || false)) = true at h
  simp only [Bool.or_false, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact keepSig_sig h
  · unfold keepSig; simp only [Bool.or_eq_true]; exact .inl h
  · exact keepSig_sig h

end Middle.MachineFrag
