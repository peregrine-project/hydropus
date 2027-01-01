import Middle.Inline.Hyd.Fast.Tab
import Middle.Peregrine.Cse

/-!
# Common subexpressions of λ□ in the depth of a term

`cseT` asks at each application `f a` whether `a` occurs in `f`. For this `absT` compares each subterm of `f` with `a` lifted, and lifts `a`
again each time, so a list of `n` elements written out costs `n²`.

`cseTF` computes from below a hash of each subterm that does not depend on the indices (`sk`), so lifting does not change it (`sk_lift`), and the
set of the hashes in a term. If the hash of `a` is not in the set of `f`, then `a` does not occur in `f` (`cseAbs?_none`). Only otherwise
`cseAbs?` is computed.
-/

open Lean EraseProof

namespace Middle.Inline.Hyd.Fast.CseH

open Middle.PG
open LcnfProof.PassB (tEq tEqL tEqB tEqD tEq_sound)

/-! ## The comparison is reflexive -/

mutual
theorem tEq_refl : ∀ t : LBTerm, tEq t t = true
  | .box => by simp [tEq]
  | .bvar _ => by simp [tEq]
  | .fvar _ => by simp [tEq]
  | .const _ => by simp [tEq]
  | .prim _ => by simp [tEq]
  | .lambda _ b => by simp [tEq, tEq_refl b]
  | .letIn _ b c => by simp [tEq, tEq_refl b, tEq_refl c]
  | .app f a => by simp [tEq, tEq_refl f, tEq_refl a]
  | .construct _ _ as => by simp [tEq, tEqL_refl as]
  | .case _ d bs => by simp [tEq, tEq_refl d, tEqB_refl bs]
  | .proj _ d => by simp [tEq, tEq_refl d]
  | .fix ds _ => by simp [tEq, tEqD_refl ds]
theorem tEqL_refl : ∀ l : List LBTerm, tEqL l l = true
  | [] => by simp [tEqL]
  | a :: l => by simp [tEqL, tEq_refl a, tEqL_refl l]
theorem tEqB_refl : ∀ l : List (List BinderName × LBTerm), tEqB l l = true
  | [] => by simp [tEqB]
  | (_, a) :: l => by simp [tEqB, tEq_refl a, tEqB_refl l]
theorem tEqD_refl : ∀ l : List (@FixDef LBTerm), tEqD l l = true
  | [] => by simp [tEqD]
  | ⟨_, a, _⟩ :: l => by simp [tEqD, tEq_refl a, tEqD_refl l]
end

/-! ## A hash that does not depend on the indices -/

def primH : PrimVal → UInt64
  | ⟨.primInt, v⟩ => hash v.toNat

mutual
/-- The hash of a term without its indices. -/
def sk : LBTerm → UInt64
  | .box => 3
  | .bvar _ => 5
  | .fvar _ => 7
  | .const k => mixHash 11 (hash k)
  | .prim p => mixHash 13 (primH p)
  | .lambda _ b => mixHash 17 (sk b)
  | .letIn _ b c => mixHash 19 (mixHash (sk b) (sk c))
  | .app f a => mixHash 23 (mixHash (sk f) (sk a))
  | .construct _ c as => mixHash 29 (mixHash (hash c) (skL as))
  | .case _ d bs => mixHash 31 (mixHash (sk d) (skB bs))
  | .proj p d => mixHash 37 (mixHash (hash p.fieldIdx) (sk d))
  | .fix ds _ => mixHash 41 (skD ds)
def skL : List LBTerm → UInt64
  | [] => 43
  | a :: l => mixHash (sk a) (skL l)
def skB : List (List BinderName × LBTerm) → UInt64
  | [] => 47
  | (_, a) :: l => mixHash (sk a) (skB l)
def skD : List (@FixDef LBTerm) → UInt64
  | [] => 53
  | ⟨_, a, _⟩ :: l => mixHash (sk a) (skD l)
end

mutual
theorem sk_lift (n : Nat) : ∀ (t : LBTerm) (k : Nat), sk (lbLift n k t) = sk t
  | .box, _ => rfl
  | .bvar i, k => by rw [lbLift]; split <;> rfl
  | .fvar _, _ => rfl
  | .const _, _ => rfl
  | .prim _, _ => rfl
  | .lambda _ b, k => by rw [lbLift, sk, sk, sk_lift n b]
  | .letIn _ b c, k => by rw [lbLift, sk, sk, sk_lift n b, sk_lift n c]
  | .app f a, k => by rw [lbLift, sk, sk, sk_lift n f, sk_lift n a]
  | .construct _ _ as, k => by rw [lbLift, sk, sk, skL_lift n as]
  | .case _ d bs, k => by rw [lbLift, sk, sk, sk_lift n d, skB_lift n bs]
  | .proj _ d, k => by rw [lbLift, sk, sk, sk_lift n d]
  | .fix ds _, k => by rw [lbLift, sk, sk, skD_lift n ds]
theorem skL_lift (n : Nat) : ∀ (l : List LBTerm) (k : Nat), skL (lbLiftL n k l) = skL l
  | [], _ => rfl
  | a :: l, k => by rw [lbLiftL, skL, skL, sk_lift n a, skL_lift n l]
theorem skB_lift (n : Nat) : ∀ (l : List (List BinderName × LBTerm)) (k : Nat), skB (lbLiftB n k l) = skB l
  | [], _ => rfl
  | (_, a) :: l, k => by rw [lbLiftB, skB, skB, sk_lift n a, skB_lift n l]
theorem skD_lift (n : Nat) : ∀ (l : List (@FixDef LBTerm)) (k : Nat), skD (lbLiftD n k l) = skD l
  | [], _ => rfl
  | ⟨_, a, _⟩ :: l, k => by rw [lbLiftD, skD, skD, sk_lift n a, skD_lift n l]
end

/-! ## The hashes in a term -/

mutual
/-- `h` is the hash of a subterm. -/
def hasSk (h : UInt64) : LBTerm → Bool
  | .box => h == 3
  | .bvar _ => h == 5
  | .fvar _ => h == 7
  | .const k => h == mixHash 11 (hash k)
  | .prim p => h == mixHash 13 (primH p)
  | .lambda na b => h == sk (.lambda na b) || hasSk h b
  | .letIn na b c => h == sk (.letIn na b c) || (hasSk h b || hasSk h c)
  | .app f a => h == sk (.app f a) || (hasSk h f || hasSk h a)
  | .construct i c as => h == sk (.construct i c as) || hasSkL h as
  | .case ip d bs => h == sk (.case ip d bs) || (hasSk h d || hasSkB h bs)
  | .proj p d => h == sk (.proj p d) || hasSk h d
  | .fix ds i => h == sk (.fix ds i) || hasSkD h ds
def hasSkL (h : UInt64) : List LBTerm → Bool
  | [] => false
  | a :: l => hasSk h a || hasSkL h l
def hasSkB (h : UInt64) : List (List BinderName × LBTerm) → Bool
  | [] => false
  | (_, a) :: l => hasSk h a || hasSkB h l
def hasSkD (h : UInt64) : List (@FixDef LBTerm) → Bool
  | [] => false
  | ⟨_, a, _⟩ :: l => hasSk h a || hasSkD h l
end

theorem hasSk_self (t : LBTerm) : hasSk (sk t) t = true := by
  cases t <;> simp [hasSk, sk]

/-- A term with another hash is not `a` lifted. -/
theorem tEq_false {a t : LBTerm} {j : Nat} (h : hasSk (sk a) t = false) : tEq t (lbLift j 0 a) = false := by
  rw [Bool.eq_false_iff]
  intro e
  have e := tEq_sound _ _ e
  rw [← sk_lift j a 0, ← e, hasSk_self] at h
  cases h

mutual
theorem absT_none {a : LBTerm} : ∀ (t : LBTerm) (j : Nat), hasSk (sk a) t = false → absT a j t = lbLift 1 j t
  | .box, j, h => by rw [absT, tEq_false h] <;> first | rfl | nofun
  | .bvar i, j, h => by rw [absT, tEq_false h]; rfl
  | .fvar _, j, h => by rw [absT, tEq_false h] <;> first | rfl | nofun
  | .const _, j, h => by rw [absT, tEq_false h] <;> first | rfl | nofun
  | .prim _, j, h => by rw [absT, tEq_false h] <;> first | rfl | nofun
  | .lambda _ b, j, h => by
    rw [absT, tEq_false h]
    simp only [hasSk, Bool.or_eq_false_iff] at h
    simp only [Bool.false_eq_true, ↓reduceIte, lbLift, absT_none b _ h.2]
  | .letIn _ b c, j, h => by
    rw [absT, tEq_false h]
    simp only [hasSk, Bool.or_eq_false_iff] at h
    simp only [Bool.false_eq_true, ↓reduceIte, lbLift, absT_none b _ h.2.1, absT_none c _ h.2.2]
  | .app f x, j, h => by
    rw [absT, tEq_false h]
    simp only [hasSk, Bool.or_eq_false_iff] at h
    simp only [Bool.false_eq_true, ↓reduceIte, lbLift, absT_none f _ h.2.1, absT_none x _ h.2.2]
  | .construct _ _ as, j, h => by
    rw [absT, tEq_false h]
    simp only [hasSk, Bool.or_eq_false_iff] at h
    simp only [Bool.false_eq_true, ↓reduceIte, lbLift, absL_none as _ h.2]
  | .case _ d bs, j, h => by
    rw [absT, tEq_false h]
    simp only [hasSk, Bool.or_eq_false_iff] at h
    simp only [Bool.false_eq_true, ↓reduceIte, lbLift, absT_none d _ h.2.1, absB_none bs _ h.2.2]
  | .proj _ d, j, h => by
    rw [absT, tEq_false h]
    simp only [hasSk, Bool.or_eq_false_iff] at h
    simp only [Bool.false_eq_true, ↓reduceIte, lbLift, absT_none d _ h.2]
  | .fix ds _, j, h => by
    rw [absT, tEq_false h]
    simp only [hasSk, Bool.or_eq_false_iff] at h
    simp only [Bool.false_eq_true, ↓reduceIte, lbLift, absD_none ds _ h.2]
theorem absL_none {a : LBTerm} : ∀ (l : List LBTerm) (j : Nat), hasSkL (sk a) l = false → absL a j l = lbLiftL 1 j l
  | [], _, _ => rfl
  | x :: l, j, h => by
    simp only [hasSkL, Bool.or_eq_false_iff] at h
    rw [absL, lbLiftL, absT_none x _ h.1, absL_none l _ h.2]
theorem absB_none {a : LBTerm} : ∀ (l : List (List BinderName × LBTerm)) (j : Nat), hasSkB (sk a) l = false → absB a j l = lbLiftB 1 j l
  | [], _, _ => rfl
  | (_, x) :: l, j, h => by
    simp only [hasSkB, Bool.or_eq_false_iff] at h
    rw [absB, lbLiftB, absT_none x _ h.1, absB_none l _ h.2]
theorem absD_none {a : LBTerm} : ∀ (l : List (@FixDef LBTerm)) (j : Nat), hasSkD (sk a) l = false → absD a j l = lbLiftD 1 j l
  | [], _, _ => rfl
  | ⟨_, x, _⟩ :: l, j, h => by
    simp only [hasSkD, Bool.or_eq_false_iff] at h
    rw [absD, lbLiftD, absT_none x _ h.1, absD_none l _ h.2]
end

theorem cseAbs?_none {f a : LBTerm} (h : hasSk (sk a) f = false) : cseAbs? f a = none := by
  have : occursIn a f = false := by rw [occursIn, absT_none f 0 h, tEq_refl]; rfl
  simp [cseAbs?, this]

/-! ## The pass -/

/-- What `cseTF` returns: the rewritten term, and the hash and the set of the hashes of the source. -/
structure CR (α : Type) where
  r : α
  h : UInt64
  s : Std.HashSet UInt64

mutual
/-- `cseT` with the hashes. -/
def cseTF : LBTerm → CR LBTerm
  | .lambda na b =>
    let ⟨b', h, s⟩ := cseTF b
    let h := mixHash 17 h
    ⟨.lambda na b', h, s.insert h⟩
  | .letIn na b c =>
    let ⟨b', hb, sb⟩ := cseTF b
    let ⟨c', hc, sc⟩ := cseTF c
    let h := mixHash 19 (mixHash hb hc)
    ⟨.letIn na b' c', h, (sb ∪ sc).insert h⟩
  | .app f a =>
    let ⟨f', hf, sf⟩ := cseTF f
    let ⟨a', ha, sa⟩ := cseTF a
    let h := mixHash 23 (mixHash hf ha)
    let r := if sf.contains ha then
        match cseAbs? f a with
        | some F => .letIn .anon a' (.app F (.bvar 0))
        | none => .app f' a'
      else .app f' a'
    ⟨r, h, (sf ∪ sa).insert h⟩
  | .construct i c as =>
    let ⟨as', h, s⟩ := cseLF as
    let h := mixHash 29 (mixHash (hash c) h)
    ⟨.construct i c as', h, s.insert h⟩
  | .case ip d bs =>
    let ⟨d', hd, sd⟩ := cseTF d
    let ⟨bs', hb, sb⟩ := cseBF bs
    let h := mixHash 31 (mixHash hd hb)
    ⟨.case ip d' bs', h, (sd ∪ sb).insert h⟩
  | .proj p d =>
    let ⟨d', h, s⟩ := cseTF d
    let h := mixHash 37 (mixHash (hash p.fieldIdx) h)
    ⟨.proj p d', h, s.insert h⟩
  | .fix ds i =>
    let ⟨ds', h, s⟩ := cseDF ds
    let h := mixHash 41 h
    ⟨.fix ds' i, h, s.insert h⟩
  | .box => ⟨.box, 3, ({} : Std.HashSet UInt64).insert 3⟩
  | .bvar i => ⟨.bvar i, 5, ({} : Std.HashSet UInt64).insert 5⟩
  | .fvar x => ⟨.fvar x, 7, ({} : Std.HashSet UInt64).insert 7⟩
  | .const k => let h := mixHash 11 (hash k); ⟨.const k, h, ({} : Std.HashSet UInt64).insert h⟩
  | .prim p => let h := mixHash 13 (primH p); ⟨.prim p, h, ({} : Std.HashSet UInt64).insert h⟩
def cseLF : List LBTerm → CR (List LBTerm)
  | [] => ⟨.nil, 43, {}⟩
  | a :: l =>
    let ⟨a', ha, sa⟩ := cseTF a
    let ⟨l', hl, sl⟩ := cseLF l
    ⟨a' :: l', mixHash ha hl, sa ∪ sl⟩
def cseBF : List (List BinderName × LBTerm) → CR (List (List BinderName × LBTerm))
  | [] => ⟨.nil, 47, {}⟩
  | (ns, a) :: l =>
    let ⟨a', ha, sa⟩ := cseTF a
    let ⟨l', hl, sl⟩ := cseBF l
    ⟨(ns, a') :: l', mixHash ha hl, sa ∪ sl⟩
def cseDF : List (@FixDef LBTerm) → CR (List (@FixDef LBTerm))
  | [] => ⟨.nil, 53, {}⟩
  | ⟨nm, a, r⟩ :: l =>
    let ⟨a', ha, sa⟩ := cseTF a
    let ⟨l', hl, sl⟩ := cseDF l
    ⟨⟨nm, a', r⟩ :: l', mixHash ha hl, sa ∪ sl⟩
end

theorem contains_ins (s : Std.HashSet UInt64) (h x : UInt64) : (s.insert h).contains x = (x == h || s.contains x) := by
  rw [Std.HashSet.contains_insert, Bool.beq_comm]

mutual
theorem cseTF_eq : ∀ t : LBTerm, (cseTF t).r = cseT t ∧ (cseTF t).h = sk t ∧ ∀ x, (cseTF t).s.contains x = hasSk x t
  | .box => by rw [cseTF, cseT] <;> simp [sk, hasSk] <;> exact fun _ => eq_comm
  | .bvar _ => by rw [cseTF, cseT] <;> simp [sk, hasSk] <;> exact fun _ => eq_comm
  | .fvar _ => by rw [cseTF, cseT] <;> simp [sk, hasSk] <;> exact fun _ => eq_comm
  | .const _ => by rw [cseTF, cseT] <;> simp [sk, hasSk] <;> exact fun _ => eq_comm
  | .prim _ => by rw [cseTF, cseT] <;> simp [sk, hasSk] <;> exact fun _ => eq_comm
  | .lambda _ b => by
    obtain ⟨h1, h2, h3⟩ := cseTF_eq b
    rw [cseTF, cseT]
    exact ⟨by simp only [h1], by simp only [h2, sk], fun x => by simp only [contains_ins, h2, h3, hasSk, sk]⟩
  | .letIn _ b c => by
    obtain ⟨h1, h2, h3⟩ := cseTF_eq b
    obtain ⟨k1, k2, k3⟩ := cseTF_eq c
    rw [cseTF, cseT]
    exact ⟨by simp only [h1, k1], by simp only [h2, k2, sk],
      fun x => by simp only [contains_ins, Std.HashSet.contains_union, h2, h3, k2, k3, hasSk, sk]⟩
  | .app f a => by
    obtain ⟨h1, h2, h3⟩ := cseTF_eq f
    obtain ⟨k1, k2, k3⟩ := cseTF_eq a
    rw [cseTF, cseT]
    refine ⟨?_, by simp only [h2, k2, sk],
      fun x => by simp only [contains_ins, Std.HashSet.contains_union, h2, h3, k2, k3, hasSk, sk]⟩
    simp only [h1, k1, k2, h3]
    split
    · rfl
    · rename_i h
      rw [cseAbs?_none (Bool.eq_false_iff.2 h)]
  | .construct _ _ as => by
    obtain ⟨h1, h2, h3⟩ := cseLF_eq as
    rw [cseTF, cseT]
    exact ⟨by simp only [h1], by simp only [h2, sk], fun x => by simp only [contains_ins, h2, h3, hasSk, sk]⟩
  | .case _ d bs => by
    obtain ⟨h1, h2, h3⟩ := cseTF_eq d
    obtain ⟨k1, k2, k3⟩ := cseBF_eq bs
    rw [cseTF, cseT]
    exact ⟨by simp only [h1, k1], by simp only [h2, k2, sk],
      fun x => by simp only [contains_ins, Std.HashSet.contains_union, h2, h3, k2, k3, hasSk, sk]⟩
  | .proj _ d => by
    obtain ⟨h1, h2, h3⟩ := cseTF_eq d
    rw [cseTF, cseT]
    exact ⟨by simp only [h1], by simp only [h2, sk], fun x => by simp only [contains_ins, h2, h3, hasSk, sk]⟩
  | .fix ds _ => by
    obtain ⟨h1, h2, h3⟩ := cseDF_eq ds
    rw [cseTF, cseT]
    exact ⟨by simp only [h1], by simp only [h2, sk], fun x => by simp only [contains_ins, h2, h3, hasSk, sk]⟩
theorem cseLF_eq : ∀ l : List LBTerm, (cseLF l).r = cseL l ∧ (cseLF l).h = skL l ∧ ∀ x, (cseLF l).s.contains x = hasSkL x l
  | [] => by rw [cseLF, cseL] <;> simp [skL, hasSkL]
  | a :: l => by
    obtain ⟨h1, h2, h3⟩ := cseTF_eq a
    obtain ⟨k1, k2, k3⟩ := cseLF_eq l
    rw [cseLF, cseL]
    exact ⟨by simp only [h1, k1], by simp only [h2, k2, skL], fun x => by simp only [Std.HashSet.contains_union, h3, k3, hasSkL]⟩
theorem cseBF_eq : ∀ l : List (List BinderName × LBTerm),
    (cseBF l).r = cseB l ∧ (cseBF l).h = skB l ∧ ∀ x, (cseBF l).s.contains x = hasSkB x l
  | [] => by rw [cseBF, cseB] <;> simp [skB, hasSkB]
  | (_, a) :: l => by
    obtain ⟨h1, h2, h3⟩ := cseTF_eq a
    obtain ⟨k1, k2, k3⟩ := cseBF_eq l
    rw [cseBF, cseB]
    exact ⟨by simp only [h1, k1], by simp only [h2, k2, skB], fun x => by simp only [Std.HashSet.contains_union, h3, k3, hasSkB]⟩
theorem cseDF_eq : ∀ l : List (@FixDef LBTerm), (cseDF l).r = cseD l ∧ (cseDF l).h = skD l ∧ ∀ x, (cseDF l).s.contains x = hasSkD x l
  | [] => by rw [cseDF, cseD] <;> simp [skD, hasSkD]
  | ⟨_, a, _⟩ :: l => by
    obtain ⟨h1, h2, h3⟩ := cseTF_eq a
    obtain ⟨k1, k2, k3⟩ := cseDF_eq l
    rw [cseDF, cseD]
    exact ⟨by simp only [h1, k1], by simp only [h2, k2, skD], fun x => by simp only [Std.HashSet.contains_union, h3, k3, hasSkD]⟩
end

/-- `cseT` in almost linear time, up to the comparisons for subterms of the same hash. -/
def cseT' (t : LBTerm) : LBTerm := (cseTF t).r

@[csimp] theorem cseT_csimp : @cseT = @cseT' := by
  funext t; exact (cseTF_eq t).1.symm

def cseProg' : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm := unfolded% Middle.PG.cseProg []
@[csimp] theorem cseProg_csimp : @Middle.PG.cseProg = @cseProg' := rfl

end Middle.Inline.Hyd.Fast.CseH
