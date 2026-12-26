import Middle.MachineFrag.FOPrims
import Middle.MachineFrag.ArrayInt
import Middle.FrontProg.Inv

/-!
# The `Array` and `Int` builtins of pass B's λpure programs

the builtin table `natPrimsB` gives the λpure meaning of the `Nat` operations of
`RNatS` (`LcnfProof/PassBN/Semantics.lean`). This file gives the table of the first-order
operations of `aiTable` in the same way: a builtin decodes its λpure arguments into first-order
values (`decFVI`, pass B's encoding: numbers `.num n`, `□` as `boxI`, constructor objects
`.ctor (ctorInfo ind c arity) objs []` with the constructors of a signature), applies the same
function as the λ□ realizer, and encodes the result (`FV.toI`).

* `aiPrimsB sig`, `primsAI sig` (`aiPrimsB sig`, else `natPrimsB`): the builtin tables.
* `foPrims_primsAI`: they read and return first-order λpure values (`FOPrims`), the condition of
  the λpure passes (`Middle.M4.*Sim`, generalised from `NumPrims`).
* `gFO_toLB`, `gFOI_toI`: on the encodings of first-order values with the constructors of `sig`,
  the λ□ realizer `gFO sig f` and the λpure builtin `gFOI sig f` compute the encodings of the same
  result `f vs`: the per-builtin part of pass B's simulation of a realised application. (Pass B's
  simulation of `RAI` itself, `lbox_to_pure_nat` for a realizer other than `RNatS`, is
  not done.)
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof.Impure
open LcnfProof.PassB (ctorInfo boxName)
open LcnfProof.PassB.N (boxI natPrimsB decS decS_enc)

namespace Middle.MachineFrag

open Middle.M4 (Prims NumPrims)

/-! ## The λpure encoding of first-order values -/

mutual
/-- Pass B's λpure value of a first-order value. -/
def FV.toI : FV → IVal
  | .nat n => .num n
  | .box => boxI
  | .ctor i c xs => .ctor (ctorInfo i c xs.length) (FV.toIs xs) List.nil

def FV.toIs : List FV → List IVal
  | List.nil => List.nil
  | x :: xs => x.toI :: FV.toIs xs
end

theorem FV.toIs_eq : ∀ (xs : List FV), FV.toIs xs = xs.map FV.toI
  | List.nil => rfl
  | x :: xs => by simp [FV.toIs, FV.toIs_eq xs]

/-- The constructor of the signature whose `CtorInfo` is `info`. -/
def sigCtor? (sig : Sig) (info : CtorInfo) : Option (InductiveId × Nat) :=
  (sig.find? fun e => LcnfProof.PassB.ctorInfoEq (ctorInfo e.1 e.2.1 e.2.2) info).map
    fun e => (e.1, e.2.1)

mutual
/-- The first-order value of a λpure value, with the constructors of `sig`. -/
def decFVI (sig : Sig) : IVal → Option FV
  | .num n => some (.nat n)
  | .pap f List.nil => if f == boxName then some .box else none
  | .ctor info objs List.nil =>
    match sigCtor? sig info, decFVIs sig objs with
    | some (i, c), some xs => some (.ctor i c xs)
    | _, _ => none
  | _ => none

def decFVIs (sig : Sig) : List IVal → Option (List FV)
  | List.nil => some List.nil
  | o :: os =>
    match decFVI sig o, decFVIs sig os with
    | some x, some xs => some (x :: xs)
    | _, _ => none
end

theorem decFVIs_eq (sig : Sig) : ∀ (os : List IVal), decFVIs sig os = os.mapM (decFVI sig)
  | List.nil => rfl
  | o :: os => by
    rw [decFVIs, decFVIs_eq sig os, List.mapM_cons]
    cases decFVI sig o <;> cases os.mapM (decFVI sig) <;> rfl

/-- The constructors of the signature have distinct `CtorInfo`s (a check). -/
def SigInj (sig : Sig) : Prop :=
  ∀ e ∈ sig, ∀ e' ∈ sig, ctorInfo e.1 e.2.1 e.2.2 = ctorInfo e'.1 e'.2.1 e'.2.2 →
    e.1 = e'.1 ∧ e.2.1 = e'.2.1

theorem sigCtor?_of_mem {sig : Sig} (hinj : SigInj sig) {i : InductiveId} {c n : Nat}
    (h : (i, c, n) ∈ sig) : sigCtor? sig (ctorInfo i c n) = some (i, c) := by
  unfold sigCtor?
  cases hf : sig.find? (fun e => LcnfProof.PassB.ctorInfoEq (ctorInfo e.1 e.2.1 e.2.2) (ctorInfo i c n)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf (i, c, n) h
    have hr : LcnfProof.PassB.ctorInfoEq (ctorInfo i c n) (ctorInfo i c n) = true := by
      simp [LcnfProof.PassB.ctorInfoEq]
    simp_all
  | some e =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    have he := LcnfProof.PassB.ctorInfoEq_sound hp
    obtain ⟨h1, h2⟩ := hinj e hm (i, c, n) h he
    simp only [Option.map_some, h1, h2]

theorem decFVI_toI {sig : Sig} (hinj : SigInj sig) (v : FV) :
    v.ok sig = true → decFVI sig v.toI = some v := by
  induction v using FV.rec (motive_2 := fun xs => FV.oks sig xs = true →
      (FV.toIs xs).mapM (decFVI sig) = some xs) with
  | nat n => intro _; simp only [FV.toI, decFVI]
  | box => intro _; simp only [FV.toI, boxI, decFVI, beq_self_eq_true, if_true]
  | ctor i c xs ih =>
    intro hv
    simp only [FV.ok, Bool.and_eq_true] at hv
    have hl : (FV.toIs xs).length = xs.length := by simp [FV.toIs_eq]
    have hm : decFVIs sig (FV.toIs xs) = some xs := by
      rw [decFVIs_eq]
      exact ih hv.2
    simp only [FV.toI, decFVI, hl, sigCtor?_of_mem hinj (sigHas_mem hv.1), hm]
  | nil => rfl
  | cons x xs ihx ihxs =>
    rename_i h
    simp only [FV.oks, Bool.and_eq_true] at h
    simp only [FV.toIs, List.mapM_cons, ihx h.1, ihxs h.2]
    rfl

/-! ## The builtins -/

/-- The λpure builtin of a first-order operation `f`: decode, apply, encode. -/
def gFOI (sig : Sig) (f : List FV → Option FV) (ws : List IVal) : Option IVal :=
  match ws.mapM (decFVI sig) with
  | some vs => (f vs).map FV.toI
  | none => none

/-- **The `Array` and `Int` builtins of pass B's λpure programs**, by their Lean names. -/
def aiPrimsB (sig : Sig) : Prims := fun f =>
  (aiOps.find? fun e => e.1 == f).map fun e => (e.2.1, gFOI sig e.2.2)

/-- `aiPrimsB sig`, else `natPrimsB`. -/
def primsAI (sig : Sig) : Prims := fun f =>
  match aiPrimsB sig f with
  | some r => some r
  | none => natPrimsB f

/-! ## First-order values -/

theorem toI_foi {B : Prop} (hB : B) (v : FV) : FOI B v.toI := by
  induction v using FV.rec (motive_2 := fun xs => ∀ o ∈ FV.toIs xs, FOI B o) with
  | nat n => exact .num n
  | box => exact .box hB
  | ctor i c xs ih => exact .ctor ih
  | nil => rename_i ho; cases ho
  | cons x xs ihx ihxs =>
    rename_i o ho
    simp only [FV.toIs, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact ihx
    · exact ihxs o ho

theorem mapM_some_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β},
    l.mapM f = some r → ∀ a ∈ l, ∃ b ∈ r, f a = some b
  | List.nil, _, _, _, ha => by cases ha
  | x :: xs, r, h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨b', hb', e⟩ := mapM_some_mem hbs a ha
      exact ⟨b', by simp [hb'], e⟩

/-- First-order values, element by element (structural on the list). -/
def FOIL (B : Prop) : List IVal → Prop
  | List.nil => True
  | o :: os => FOI B o ∧ FOIL B os

theorem FOIL.mem {B : Prop} : ∀ {os : List IVal}, FOIL B os → ∀ o ∈ os, FOI B o
  | List.nil, _, _, ho => by cases ho
  | o :: os, h, o', ho' => by
    rcases List.mem_cons.mp ho' with rfl | ho'
    · exact h.1
    · exact FOIL.mem h.2 o' ho'

mutual
theorem decFVI_foi {B : Prop} (hB : B) {sig : Sig} : ∀ (w : IVal) {v : FV}, decFVI sig w = some v →
    FOI B w
  | .num n, _, _ => .num n
  | .pap f List.nil, _, h => by
    simp only [decFVI] at h
    split at h
    · rename_i hf
      simp only [beq_iff_eq] at hf
      subst hf
      exact .box hB
    · cases h
  | .ctor info objs List.nil, _, h => by
    simp only [decFVI] at h
    split at h
    · rename_i i c xs _ hxs
      exact .ctor (FOIL.mem (decFVIs_foi hB objs hxs))
    · cases h
  | .erased, _, h | .str _, _, h | .pap _ (_ :: _), _, h | .ctor _ _ (_ :: _), _, h
  | .jp _ _ _, _, h => by simp [decFVI] at h

theorem decFVIs_foi {B : Prop} (hB : B) {sig : Sig} : ∀ (os : List IVal) {xs : List FV},
    decFVIs sig os = some xs → FOIL B os
  | List.nil, _, _ => trivial
  | o :: os, _, h => by
    simp only [decFVIs] at h
    split at h
    · rename_i x xs' hx hxs'
      exact ⟨decFVI_foi hB o hx, decFVIs_foi hB os hxs'⟩
    · cases h
end

theorem gFOI_foi {B : Prop} (hB : B) {sig : Sig} {f : List FV → Option FV} {ws : List IVal}
    {w : IVal} (h : gFOI sig f ws = some w) : (∀ v ∈ ws, FOI B v) ∧ FOI B w := by
  unfold gFOI at h
  split at h
  · rename_i vs hvs
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨r, -, rfl⟩ := h
    refine ⟨fun v hv => ?_, toI_foi hB r⟩
    obtain ⟨y, -, hy⟩ := mapM_some_mem hvs v hv
    exact decFVI_foi hB v hy
  · cases h

/-- **The builtins of `primsAI` read and return first-order values** (with `□` when `B`). -/
theorem foPrims_primsAI {B : Prop} (hB : B) (sig : Sig) : FOPrims B (primsAI sig) := by
  intro f ar g hp vs w hg
  unfold primsAI at hp
  split at hp
  · rename_i r hr
    cases hp
    unfold aiPrimsB at hr
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hr
    obtain ⟨e, -, -, rfl⟩ := hr
    exact gFOI_foi hB hg
  · exact NumPrims.fo Middle.M4.natPrimsB_num B f ar g hp vs w hg

/-! ## The λ□ realizer and the λpure builtin compute the same function -/

theorem decFV_spine {i : InductiveId} {c : Nat} : ∀ (ts : List LBTerm) (pre : List LBTerm)
    (pvs vs : List FV), decFV (mkApps (.construct i c List.nil) pre) = some (.ctor i c pvs) →
    List.Forall₂ (fun t v => decFV t = some v) ts vs →
    decFV (mkApps (.construct i c List.nil) (pre ++ ts)) = some (.ctor i c (pvs ++ vs))
  | List.nil, pre, pvs, _, h, .nil => by simpa using h
  | t :: ts, pre, pvs, v :: vs, h, .cons ht hts => by
    have h1 : decFV (mkApps (.construct i c List.nil) (pre ++ t :: List.nil)) =
        some (.ctor i c (pvs ++ v :: List.nil)) := by
      rw [mkApps_snoc']
      simp only [decFV, h, ht]
    have := decFV_spine ts (pre ++ t :: List.nil) (pvs ++ v :: List.nil) vs h1 hts
    simpa using this

theorem decFV_toLB {sig : Sig} (v : FV) : v.ok sig = true → decFV v.toLB = some v := by
  induction v using FV.rec (motive_2 := fun xs => FV.oks sig xs = true →
      List.Forall₂ (fun t v => decFV t = some v) (FV.toLBs xs) xs) with
  | nat n =>
    intro hn
    simp only [FV.ok, decide_eq_true_eq] at hn
    have h63 : n < 2 ^ 63 := by rw [AsmNat.smallMax_eq] at hn; omega
    rw [FV.toLB]
    simp only [AsmNat.enc, hn, ↓reduceIte, AsmNat.primN, decFV, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h63]
  | box => intro _; rfl
  | ctor i c xs ih =>
    intro hv
    simp only [FV.ok, Bool.and_eq_true] at hv
    rw [FV.toLB]
    have := decFV_spine (i := i) (c := c) (FV.toLBs xs) List.nil List.nil xs rfl (ih hv.2)
    simpa using this
  | nil => exact .nil
  | cons x xs ihx ihxs =>
    rename_i h
    simp only [FV.oks, Bool.and_eq_true] at h
    exact .cons (ihx h.1) (ihxs h.2)

theorem mapM_decFV_toLB {sig : Sig} : ∀ (vs : List FV), (∀ v ∈ vs, v.ok sig = true) →
    (vs.map FV.toLB).mapM decFV = some vs
  | List.nil, _ => rfl
  | v :: vs, h => by
    simp only [List.map_cons, List.mapM_cons, decFV_toLB v (h v (by simp)),
      mapM_decFV_toLB vs (fun x hx => h x (by simp [hx]))]
    rfl

theorem mapM_decFVI_toI {sig : Sig} (hinj : SigInj sig) : ∀ (vs : List FV),
    (∀ v ∈ vs, v.ok sig = true) → (vs.map FV.toI).mapM (decFVI sig) = some vs
  | List.nil, _ => rfl
  | v :: vs, h => by
    simp only [List.map_cons, List.mapM_cons, decFVI_toI hinj v (h v (by simp)),
      mapM_decFVI_toI hinj vs (fun x hx => h x (by simp [hx]))]
    rfl

/-- **The λ□ realizer of a first-order operation on encodings**: `gFO sig f` applied to the λ□
encodings of first-order values `vs` with the constructors of `sig` returns the encoding of
`f vs` (if that has the constructors of `sig`). -/
theorem gFO_toLB {sig : Sig} {f : List FV → Option FV} {vs : List FV} {r : FV}
    (hvs : ∀ v ∈ vs, v.ok sig = true) (hf : f vs = some r) (hr : r.ok sig = true) :
    gFO sig f (vs.map FV.toLB) = some r.toLB := by
  unfold gFO
  rw [mapM_decFV_toLB vs hvs]
  simp only [(FV.oks_iff sig vs).mpr hvs, if_true, hf, hr]

/-- **The λpure builtin of a first-order operation on encodings**: `gFOI sig f` applied to the
λpure encodings of `vs` returns the λpure encoding of `f vs`. With `gFO_toLB`: the realizer of
the λ□ program and the builtin of the λpure program compute the same function on the two
encodings. -/
theorem gFOI_toI {sig : Sig} (hinj : SigInj sig) {f : List FV → Option FV} {vs : List FV} {r : FV}
    (hvs : ∀ v ∈ vs, v.ok sig = true) (hf : f vs = some r) :
    gFOI sig f (vs.map FV.toI) = some r.toI := by
  unfold gFOI
  rw [mapM_decFVI_toI hinj vs hvs]
  simp [hf]

/-- The builtin of each operation of the table is its function `gFOI sig`, at its arity. -/
theorem aiPrimsB_of_mem {sig : Sig} {f : Name} {ar : Nat} {op : List FV → Option FV}
    (h : aiOps.find? (fun e => e.1 == f) = some (f, ar, op)) :
    aiPrimsB sig f = some (ar, gFOI sig op) := by
  simp [aiPrimsB, h]

end Middle.MachineFrag
