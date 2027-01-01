import Hydropus.Univ.PartialIs
import Hydropus.Univ.PartialRawCert
import Middle.E2E.EnvBuilt

/-!
# Certificates in pieces, for the kernel

The kernel keeps all that it has computed for a theorem, and a lookup in the array of the judgements is linear. Here a certificate is cut into pieces of
numbers (`Raw.Steps`), each with its own table of terms and with a theorem of its own. A judgement that a later piece uses is exported.

* `JdN`, `jdN`: a judgement as numbers, with the table of its terms.
* `pieceB`: the test of a piece, from the judgements that it imports. **`piece_sound`: the exported judgements have derivations.**
* `prefE k E`: the environment `E` without its last `k` entries. `EntryOK`, `entry_of`, **`envP_step`: `EnvP` one entry at a time.**
* **`isNatB_of_built`: the program is a number**, from a literal of its environment, `EnvP` and one judgement.
-/

set_option autoImplicit false

open Metalean

namespace Pm.NaturalModel.E4.Gen.Raw

open Pm.Metalean.StructSemantics Pm.Metalean.StructSemantics.Cert

variable {ζ : Sigs} {E : Env ζ} {ℓ k : ℕ} {L : Adm} {ν : Param ℓ → ℕ}

/-- A judgement as numbers: the table of its terms, the context, the two sides and the type. -/
abbrev JdN := List (List ℕ) × List ℕ × ℕ × ℕ × ℕ

/-- Reads a judgement. -/
def jdN (ζ : Sigs) (ℓ : ℕ) (c : JdN) : Jd ζ ℓ :=
  let T : Tab ζ ℓ := table c.1
  let Γ := ctx T c.2.1
  ⟨Γ.2, at' T Γ.1 c.2.2.1, at' T Γ.1 c.2.2.2.1, at' T Γ.1 c.2.2.2.2⟩

/-- The judgement has a derivation with levels up to `k`, at the instances `L`. -/
def HoldsN (E : Env ζ) (k : ℕ) (L : Adm) (ν : Param ℓ → ℕ) (c : JdN) : Prop := Holds E (TopOK (· ≤ k) (insts L ζ) ν) (jdN ζ ℓ c)

open EraseProof.ProgModel (exprEqRB exprEqRB_sound)

/-- Replaces `imax a b` by `b` if `a ≤ max 1 b`. The kernel does not find that these two are equal. -/
def simpR : RawLevel ℓ → RawLevel ℓ
  | .succ l => .succ (simpR l)
  | .max a b => .max (simpR a) (simpR b)
  | .imax a b => if RawLevel.decLeK (simpR a) (.max (.succ .zero) (simpR b)) then simpR b else .imax (simpR a) (simpR b)
  | l => l

theorem simpR_equiv (l : RawLevel ℓ) : simpR l ≈ l := .of_eval fun ν => by
  induction l with
  | zero | param => rfl
  | succ l h => simp only [simpR, RawLevel.eval, h]
  | max a b ha hb => simp only [simpR, RawLevel.eval, ha, hb]
  | imax a b ha hb =>
    simp only [simpR]
    split
    · rename_i h
      have h := (RawLevel.decLeK_iff ..).1 h ν
      simp only [RawLevel.eval, ha, hb] at h ⊢
      grind [Nat.imax]
    · simp only [RawLevel.eval, ha, hb]

def simpL (l : Level ℓ) : Level ℓ := Quotient.lift (s := inferInstance) (fun a => (Quotient.mk _ (simpR a) : Level ℓ))
  (fun a b h => Quotient.sound (Setoid.trans (simpR_equiv a) (Setoid.trans h (Setoid.symm (simpR_equiv b))))) l

theorem simpL_eq (l : Level ℓ) : simpL l = l := by
  induction l using Quotient.ind with | _ a => exact Quotient.sound (simpR_equiv a)

/-- `simpL` at all levels of a term. -/
def simpE : {n : ℕ} → Expr ζ ℓ n → Expr ζ ℓ n
  | _, .sort l => .sort (simpL l)
  | _, .const η ls => .const η fun i => simpL (ls i)
  | _, .ind η s ls ps is => .ind η s (fun i => simpL (ls i)) (fun i => simpE (ps i)) fun i => simpE (is i)
  | _, .ctor η s c ls ps fs rs => .ctor η s c (fun i => simpL (ls i)) (fun i => simpE (ps i)) (fun i => simpE (fs i)) fun i => simpE (rs i)
  | _, .recr η s ls l ps ms cs is x => .recr η s (fun i => simpL (ls i)) (simpL l) (fun i => simpE (ps i)) (fun i => simpE (ms i))
      (fun t c => simpE (cs t c)) (fun i => simpE (is i)) (simpE x)
  | _, .app a b => .app (simpE a) (simpE b)
  | _, .lam a b => .lam (simpE a) (simpE b)
  | _, .forallE a b => .forallE (simpE a) (simpE b)
  | _, e => e

theorem simpE_eq {n : ℕ} (e : Expr ζ ℓ n) : simpE e = e := by induction e <;> simp_all [simpE, simpL_eq]

/-- Equality of terms, by `exprEqRB`: the kernel decides whether two levels are equal that are written in two ways. -/
def eqN {n : ℕ} (a b : Expr ζ ℓ n) : Bool := if ℓ = 0 then exprEqRB 1000 a b else exprEqRB 1000 (simpE a) (simpE b)

theorem eqN_sound {n : ℕ} {a b : Expr ζ ℓ n} (h : eqN a b = true) : a = b := by
  unfold eqN at h
  split at h
  · exact exprEqRB_sound _ h
  · exact simpE_eq a ▸ simpE_eq b ▸ exprEqRB_sound _ h

/-- Equality of contexts. -/
def ctxEq : {b : ℕ} → Ctx ζ ℓ 0 b → Ctx ζ ℓ 0 b → Bool
  | _, .nil, .nil => true
  | _, .snoc Γ t, .snoc Γ' t' => ctxEq Γ Γ' && eqN t t'
  | _, _, _ => false

theorem ctxEq_sound : ∀ {b : ℕ} {Γ Γ' : Ctx ζ ℓ 0 b}, ctxEq Γ Γ' = true → Γ = Γ'
  | _, .nil, .nil, _ => rfl
  | _, .snoc Γ t, .snoc Γ' t', h => by
    simp only [ctxEq, Bool.and_eq_true] at h
    rw [ctxEq_sound h.1, eqN_sound h.2]

/-- Equality of judgements. -/
def sameN (i j : Jd ζ ℓ) : Bool :=
  if h : i.n = j.n then eqN (h ▸ i.a) j.a && eqN (h ▸ i.b) j.b && eqN (h ▸ i.t) j.t && ctxEq (h ▸ i.Γ) j.Γ else false

theorem sameN_eq {i j : Jd ζ ℓ} (h : sameN i j = true) : i = j := by
  obtain ⟨Γ, a, b, t⟩ := i
  obtain ⟨Γ', a', b', t'⟩ := j
  unfold sameN at h
  split at h <;> [skip; cases h]
  rename_i hn
  dsimp only at hn
  subst hn
  simp only [Bool.and_eq_true] at h
  rw [eqN_sound h.1.1.1, eqN_sound h.1.1.2, eqN_sound h.1.2, ctxEq_sound h.2]

/-- The judgements `js` are at the places `is`; the last judgement has the place 0. -/
def allN (acc : List (Jd ζ ℓ)) : List (Jd ζ ℓ) → List ℕ → Bool
  | .nil, _ => true
  | j :: js, i :: is => (acc[i]?).any (sameN · j) && allN acc js is
  | _ :: _, .nil => false

theorem allN_mem {acc : List (Jd ζ ℓ)} : ∀ {js : List (Jd ζ ℓ)} {is : List ℕ}, allN acc js is = true → ∀ j ∈ js, j ∈ acc
  | .nil, _, _, _, hj => nomatch hj
  | _ :: _, .nil, h, _, _ => nomatch h
  | j :: js, i :: is, h, j', hj => by
    simp only [allN, Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨⟨x, hx, hs⟩, h⟩ := h
    rcases List.mem_cons.1 hj with rfl | hj
    · exact sameN_eq hs ▸ List.mem_of_getElem? hx
    · exact allN_mem h j' hj

/-- Goes through the rule instances, with the last judgement first. -/
def runN (k : ℕ) (L : Adm) (ν : Param ℓ → ℕ) : List (Step E ℓ × List ℕ) → List (Jd ζ ℓ) → Option (List (Jd ζ ℓ))
  | .nil, acc => some acc
  | (s, is) :: c, acc => if jdB k L ν s.concl && allN acc s.prems is then runN k L ν c (s.concl :: acc) else none

theorem runN_sound : ∀ (c : List (Step E ℓ × List ℕ)) (acc acc' : List (Jd ζ ℓ)), (∀ j ∈ acc, Holds E (TopOK (· ≤ k) (insts L ζ) ν) j) →
    runN k L ν c acc = some acc' → ∀ j ∈ acc', Holds E (TopOK (· ≤ k) (insts L ζ) ν) j
  | .nil, _, _, ha, h => by cases h; exact ha
  | (s, is) :: c, acc, acc', ha, h => by
    unfold runN at h
    split at h <;> [skip; cases h]
    rename_i hs
    rw [Bool.and_eq_true] at hs
    exact runN_sound c _ _ (List.forall_mem_cons.2 ⟨s.sound (fun j hj => ha j (allN_mem hs.2 j hj)) (jdB_ok _ hs.1), ha⟩) h

/-- **The test of a piece**: the rule instances `s` from the judgements `im`, with the judgements `ex` at their places among the conclusions. -/
def pieceB (E : Env ζ) (k : ℕ) (L : Adm) (ν : Param ℓ → ℕ) (im : List JdN) (s : Steps) (ex : List (ℕ × JdN)) : Bool :=
  match runN k L ν (steps E s) (im.map (jdN ζ ℓ)) with
  | some js => ex.all fun e => (js[e.1]?).any (sameN · (jdN ζ ℓ e.2))
  | none => false

/-- **The exported judgements of a piece have derivations**, if the imported ones have. -/
theorem piece_sound {im : List JdN} {s : Steps} {ex : List (ℕ × JdN)} (hi : ∀ c ∈ im, HoldsN E k L ν c) (h : pieceB E k L ν im s ex = true) :
    ∀ c ∈ ex.map (·.2), HoldsN E k L ν c := by
  unfold pieceB at h
  split at h <;> [skip; cases h]
  rename_i js hr
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  obtain ⟨j, hj, hs⟩ := (Option.any_eq_true ..).1 (List.all_eq_true.1 h e he)
  unfold HoldsN
  rw [← sameN_eq hs]
  exact runN_sound _ _ _ (fun j hj => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hj; exact hi c hc) hr j (List.mem_of_getElem? hj)

/-- One exported judgement, by its place in the list. -/
theorem holdsN_at {cs : List JdN} (h : ∀ c ∈ cs, HoldsN E k L ν c) (i : ℕ) {c : JdN} (hi : cs[i]? = some c) : HoldsN E k L ν c :=
  h c (List.mem_of_getElem? hi)

theorem holdsN_nil : ∀ c ∈ ([] : List JdN), HoldsN E k L ν c := fun _ h => nomatch h
theorem holdsN_cons {c : JdN} {cs : List JdN} (h : HoldsN E k L ν c) (hs : ∀ c ∈ cs, HoldsN E k L ν c) : ∀ c' ∈ c :: cs, HoldsN E k L ν c' :=
  List.forall_mem_cons.2 ⟨h, hs⟩

/-! ## The environment, one entry at a time -/

/-- The signature without its last `k` entries. -/
def prefS : ℕ → Sigs → Sigs
  | 0, ζ => ζ
  | _ + 1, .nil => .nil
  | k + 1, .snoc ζ _ => prefS k ζ

/-- The environment without its last `k` entries. -/
def prefE : (k : ℕ) → {ζ : Sigs} → Env ζ → Env (prefS k ζ)
  | 0, _, E => E
  | _ + 1, _, .nil => .nil
  | k + 1, _, .snoc E _ => prefE k E

/-- The levels `us` as values of the parameters. -/
abbrev at0 (ℓ : ℕ) (us : List ℕ) : Param ℓ → ℕ := fun i => us.getD i.val 0

theorem at0_ofFn {ℓ : ℕ} (us : Param ℓ → ℕ) : at0 ℓ (List.ofFn us) = us := by funext i; simp [at0]

/-- What `EnvP` says of the last entry, at each instance. A constant `opaque` or an axiom has none here. -/
def EntryOK (k : ℕ) (L : Adm) : {ζ : Sigs} → Env ζ → Prop
  | _, .nil => True
  | _, .snoc (ζ := ζ) E (.def (ℓ := nl) t e) => ∀ x ∈ L, x.1 = ζ.length → DefeqP E (TopOK (· ≤ k) (insts L ζ) (at0 nl x.2)) .nil e e t
  | _, .snoc (ζ := ζ) E (.inductive (ι := ι) I) => ∀ x ∈ L, x.1 = ζ.length → BlockP E I (TopOK (· ≤ k) (insts L ζ) (at0 ι.nlevels x.2))
  | _, .snoc (ζ := ζ) _ _ => ∀ x ∈ L, x.1 ≠ ζ.length

/-- The last entry has no instance. -/
theorem entry_none : ∀ {ζ : Sigs} {E : Env ζ}, (L.all fun x => x.1 + 1 != ζ.length) = true → EntryOK k L E
  | _, .nil, _ => trivial
  | _, .snoc (ζ := ζ) E e, h => by
    have h' : ∀ x ∈ L, x.1 ≠ ζ.length := fun x hx e => by simpa [Sigs.length, e] using List.all_eq_true.1 h x hx
    cases e <;> first | exact h' | exact fun x hx e => (h' x hx e).elim

/-- The last entry has only the instance `us`, and the judgements `cs` are those that its test reads: one for a definition. -/
def entryB (ℓ : ℕ) (L : Adm) (us : List ℕ) (cs : List JdN) : {ζ : Sigs} → Env ζ → Bool
  | _, .snoc (ζ := ζ) _ (.def (ℓ := nl) t e) => if ℓ = nl then
      (L.all fun x => x.1 != ζ.length || x.2 == us) && cs.any fun c => sameN (jdN ζ nl c) (.ty .nil e t) else false
  | _, .snoc (ζ := ζ) _ (.inductive (ι := ι) I) => if ℓ = ι.nlevels then
      (L.all fun x => x.1 != ζ.length || x.2 == us) && blockB I (cs.map (jdN ζ _)).toArray else false
  | _, _ => false

/-- **The last entry, from judgements with derivations.** -/
theorem entry_of {us : List ℕ} {cs : List JdN} : ∀ {ζ : Sigs} {E : Env ζ}, (∀ c ∈ cs, HoldsN (prefE 1 E) k L (at0 ℓ us) c) →
    entryB ℓ L us cs E = true → EntryOK k L E
  | _, .snoc (ζ := ζ) E (.def t e), h, hb => by
    simp only [entryB] at hb
    split at hb
    case isFalse => cases hb
    subst ℓ
    rw [Bool.and_eq_true] at hb
    intro x hx hp
    have hu := List.all_eq_true.1 hb.1 x hx
    simp only [hp, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hu
    obtain ⟨c, hc, hs⟩ := List.any_eq_true.1 hb.2
    have h := h c hc
    unfold HoldsN at h
    rw [show jdN (prefS 1 (ζ.snoc _)) _ c = _ from sameN_eq hs] at h
    exact hu ▸ h
  | _, .snoc (ζ := ζ) E (.inductive I), h, hb => by
    simp only [entryB] at hb
    split at hb
    case isFalse => cases hb
    subst ℓ
    rw [Bool.and_eq_true] at hb
    intro x hx hp
    have hu := List.all_eq_true.1 hb.1 x hx
    simp only [hp, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hu
    rw [hu]
    exact blockB_ok (fun j hj => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hj); exact h c hc) hb.2

/-- **`EnvP` with one entry more.** -/
theorem envP_step (k : ℕ) (L : Adm) : ∀ {ζ : Sigs} {E : Env ζ}, EnvP (· ≤ k) (prefE 1 E) (insts L _) → EntryOK k L E → EnvP (· ≤ k) E (insts L ζ)
  | _, .nil, _, _ => .nil _
  | _, .snoc _ (.def _ _), h, ho => .defn h fun us hu => at0_ofFn us ▸ ho _ hu rfl
  | _, .snoc _ (.inductive _), h, ho => .ind h fun us hu => at0_ofFn us ▸ ho _ hu rfl
  | _, .snoc _ (.opaque _), h, ho => .opaq h fun _ hu => (ho _ hu rfl).elim
  | _, .snoc _ (.axiom _), h, ho => .ax h fun _ hu => (ho _ hu rfl).elim
  | _, .snoc _ (.quot _), h, ho => .quot h fun _ hu => (ho _ hu rfl).elim

end Pm.NaturalModel.E4.Gen.Raw

namespace Hydropus.Univ

open Lean EraseProof.ProgModel.Gen Middle.FrontProg.EnvLit Middle.E2E.EnvSteps NaturalModel.E4.Gen EraseProof
open EraseProof.Test.NVL (mN)
open Pm.Metalean.StructSemantics (EnvP)
open Pm.Metalean.StructSemantics.Cert (Adm insts)
open Pm.NaturalModel.E4.Gen.Raw

/-- The judgement `c` says that the program is the number `i`. -/
def goalB {P : List ConstantInfo} (g : GEnv P) (k i : ℕ) (e : Lean.Expr) (c : JdN) : Bool :=
  (natTermAt g k k e).any fun p => sameN (jdN g.ζ 0 c) ⟨.nil, p.1.2, natLitM p.1.1 i, mN p.1.1⟩

/-- **The program is the number `i`**: the literal `L` is its environment, and `EnvP` and the judgement `c` have derivations. -/
theorem isNatB_of_built {m k n i : ℕ} {P : List ConstantInfo} {L : CLit} {A : Adm} {e : Lean.Expr} {c : JdN} (h : BuiltAt k n P L)
    (hk : k < EraseProof.ProgModel.SlowW.wOff ∧ n ≤ P.length) (hE : EnvP (· ≤ m) L.E (insts A L.ζ)) (hc : HoldsN L.E m A (at0 0 .nil) c)
    (hg : goalB (L.genv h.lit) k i e c = true) : IsNatB m k P e i := by
  obtain ⟨p, hp, hs⟩ := (Option.any_eq_true ..).1 hg
  refine ⟨_, ?_, p, hp, _, hE, ?_⟩
  · unfold buildEnvL
    rw [ite_eq_right (by omega)]
    exact h.run _ hk.2
  · unfold HoldsN at hc
    rw [show jdN L.ζ 0 c = _ from sameN_eq hs, Subsingleton.elim (at0 0 .nil) (·.elim0)] at hc
    exact hc

/-! ## The premise `DerivedJ` -/

/-- Judgements with derivations, in place of a certificate. -/
abbrev Held {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (m : ℕ) (A : Adm) := {cs : List JdN // ∀ c ∈ cs, HoldsN E m A (at0 0 .nil) c}

/-- Tests `f` on these judgements. -/
def Held.test {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {m : ℕ} {A : Adm} (q : Held E m A)
    (f : Array (Pm.Metalean.StructSemantics.Cert.Jd ζ 0) → Bool) : Bool := f ⟨q.1.map (jdN ζ 0)⟩

/-- **`DerivedJ` from a literal of the environment, `EnvP`, and a tree whose judgements have derivations.** -/
theorem derivedJ_of_built {m k n : ℕ} {P : List ConstantInfo} {L : CLit} {s : Middle.FrontProg.Closed.FrontSrc} (h : BuiltAt k n P L)
    (hk : k < EraseProof.ProgModel.SlowW.wOff ∧ n ≤ P.length) {A : Adm} (hE : EnvP (· ≤ m) L.E (insts A L.ζ))
    (c : Pm.NaturalModel.E4.Gen.TreeC L.ζ (Held L.E m A)) (hA : c.L = A)
    (hc : progB k (L.genv h.lit : GEnv P) s (c.ok Held.test L.E P L.B) = true) : DerivedJ m k P s := by
  refine derivedJ_of_progB (g := L.genv h.lit) ?_ hc fun hf => ⟨_, _, c, hA.symm ▸ hE, fun q f hq => ⟨_, hq, fun j hj => ?_⟩, hf⟩
  · unfold buildEnvL
    rw [ite_eq_right (by omega)]
    exact h.run _ hk.2
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hj)
    have h := q.2 x hx
    rw [show at0 0 .nil = _root_.NaturalModel.Struct3.ν0 from Subsingleton.elim ..] at h
    exact hA.symm ▸ h

end Hydropus.Univ
