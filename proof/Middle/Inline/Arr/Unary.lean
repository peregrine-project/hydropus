import Middle.Inline.Arr.Lists

/-!
# Functions on one number

A machine word is a number in the program. Its conversions are remainders, and each front has them in functions of its own: `UInt8.toNat` is the identity
or a remainder by 256, and `UInt8.ofNat` a remainder by 256, in one function or in a chain of calls. So a fixed tree does not describe them.

`uf` computes from the code of a function on one argument the list of the moduli of its remainders, in their order; `[]` is the identity.
**`uf_ok`**: the function returns the argument after these remainders (`URel`). The operations then ask for a property of the list: `red8` (the function is the
remainder by 256), `idU` (it changes no number below 256).
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront

namespace Middle.Inline.Arr

/-! ## The analysis -/

/-- What is known of a variable: a literal, or the argument after some remainders. -/
inductive U
  | lit (n : Nat)
  | red (ms : List Nat)

/-- The moduli of a tree; `r` gives those of the functions that it calls, `env` what is known of its variables. -/
def ufT (r : Name → Option (List Nat)) (env : List U) : T → Option (List Nat)
  | .ret (.v k) => match env[k]? with
    | some (.red ms) => some ms
    | _ => none
  | .bind (.nat n) k => ufT r (env ++ [.lit n]) k
  | .bind (.call g [.v a]) k => match env[a]?, r g with
    | some (.red ms), some ms' => ufT r (env ++ [.red (ms ++ ms')]) k
    | _, _ => none
  | .bind (.call g [.v a, .v b]) k => match env[a]?, env[b]? with
    | some (.red ms), some (.lit n) => if g = ``Nat.mod then ufT r (env ++ [.red (ms ++ [n])]) k else none
    | _, _ => none
  | _ => none

/-- **The moduli of the function `g` on one argument**, with calls of depth at most `d`. -/
def uf (P : IProg) (ord : Ord) (fuel : Nat) : Nat → Name → Option (List Nat)
  | 0, _ => none
  | d + 1, g => (treeO P ord fuel g).bind (ufT (uf P ord fuel d) [.red []])

/-! ## What a function computes -/

/-- The remainders by the members of the list, one after the other. -/
def mods (ms : List Nat) (a : Nat) : Nat := ms.foldl (· % ·) a

/-- `w` is `u` after the remainders. Without a remainder, `u` can be any value. -/
def URel (ms : List Nat) (u w : IVal) : Prop := (ms = [] ∧ w = u) ∨ ∃ a, u = .num a ∧ w = .num (mods ms a)

theorem URel.trans {ms ms' : List Nat} {u v w : IVal} (h : URel ms u v) (h' : URel ms' v w) : URel (ms ++ ms') u w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
  · simpa using h'
  · rcases h' with ⟨rfl, rfl⟩ | ⟨b, h1, rfl⟩
    · exact .inr ⟨a, rfl, by simp⟩
    · cases h1; exact .inr ⟨a, rfl, by simp [mods]⟩

theorem URel.num {ms : List Nat} {a : Nat} {w : IVal} (h : URel ms (.num a) w) : w = .num (mods ms a) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨b, h1, rfl⟩
  · rfl
  · cases h1; rfl

/-- The knowledge of a variable is true, for the argument `u`. -/
def U.ok (u : IVal) : U → IVal → Prop
  | .lit n, v => v = .num n
  | .red ms, v => URel ms u v

variable {qs : List (Decl .impure)} {ord : Ord}

theorem listRel_get {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, ListRel R l l' → ∀ {i : Nat} {a : α} {b : β},
    l[i]? = some a → l'[i]? = some b → R a b
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons h hr, 0, _, _, h1, h2 => by cases h1; cases h2; exact h
  | _, _, .cons h hr, i + 1, _, _, h1, h2 => listRel_get hr (i := i) (by simpa using h1) (by simpa using h2)

theorem listRel_snoc {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, ListRel R l l' → ∀ {a : α} {b : β}, R a b →
    ListRel R (l ++ [a]) (l' ++ [b])
  | _, _, .nil, _, _, h => .cons h .nil
  | _, _, .cons h hr, _, _, h' => .cons h (listRel_snoc hr h')

theorem ufT_ok (hN : natOK (progC qs) ord) {n : Nat} {u : IVal} {r : Name → Option (List Nat)}
    (hr : ∀ g ms v w, r g = some ms → CallV (progC qs) ord n g [v] w → URel ms v w) : ∀ (t : T) {env : List U} {vs : List IVal} {ms : List Nat}
    {w : IVal}, ufT r env t = some ms → ListRel (U.ok u) env vs → t.Sem (CallV (progC qs) ord n) vs w → URel ms u w := by
  intro t
  induction t with
  | no => intro _ _ _ _ _ _ hs; exact hs.elim
  | ite => intro _ _ _ _ h; simp [ufT] at h
  | ret x =>
    intro env vs ms w h he hs
    cases x with
    | er => simp [ufT] at h
    | v k =>
      simp only [ufT] at h
      split at h
      · rename_i ms' h1; cases h; exact listRel_get he h1 hs
      · cases h
  | bind q k ih =>
    intro env vs ms w h he hs
    obtain ⟨x, h1, h2⟩ := hs
    unfold ufT at h
    split at h
    · cases ‹T.bind _ _ = _›
    · cases ‹T.bind _ _ = _›
      exact ih h (listRel_snoc he h1) h2
    · cases ‹T.bind _ _ = _›
      split at h
      · rename_i a _ _ _ ms₁ ms₂ h3 h4
        obtain ⟨us, h5, h6⟩ := h1
        simp only [List.mapM_cons, List.mapM_nil, Ar.val] at h5
        obtain ⟨v, h7, h5⟩ := Option.bind_eq_some_iff.1 h5
        cases h5
        exact ih h (listRel_snoc he ((listRel_get he h3 h7 : URel ms₁ u v).trans (hr _ _ _ _ h4 h6))) h2
      · cases h
    · cases ‹T.bind _ _ = _›
      split at h
      · rename_i a b _ _ _ ms₁ m h3 h4
        split at h
        · rename_i hg
          subst hg
          obtain ⟨us, h5, h6⟩ := h1
          simp only [List.mapM_cons, List.mapM_nil, Ar.val] at h5
          obtain ⟨v, h7, h5⟩ := Option.bind_eq_some_iff.1 h5
          obtain ⟨l, h8, h5⟩ := Option.bind_eq_some_iff.1 h5
          obtain ⟨v', h9, h8⟩ := Option.bind_eq_some_iff.1 h8
          cases h8; cases h5
          cases (listRel_get he h4 h9 : v' = .num m)
          obtain ⟨c, rfl, rfl⟩ := mod_call hN h6
          exact ih h (listRel_snoc he ((listRel_get he h3 h7 : URel ms₁ u _).trans (.inr ⟨c, rfl, rfl⟩))) h2
        · cases h
      · cases h
    · cases h

/-- **The function `g` computes its remainders.** -/
theorem uf_ok (hN : natOK (progC qs) ord) {fuel : Nat} : ∀ (d : Nat) {g : Name} {ms : List Nat}, uf (progC qs) ord fuel d g = some ms →
    ∀ {n : Nat} {u w : IVal}, CallV (progC qs) ord n g [u] w → URel ms u w
  | 0, _, _, h => by cases h
  | d + 1, g, ms, h => by
    intro hc
    obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, -, hs⟩ := cut_run h1 hc
    exact ufT_ok hN (fun _ _ _ _ h3 h4 => uf_ok hN d h3 h4) t h2 (.cons (.inl ⟨rfl, rfl⟩) .nil) hs

/-! ## The properties of the list -/

/-- The function is the remainder by 256. -/
def red8 (ms : List Nat) : Bool := ms.all (· % 256 == 0) && ms.getLast? == some 256

/-- The function changes no number below 256. -/
def idU (ms : List Nat) : Bool := ms.all (256 ≤ ·)

theorem mods_mod : ∀ {ms : List Nat} (a : Nat), (∀ m ∈ ms, m % 256 = 0) → mods ms a % 256 = a % 256
  | [], _, _ => rfl
  | m :: ms, a, h => by
    have h1 : mods (m :: ms) a = mods ms (a % m) := rfl
    rw [h1, mods_mod _ fun k hk => h k (List.mem_cons_of_mem _ hk)]
    exact Nat.mod_mod_of_dvd a (Nat.dvd_of_mod_eq_zero (h m List.mem_cons_self))

theorem mods_red8 {ms : List Nat} (h : red8 ms = true) (a : Nat) : mods ms a = a % 256 := by
  simp only [red8, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨ms', rfl⟩ := List.getLast?_eq_some_iff.1 h2
  have : mods (ms' ++ [256]) a = mods ms' a % 256 := by simp [mods]
  rw [this, mods_mod a fun m hm => h1 m (List.mem_append_left _ hm)]

/-- A remainder by 256 returns only for a number. -/
theorem URel.red8 {ms : List Nat} {u w : IVal} (hr : URel ms u w) (h : red8 ms = true) : ∃ a, u = .num a ∧ w = .num (a % 256) := by
  rcases hr with ⟨rfl, -⟩ | ⟨a, h1, h2⟩
  · simp [Arr.red8] at h
  · exact ⟨a, h1, by rw [h2, mods_red8 h]⟩

theorem mods_zero : ∀ (ms : List Nat), mods ms 0 = 0
  | [] => rfl
  | m :: ms => by have := mods_zero ms; simpa [mods] using this

theorem mods_idU : ∀ {ms : List Nat}, idU ms = true → ∀ {b : Nat}, b < 256 → mods ms b = b
  | [], _, _, _ => rfl
  | m :: ms, h, b, hb => by
    simp only [idU, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : mods (m :: ms) b = mods ms (b % m) := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega)]
    exact mods_idU h.2 hb

/-! ## The search for the orders -/

/-- The functions that a tree calls, in their order. -/
def T.calls : T → List Name
  | .bind (.call g _) k => g :: k.calls
  | .bind _ k => k.calls
  | .ite _ a b => a.calls ++ b.calls
  | _ => []

/-- The orders of the parameters for `uf`: the parameter that counts, for `g` and the functions that it calls. -/
def ufOrd (P : IProg) (fuel : Nat) : Nat → Name → Option Ord
  | 0, _ => none
  | d + 1, g => do
    let (ar, t) ← treeD P fuel g
    let hs := (t.calls.filter fun h => (P.decl? h).isSome).eraseDups
    let os : Ord ← hs.foldlM (fun (os : Ord) h => if (Ord.get os h).isSome then some os else (ufOrd P fuel d h).map (os ++ ·)) ([] : Ord)
    let i ← (List.range ar).find? fun i => (uf P ((g, [i]) :: os) fuel (d + 1) g).isSome
    return (g, [i]) :: os

end Middle.Inline.Arr
