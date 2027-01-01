import Middle.Glob.Defs
import Middle.Known.Rel
import Std.Data.HashSet.Lemmas

/-!
# The selection of the shared constants in linear time

`Glob.selK` asks for each constant whether it evaluates (`evalsB`), and runs the interpreter, whose environment is a list: quadratic in the length of the
body, for the table of a program above all. The body of such a constant is static (`staticC`): it always has a value if its variables are bound,
its constructors have all fields and the constants that it reads have values. `need` checks this with a set of the bound variables, and returns a clock that is
enough. Where it says nothing the interpreter runs as before. `selK_csimp`: the selection is equal.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Fast

open LcnfProof.Impure
open LcnfProof (Res)
open Middle.Glob

/-- The argument has a value if the variables `S` are bound. -/
def argIn (S : Std.HashSet FVarId) : Arg .impure → Bool
  | .fvar x => S.contains x
  | _ => true

/-- A clock that is enough for the value, if the constants have the clocks `T`. -/
def needLV (T : Std.HashMap Name Nat) (S : Std.HashSet FVarId) : LetValue .impure → Option Nat
  | .lit _ => some 1
  | .erased => some 1
  | .ctor i args _ => if args.toList.length == i.size && args.toList.all (argIn S) then some 1 else none
  | .fap c args _ => if args.toList.isEmpty then T[c]?.map (· + 1) else none
  | _ => none

/-- A clock that is enough for static code. -/
def need (T : Std.HashMap Name Nat) : Std.HashSet FVarId → Code .impure → Option Nat
  | S, .let d k => match needLV T S d.value with
    | some m => (need T (S.insert d.fvarId) k).map fun n => max m n + 1
    | none => none
  | S, .return x => if S.contains x then some 1 else none
  | _, _ => none

/-- The clocks `T` are enough for the constants. -/
def ClockOK (P : IProg) (T : Std.HashMap Name Nat) : Prop :=
  ∀ (c : Name) (m : Nat), T[c]? = some m → ∀ F, m ≤ F → ∃ v, callDecl P F c [] = .ok v

def Bound (S : Std.HashSet FVarId) (ρ : IEnv) : Prop := ∀ x, S.contains x = true → ∃ v, ρ.find? x = some v

theorem Bound.insert {S : Std.HashSet FVarId} {ρ : IEnv} (h : Bound S ρ) (x : FVarId) (v : IVal) : Bound (S.insert x) ((x, v) :: ρ) := by
  intro y hy
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hy
  by_cases hxy : x = y
  · subst hxy; exact ⟨v, by simp [IEnv.find?]⟩
  · obtain ⟨w, hw⟩ := h y (hy.resolve_left hxy)
    refine ⟨w, ?_⟩
    simpa [IEnv.find?, List.find?_cons, beq_eq_false_iff_ne.2 hxy] using hw

theorem argVals_ok {S : Std.HashSet FVarId} {ρ : IEnv} (h : Bound S ρ) : ∀ l : List (Arg .impure), l.all (argIn S) = true →
    ∃ vs, l.mapM (argVal ρ) = .ok vs ∧ vs.length = l.length
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, ha => by
    rw [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨vs, h1, h2⟩ := argVals_ok h l ha.2
    have : ∃ v, argVal ρ a = .ok v := by
      cases a with
      | fvar x => obtain ⟨v, hv⟩ := h x ha.1; exact ⟨v, by simp [argVal, hv, Res.ofOption]⟩
      | erased => exact ⟨_, rfl⟩
      | type _ => exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := this
    refine ⟨v :: vs, ?_, by simp [h2]⟩
    rw [List.mapM_cons, hv, h1]; rfl

theorem needLV_ok {P : IProg} {T : Std.HashMap Name Nat} (hT : ClockOK P T) {S : Std.HashSet FVarId} {ρ : IEnv} (h : Bound S ρ)
    {v : LetValue .impure} {m : Nat} (hm : needLV T S v = some m) {F : Nat} (hF : m ≤ F) : ∃ w, evalLet P F ρ v = .ok w := by
  cases v <;> simp only [needLV] at hm <;> first | cases hm; done | skip
  · cases hm; obtain ⟨F, rfl⟩ := Nat.exists_eq_add_of_le' hF; exact ⟨_, by rw [evalLet]⟩
  · cases hm; obtain ⟨F, rfl⟩ := Nat.exists_eq_add_of_le' hF; exact ⟨_, by rw [evalLet]⟩
  · split at hm <;> cases hm
    rename_i i args _ hc
    rw [Bool.and_eq_true] at hc
    obtain ⟨vs, h1, h2⟩ := argVals_ok h _ hc.2
    obtain ⟨F, rfl⟩ := Nat.exists_eq_add_of_le' hF
    refine ⟨.ctor i vs [], ?_⟩
    have hl : (vs.length == i.size) = true := by rw [h2]; exact hc.1
    rw [evalLet, show argVals ρ args = .ok vs from h1]
    show (if (vs.length == i.size) = true then _ else _) = _
    rw [ite_eq_left hl]
  · split at hm
    case isFalse => cases hm
    rename_i c args _ hc
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨F, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hF)
    obtain ⟨v, hv⟩ := hT c n hn F (by omega)
    refine ⟨v, ?_⟩
    rw [evalLet, show argVals ρ args = .ok [] by unfold argVals; rw [List.isEmpty_iff.1 hc]; rfl]
    exact hv

theorem need_ok {P : IProg} {T : Std.HashMap Name Nat} (hT : ClockOK P T) : ∀ (c : Code .impure) {S : Std.HashSet FVarId} {ρ : IEnv} {m : Nat},
    Bound S ρ → need T S c = some m → ∀ F, m ≤ F → ∃ v, evalCode P F ρ c = .ok v
  | .let d k, S, ρ, m, h, hm, F, hF => by
    rw [need] at hm
    split at hm
    · rename_i m1 h1
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hm
      obtain ⟨F, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hF)
      obtain ⟨w, hw⟩ := needLV_ok hT h h1 (F := F) (by omega)
      obtain ⟨v, hv⟩ := need_ok hT k (h.insert d.fvarId w) hn F (by omega)
      exact ⟨v, by rw [evalCode, hw]; exact hv⟩
    · cases hm
  | .return x, S, ρ, m, h, hm, F, hF => by
    rw [need] at hm
    split at hm
    · rename_i hx
      cases hm
      obtain ⟨F, rfl⟩ := Nat.exists_eq_add_of_le' hF
      obtain ⟨v, hv⟩ := h x hx
      exact ⟨v, by rw [evalCode, hv]; rfl⟩
    · cases hm
  | .jp .., _, _, _, _, hm, _, _ => by simp [need] at hm
  | .cases .., _, _, _, _, hm, _, _ => by simp [need] at hm
  | .uset .., _, _, _, _, hm, _, _ => by simp [need] at hm
  | .sset .., _, _, _, _, hm, _, _ => by simp [need] at hm
  | .jmp .., _, _, _, _, hm, _, _ => by simp [need] at hm
  | .unreach .., _, _, _, _, hm, _, _ => by simp [need] at hm
  | .oset .., _, _, _, _, hm, _, _ => by simp [need] at hm
  | .setTag .., _, _, _, _, hm, _, _ => by simp [need] at hm
  | .inc .., _, _, _, _, hm, _, _ => by simp [need] at hm
  | .dec .., _, _, _, _, hm, _, _ => by simp [need] at hm
  | .del .., _, _, _, _, hm, _, _ => by simp [need] at hm

/-- The clock of a constant without parameters. -/
def needC (P : IProg) (T : Std.HashMap Name Nat) (c : Name) : Option Nat :=
  match P.decl? c with
  | some d => match d.value with
    | .code b => if d.params.size == 0 then (need T {} b).map (· + 1) else none
    | .extern _ => none
  | none => none

theorem needC_ok {P : IProg} {T : Std.HashMap Name Nat} (hT : ClockOK P T) {c : Name} {m : Nat} (hm : needC P T c = some m) {F : Nat} (hF : m ≤ F) :
    ∃ v, callDecl P F c [] = .ok v := by
  unfold needC at hm
  split at hm
  · rename_i d hd
    split at hm
    · rename_i b hb
      split at hm
      · rename_i hp
        obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hm
        obtain ⟨F, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hF)
        have hr : bindParams [] (declParams d) [] = [] := by simp [bindParams]
        obtain ⟨v, hv⟩ := need_ok hT b (S := {}) (ρ := []) (fun x hx => by simp at hx) hn F (by omega)
        refine ⟨v, ?_⟩
        rw [callDecl, hd]
        simp only [hb]
        rw [ite_eq_left (by simpa using hp), hr, hv]
      · cases hm
    · cases hm
  · cases hm

theorem ClockOK.insert {P : IProg} {T : Std.HashMap Name Nat} (hT : ClockOK P T) {c : Name} {m : Nat} (hm : needC P T c = some m) :
    ClockOK P (T.insert c m) := by
  intro c' m' h F hF
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i e
    cases h; rw [← beq_iff_eq.1 e]; exact needC_ok hT hm hF
  · exact hT c' m' h F hF

/-- `evalsB` by the clock, or by the interpreter. -/
def evalsF (P : IProg) (c : Name) (o : Option Nat) : Bool := match o with
  | some m => m ≤ initFuel || evalsB P c
  | none => evalsB P c

theorem evalsF_eq {P : IProg} {T : Std.HashMap Name Nat} (hT : ClockOK P T) (c : Name) : evalsF P c (needC P T c) = evalsB P c := by
  unfold evalsF
  split
  · rename_i m hm
    by_cases h : m ≤ initFuel
    · obtain ⟨v, hv⟩ := needC_ok hT hm h
      simp [h, evalsB, hv]
    · simp [h]
  · rfl

/-- `constOK` with the answer of `evalsB`. -/
def constOKF (P : IProg) (K : List Name) (c : Name) (ev : Unit → Bool) : Bool :=
  c != LcnfProof.PassB.mainName && !K.contains c &&
    match P.decl? c with
    | some d =>
      d.params.size == 0 &&
        (match d.value with
         | .code b => staticC K b && allocC b && ev ()
         | .extern _ => false)
    | none => false

theorem constOKF_eq (P : IProg) (K : List Name) (c : Name) : constOKF P K c (fun _ => evalsB P c) = constOK P K c := rfl

/-- `selK` with the clocks of the constants that are selected. -/
def selGo (P : IProg) : List Name → List Name → Std.HashMap Name Nat → List Name
  | [], K, _ => K
  | c :: cs, K, T =>
    if K.length < maxK && constOKF P K c (fun _ => evalsF P c (needC P T c)) then
      selGo P cs (K ++ [c]) (match needC P T c with
        | some m => T.insert c m
        | none => T)
    else selGo P cs K T

theorem selGo_eq (P : IProg) : ∀ (cs K : List Name) (T : Std.HashMap Name Nat), ClockOK P T →
    selGo P cs K T = cs.foldl (fun K c => if K.length < maxK && constOK P K c then K ++ [c] else K) K
  | [], _, _, _ => rfl
  | c :: cs, K, T, hT => by
    rw [selGo, List.foldl_cons, evalsF_eq hT, constOKF_eq]
    split
    · refine selGo_eq P cs _ _ ?_
      split
      · rename_i hm; exact hT.insert hm
      · exact hT
    · exact selGo_eq P cs K T hT

/-- `selK` in linear time. -/
def selKF (P : IProg) (names : List Name) : List Name := selGo P names [] {}

@[csimp] theorem selK_csimp : @Middle.Glob.selK = @selKF := by
  funext P names
  exact (selGo_eq P names [] {} fun c m h => by simp at h).symm

end Middle.Inline.Hyd.Fast
