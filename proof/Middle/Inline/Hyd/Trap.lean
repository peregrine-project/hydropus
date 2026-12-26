import Middle.LPure.Step
import Middle.M4.DeadSim
import Middle.Inline.Hyd.Pass

/-!
# Unreachable code in the fragment of the reference counting

A `match` without alternatives (`False.rec` of an impossible branch) is `unreach` in λpure. The fragment that pure-veir counts
has no such code (`RcMain.okC`), so a program with an impossible branch in a reached function was refused.

`trapDs` writes `let x := ◾; return x` for `unreach`. The evaluator is stuck at `unreach`, so a program that returns never
gets there, and any code in its place keeps the result: **`trapDs_num`**. `trapW` keeps the program as it is where nothing changes
or the result fails `wcheck`, so also if the program itself does.

Only this direction holds: a program that gets to an `unreach` has no value, and its translation can have one. The theorems of the
route say nothing about such a program.
-/

open Lean Lean.Compiler.LCNF
open Pipeline E2E.NatE2E

namespace Middle.Inline.Hyd.Trap

open LcnfProof.Impure
open Middle Middle.M4
open Middle.Known (argsMention)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

/-! ## The pass -/

/-- The code in the place of `unreach`. -/
def trapCode : Code .impure :=
  let x : FVarId := ⟨`hyd.trap⟩
  .let { fvarId := x, binderName := `trap, type := LcnfProof.PassB.tobjTy, value := .erased } (.return x)

mutual
/-- `unreach` becomes `trapCode`. -/
def trapC : Code .impure → Code .impure
  | .let d k => .let d (trapC k)
  | .jp (.mk x n ps t v) k => .jp (.mk x n ps t (trapC v)) (trapC k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (trapAs alts))
  | .uset x i y k h => .uset x i y (trapC k) h
  | .sset x i off y ty k h => .sset x i off y ty (trapC k) h
  | .unreach _ => trapCode
  | c => c

def trapAs : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨trapAl l⟩

def trapAl : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => trapA a :: trapAl l

def trapA : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (trapC c) h
  | .ctorAlt i c h => .ctorAlt i (trapC c) h
  | .default c => .default (trapC c)
end

def trapDecl (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (trapC b)
    | .extern e => .extern e }

/-- **The pass.** -/
def trapDs (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map trapDecl

mutual
/-- The code has an `unreach`. -/
def hasTrap : Code .impure → Bool
  | .let _ k => hasTrap k
  | .jp (.mk _ _ _ _ v) k => hasTrap v || hasTrap k
  | .cases (.mk _ _ _ alts) => hasTrapAs alts
  | .uset _ _ _ k _ => hasTrap k
  | .sset _ _ _ _ _ k _ => hasTrap k
  | .unreach _ => true
  | _ => false

def hasTrapAs : Array (Alt .impure) → Bool
  | ⟨l⟩ => hasTrapAl l

def hasTrapAl : List (Alt .impure) → Bool
  | [] => false
  | a :: l => hasTrapA a || hasTrapAl l

def hasTrapA : Alt .impure → Bool
  | .alt _ _ c _ => hasTrap c
  | .ctorAlt _ c _ => hasTrap c
  | .default c => hasTrap c
end

/-- The pass where it changes something and keeps `wcheck`. -/
def trapW (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  if ds.any fun d => match d.value with
    | .code b => hasTrap b
    | .extern _ => false
  then
    let ds' := trapDs ds
    if E2E.NatW.wcheck ds' then ds' else ds
  else ds

/-! ## The simulation -/

/-- A join point: the body is translated. -/
def JT : LPure.JInv := fun G _ _ _ body body' => G = LPure.noG ∧ body' = trapC body

abbrev VT : IVal → IVal → Prop := LPure.V LPure.eqP JT
abbrev VTL : List IVal → List IVal → Prop := LPure.VL LPure.eqP JT
abbrev EnvT : IEnv → IEnv → Prop := LPure.EnvV LPure.eqP JT LPure.noG

variable {pr : Prims} {ds : Array (Decl .impure)}

theorem decl?_trap (f : Name) : (progP pr (trapDs ds)).decl? f = ((progP pr ds).decl? f).map trapDecl := by
  simp only [progP, trapDs, Array.find?_map]
  congr 1

theorem arity?_trap (f : Name) : (progP pr (trapDs ds)).arity? f = (progP pr ds).arity? f := by
  unfold IProg.arity?
  rw [decl?_trap]
  cases (progP pr ds).decl? f <;> rfl

theorem ctorSel_trap (t : Nat) : ∀ l : List (Alt .impure),
    (trapAl l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map trapC
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [trapAl, trapA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact ctorSel_trap t l
    | default c =>
      simp only [trapAl, trapA, List.findSome?_cons, ctorSel]
      exact ctorSel_trap t l

theorem defSel_trap : ∀ l : List (Alt .impure), (trapAl l).findSome? defSel = (l.findSome? defSel).map trapC
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [trapAl, trapA, List.findSome?_cons, defSel]
      exact defSel_trap l
    | default c => simp only [trapAl, trapA, List.findSome?_cons, defSel, Option.map_some]

theorem altForTag_trap (l : List (Alt .impure)) (t : Nat) :
    altForTag (trapAl l) t = (altForTag l t).map trapC := by
  rw [altForTag_eq, altForTag_eq, ctorSel_trap, defSel_trap]
  cases l.findSome? (ctorSel t) <;> rfl

/-- The simulation at the fuel `n`. -/
def Stmt (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ ρ ρ' c w, EnvT ρ ρ' → evalCode (progP pr ds) n ρ c = .ok w →
      ∃ w', evalCode (progP pr (trapDs ds)) n ρ' (trapC c) = .ok w' ∧ VT w w') ∧
  (∀ ρ ρ' e w, EnvT ρ ρ' → evalLet (progP pr ds) n ρ e = .ok w →
      ∃ w', evalLet (progP pr (trapDs ds)) n ρ' e = .ok w' ∧ VT w w') ∧
  LPure.CallSim JT (progP pr ds) (progP pr (trapDs ds)) n ∧
  LPure.ApplySim JT (progP pr ds) (progP pr (trapDs ds)) n

theorem declSim {n : Nat} (h : Stmt pr ds n) : LPure.DeclSim JT pr ds (trapDs ds) n :=
  fun f d b hd hv => ⟨trapDecl d, trapC b, by rw [decl?_trap, hd]; rfl, rfl, by simp [trapDecl, hv],
    fun ρ ρ' w hρ hb => h.1 ρ ρ' b w hρ hb⟩

theorem code_succ {n : Nat} (ih : Stmt pr ds n) {ρ ρ' : IEnv} {c : Code .impure} {w : IVal} (hρ : EnvT ρ ρ')
    (h : evalCode (progP pr ds) (n + 1) ρ c = .ok w) :
    ∃ w', evalCode (progP pr (trapDs ds)) (n + 1) ρ' (trapC c) = .ok w' ∧ VT w w' := by
  have no : ∀ x, ¬ LPure.noG x := fun _ h => h
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨a', e1, ha⟩ := ih.2.1 _ _ _ _ hρ h1
    obtain ⟨w', e2, hw⟩ := ih.1 _ _ _ _ (hρ.cons ha) h2
    exact ⟨w', by simp only [trapC, evalCode]; exact bind_eq_ok.mpr ⟨a', e1, e2⟩, hw⟩
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    simp only [trapC, evalCode]
    exact ih.1 _ _ _ _ (hρ.cons (LPure.V.jp (G := LPure.noG) hρ ⟨rfl, rfl⟩)) h
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [trapC, evalCode]
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some (no j) ej
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨rfl, rfl⟩ := hJ
        simp only at h2
        split at h2
        · rename_i hl
          obtain ⟨w', e2, hw⟩ := ih.1 _ _ _ _ (LPure.EnvV.bindParams hE hvs) h2
          refine ⟨w', bind_eq_ok.mpr ⟨vs', e1, ?_⟩, hw⟩
          simp only [ej']
          rw [ite_eq_left (by rw [← LPure.VL.length hvs]; exact hl)]
          exact e2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    simp only [trapC, trapAs, evalCode]
    have tg := LPure.find_bind_tagOf hρ (no dsc)
    have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
    have d2 : (Cases.mk tn rt dsc ({ toList := trapAl l } : Array _)).discr = dsc := rfl
    rw [d2, tg]
    rw [d1] at h
    revert h
    split
    · rename_i t ht
      have e : (Cases.mk tn rt dsc ({ toList := trapAl l } : Array _)).alts.toList = trapAl l := rfl
      have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
      rw [e, e', altForTag_trap]
      cases hc : altForTag l t with
      | none => intro h; cases h
      | some code => intro h; exact ih.1 _ _ _ _ hρ h
    · intro h; cases h
  | «return» x =>
    simp only [evalCode] at h ⊢
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      cases h
      obtain ⟨v', ex', hv⟩ := hρ.find_some (no x) ex
      simp only [trapC, evalCode, ex']
      exact ⟨v', rfl, hv⟩
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ (no x) (no y) h1
    obtain ⟨w', e2, hw⟩ := ih.1 _ _ _ _ (hρ.cons hu) h2
    simp only [trapC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ (no x) (no y) h1
    obtain ⟨w', e2, hw⟩ := ih.1 _ _ _ _ (hρ.cons hu) h2
    simp only [trapC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

theorem stmt_all (hpr : NumPrims pr) : ∀ n, Stmt pr ds n
  | 0 => ⟨fun _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ h => by simp [evalLet] at h,
      fun _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩
  | n + 1 =>
    have ih := stmt_all hpr n
    have har : ∀ f a, (progP pr ds).arity? f = some a → (progP pr (trapDs ds)).arity? f = some a :=
      fun f _ h => (arity?_trap f).trans h
    ⟨fun _ _ _ _ hρ h => code_succ ih hρ h,
      fun _ _ _ _ hρ h => LPure.let_step har ih.2.2.1 ih.2.2.2 hρ (fun _ h => h.elim) h,
      LPure.call_step (Middle.MachineFrag.NumPrims.fo hpr _) (fun f _ hd _ => by rw [decl?_trap, hd]; rfl) (declSim ih),
      LPure.apply_step har ih.2.2.1 ih.2.2.2⟩

/-- **The pass keeps the number that the program returns.** -/
theorem trapDs_num {n : Nat} (h : PureNL.Eval ds (.num n)) : PureNL.Eval (trapDs ds) (.num n) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨w, e, hr⟩ := LPure.entry_step (declSim (stmt_all (ds := ds) (pr := PB) natPrimsB_num k)) hk
  obtain rfl : w = .num n := by cases hr; rfl
  exact ⟨k, e⟩

theorem trapW_num {n : Nat} (h : PureNL.Eval ds (.num n)) : PureNL.Eval (trapW ds) (.num n) := by
  unfold trapW
  dsimp only
  split
  · split
    · exact trapDs_num h
    · exact h
  · exact h

theorem trapW_wcheck (h : E2E.NatW.wcheck ds = true) : E2E.NatW.wcheck (trapW ds) = true := by
  unfold trapW
  dsimp only
  split
  · split
    · assumption
    · exact h
  · exact h

end Middle.Inline.Hyd.Trap
