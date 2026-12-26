import LcnfProof.Semantics
import LcnfProof.Sim.Simulation

/-!
# Runs in environments that agree on the free variables

The LCNF semantics stores the whole environment in a closure (`Val.clo`), so a run in an
environment with more bindings gives closures with other environments. `VEq` relates values up to
the environments of closures, which need only agree on the free variables of the closure's body
(`Occ`). `frame`: two runs of the same code in environments that agree on its free variables give
results related by `VEq`, for a program whose builtins respect `VEq` (`PrimResp`); on first-order
values `VEq` is equality (`VEq.eq_of_firstOrder`).
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Keq

/-- The variable of an argument. -/
def argFV : Arg .pure → List FVarId
  | .fvar x => [x]
  | _ => []

/-- The variables of a `let` value. -/
def letFV : LetValue .pure → List FVarId
  | .proj _ _ x _ => [x]
  | .const _ _ args _ => args.toList.flatMap argFV
  | .fvar f args => f :: args.toList.flatMap argFV
  | _ => []

/-- `x` occurs free in the code. The variables of an alternative of a `cases` include its fields
(a constructor value may have fewer fields than the alternative binds; the others are then read
from the environment). -/
inductive Occ : Code .pure → FVarId → Prop
  | letV {d : LetDecl .pure} {k : Code .pure} {x : FVarId} : x ∈ letFV d.value → Occ (.let d k) x
  | letK {d : LetDecl .pure} {k : Code .pure} {x : FVarId} : Occ k x → x ≠ d.fvarId →
      Occ (.let d k) x
  | funV {d : FunDecl .pure} {k : Code .pure} {h} {x : FVarId} : Occ d.value x →
      x ∉ funParams d → Occ (.fun d k h) x
  | funK {d : FunDecl .pure} {k : Code .pure} {h} {x : FVarId} : Occ k x → x ≠ d.fvarId →
      Occ (.fun d k h) x
  | jpV {d : FunDecl .pure} {k : Code .pure} {x : FVarId} : Occ d.value x → x ∉ funParams d →
      Occ (.jp d k) x
  | jpK {d : FunDecl .pure} {k : Code .pure} {x : FVarId} : Occ k x → x ≠ d.fvarId →
      Occ (.jp d k) x
  | jmpJ {j : FVarId} {args : Array (Arg .pure)} : Occ (.jmp j args) j
  | jmpA {j : FVarId} {args : Array (Arg .pure)} {x : FVarId} :
      x ∈ args.toList.flatMap argFV → Occ (.jmp j args) x
  | discr {cs : Cases .pure} : Occ (.cases cs) cs.discr
  | alt {cs : Cases .pure} {x : FVarId} {ps : List FVarId} {code : Code .pure} {c : Name} :
      altFor cs.alts.toList c = some (ps, code) → Occ code x → Occ (.cases cs) x
  | onlyAlt {cs : Cases .pure} {x : FVarId} {ps : List FVarId} {code : Code .pure} :
      onlyAlt cs.alts.toList = some (ps, code) → Occ code x → Occ (.cases cs) x
  | ret {x : FVarId} : Occ (.return x) x

mutual
/-- Values up to the environments of closures. -/
inductive VEq : Val → Val → Prop
  | erased : VEq .erased .erased
  | nat (n : Nat) : VEq (.nat n) (.nat n)
  | str (s : String) : VEq (.str s) (.str s)
  | ctor {c : Name} {ws ws' : List Val} : VEqL ws ws' → VEq (.ctor c ws) (.ctor c ws')
  | fn {c : Name} {ws ws' : List Val} : VEqL ws ws' → VEq (.fn c ws) (.fn c ws')
  | clo {ρ ρ' : Env} {ps : List FVarId} {body : Code .pure} :
      (∀ x, Occ body x → x ∉ ps → OVEq (ρ.find? x) (ρ'.find? x)) →
      VEq (.clo ρ ps body) (.clo ρ' ps body)
/-- Argument by argument. -/
inductive VEqL : List Val → List Val → Prop
  | nil : VEqL [] []
  | cons {a b : Val} {as bs : List Val} : VEq a b → VEqL as bs → VEqL (a :: as) (b :: bs)
/-- On optional values. -/
inductive OVEq : Option Val → Option Val → Prop
  | none : OVEq none none
  | some {a b : Val} : VEq a b → OVEq (some a) (some b)
end

/-- On results. -/
inductive RVEq : Res Val → Res Val → Prop
  | ok {a b : Val} : VEq a b → RVEq (.ok a) (.ok b)
  | stuck : RVEq .stuck .stuck
  | timeout : RVEq .timeout .timeout

/-- Environments that agree on the variables satisfying `X`. -/
def EnvEq (X : FVarId → Prop) (ρ ρ' : Env) : Prop := ∀ x, X x → OVEq (ρ.find? x) (ρ'.find? x)

/-- The builtins of the program respect `VEq`. -/
def PrimResp (P : Prog) : Prop :=
  ∀ c ar f, P.prim? c = some (ar, f) → ∀ ws ws', VEqL ws ws' → OVEq (f ws) (f ws')

/-! ## Basic lemmas -/

theorem VEqL.length_eq : ∀ {ws ws' : List Val}, VEqL ws ws' → ws.length = ws'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [VEqL.length_eq h]

theorem VEqL.append : ∀ {as bs cs ds : List Val}, VEqL as bs → VEqL cs ds → VEqL (as ++ cs) (bs ++ ds)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons ha hl, h => .cons ha (VEqL.append hl h)

theorem VEqL.take : ∀ (k : Nat) {ws ws' : List Val}, VEqL ws ws' → VEqL (ws.take k) (ws'.take k)
  | 0, _, _, _ => by simp; exact .nil
  | _ + 1, _, _, .nil => by simp; exact .nil
  | k + 1, _, _, .cons ha hl => by simpa using VEqL.cons ha (VEqL.take k hl)

theorem VEqL.drop : ∀ (k : Nat) {ws ws' : List Val}, VEqL ws ws' → VEqL (ws.drop k) (ws'.drop k)
  | 0, _, _, h => by simpa using h
  | _ + 1, _, _, .nil => by simp; exact .nil
  | k + 1, _, _, .cons _ hl => by simpa using VEqL.drop k hl

theorem VEqL.getElem? : ∀ {ws ws' : List Val} (i : Nat), VEqL ws ws' → OVEq ws[i]? ws'[i]?
  | _, _, _, .nil => by simp; exact .none
  | _, _, 0, .cons ha _ => by simpa using OVEq.some ha
  | _, _, i + 1, .cons _ hl => by simpa using VEqL.getElem? i hl

/-- The result of a lookup. -/
theorem RVEq.ofOption {o o' : Option Val} (h : OVEq o o') : RVEq (.ofOption o) (.ofOption o') := by
  cases h with
  | none => exact .stuck
  | some h => exact .ok h

/-- Results of argument lists. -/
inductive RLVEq : Res (List Val) → Res (List Val) → Prop
  | ok {as bs : List Val} : VEqL as bs → RLVEq (.ok as) (.ok bs)
  | stuck : RLVEq .stuck .stuck
  | timeout : RLVEq .timeout .timeout

theorem argVal_veq {X : FVarId → Prop} {ρ ρ' : Env} (h : EnvEq X ρ ρ') {a : Arg .pure}
    (ha : ∀ x ∈ argFV a, X x) : RVEq (argVal ρ a) (argVal ρ' a) := by
  cases a with
  | fvar x => exact RVEq.ofOption (h x (ha x (by simp [argFV])))
  | erased => simp only [argVal]; exact .ok .erased
  | type _ _ => simp only [argVal]; exact .ok .erased

theorem mapM_argVal_veq {X : FVarId → Prop} {ρ ρ' : Env} (h : EnvEq X ρ ρ') :
    ∀ {as : List (Arg .pure)}, (∀ x ∈ as.flatMap argFV, X x) →
      RLVEq (as.mapM (argVal ρ)) (as.mapM (argVal ρ'))
  | [], _ => .ok .nil
  | a :: as, hx => by
    rw [List.mapM_cons, List.mapM_cons]
    have h1 := argVal_veq h (a := a) (fun x hx' => hx x (by simp [hx']))
    have h2 := mapM_argVal_veq h (as := as) (fun x hx' => hx x (by
      simp only [List.flatMap_cons, List.mem_append]; exact .inr hx'))
    generalize argVal ρ a = r1 at h1 ⊢
    generalize argVal ρ' a = r2 at h1 ⊢
    generalize as.mapM (argVal ρ) = l1 at h2 ⊢
    generalize as.mapM (argVal ρ') = l2 at h2 ⊢
    cases h1 with
    | ok hab =>
      cases h2 with
      | ok hl => exact .ok (.cons hab hl)
      | stuck => exact .stuck
      | timeout => exact .timeout
    | stuck => exact .stuck
    | timeout => exact .timeout

theorem argVals_veq {X : FVarId → Prop} {ρ ρ' : Env} (h : EnvEq X ρ ρ') {args : Array (Arg .pure)}
    (hx : ∀ x ∈ args.toList.flatMap argFV, X x) : RLVEq (argVals ρ args) (argVals ρ' args) :=
  mapM_argVal_veq h hx

theorem mkCtor_veq (c : Name) {ws ws' : List Val} (h : VEqL ws ws') :
    RVEq (mkCtor c ws) (mkCtor c ws') := by
  unfold mkCtor
  split
  · exact .ok (.nat 0)
  · split
    · cases h with
      | nil => exact .stuck
      | cons ha hl =>
        cases hl with
        | cons _ _ => cases ha <;> exact .stuck
        | nil =>
          cases ha with
          | nat n => exact .ok (.nat _)
          | _ => exact .stuck
    · exact .ok (.ctor h)

/-- Lookups in pair lists with the same keys and related values. -/
theorem find_zip_veq (x : FVarId) :
    ∀ {l l' : List (FVarId × Val)}, List.Forall₂ (fun p q => p.1 = q.1 ∧ VEq p.2 q.2) l l' →
      (∀ ρ ρ' : Env, (x ∉ l.map Prod.fst → OVEq (ρ.find? x) (ρ'.find? x)) →
        OVEq (Env.find? (l ++ ρ) x) (Env.find? (l' ++ ρ') x))
  | [], [], .nil, ρ, ρ', h => by simpa using h (by simp)
  | p :: l, q :: l', .cons ⟨h1, h2⟩ hl, ρ, ρ', h => by
    by_cases hx : p.1 = x
    · have hq : q.1 = x := h1 ▸ hx
      simp only [Env.find?, List.cons_append, List.find?_cons, hx, hq, beq_self_eq_true,
        Option.map_some]
      exact .some h2
    · have hq : ¬ q.1 = x := h1 ▸ hx
      have := find_zip_veq x hl ρ ρ' (fun hn => h (by
        simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨fun e => hx e.symm, hn⟩))
      simpa [Env.find?, List.find?_cons, hx, hq] using this

theorem forall₂_zip {ps : List FVarId} :
    ∀ {vs vs' : List Val}, VEqL vs vs' →
      List.Forall₂ (fun p q => p.1 = q.1 ∧ VEq p.2 q.2) (ps.zip vs) (ps.zip vs') := by
  induction ps with
  | nil => intro vs vs' _; simp
  | cons p ps ih =>
    intro vs vs' h
    cases h with
    | nil => simp
    | cons ha hl => exact .cons ⟨rfl, ha⟩ (ih hl)

theorem forall₂_app {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m₁ m₂ : List β}, List.Forall₂ R l₁ m₁ → List.Forall₂ R l₂ m₂ →
      List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hab hl, h => .cons hab (forall₂_app hl h)

theorem forall₂_reverse {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : List.Forall₂ R l.reverse l'.reverse := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.reverse_cons]
    exact forall₂_app ih (.cons hab .nil)

/-- `bindParams` with related values, on environments that agree where the parameters bind
nothing. -/
theorem find_bind_veq {ρ ρ' : Env} {ps : List FVarId} {vs vs' : List Val} (x : FVarId)
    (hv : VEqL vs vs') (hρ : x ∉ (ps.zip vs).map Prod.fst → OVEq (ρ.find? x) (ρ'.find? x)) :
    OVEq ((bindParams ρ ps vs).find? x) ((bindParams ρ' ps vs').find? x) := by
  unfold bindParams
  refine find_zip_veq x (forall₂_reverse (forall₂_zip hv)) ρ ρ' (fun hn => hρ ?_)
  simpa [List.map_reverse] using hn

/-- The keys of `ps.zip vs` are among `ps`. -/
theorem mem_zip_fst {ps : List FVarId} {vs : List Val} {x : FVarId}
    (h : x ∈ (ps.zip vs).map Prod.fst) : x ∈ ps := by
  obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip hm).1

/-- With as many values as parameters, the keys are the parameters. -/
theorem mem_zip_fst_of_le {ps : List FVarId} {vs : List Val} {x : FVarId} (hl : ps.length ≤ vs.length)
    (h : x ∈ ps) : x ∈ (ps.zip vs).map Prod.fst := by
  rw [List.map_fst_zip hl]; exact h

theorem RVEq.bind {r r' : Res Val} {f g : Val → Res Val} (h : RVEq r r')
    (hfg : ∀ a b, VEq a b → RVEq (f a) (g b)) : RVEq (r >>= f) (r' >>= g) := by
  cases h with
  | ok hab => exact hfg _ _ hab
  | stuck => exact .stuck
  | timeout => exact .timeout

theorem RLVEq.bind {r r' : Res (List Val)} {f g : List Val → Res Val} (h : RLVEq r r')
    (hfg : ∀ a b, VEqL a b → RVEq (f a) (g b)) : RVEq (r >>= f) (r' >>= g) := by
  cases h with
  | ok hab => exact hfg _ _ hab
  | stuck => exact .stuck
  | timeout => exact .timeout

theorem envEq_nil (X : FVarId → Prop) : EnvEq X [] [] := fun _ _ => by
  simp [Env.find?]; exact .none

theorem VEqL.map_erased (ps : List FVarId) : VEqL (ps.map fun _ => Val.erased) (ps.map fun _ => Val.erased) := by
  induction ps with
  | nil => exact .nil
  | cons _ _ ih => exact .cons .erased ih

theorem envEq_cons {X : FVarId → Prop} {ρ ρ' : Env} {y : FVarId} {a b : Val} (hab : VEq a b)
    (h : ∀ x, X x → x ≠ y → OVEq (ρ.find? x) (ρ'.find? x)) : EnvEq X ((y, a) :: ρ) ((y, b) :: ρ') := by
  intro x hx
  by_cases hxy : x = y
  · subst hxy; simp [Env.find?]; exact .some hab
  · have := h x hx hxy
    have hyx : ¬ y = x := fun e => hxy e.symm
    simpa [Env.find?, List.find?_cons, hyx] using this

/-! ## The frame lemma -/

/-- The statement at one clock. -/
def FrameAt (P : Prog) (n : Nat) : Prop :=
  (∀ (ρ ρ' : Env) (c : Code .pure), EnvEq (Occ c) ρ ρ' →
    RVEq (evalCode P n ρ c) (evalCode P n ρ' c)) ∧
  (∀ (ρ ρ' : Env) (v : LetValue .pure), EnvEq (· ∈ letFV v) ρ ρ' →
    RVEq (evalLet P n ρ v) (evalLet P n ρ' v)) ∧
  (∀ (v v' : Val) (ws ws' : List Val), VEq v v' → VEqL ws ws' →
    RVEq (applyVal P n v ws) (applyVal P n v' ws'))

theorem frame_code {P : Prog} {n : Nat} (ih : FrameAt P n) :
    ∀ (ρ ρ' : Env) (c : Code .pure), EnvEq (Occ c) ρ ρ' →
      RVEq (evalCode P (n + 1) ρ c) (evalCode P (n + 1) ρ' c) := by
  obtain ⟨ihC, ihL, ihA⟩ := ih
  intro ρ ρ' c h
  cases c with
  | «let» d k =>
    simp only [evalCode]
    refine RVEq.bind (ihL ρ ρ' d.value (fun x hx => h x (.letV hx))) (fun a b hab => ?_)
    exact ihC _ _ k (envEq_cons hab (fun x hx hne => h x (.letK hx hne)))
  | «fun» d k hp =>
    simp only [evalCode]
    refine ihC _ _ k (envEq_cons (.clo fun y hy hyp => h y (.funV hy hyp)) ?_)
    exact fun x hx hne => h x (.funK hx hne)
  | jp d k =>
    simp only [evalCode]
    refine ihC _ _ k (envEq_cons (.clo fun y hy hyp => h y (.jpV hy hyp)) ?_)
    exact fun x hx hne => h x (.jpK hx hne)
  | jmp j args =>
    simp only [evalCode]
    refine RLVEq.bind (argVals_veq h (fun x hx => .jmpA hx)) (fun vs vs' hvs => ?_)
    have hj := h j .jmpJ
    generalize ρ.find? j = o at hj ⊢
    generalize ρ'.find? j = o' at hj ⊢
    cases hj with
    | none => exact .stuck
    | some hab =>
      cases hab with
      | clo hclo =>
        rename_i ρ1 ρ2 ps body
        have hlen := VEqL.length_eq hvs
        simp only [← hlen]
        split
        · rename_i hl
          refine ihC _ _ body (fun x hx => find_bind_veq x hvs (fun hn => hclo x hx ?_))
          intro hxp
          exact hn (mem_zip_fst_of_le (by simp at hl; omega) hxp)
        · exact .stuck
      | _ => exact .stuck
  | cases cs =>
    simp only [evalCode]
    have hd := h cs.discr .discr
    generalize ρ.find? cs.discr = o at hd ⊢
    generalize ρ'.find? cs.discr = o' at hd ⊢
    cases hd with
    | none => exact .stuck
    | some hab =>
      cases hab with
      | erased =>
        simp only
        split
        · rename_i ps code hoa
          refine ihC _ _ code (fun x hx => find_bind_veq x (VEqL.map_erased ps) (fun _ => ?_))
          exact h x (.onlyAlt hoa hx)
        · exact .stuck
      | nat m =>
        cases m with
        | zero =>
          simp only
          split
          · rename_i ps code hal
            exact ihC _ _ code (fun x hx => h x (.alt hal hx))
          · exact .stuck
        | succ m =>
          simp only
          split
          · rename_i ps code hal
            refine ihC _ _ code (fun x hx => find_bind_veq x (.cons (.nat m) .nil) (fun _ => ?_))
            exact h x (.alt hal hx)
          · exact .stuck
      | ctor hl =>
        rename_i c ws ws'
        simp only
        split
        · rename_i ps code np nf hal hpc
          split
          · exact ihC _ _ code (fun x hx => h x (.alt hal hx))
          · refine ihC _ _ code (fun x hx => find_bind_veq x (VEqL.drop np hl) (fun _ => ?_))
            exact h x (.alt hal hx)
        · exact .stuck
      | _ => exact .stuck
  | «return» x =>
    simp only [evalCode]
    exact RVEq.ofOption (h x .ret)
  | unreach _ =>
    simp only [evalCode]
    exact .stuck
  | _ =>
    simp only [evalCode]
    exact .stuck

theorem frame_let {P : Prog} {n : Nat} (ih : FrameAt P n) :
    ∀ (ρ ρ' : Env) (v : LetValue .pure), EnvEq (· ∈ letFV v) ρ ρ' →
      RVEq (evalLet P (n + 1) ρ v) (evalLet P (n + 1) ρ' v) := by
  obtain ⟨ihC, ihL, ihA⟩ := ih
  intro ρ ρ' v h
  cases v with
  | lit l =>
    cases l with
    | nat m => simp only [evalLet]; exact .ok (.nat m)
    | str s => simp only [evalLet]; exact .ok (.str s)
    | _ => simp only [evalLet]; exact .stuck
  | erased => simp only [evalLet]; exact .ok .erased
  | proj S i x hp =>
    simp only [evalLet]
    have hx := h x (by simp [letFV])
    generalize ρ.find? x = o at hx ⊢
    generalize ρ'.find? x = o' at hx ⊢
    cases hx with
    | none => exact .stuck
    | some hab =>
      cases hab with
      | ctor hl =>
        rename_i c ws ws'
        simp only
        split
        · rename_i np nf hpc
          exact RVEq.ofOption (VEqL.getElem? _ hl)
        · exact .stuck
      | _ => exact .stuck
  | const c us args hp =>
    simp only [evalLet]
    refine RLVEq.bind (argVals_veq h (fun x hx => by simpa [letFV] using hx)) (fun vs vs' hvs => ?_)
    have hlen := VEqL.length_eq hvs
    split
    · rename_i np nf hpc
      simp only [← hlen]
      split
      · exact mkCtor_veq c hvs
      · exact .stuck
    · split
      · rename_i d hd
        split
        · rename_i body hb
          split
          · exact RVEq.bind (ihC [] [] body (envEq_nil _)) (fun a b hab => ihA a b vs vs' hab hvs)
          · exact ihA _ _ vs vs' (.fn .nil) hvs
        · exact .stuck
      · exact ihA _ _ vs vs' (.fn .nil) hvs
  | fvar f args =>
    simp only [evalLet]
    refine RLVEq.bind (argVals_veq h (fun x hx => by simp [letFV, hx])) (fun vs vs' hvs => ?_)
    have hf := h f (by simp [letFV])
    generalize ρ.find? f = o at hf ⊢
    generalize ρ'.find? f = o' at hf ⊢
    cases hf with
    | none => exact .stuck
    | some hab => exact ihA _ _ vs vs' hab hvs
  | _ => simp only [evalLet]; exact .stuck

theorem frame_apply {P : Prog} (hP : PrimResp P) {n : Nat} (ih : FrameAt P n) :
    ∀ (v v' : Val) (ws ws' : List Val), VEq v v' → VEqL ws ws' →
      RVEq (applyVal P (n + 1) v ws) (applyVal P (n + 1) v' ws') := by
  obtain ⟨ihC, ihL, ihA⟩ := ih
  intro v v' ws ws' hv hws
  cases hws with
  | nil => simp only [applyVal]; exact .ok hv
  | cons ha hl =>
    rename_i a b as bs
    cases hv with
    | erased => simp only [applyVal]; exact .ok .erased
    | clo hclo =>
      rename_i ρ1 ρ2 ps body
      have hlen : (a :: as).length = (b :: bs).length := VEqL.length_eq (.cons ha hl)
      have hws : VEqL (a :: as) (b :: bs) := .cons ha hl
      simp only [applyVal]
      rw [← hlen]
      split
      · rename_i hlt
        refine .ok (.clo fun x hx hxd => find_bind_veq x hws (fun hn => hclo x hx ?_))
        intro hxp
        have : x ∈ ps.take (a :: as).length := by
          rw [← List.take_append_drop (a :: as).length ps, List.mem_append] at hxp
          exact hxp.resolve_right hxd
        exact hn (mem_zip_fst_of_le (by simp; omega) this)
      · rename_i hge
        refine RVEq.bind (ihC _ _ body (fun x hx => find_bind_veq x (VEqL.take ps.length hws)
          (fun hn => hclo x hx ?_))) (fun r r' hr => ihA r r' _ _ hr (VEqL.drop ps.length hws))
        intro hxp
        have h1 := VEqL.length_eq hl
        exact hn (mem_zip_fst_of_le (by simp at hge ⊢; omega) hxp)
    | fn hus =>
      rename_i c us us'
      have hall : VEqL (us ++ a :: as) (us' ++ b :: bs) := VEqL.append hus (.cons ha hl)
      have hlen := VEqL.length_eq hall
      simp only [applyVal]
      split
      · rename_i d hd
        split
        · rename_i body hb
          rw [← hlen]
          split
          · exact .ok (.fn hall)
          · exact RVEq.bind (ihC _ _ body (fun x _ => find_bind_veq x (VEqL.take _ hall)
              (fun _ => by simp [Env.find?]; exact .none)))
              (fun r r' hr => ihA r r' _ _ hr (VEqL.drop _ hall))
        · exact .stuck
      · split
        · rename_i ar f hpf
          rw [← hlen]
          split
          · exact .ok (.fn hall)
          · exact RVEq.bind (RVEq.ofOption (hP c ar f hpf _ _ (VEqL.take ar hall)))
              (fun r r' hr => ihA r r' _ _ hr (VEqL.drop ar hall))
        · exact .stuck
    | _ => simp only [applyVal]; exact .stuck

/-- **The frame lemma.** At every clock, runs of the same code (`let` value, application) in
environments that agree on its free variables (on related values) give related results. -/
theorem frame {P : Prog} (hP : PrimResp P) : ∀ n, FrameAt P n
  | 0 => ⟨fun _ _ _ _ => by simp only [evalCode]; exact .timeout,
      fun _ _ _ _ => by simp only [evalLet]; exact .timeout,
      fun _ _ _ _ _ _ => by simp only [applyVal]; exact .timeout⟩
  | n + 1 => ⟨frame_code (frame hP n), frame_let (frame hP n), frame_apply hP (frame hP n)⟩

mutual
/-- On a first-order value `VEq` is equality. -/
theorem VEq.eq_of_firstOrder : ∀ {w w' : Val}, FirstOrder w → VEq w w' → w' = w
  | _, _, .erased, .erased => rfl
  | _, _, .nat _, .nat _ => rfl
  | _, _, .ctor _ _ hfo, .ctor hl => by rw [VEqL.eq_of_firstOrder hfo hl]
theorem VEqL.eq_of_firstOrder : ∀ {ws ws' : List Val}, (∀ a ∈ ws, FirstOrder a) → VEqL ws ws' →
    ws' = ws
  | _, _, _, .nil => rfl
  | _, _, h, .cons ha hl => by
    rw [VEq.eq_of_firstOrder (h _ List.mem_cons_self) ha,
      VEqL.eq_of_firstOrder (fun a hm => h a (List.mem_cons_of_mem _ hm)) hl]
end

/-- **First-order results do not depend on the variables that do not occur.** A run of code in
an environment that returns a first-order value returns the same value in every environment that
agrees on the free variables of the code. -/
theorem evalCode_frame {P : Prog} (hP : PrimResp P) {n : Nat} {ρ ρ' : Env} {c : Code .pure}
    {w : Val} (h : EnvEq (Occ c) ρ ρ') (hw : evalCode P n ρ c = .ok w) (hfo : FirstOrder w) :
    evalCode P n ρ' c = .ok w := by
  have := (frame hP n).1 ρ ρ' c h
  rw [hw] at this
  generalize evalCode P n ρ' c = r at this ⊢
  cases this with
  | ok hab => rw [VEq.eq_of_firstOrder hfo hab]

end LcnfProof.Keq
