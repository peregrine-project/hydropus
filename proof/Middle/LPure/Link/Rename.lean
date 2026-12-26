import Middle.LPure.Link.Box
import Middle.M4.KnownSim

/-!
# Renamed variables keep the results

`RC L c c'`: the code `c'` is `c` with each variable `x` of the list `L` renamed to `ren L x`, the variable with the number of the place
of `x` in `L`; what the interpreter does not read may differ: types, binder names, the type name of a `cases`, the names of
constructors, and the number of fields in the head of an alternative.
`RR R r r'`: two results are both a timeout, both stuck, or related values. `stmtR_all`: a run of renamed code has a related result
**at the same fuel**, so the simulation holds in both directions. `evalDecl_num_iff`: at a number.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.LPure.Link

open LcnfProof.Impure
open LcnfProof.PassB.N (natPrimsB)
open Middle.Known (find?_cons_eq find?_cons_ne)

/-! ## Renamed code -/

/-- The new name of `x`. -/
def ren (L : List FVarId) (x : FVarId) : FVarId := vId (L.idxOf x)

theorem ren_inj {L : List FVarId} {x y : FVarId} (hx : x ∈ L) (hy : y ∈ L) (h : ren L x = ren L y) : x = y := by
  simp only [ren, vId, FVarId.mk.injEq, Name.num.injEq, true_and] at h
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  rw [← h1, ← h2]
  simp only [h]

/-- Renamed arguments. An argument that is not a variable has the value `erased`. -/
inductive RArg (L : List FVarId) : Arg .impure → Arg .impure → Prop
  | fvar {x : FVarId} : x ∈ L → RArg L (.fvar x) (.fvar (ren L x))
  | other {a : Arg .impure} : (∀ x, a ≠ .fvar x) → RArg L a .erased

def RArgs (L : List FVarId) (as as' : Array (Arg .impure)) : Prop := List.Forall₂ (RArg L) as.toList as'.toList

/-- Constructors with the same tag and number of fields. -/
def RI (i i' : CtorInfo) : Prop := i'.cidx = i.cidx ∧ i'.size = i.size

inductive RVal (L : List FVarId) : LetValue .impure → LetValue .impure → Prop
  | lit {l l' : LitValue} : litVal l' = litVal l → RVal L (.lit l) (.lit l')
  | erased : RVal L .erased .erased
  | ctor {i i' : CtorInfo} {as as' : Array (Arg .impure)} : RI i i' → RArgs L as as' → RVal L (.ctor i as) (.ctor i' as')
  | oproj {i : Nat} {x : FVarId} : x ∈ L → RVal L (.oproj i x) (.oproj i (ren L x))
  | uproj {i : Nat} {x : FVarId} : x ∈ L → RVal L (.uproj i x) (.uproj i (ren L x))
  | sproj {n o : Nat} {x : FVarId} : x ∈ L → RVal L (.sproj n o x) (.sproj n o (ren L x))
  | fap {f : Name} {as as' : Array (Arg .impure)} : RArgs L as as' → RVal L (.fap f as) (.fap f as')
  | pap {f : Name} {as as' : Array (Arg .impure)} : RArgs L as as' → RVal L (.pap f as) (.pap f as')
  | fvar {x : FVarId} {as as' : Array (Arg .impure)} : x ∈ L → RArgs L as as' → RVal L (.fvar x as) (.fvar (ren L x) as')

mutual
/-- **Renamed code.** -/
inductive RC (L : List FVarId) : Code .impure → Code .impure → Prop
  | «let» {d d' : LetDecl .impure} {k k' : Code .impure} : d.fvarId ∈ L → d'.fvarId = ren L d.fvarId →
      RVal L d.value d'.value → RC L k k' → RC L (.let d k) (.let d' k')
  | jp {d d' : FunDecl .impure} {k k' : Code .impure} : d.fvarId ∈ L → d'.fvarId = ren L d.fvarId →
      (∀ x ∈ jpParams d, x ∈ L) → jpParams d' = (jpParams d).map (ren L) → RC L d.value d'.value → RC L k k' →
      RC L (.jp d k) (.jp d' k')
  | jmp {j : FVarId} {as as' : Array (Arg .impure)} : j ∈ L → RArgs L as as' → RC L (.jmp j as) (.jmp (ren L j) as')
  | cases {c c' : Cases .impure} : c.discr ∈ L → c'.discr = ren L c.discr → RAl L c.alts.toList c'.alts.toList →
      RC L (.cases c) (.cases c')
  | ret {x : FVarId} : x ∈ L → RC L (.return x) (.return (ren L x))
  | unreach {t t' : Lean.Expr} : RC L (.unreach t) (.unreach t')
inductive RAl (L : List FVarId) : List (Alt .impure) → List (Alt .impure) → Prop
  | nil : RAl L [] []
  | ctorAlt {i i' : CtorInfo} {k k' : Code .impure} {l l' : List (Alt .impure)} : i'.cidx = i.cidx → RC L k k' → RAl L l l' →
      RAl L (.ctorAlt i k :: l) (.ctorAlt i' k' :: l')
  | default {k k' : Code .impure} {l l' : List (Alt .impure)} : RC L k k' → RAl L l l' →
      RAl L (.default k :: l) (.default k' :: l')
end

/-! ## Related values -/

mutual
/-- Values that are equal up to the names of constructors and the code of join points. -/
inductive R : IVal → IVal → Prop
  | erased : R .erased .erased
  | num (n : Nat) : R (.num n) (.num n)
  | str (s : String) : R (.str s) (.str s)
  | ctor {i i' : CtorInfo} {os os' : List IVal} {sc : List (Nat × Nat)} : RI i i' → RL os os' →
      R (.ctor i os sc) (.ctor i' os' sc)
  | pap {f : Name} {as as' : List IVal} : RL as as' → R (.pap f as) (.pap f as')
  | jp {L : List FVarId} {env env' : IEnv} {ps : List FVarId} {b b' : Code .impure} :
      (∀ x ∈ L, RO (env.find? x) (env'.find? (ren L x))) → (∀ x ∈ ps, x ∈ L) → RC L b b' →
      R (.jp env ps b) (.jp env' (ps.map (ren L)) b')
inductive RL : List IVal → List IVal → Prop
  | nil : RL [] []
  | cons {v v' : IVal} {vs vs' : List IVal} : R v v' → RL vs vs' → RL (v :: vs) (v' :: vs')
inductive RO : Option IVal → Option IVal → Prop
  | none : RO none none
  | some {v v' : IVal} : R v v' → RO (some v) (some v')
end

/-- Related environments. -/
def REnv (L : List FVarId) (ρ ρ' : IEnv) : Prop := ∀ x ∈ L, RO (ρ.find? x) (ρ'.find? (ren L x))

/-- Related results. -/
inductive RR {α β : Type} (Q : α → β → Prop) : LcnfProof.Res α → LcnfProof.Res β → Prop
  | ok {a : α} {b : β} : Q a b → RR Q (.ok a) (.ok b)
  | stuck : RR Q .stuck .stuck
  | timeout : RR Q .timeout .timeout

variable {L : List FVarId}

theorem RR.bind {α β α' β' : Type} {Q : α → α' → Prop} {Q' : β → β' → Prop} {x : LcnfProof.Res α}
    {x' : LcnfProof.Res α'} {f : α → LcnfProof.Res β} {f' : α' → LcnfProof.Res β'} (h : RR Q x x') (hf : ∀ a a', Q a a' → RR Q' (f a) (f' a')) : RR Q' (x >>= f) (x' >>= f') := by
  cases h with
  | «ok» h => exact hf _ _ h
  | stuck => exact .stuck
  | timeout => exact .timeout

theorem RO.res {o o' : Option IVal} (h : RO o o') : RR R (.ofOption o) (.ofOption o') := by
  cases h with
  | none => exact .stuck
  | some h => exact .ok h

theorem RL.length {vs vs' : List IVal} (h : RL vs vs') : vs'.length = vs.length := by
  induction vs generalizing vs' with
  | nil => cases h; rfl
  | cons v vs ih => cases h with | cons _ h => simp [ih h]

theorem RL.append {as bs as' bs' : List IVal} (h : RL as as') (h' : RL bs bs') : RL (as ++ bs) (as' ++ bs') := by
  induction as generalizing as' with
  | nil => cases h; exact h'
  | cons v vs ih => cases h with | cons h1 h => exact .cons h1 (ih h)

theorem RL.take {as as' : List IVal} (h : RL as as') (n : Nat) : RL (as.take n) (as'.take n) := by
  induction as generalizing as' n with
  | nil => cases h; simp; exact .nil
  | cons v vs ih =>
    cases h with
    | cons h1 h => cases n with
      | zero => exact .nil
      | succ n => exact .cons h1 (ih h n)

theorem RL.drop {as as' : List IVal} (h : RL as as') (n : Nat) : RL (as.drop n) (as'.drop n) := by
  induction as generalizing as' n with
  | nil => cases h; simp; exact .nil
  | cons v vs ih =>
    cases h with
    | cons h1 h => cases n with
      | zero => exact .cons h1 h
      | succ n => exact ih h n

theorem RL.get {as as' : List IVal} (h : RL as as') (i : Nat) : RO as[i]? as'[i]? := by
  induction as generalizing as' i with
  | nil => cases h; simp; exact .none
  | cons v vs ih =>
    cases h with
    | cons h1 h => cases i with
      | zero => exact .some h1
      | succ i => simpa using ih h i

theorem R.tag {v v' : IVal} (h : R v v') : tagOf v' = tagOf v := by
  cases h with
  | ctor h _ => simp [tagOf, h.1]
  | _ => rfl

/-! ## Environments -/

theorem REnv.nil : REnv L [] [] := fun _ _ => .none

theorem REnv.cons {ρ ρ' : IEnv} (h : REnv L ρ ρ') {x : FVarId} (hx : x ∈ L) {v v' : IVal} (hv : R v v') :
    REnv L ((x, v) :: ρ) ((ren L x, v') :: ρ') := by
  intro y hy
  by_cases e : x = y
  · subst e; rw [find?_cons_eq, find?_cons_eq]; exact .some hv
  · rw [find?_cons_ne e, find?_cons_ne (fun e' => e (ren_inj hx hy e'))]; exact h y hy

theorem REnv.binds {ps : List FVarId} : ∀ {ρ ρ' : IEnv}, REnv L ρ ρ' → (∀ x ∈ ps, x ∈ L) → ∀ {vs vs' : List IVal}, RL vs vs' →
    REnv L (bindParams ρ ps vs) (bindParams ρ' (ps.map (ren L)) vs') := by
  induction ps with
  | nil => intro ρ ρ' h _ vs vs' _; simpa [bindParams] using h
  | cons p ps ih =>
    intro ρ ρ' h hp vs vs' hv
    cases hv with
    | nil => simpa [bindParams] using h
    | cons h1 h2 =>
      have := ih (h.cons (hp p (by simp)) h1) (fun x hx => hp x (by simp [hx])) h2
      simpa [bindParams] using this

theorem RArg.val {ρ ρ' : IEnv} (h : REnv L ρ ρ') {a a' : Arg .impure} (ha : RArg L a a') : RR R (argVal ρ a) (argVal ρ' a') := by
  cases ha with
  | fvar hx => exact (h _ hx).res
  | other hn => cases a with
    | fvar x => exact absurd rfl (hn x)
    | _ => exact .ok .erased

theorem RArgs.vals {ρ ρ' : IEnv} (h : REnv L ρ ρ') {as as' : Array (Arg .impure)} (ha : RArgs L as as') :
    RR RL (argVals ρ as) (argVals ρ' as') := by
  unfold argVals RArgs at *
  generalize as.toList = l at *
  generalize as'.toList = l' at *
  induction ha with
  | nil => exact .ok .nil
  | cons h1 _ ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact (h1.val h).bind fun _ _ hv => ih.bind fun _ _ hvs => .ok (.cons hv hvs)

/-! ## Alternatives -/

theorem RAl.ctorSel {l l' : List (Alt .impure)} (h : RAl L l l') (t : Nat) :
    (l.findSome? (Middle.M4.Known.ctorSel t) = none ∧ l'.findSome? (Middle.M4.Known.ctorSel t) = none) ∨
    ∃ k k', l.findSome? (Middle.M4.Known.ctorSel t) = some k ∧ l'.findSome? (Middle.M4.Known.ctorSel t) = some k' ∧ RC L k k' := by
  induction l generalizing l' with
  | nil => cases h; exact .inl ⟨rfl, rfl⟩
  | cons a l ih =>
    cases h with
    | ctorAlt hi hk hl =>
      simp only [List.findSome?_cons, Middle.M4.Known.ctorSel, hi]
      cases (_ == t : Bool) with
      | true => exact .inr ⟨_, _, rfl, rfl, hk⟩
      | false => exact ih hl
    | default hk hl => simpa only [List.findSome?_cons, Middle.M4.Known.ctorSel] using ih hl

theorem RAl.defSel {l l' : List (Alt .impure)} (h : RAl L l l') :
    (l.findSome? Middle.M4.Known.defSel = none ∧ l'.findSome? Middle.M4.Known.defSel = none) ∨
    ∃ k k', l.findSome? Middle.M4.Known.defSel = some k ∧ l'.findSome? Middle.M4.Known.defSel = some k' ∧ RC L k k' := by
  induction l generalizing l' with
  | nil => cases h; exact .inl ⟨rfl, rfl⟩
  | cons a l ih =>
    cases h with
    | ctorAlt hi hk hl => simpa only [List.findSome?_cons, Middle.M4.Known.defSel] using ih hl
    | default hk hl => exact .inr ⟨_, _, rfl, rfl, hk⟩

theorem RAl.select {l l' : List (Alt .impure)} (h : RAl L l l') (t : Nat) :
    (altForTag l t = none ∧ altForTag l' t = none) ∨ ∃ k k', altForTag l t = some k ∧ altForTag l' t = some k' ∧ RC L k k' := by
  rw [Middle.M4.Known.altForTag_eq, Middle.M4.Known.altForTag_eq]
  rcases h.ctorSel t with ⟨e, e'⟩ | ⟨k, k', e, e', hk⟩
  · rw [e, e']; exact h.defSel
  · rw [e, e']; exact .inr ⟨k, k', rfl, rfl, hk⟩

/-! ## Builtins -/

theorem RL.numOf {vs vs' : List IVal} (h : RL vs vs') :
    vs'.mapM LcnfProof.PassB.N.numOf? = vs.mapM LcnfProof.PassB.N.numOf? := by
  induction vs generalizing vs' with
  | nil => cases h; rfl
  | cons v vs ih =>
    cases h with
    | cons h1 h =>
      rw [List.mapM_cons, List.mapM_cons, ih h]
      cases h1 <;> rfl

theorem prim_rel {f : Name} {a : Nat} {g : List IVal → Option IVal} (h : natPrimsB f = some (a, g)) {vs vs' : List IVal}
    (hv : RL vs vs') : RR R (.ofOption (g vs)) (.ofOption (g vs')) := by
  simp only [natPrimsB, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨op, -, -, rfl⟩ := h
  simp only [LcnfProof.PassB.N.gI, hv.length, hv.numOf]
  split
  · cases vs.mapM LcnfProof.PassB.N.numOf? with
    | none => exact .stuck
    | some xs =>
      obtain ⟨m, hm⟩ := Middle.M4.builtinRes_num (op.f xs)
      simp only [Option.map_some, hm]
      exact .ok (.num m)
  · exact .stuck

/-! ## The simulation -/

/-- Renamed declarations. -/
def RDecl (d d' : Decl .impure) : Prop :=
  d'.name = d.name ∧ ∃ L b b', d.value = .code b ∧ d'.value = .code b' ∧ (∀ x ∈ declParams d, x ∈ L) ∧
    declParams d' = (declParams d).map (ren L) ∧ RC L b b'

/-- Programs with the builtins of pass B whose declarations are renamed. -/
structure RProg (P P' : IProg) : Prop where
  prim : P.prim? = natPrimsB
  prim' : P'.prim? = natPrimsB
  decl : ∀ f, (P.decl? f = none ∧ P'.decl? f = none) ∨ ∃ d d', P.decl? f = some d ∧ P'.decl? f = some d' ∧ RDecl d d'

theorem RDecl.size {d d' : Decl .impure} (h : RDecl d d') : d'.params.size = d.params.size := by
  obtain ⟨-, L, b, b', -, -, -, h, -⟩ := h
  have := congrArg List.length h
  simpa [declParams] using this

theorem RProg.arity {P P' : IProg} (h : RProg P P') (f : Name) : P'.arity? f = P.arity? f := by
  unfold IProg.arity?
  rcases h.decl f with ⟨e, e'⟩ | ⟨d, d', e, e', hd⟩
  · rw [e, e', h.prim, h.prim']
  · rw [e, e']; simp [hd.size]

/-- The simulation at the fuel `n`. -/
def StmtR (P P' : IProg) (n : Nat) : Prop :=
  (∀ L ρ ρ' c c', REnv L ρ ρ' → RC L c c' → RR R (evalCode P n ρ c) (evalCode P' n ρ' c')) ∧
  (∀ L ρ ρ' e e', REnv L ρ ρ' → RVal L e e' → RR R (evalLet P n ρ e) (evalLet P' n ρ' e')) ∧
  (∀ f vs vs', RL vs vs' → RR R (callDecl P n f vs) (callDecl P' n f vs')) ∧
  (∀ v v' vs vs', R v v' → RL vs vs' → RR R (applyVal P n v vs) (applyVal P' n v' vs'))

variable {P P' : IProg}

theorem scalarAt_R {o o' : Option IVal} (h : RO o o') (key : Nat) : RR R (scalarAt o key) (scalarAt o' key) := by
  cases h with
  | none => exact .stuck
  | some h => cases h with
    | @ctor i i' os os' sc _ _ =>
      simp only [scalarAt]
      cases sc.find? (·.1 == key) with
      | none => exact .stuck
      | some p => exact .ok (.num p.2)
    | _ => exact .stuck

theorem codeR (hP : RProg P P') {n : Nat} (ih : StmtR P P' n) (L : List FVarId) (ρ ρ' : IEnv) (c c' : Code .impure)
    (hρ : REnv L ρ ρ') (h : RC L c c') : RR R (evalCode P (n + 1) ρ c) (evalCode P' (n + 1) ρ' c') := by
  cases h with
  | «let» hx hx' hv hk =>
    simp only [evalCode, hx']
    exact (ih.2.1 _ _ _ _ _ hρ hv).bind fun _ _ ha => ih.1 _ _ _ _ _ (hρ.cons hx ha) hk
  | jp hx hx' hp hp' hb hk =>
    simp only [evalCode, hx', hp']
    exact ih.1 _ _ _ _ _ (hρ.cons hx (.jp hρ hp hb)) hk
  | @jmp j as as' hj ha =>
    simp only [evalCode]
    refine (ha.vals hρ).bind fun vs vs' hv => ?_
    have := hρ j hj
    generalize ρ.find? j = o at this ⊢
    generalize ρ'.find? (ren L j) = o' at this ⊢
    cases this with
    | none => exact .stuck
    | some h => cases h with
      | jp he hp hb =>
        simp only [List.length_map, hv.length]
        split
        · exact ih.1 _ _ _ _ _ (REnv.binds he hp hv) hb
        · exact .stuck
      | _ => exact .stuck
  | @cases cs cs' hx hx' hal =>
    simp only [evalCode, hx']
    have := hρ _ hx
    generalize ρ.find? cs.discr = o at this ⊢
    generalize ρ'.find? (ren L cs.discr) = o' at this ⊢
    cases this with
    | none => exact .stuck
    | some h =>
      simp only [Option.bind_some, h.tag]
      split
      · rename_i t _
        rcases hal.select t with ⟨e, e'⟩ | ⟨k, k', e, e', hk⟩
        · rw [e, e']; exact .stuck
        · rw [e, e']; exact ih.1 _ _ _ _ _ hρ hk
      · exact .stuck
  | ret hx => simp only [evalCode]; exact (hρ _ hx).res
  | unreach => simp only [evalCode]; exact .stuck

theorem letR (hP : RProg P P') {n : Nat} (ih : StmtR P P' n) (L : List FVarId) (ρ ρ' : IEnv) (e e' : LetValue .impure)
    (hρ : REnv L ρ ρ') (h : RVal L e e') : RR R (evalLet P (n + 1) ρ e) (evalLet P' (n + 1) ρ' e') := by
  cases h with
  | @lit l l' hl => simp only [evalLet, hl]; exact .ok (by cases l <;> first | exact .num _ | exact .str _)
  | erased => simp only [evalLet]; exact .ok .erased
  | ctor hi ha =>
    simp only [evalLet]
    refine (ha.vals hρ).bind fun vs vs' hv => ?_
    simp only [hv.length, hi.2]
    split
    · exact .ok (.ctor hi hv)
    · exact .stuck
  | @oproj i x hx =>
    simp only [evalLet]
    have := hρ x hx
    generalize ρ.find? x = o at this ⊢
    generalize ρ'.find? (ren L x) = o' at this ⊢
    cases this with
    | none => exact .stuck
    | some h => cases h with
      | ctor _ hl => exact (hl.get i).res
      | _ => exact .stuck
  | uproj hx => simp only [evalLet]; exact scalarAt_R (hρ _ hx) _
  | sproj hx => simp only [evalLet]; exact scalarAt_R (hρ _ hx) _
  | fap ha => simp only [evalLet]; exact (ha.vals hρ).bind fun _ _ hv => ih.2.2.1 _ _ _ hv
  | pap ha =>
    simp only [evalLet]
    refine (ha.vals hρ).bind fun vs vs' hv => ?_
    simp only [hP.arity, hv.length]
    split
    · split
      · exact .ok (.pap hv)
      · exact .stuck
    · exact .stuck
  | @fvar x as as' hx ha =>
    simp only [evalLet]
    refine (ha.vals hρ).bind fun vs vs' hv => ?_
    have := hρ x hx
    generalize ρ.find? x = o at this ⊢
    generalize ρ'.find? (ren L x) = o' at this ⊢
    cases this with
    | none => exact .stuck
    | some h => exact ih.2.2.2 _ _ _ _ h hv

theorem callR (hP : RProg P P') {n : Nat} (ih : StmtR P P' n) (f : Name) (vs vs' : List IVal) (hv : RL vs vs') :
    RR R (callDecl P (n + 1) f vs) (callDecl P' (n + 1) f vs') := by
  simp only [callDecl]
  rcases hP.decl f with ⟨e, e'⟩ | ⟨d, d', e, e', hd⟩
  · rw [e, e', hP.prim, hP.prim']
    cases hp : natPrimsB f with
    | none => exact .stuck
    | some ag =>
      simp only [hv.length]
      split
      · exact prim_rel hp hv
      · exact .stuck
  · have hs := hd.size
    obtain ⟨-, L, b, b', hb, hb', hp, hp', hc⟩ := hd
    rw [e, e']
    simp only [hb, hb', hs, hv.length, hp']
    split
    · exact ih.1 _ _ _ _ _ (REnv.binds REnv.nil hp hv) hc
    · exact .stuck

theorem applyR (hP : RProg P P') {n : Nat} (ih : StmtR P P' n) (v v' : IVal) (vs vs' : List IVal) (h : R v v') (hv : RL vs vs') :
    RR R (applyVal P (n + 1) v vs) (applyVal P' (n + 1) v' vs') := by
  cases hv with
  | nil => simp only [applyVal]; exact .ok h
  | cons h1 h2 => cases h with
    | @pap f us us' hu =>
      have hall := hu.append (.cons h1 h2)
      simp only [applyVal, hP.arity, hall.length]
      split
      · split
        · exact .ok (.pap hall)
        · exact (ih.2.2.1 _ _ _ (hall.take _)).bind fun _ _ hr => ih.2.2.2 _ _ _ _ hr (hall.drop _)
      · exact .stuck
    | _ => simp only [applyVal]; exact .stuck

/-- **The simulation**, for every fuel and in both directions. -/
theorem stmtR_all (hP : RProg P P') : ∀ n, StmtR P P' n
  | 0 => ⟨fun _ _ _ _ _ _ _ => by simp only [evalCode]; exact .timeout, fun _ _ _ _ _ _ _ => by simp only [evalLet]; exact .timeout,
      fun _ _ _ _ => by simp only [callDecl]; exact .timeout, fun _ _ _ _ _ _ => by simp only [applyVal]; exact .timeout⟩
  | n + 1 => ⟨codeR hP (stmtR_all hP n), letR hP (stmtR_all hP n), callR hP (stmtR_all hP n), applyR hP (stmtR_all hP n)⟩

/-- The entry has related results. -/
theorem evalDecl_R (hP : RProg P P') (n : Nat) (f : Name) : RR R (evalDecl P n f) (evalDecl P' n f) := by
  unfold evalDecl
  rcases hP.decl f with ⟨e, e'⟩ | ⟨d, d', e, e', hd⟩
  · rw [e, e']; exact .stuck
  · have hs := hd.size
    obtain ⟨-, L, b, b', hb, hb', hp, hp', hc⟩ := hd
    rw [e, e']
    simp only [hb, hb', Array.isEmpty, hs]
    by_cases h0 : d.params.size = 0
    · simp only [h0, decide_true, ite_true]; exact (stmtR_all hP n).1 _ _ _ _ _ REnv.nil hc
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]; exact .ok (.pap .nil)

/-- At a number, with the same fuel. -/
theorem evalDecl_num_iff (hP : RProg P P') (k : Nat) (f : Name) (n : Nat) :
    evalDecl P k f = .ok (.num n) ↔ evalDecl P' k f = .ok (.num n) := by
  have := evalDecl_R hP k f
  generalize evalDecl P k f = r at this ⊢
  generalize evalDecl P' k f = r' at this ⊢
  constructor <;> intro h <;> rw [h] at this <;> cases this with | «ok» h => cases h; rfl

end Middle.LPure.Link
