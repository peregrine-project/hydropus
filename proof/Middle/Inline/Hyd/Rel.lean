import Middle.Inline.Hyd.Chk
import LcnfProof.Impure.Semantics

/-!
# The checker of the inliner: invariants and their lemmas

* `Den ρ s v`: what `s` says about the value `v` is true, in the target environment `ρ`.
* `Ext ρ ρ'`: the target environment only grows, because the checker lets the target bind fresh variables only (`B`).
* `SOK`, `KOK`: `Den` for the source variables (`σ`) and for the facts (`K`).
* `T P ρ c w`: `c` returns `w` with some fuel; `TL` the same for the value of a `let`.
* `JOK`: the join points of the source in scope.

Source and target compute *equal* values: a value of λpure holds no code, except the join points, which are not first class.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd

open LcnfProof (Res)
open LcnfProof.Impure
open Middle.M4 (ofOption_eq_ok)
open Middle.Known (find?_cons_eq find?_cons_ne)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

/-! ## The meaning of what is known -/

mutual
/-- What `s` says about `v` is true. -/
def Den (ρ : IEnv) : Sa → IVal → Prop
  | .none, _ => True
  | .ar a, v => argVal ρ a = .ok v
  | .ctor i ss, v => ∃ vs, v = .ctor i vs [] ∧ DenL ρ ss vs
  | .cst w, v => v = w
def DenL (ρ : IEnv) : List Sa → List IVal → Prop
  | [], [] => True
  | s :: ss, v :: vs => Den ρ s v ∧ DenL ρ ss vs
  | [], _ :: _ => False
  | _ :: _, [] => False
end

/-- `ρ'` has the bindings of `ρ`. -/
def Ext (ρ ρ' : IEnv) : Prop := ∀ x v, ρ.find? x = some v → ρ'.find? x = some v

theorem Ext.refl (ρ : IEnv) : Ext ρ ρ := fun _ _ h => h

theorem Ext.trans {a b c : IEnv} (h : Ext a b) (h' : Ext b c) : Ext a c := fun x v hx => h' x v (h x v hx)

theorem Ext.cons {ρ : IEnv} {B : List FVarId} {y : FVarId} (hB : DomB ρ B) (hy : B.contains y = false) (v : IVal) :
    Ext ρ ((y, v) :: ρ) := by
  intro x w hx
  have : y ≠ x := by
    intro e; subst e
    have := hB _ _ hx
    simp_all
  rw [find?_cons_ne this]; exact hx

theorem ofOption_some {α : Type} {o : Option α} {a : α} (h : o = some a) : Res.ofOption o = .ok a := by
  subst h; rfl

theorem argVal_ext {ρ ρ' : IEnv} (h : Ext ρ ρ') {a : Ar} {v : IVal} (ha : argVal ρ a = .ok v) : argVal ρ' a = .ok v := by
  cases a with
  | fvar x => exact ofOption_some (h x v (ofOption_eq_ok ha))
  | erased => exact ha
  | type _ _ => exact ha

mutual
theorem Den.ext {ρ ρ' : IEnv} (h : Ext ρ ρ') : ∀ (s : Sa) (v : IVal), Den ρ s v → Den ρ' s v
  | .none, _, _ => by simp only [Den]
  | .ar a, v, hv => by simp only [Den] at hv ⊢; exact argVal_ext h hv
  | .ctor i ss, v, hv => by
    simp only [Den] at hv ⊢
    obtain ⟨vs, e, hs⟩ := hv
    exact ⟨vs, e, DenL.ext h ss vs hs⟩
  | .cst w, v, hv => by simp only [Den] at hv ⊢; exact hv
theorem DenL.ext {ρ ρ' : IEnv} (h : Ext ρ ρ') : ∀ (ss : List Sa) (vs : List IVal), DenL ρ ss vs → DenL ρ' ss vs
  | [], [], _ => by simp only [DenL]
  | s :: ss, v :: vs, hv => by
    simp only [DenL] at hv ⊢
    exact ⟨Den.ext h s v hv.1, DenL.ext h ss vs hv.2⟩
  | [], _ :: _, hv => by simp only [DenL] at hv
  | _ :: _, [], hv => by simp only [DenL] at hv
end

theorem DenL.length {ρ : IEnv} : ∀ {ss : List Sa} {vs : List IVal}, DenL ρ ss vs → ss.length = vs.length
  | [], [], _ => rfl
  | s :: ss, v :: vs, h => by simp only [DenL] at h; simp [DenL.length h.2]
  | [], _ :: _, h => by simp only [DenL] at h
  | _ :: _, [], h => by simp only [DenL] at h

theorem DenL.get {ρ : IEnv} : ∀ {ss : List Sa} {vs : List IVal} {i : Nat} {v : IVal}, DenL ρ ss vs → vs[i]? = some v →
    Den ρ (ss[i]?.getD .none) v
  | [], [], _, _, _, h => by simp at h
  | s :: ss, v :: vs, 0, w, hd, h => by
    simp only [DenL] at hd
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simpa using hd.1
  | s :: ss, v :: vs, i + 1, w, hd, h => by
    simp only [DenL] at hd
    simp only [List.getElem?_cons_succ] at h ⊢
    exact DenL.get hd.2 h
  | [], _ :: _, _, _, h, _ => by simp only [DenL] at h
  | _ :: _, [], _, _, h, _ => by simp only [DenL] at h

theorem DenL.sel {ρ : IEnv} : ∀ {m : List Bool} {ss : List Sa} {vs : List IVal}, DenL ρ ss vs →
    DenL ρ (sel m ss) (sel m vs)
  | [], _, _, _ => by simp only [Hyd.sel, DenL]
  | _ :: _, [], [], _ => by simp only [Hyd.sel, DenL]
  | true :: m, s :: ss, v :: vs, h => by
    simp only [DenL] at h; simp only [Hyd.sel, DenL]; exact ⟨h.1, DenL.sel h.2⟩
  | false :: m, s :: ss, v :: vs, h => by
    simp only [DenL] at h; simp only [Hyd.sel]; exact DenL.sel h.2
  | _ :: _, [], _ :: _, h => by simp only [DenL] at h
  | _ :: _, _ :: _, [], h => by simp only [DenL] at h

theorem Den.var {ρ : IEnv} {s : Sa} {v : IVal} {x : FVarId} (h : Den ρ s v) (hx : s.var? = some x) :
    ρ.find? x = some v := by
  unfold Sa.var? at hx
  split at hx
  · cases hx; simp only [Den] at h; exact ofOption_eq_ok h
  · cases hx

/-! ## The value of a `let` -/

/-- The `let` value `e` has the value `v`. -/
def TL (P : IProg) (ρ : IEnv) (e : LetValue .impure) (v : IVal) : Prop := ∃ m, evalLet P m ρ e = .ok v

theorem mapM_ext {ρ ρ' : IEnv} (h : Ext ρ ρ') : ∀ {as : List Ar} {vs : List IVal}, as.mapM (argVal ρ) = .ok vs →
    as.mapM (argVal ρ') = .ok vs
  | [], _, hv => hv
  | a :: as, vs, hv => by
    rw [List.mapM_cons] at hv ⊢
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp hv
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    rw [argVal_ext h h1, mapM_ext h h3]
    exact h4

theorem TL.ext {P : IProg} {ρ ρ' : IEnv} (h : Ext ρ ρ') {e : LetValue .impure} {v : IVal} (hv : TL P ρ e v) : TL P ρ' e v := by
  obtain ⟨m, hv⟩ := hv
  refine ⟨m, ?_⟩
  have hs : ∀ x k, scalarAt (ρ.find? x) k = .ok v → scalarAt (ρ'.find? x) k = .ok v := by
    intro x k hk
    cases hx : ρ.find? x with
    | none => rw [hx] at hk; cases hk
    | some u => rw [hx] at hk; rw [h _ _ hx]; exact hk
  cases m with
  | zero => simp only [evalLet] at hv; cases hv
  | succ m =>
  cases e with
  | lit l => simpa only [evalLet] using hv
  | erased => simpa only [evalLet] using hv
  | ctor i as _ =>
    simp only [evalLet, argVals] at hv ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp hv
    rw [mapM_ext h h1]; exact h2
  | oproj i x _ =>
    simp only [evalLet] at hv ⊢
    cases hx : ρ.find? x with
    | none => rw [hx] at hv; cases hv
    | some u => rw [hx] at hv; rw [h _ _ hx]; exact hv
  | uproj i x _ => simp only [evalLet] at hv ⊢; exact hs _ _ hv
  | sproj k o x _ => simp only [evalLet] at hv ⊢; exact hs _ _ hv
  | fap f as _ =>
    simp only [evalLet, argVals] at hv ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp hv
    rw [mapM_ext h h1]; exact h2
  | pap f as _ =>
    simp only [evalLet, argVals] at hv ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp hv
    rw [mapM_ext h h1]; exact h2
  | fvar x as =>
    simp only [evalLet, argVals] at hv ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp hv
    rw [mapM_ext h h1]
    cases hx : ρ.find? x with
    | none => rw [hx] at h2; cases h2
    | some u => rw [hx] at h2; rw [h _ _ hx]; exact h2
  | _ => simp only [evalLet] at hv; cases hv

/-- A `let` value has one value: a call that has returned returns the same again. -/
theorem TL.det {P : IProg} {ρ : IEnv} {e : LetValue .impure} {v w : IVal} (h : TL P ρ e v) (h' : TL P ρ e w) : v = w := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  have h1 := evalLet_mono h (Nat.le_max_left m m')
  rw [evalLet_mono h' (Nat.le_max_right m m')] at h1
  cases h1; rfl

/-! ## Environments and facts -/

/-- `σ` is right for the source environment `ρ`. -/
def SOK (ρ' : IEnv) (σ : Sub) (ρ : IEnv) : Prop := ∀ x v, ρ.find? x = some v → Den ρ' (σ.get x) v

/-- The facts are about variables that are bound, and true: what is known of the value, and that the `let` value has it in the source program `P`.
The arguments of that `let` value are variables of the target environment `ρ'`. -/
def KOK (P : IProg) (ρ' : IEnv) (K : Facts) : Prop :=
  ∀ q ∈ K, ∃ v, ρ'.find? q.1 = some v ∧ Den ρ' q.2.1 v ∧ TL P ρ' q.2.2 v

theorem factOf_mem {x : FVarId} {s : Sa} : ∀ {K : Facts}, factOf K x = some s → ∃ e, (x, s, e) ∈ K
  | [], h => by simp [factOf] at h
  | (y, t, e) :: K, h => by
    simp only [factOf] at h
    split at h
    · rename_i hy
      have hy := eq_of_beq hy
      subst hy; cases h; exact ⟨e, by simp⟩
    · obtain ⟨e', h⟩ := factOf_mem h; exact ⟨e', by simp [h]⟩

theorem eqVar_mem {p : LetValue .impure → Bool} {y : FVarId} : ∀ {K : Facts}, eqVar K p = some y → ∃ s e, (y, s, e) ∈ K ∧ p e = true
  | [], h => by simp [eqVar] at h
  | (x, t, e) :: K, h => by
    simp only [eqVar] at h
    split at h
    · rename_i hp; cases h; exact ⟨t, e, by simp, hp⟩
    · obtain ⟨s', e', h, hp⟩ := eqVar_mem h; exact ⟨s', e', by simp [h], hp⟩

variable {P : IProg}

/-- **A value that the target has computed before.** If every `let` value with the property `p` has the value `v` in the source, then the variable
that `eqVar` finds has the value `v`. -/
theorem KOK.eqVar {ρ' : IEnv} {K : Facts} (hK : KOK P ρ' K) {p : LetValue .impure → Bool} {y : FVarId} {v : IVal}
    (h : Hyd.eqVar K p = some y) (hp : ∀ e, p e = true → TL P ρ' e v) : Den ρ' (.ar (.fvar y)) v := by
  obtain ⟨s, e, hm, he⟩ := eqVar_mem h
  obtain ⟨u, h1, -, h3⟩ := hK _ hm
  cases h3.det (hp e he)
  simp only [Den, argVal]
  exact ofOption_some h1

theorem SOK.nil (ρ' : IEnv) (σ : Sub) : SOK ρ' σ [] := fun _ _ h => by simp [IEnv.find?] at h

theorem SOK.ext {ρ' ρ'' ρ : IEnv} {σ : Sub} (h : SOK ρ' σ ρ) (e : Ext ρ' ρ'') : SOK ρ'' σ ρ :=
  fun x v hx => Den.ext e _ _ (h x v hx)

theorem SOK.cons {ρ' ρ : IEnv} {σ : Sub} (h : SOK ρ' σ ρ) {x : FVarId} {s : Sa} {v : IVal} (hv : Den ρ' s v) :
    SOK ρ' ((x, s) :: σ) ((x, v) :: ρ) := by
  intro y w hy
  by_cases e : x = y
  · subst e
    rw [find?_cons_eq] at hy; cases hy
    simpa [Sub.get] using hv
  · rw [find?_cons_ne e] at hy
    simpa [Sub.get, e] using h y w hy

theorem KOK.nil (ρ' : IEnv) : KOK P ρ' [] := fun _ h => by cases h

theorem KOK.ext {ρ' ρ'' : IEnv} {K : Facts} (h : KOK P ρ' K) (e : Ext ρ' ρ'') : KOK P ρ'' K := by
  intro q hq
  obtain ⟨v, h1, h2, h3⟩ := h q hq
  exact ⟨v, e _ _ h1, Den.ext e _ _ h2, h3.ext e⟩

theorem KOK.cons {ρ' : IEnv} {K : Facts} (h : KOK P ρ' K) {y : FVarId} {s : Sa} {e : LetValue .impure} {v : IVal}
    (hy : ρ'.find? y = some v) (hs : Den ρ' s v) (he : TL P ρ' e v) : KOK P ρ' ((y, s, e) :: K) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨v, hy, hs, he⟩
  · exact h q hq

theorem Den.res {ρ' : IEnv} {K : Facts} {s : Sa} {v : IVal} (h : Den ρ' s v) (hK : KOK P ρ' K) : Den ρ' (res K s) v := by
  unfold Hyd.res
  split
  · rename_i x
    cases e : factOf K x with
    | none => exact h
    | some t =>
      obtain ⟨e', hm⟩ := factOf_mem e
      obtain ⟨u, h1, h2, -⟩ := hK _ hm
      have := Den.var h rfl
      rw [h1] at this; cases this
      exact h2
  · exact h

theorem Den.tag {ρ' : IEnv} {s : Sa} {v : IVal} {t : Nat} (h : Den ρ' s v) (ht : s.tag? = some t) : tagOf v = some t := by
  unfold Sa.tag? at ht
  split at ht
  · simp only [Den] at h; obtain ⟨vs, e, _⟩ := h; subst e; simpa [tagOf] using ht
  · simp only [Den] at h; subst h; exact ht
  · cases ht

theorem isErasedSa_den {ρ' : IEnv} {s : Sa} {v : IVal} (h : Den ρ' s v) (hs : isErasedSa s = true) : v = .erased := by
  unfold isErasedSa at hs
  split at hs
  · cases hs
  · rename_i a hn
    simp only [Den] at h
    cases a with
    | fvar x => exact absurd rfl (hn x)
    | erased => cases h; rfl
    | type _ _ => cases h; rfl
  · cases hs

/-! ## Lists of arguments -/

theorem Den.arMap {ρ' ρ : IEnv} {σ : Sub} (hS : SOK ρ' σ ρ) {a : Ar} {v : IVal} (h : argVal ρ a = .ok v) :
    Den ρ' (arMap σ a) v := by
  cases a with
  | fvar x => exact hS x v (ofOption_eq_ok h)
  | erased => simp only [Hyd.arMap, Den]; exact h
  | type _ _ => simp only [Hyd.arMap, Den]; exact h

theorem DenL.map {ρ' ρ : IEnv} {σ : Sub} (hS : SOK ρ' σ ρ) : ∀ {as : List Ar} {vs : List IVal},
    as.mapM (argVal ρ) = .ok vs → DenL ρ' (as.map (arMap σ)) vs
  | [], [], _ => by simp only [List.map_nil, DenL]
  | [], _ :: _, h => by cases h
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    simp only [List.map_cons, DenL]
    exact ⟨Den.arMap hS h1, DenL.map hS h3⟩

theorem mapM_cons_ok {ρ : IEnv} {a : Ar} {as : List Ar} {v : IVal} {vs : List IVal} (h1 : argVal ρ a = .ok v)
    (h2 : as.mapM (argVal ρ) = .ok vs) : (a :: as).mapM (argVal ρ) = .ok (v :: vs) := by
  rw [List.mapM_cons, h1, h2]; rfl

theorem allAr_ok {ρ' : IEnv} : ∀ {ss : List Sa} {as : List Ar} {vs : List IVal}, allAr ss = some as → DenL ρ' ss vs →
    as.mapM (argVal ρ') = .ok vs
  | [], _, [], h, _ => by cases h; rfl
  | [], _, _ :: _, _, hd => by simp only [DenL] at hd
  | _ :: _, _, [], _, hd => by simp only [DenL] at hd
  | .ar a :: l, as, v :: vs, h, hd => by
    simp only [allAr, Option.map_eq_some_iff] at h
    obtain ⟨bs, h1, h2⟩ := h
    subst h2
    simp only [DenL, Den] at hd
    exact mapM_cons_ok hd.1 (allAr_ok h1 hd.2)
  | .none :: _, _, _ :: _, h, _ => by simp [allAr] at h
  | .ctor _ _ :: _, _, _ :: _, h, _ => by simp [allAr] at h
  | .cst _ :: _, _, _ :: _, h, _ => by simp [allAr] at h

theorem arEq_ok {ρ : IEnv} {a b : Ar} (h : arEq a b = true) : argVal ρ a = argVal ρ b := by
  cases a <;> cases b <;> simp_all [arEq, argVal]

theorem asEq_ok {ρ : IEnv} : ∀ {as bs : List Ar}, asEq as bs = true → as.mapM (argVal ρ) = bs.mapM (argVal ρ)
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [asEq, Bool.and_eq_true] at h
    rw [List.mapM_cons, List.mapM_cons, arEq_ok h.1, asEq_ok h.2]
  | [], _ :: _, h => by simp [asEq] at h
  | _ :: _, [], h => by simp [asEq] at h

theorem ivEq_ok {a b : IVal} (h : ivEq a b = true) : a = b := by
  unfold ivEq at h
  split at h
  · rw [eq_of_beq h]
  · rw [eq_of_beq h]
  · cases h

theorem ciEq_ok {i i' : CtorInfo} (h : ciEq i i' = true) : i = i' := by
  cases i; cases i'
  simp only [ciEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  subst h1 h2 h3 h4 h5
  rfl

theorem cstArgs_ok {ρ' : IEnv} {K : Facts} (hK : KOK P ρ' K) : ∀ {ss : List Sa} {ws vs : List IVal},
    cstArgs K ss = some ws → DenL ρ' ss vs → vs = ws
  | [], _, [], h, _ => by cases h; rfl
  | [], _, _ :: _, _, hd => by simp only [DenL] at hd
  | _ :: _, _, [], _, hd => by simp only [DenL] at hd
  | s :: ss, ws, v :: vs, h, hd => by
    simp only [DenL] at hd
    simp only [cstArgs] at h
    split at h
    · rename_i w e
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨us, h1, h2⟩ := h
      subst h2
      have := hd.1.res hK
      rw [e] at this
      simp only [Den] at this
      rw [this, cstArgs_ok hK h1 hd.2]
    · cases h

/-! ## Results with some fuel -/

/-- `c` returns `w`. -/
def T (P : IProg) (ρ : IEnv) (c : Cd) (w : IVal) : Prop := ∃ m, evalCode P m ρ c = .ok w

theorem T.let {P : IProg} {ρ : IEnv} {d : LetDecl .impure} {k : Cd} {v w : IVal} (h1 : TL P ρ d.value v)
    (h2 : T P ((d.fvarId, v) :: ρ) k w) : T P ρ (.let d k) w := by
  obtain ⟨m1, h1⟩ := h1
  obtain ⟨m2, h2⟩ := h2
  refine ⟨max m1 m2 + 1, ?_⟩
  simp only [evalCode]
  rw [evalLet_mono h1 (Nat.le_max_left ..)]
  exact evalCode_mono h2 (Nat.le_max_right ..)

theorem T.jp {P : IProg} {ρ : IEnv} {d : FunDecl .impure} {k : Cd} {w : IVal}
    (h : T P ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k w) : T P ρ (.jp d k) w := by
  obtain ⟨m, h⟩ := h
  exact ⟨m + 1, by simp only [evalCode]; exact h⟩

theorem T.jmp {P : IProg} {ρ ρj : IEnv} {j : FVarId} {as : Array Ar} {ps : List FVarId} {b : Cd} {vs : List IVal} {w : IVal}
    (hj : ρ.find? j = some (.jp ρj ps b)) (ha : as.toList.mapM (argVal ρ) = .ok vs) (hl : ps.length = vs.length)
    (h : T P (bindParams ρj ps vs) b w) : T P ρ (.jmp j as) w := by
  obtain ⟨m, h⟩ := h
  refine ⟨m + 1, ?_⟩
  simp only [evalCode, argVals]
  rw [ha]
  show (match ρ.find? j with
    | some (.jp ρ' ps body) => if ps.length == vs.length then evalCode P m (bindParams ρ' ps vs) body else .stuck
    | _ => .stuck) = _
  rw [hj]
  simp only [hl, beq_self_eq_true, ite_true]
  exact h

theorem T.cases {P : IProg} {ρ : IEnv} {cs : Cases .impure} {u w : IVal} {t : Nat} {c : Cd}
    (hx : ρ.find? cs.discr = some u) (ht : tagOf u = some t) (ha : altForTag cs.alts.toList t = some c)
    (h : T P ρ c w) : T P ρ (.cases cs) w := by
  obtain ⟨m, h⟩ := h
  refine ⟨m + 1, ?_⟩
  simp only [evalCode, hx, Option.bind_some, ht, ha]
  exact h

theorem T.return {P : IProg} {ρ : IEnv} {x : FVarId} {w : IVal} (h : ρ.find? x = some w) : T P ρ (.return x) w :=
  ⟨1, by rw [evalCode_return]; exact ofOption_some h⟩

/-! ## Join points -/

/-- The join points of the source environment `ρ` that `J` lists. For a join point that the target keeps: if the source body has
the property `S m`, for `m < n`, then the target body has the property `U m`. The simulation of values and that of divergence
use different `S` and `U`. -/
def JOK (S U : Nat → IEnv → Cd → Prop) (n : Nat) (ρ' : IEnv) : JS → IEnv → Prop
  | [], _ => True
  | (j, .copy σ ps b) :: J, ρ => JOK S U n ρ' J ρ ∧
      ∃ ρj, ρ.find? j = some (.jp ρj ps b) ∧ SOK ρ' σ ρj ∧ JOK S U n ρ' J ρj
  | (j, .out j' mask) :: J, ρ => JOK S U n ρ' J ρ ∧
      ∃ ρj ps b ρj' ps' b', ρ.find? j = some (.jp ρj ps b) ∧ ρ'.find? j' = some (.jp ρj' ps' b') ∧
        ∀ m, m < n → ∀ vs, ps.length = vs.length → S m (bindParams ρj ps vs) b →
          ps'.length = (sel mask vs).length ∧ U m (bindParams ρj' ps' (sel mask vs)) b'
  | (j, .push j' mask σ ps b) :: J, ρ => JOK S U n ρ' J ρ ∧
      ∃ ρj ρj' ps' b' xs r, ρ.find? j = some (.jp ρj ps b) ∧ ρ'.find? j' = some (.jp ρj' ps' b') ∧ SOK ρ' σ ρj ∧
        splitApp b = some (xs, r) ∧
        ∀ m, m < n → ∀ vs, (ps ++ xs).length = vs.length → S m (bindParams ρj (ps ++ xs) vs) r →
          ps'.length = (sel mask vs).length ∧ U m (bindParams ρj' ps' (sel mask vs)) b'

variable {P' : IProg} {S U : Nat → IEnv → Cd → Prop} {n : Nat} {v w : IVal} {ρ ρ' ρ'' : IEnv}

theorem JOK.le {n' : Nat} (hn : n' ≤ n) : ∀ {J : JS} {ρ : IEnv}, JOK S U n ρ' J ρ → JOK S U n' ρ' J ρ
  | [], _, _ => by simp only [JOK]
  | (j, .copy σ ps b) :: J, ρ, h => by
    simp only [JOK] at h ⊢
    obtain ⟨h1, ρj, h2, h3, h4⟩ := h
    exact ⟨JOK.le hn h1, ρj, h2, h3, JOK.le hn h4⟩
  | (j, .out j' mask) :: J, ρ, h => by
    simp only [JOK] at h ⊢
    obtain ⟨h1, ρj, ps, b, ρj', ps', b', h2, h3, h4⟩ := h
    exact ⟨JOK.le hn h1, ρj, ps, b, ρj', ps', b', h2, h3, fun m hm => h4 m (Nat.lt_of_lt_of_le hm hn)⟩
  | (j, .push j' mask σ ps b) :: J, ρ, h => by
    simp only [JOK] at h ⊢
    obtain ⟨h1, ρj, ρj', ps', b', xs, r, h2, h3, h4, h5, h6⟩ := h
    exact ⟨JOK.le hn h1, ρj, ρj', ps', b', xs, r, h2, h3, h4, h5, fun m hm => h6 m (Nat.lt_of_lt_of_le hm hn)⟩

theorem JOK.ext (e : Ext ρ' ρ'') : ∀ {J : JS} {ρ : IEnv}, JOK S U n ρ' J ρ → JOK S U n ρ'' J ρ
  | [], _, _ => by simp only [JOK]
  | (j, .copy σ ps b) :: J, ρ, h => by
    simp only [JOK] at h ⊢
    obtain ⟨h1, ρj, h2, h3, h4⟩ := h
    exact ⟨JOK.ext e h1, ρj, h2, h3.ext e, JOK.ext e h4⟩
  | (j, .out j' mask) :: J, ρ, h => by
    simp only [JOK] at h ⊢
    obtain ⟨h1, ρj, ps, b, ρj', ps', b', h2, h3, h4⟩ := h
    exact ⟨JOK.ext e h1, ρj, ps, b, ρj', ps', b', h2, e _ _ h3, h4⟩
  | (j, .push j' mask σ ps b) :: J, ρ, h => by
    simp only [JOK] at h ⊢
    obtain ⟨h1, ρj, ρj', ps', b', xs, r, h2, h3, h4, h5⟩ := h
    exact ⟨JOK.ext e h1, ρj, ρj', ps', b', xs, r, h2, e _ _ h3, h4.ext e, h5⟩

theorem notKey_cons {j x : FVarId} {e : JE} {J : JS} (h : notKey ((j, e) :: J) x = true) : j ≠ x ∧ notKey J x = true := by
  simp only [notKey, List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact ⟨h.1, h.2⟩

/-- A binding of the source that hides no join point of `J`. -/
theorem JOK.cons {x : FVarId} {u : IVal} : ∀ {J : JS} {ρ : IEnv}, notKey J x = true → JOK S U n ρ' J ρ →
    JOK S U n ρ' J ((x, u) :: ρ)
  | [], _, _, _ => by simp only [JOK]
  | (j, .copy σ ps b) :: J, ρ, hx, h => by
    obtain ⟨hx1, hx2⟩ := notKey_cons hx
    simp only [JOK] at h ⊢
    obtain ⟨h1, ρj, h2, h3, h4⟩ := h
    exact ⟨JOK.cons hx2 h1, ρj, by rw [find?_cons_ne (Ne.symm hx1)]; exact h2, h3, h4⟩
  | (j, .out j' mask) :: J, ρ, hx, h => by
    obtain ⟨hx1, hx2⟩ := notKey_cons hx
    simp only [JOK] at h ⊢
    obtain ⟨h1, ρj, ps, b, ρj', ps', b', h2, h3, h4⟩ := h
    exact ⟨JOK.cons hx2 h1, ρj, ps, b, ρj', ps', b', by rw [find?_cons_ne (Ne.symm hx1)]; exact h2, h3, h4⟩
  | (j, .push j' mask σ ps b) :: J, ρ, hx, h => by
    obtain ⟨hx1, hx2⟩ := notKey_cons hx
    simp only [JOK] at h ⊢
    obtain ⟨h1, ρj, ρj', ps', b', xs, r, h2, h3⟩ := h
    exact ⟨JOK.cons hx2 h1, ρj, ρj', ps', b', xs, r, by rw [find?_cons_ne (Ne.symm hx1)]; exact h2, h3⟩

theorem bindParams_cons (ρ : IEnv) (p : FVarId) (ps : List FVarId) (v : IVal) (vs : List IVal) :
    bindParams ρ (p :: ps) (v :: vs) = bindParams ((p, v) :: ρ) ps vs := by
  simp [bindParams]

theorem bindParams_nil (ρ : IEnv) (vs : List IVal) : bindParams ρ [] vs = ρ := by simp [bindParams]

theorem bindParams_nil' (ρ : IEnv) (ps : List FVarId) : bindParams ρ ps [] = ρ := by simp [bindParams]

theorem JOK.bindParams {J : JS} : ∀ {ps : List FVarId} {vs : List IVal} {ρ : IEnv}, ps.all (notKey J) = true →
    JOK S U n ρ' J ρ → JOK S U n ρ' J (LcnfProof.Impure.bindParams ρ ps vs)
  | [], vs, ρ, _, h => by rw [bindParams_nil]; exact h
  | p :: ps, [], ρ, _, h => by rw [bindParams_nil']; exact h
  | p :: ps, u :: vs, ρ, hp, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rw [bindParams_cons]
    exact JOK.bindParams hp.2 (JOK.cons hp.1 h)

theorem JOK.copy {j : FVarId} {σ : Sub} {ps : List FVarId} {b : Cd} {Jt : JS} : ∀ {J : JS} {ρ : IEnv},
    findJ J j = some (.copy σ ps b, Jt) → JOK S U n ρ' J ρ →
    ∃ ρj, ρ.find? j = some (.jp ρj ps b) ∧ SOK ρ' σ ρj ∧ JOK S U n ρ' Jt ρj
  | [], _, h, _ => by simp [findJ] at h
  | (i, e) :: J, ρ, h, hJ => by
    simp only [findJ] at h
    split at h
    · rename_i hi
      have hi := eq_of_beq hi
      subst hi
      cases h
      simp only [JOK] at hJ
      exact hJ.2
    · refine JOK.copy h ?_
      cases e <;> (simp only [JOK] at hJ; exact hJ.1)

theorem JOK.out {j j' : FVarId} {mask : List Bool} {Jt : JS} : ∀ {J : JS} {ρ : IEnv},
    findJ J j = some (.out j' mask, Jt) → JOK S U n ρ' J ρ →
    ∃ ρj ps b ρj' ps' b', ρ.find? j = some (.jp ρj ps b) ∧ ρ'.find? j' = some (.jp ρj' ps' b') ∧
        ∀ m, m < n → ∀ vs, ps.length = vs.length → S m (LcnfProof.Impure.bindParams ρj ps vs) b →
          ps'.length = (sel mask vs).length ∧ U m (LcnfProof.Impure.bindParams ρj' ps' (sel mask vs)) b'
  | [], _, h, _ => by simp [findJ] at h
  | (i, e) :: J, ρ, h, hJ => by
    simp only [findJ] at h
    split at h
    · rename_i hi
      have hi := eq_of_beq hi
      subst hi
      cases h
      simp only [JOK] at hJ
      exact hJ.2
    · refine JOK.out h ?_
      cases e <;> (simp only [JOK] at hJ; exact hJ.1)

/-- What `JOK` says of a join point whose first application the target does at the jumps. -/
theorem JOK.push {j j' : FVarId} {mask : List Bool} {σ : Sub} {ps : List FVarId} {b : Cd} {Jt : JS} : ∀ {J : JS} {ρ : IEnv},
    findJ J j = some (.push j' mask σ ps b, Jt) → JOK S U n ρ' J ρ →
    ∃ ρj ρj' ps' b' xs r, ρ.find? j = some (.jp ρj ps b) ∧ ρ'.find? j' = some (.jp ρj' ps' b') ∧ SOK ρ' σ ρj ∧
        splitApp b = some (xs, r) ∧
        ∀ m, m < n → ∀ vs, (ps ++ xs).length = vs.length → S m (LcnfProof.Impure.bindParams ρj (ps ++ xs) vs) r →
          ps'.length = (sel mask vs).length ∧ U m (LcnfProof.Impure.bindParams ρj' ps' (sel mask vs)) b'
  | [], _, h, _ => by simp [findJ] at h
  | (i, e) :: J, ρ, h, hJ => by
    simp only [findJ] at h
    split at h
    · rename_i hi
      have hi := eq_of_beq hi
      subst hi
      cases h
      simp only [JOK] at hJ
      exact hJ.2
    · refine JOK.push h ?_
      cases e <;> (simp only [JOK] at hJ; exact hJ.1)

theorem bindParams_append : ∀ {ps qs : List FVarId} {vs us : List IVal} {ρ : IEnv}, ps.length = vs.length →
    bindParams ρ (ps ++ qs) (vs ++ us) = bindParams (bindParams ρ ps vs) qs us
  | [], _, [], _, _, _ => by simp only [List.nil_append, bindParams_nil]
  | [], _, _ :: _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, h => by simp at h
  | p :: ps, qs, v :: vs, us, ρ, h => by
    simp only [List.cons_append, bindParams_cons]
    exact bindParams_append (by simpa using h)

theorem bindS_ok : ∀ {ps : List FVarId} {ss : List Sa} {vs : List IVal} {σ : Sub} {ρ ρ' : IEnv}, DenL ρ' ss vs → SOK ρ' σ ρ →
    SOK ρ' (bindS ps ss σ) (bindParams ρ ps vs)
  | [], _, _, _, _, _, _, hS => by simp only [bindS, bindParams_nil]; exact hS
  | _ :: _, [], [], _, _, _, _, hS => by simp only [bindS, bindParams_nil']; exact hS
  | _ :: _, [], _ :: _, _, _, _, hd, _ => by simp only [DenL] at hd
  | _ :: _, _ :: _, [], _, _, _, hd, _ => by simp only [DenL] at hd
  | p :: ps, s :: ss, v :: vs, σ, ρ, ρ', hd, hS => by
    simp only [DenL] at hd
    simp only [bindS, bindParams_cons]
    exact bindS_ok hd.2 (hS.cons hd.1)

theorem DenL.snoc {ρ : IEnv} {s : Sa} {v : IVal} (hv : Den ρ s v) : ∀ {ss : List Sa} {vs : List IVal}, DenL ρ ss vs →
    DenL ρ (ss ++ [s]) (vs ++ [v])
  | [], [], _ => by simp only [List.nil_append, DenL]; exact ⟨hv, trivial⟩
  | _ :: _, _ :: _, h => by simp only [List.cons_append, DenL] at h ⊢; exact ⟨h.1, DenL.snoc hv h.2⟩
  | [], _ :: _, h => by simp only [DenL] at h
  | _ :: _, [], h => by simp only [DenL] at h

/-- A jump of the target. -/
theorem jmpEq_ok {j' : FVarId} {ss : List Sa} {c' : Cd} {ρj' : IEnv} {ps' : List FVarId} {b' : Cd} {vs : List IVal}
    (h : jmpEq j' ss c' = true) (hs : DenL ρ' ss vs) (hj : ρ'.find? j' = some (.jp ρj' ps' b'))
    (hl : ps'.length = vs.length) (hT : T P' (bindParams ρj' ps' vs) b' w) : T P' ρ' c' w := by
  unfold jmpEq at h
  split at h
  · rename_i i as
    simp only [Bool.and_eq_true] at h
    obtain ⟨hi, h⟩ := h
    have hi := eq_of_beq hi
    subst hi
    split at h
    · rename_i bs hb
      exact T.jmp hj ((asEq_ok h).symm.trans (allAr_ok hb hs)) hl hT
    · cases h
  · cases h

theorem bindParams_timeout {P : IProg} {ρ ρj : IEnv} {j : FVarId} {as : Array Ar} {ps : List FVarId} {b : Cd} {vs : List IVal}
    {m : Nat} (hj : ρ.find? j = some (.jp ρj ps b)) (ha : as.toList.mapM (argVal ρ) = .ok vs) (hl : ps.length = vs.length)
    (h : ∀ i, i < m → evalCode P i (bindParams ρj ps vs) b = .timeout) : evalCode P m ρ (.jmp j as) = .timeout := by
  cases m with
  | zero => simp only [evalCode]
  | succ m =>
    simp only [evalCode, argVals]
    rw [ha]
    show (match ρ.find? j with
      | some (.jp ρ' ps body) => if ps.length == vs.length then evalCode P m (bindParams ρ' ps vs) body else .stuck
      | _ => .stuck) = _
    rw [hj]
    simp only [hl, beq_self_eq_true, ite_true]
    exact h m (Nat.lt_succ_self m)

/-- A jump of the target to a body that runs out of fuel. -/
theorem jmpEq_timeout {j' : FVarId} {ss : List Sa} {c' : Cd} {ρj' : IEnv} {ps' : List FVarId} {b' : Cd} {vs : List IVal}
    {m : Nat} (h : jmpEq j' ss c' = true) (hs : DenL ρ' ss vs) (hj : ρ'.find? j' = some (.jp ρj' ps' b'))
    (hl : ps'.length = vs.length) (hT : ∀ i, i < m → evalCode P' i (bindParams ρj' ps' vs) b' = .timeout) :
    evalCode P' m ρ' c' = .timeout := by
  unfold jmpEq at h
  split at h
  · rename_i i as
    simp only [Bool.and_eq_true] at h
    obtain ⟨hi, h⟩ := h
    have hi := eq_of_beq hi
    subst hi
    split at h
    · rename_i bs hb
      exact bindParams_timeout hj ((asEq_ok h).symm.trans (allAr_ok hb hs)) hl hT
    · cases h
  · cases h

/-- A `let` of the target whose value is known, before code that runs out of fuel. -/
theorem let_timeout {P : IProg} {ρ : IEnv} {d : LetDecl .impure} {k : Cd} {u : IVal} {m : Nat} (hu : TL P ρ d.value u)
    (h : ∀ i, i < m → evalCode P i ((d.fvarId, u) :: ρ) k = .timeout) : evalCode P m ρ (.let d k) = .timeout := by
  cases m with
  | zero => simp only [evalCode]
  | succ m =>
    obtain ⟨m0, hu⟩ := hu
    simp only [evalCode]
    rcases LPure.evalLet_of_ok_any hu m with h1 | h1
    · rw [h1]; rfl
    · rw [h1]; exact h m (Nat.lt_succ_self m)

/-! ## Parameters -/

theorem pairP_ok {all : Bool} : ∀ {ps : List FVarId} {qs : List (Param .impure)} {σ σ1 : Sub} {B B1 : List FVarId}
    {mask : List Bool} {vs : List IVal} {ρ ρ' : IEnv}, pairP all ps qs σ B = some (mask, σ1, B1) →
    ps.length = vs.length → SOK ρ' σ ρ → DomB ρ' B →
    qs.length = (sel mask vs).length ∧ (all = true → sel mask vs = vs) ∧
    SOK (bindParams ρ' (qs.map (·.fvarId)) (sel mask vs)) σ1 (bindParams ρ ps vs) ∧
    DomB (bindParams ρ' (qs.map (·.fvarId)) (sel mask vs)) B1 ∧
    Ext ρ' (bindParams ρ' (qs.map (·.fvarId)) (sel mask vs))
  | [], [], σ, σ1, B, B1, mask, [], ρ, ρ', h, _, hS, hB => by
    simp only [pairP, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [sel, List.map_nil, bindParams_nil]
    exact ⟨by simp, by simp, hS, hB, Ext.refl _⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, h, _, _, _ => by simp [pairP] at h
  | [], [], _, _, _, _, _, _ :: _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, _, _, _, _, _, _, [], _, _, _, hl, _, _ => by simp at hl
  | p :: ps, [], σ, σ1, B, B1, mask, u :: vs, ρ, ρ', h, hl, hS, hB => by
    simp only [pairP] at h
    split at h
    · cases h
    · rename_i ha
      simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨m, σ2, B2, h1, rfl, rfl, rfl⟩ := h
      have := pairP_ok h1 (by simpa using hl) (hS.cons (x := p) (s := .none) (v := u) (by simp only [Den])) hB
      rw [bindParams_cons]
      simp only [sel]
      exact ⟨this.1, fun e => absurd e ha, this.2.2⟩
  | p :: ps, q :: qs, σ, σ1, B, B1, mask, u :: vs, ρ, ρ', h, hl, hS, hB => by
    simp only [pairP] at h
    split at h
    · split at h
      · cases h
      · rename_i hq
        have hq : B.contains q.fvarId = false := by simpa using hq
        simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
        obtain ⟨m, σ2, B2, h1, rfl, rfl, rfl⟩ := h
        have e := Ext.cons hB hq u
        have := pairP_ok h1 (by simpa using hl)
          ((hS.ext e).cons (x := p) (s := .ar (.fvar q.fvarId)) (v := u)
            (by simp only [Den, argVal]; exact ofOption_some find?_cons_eq)) (hB.cons q.fvarId u)
        rw [bindParams_cons]
        simp only [sel, List.map_cons, bindParams_cons]
        obtain ⟨h1, h2, h3, h4, h5⟩ := this
        exact ⟨by simp [h1], fun ha => by rw [h2 ha], h3, h4, e.trans h5⟩
    · rename_i ha
      simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨m, σ2, B2, h1, rfl, rfl, rfl⟩ := h
      have := pairP_ok h1 (by simpa using hl) (hS.cons (x := p) (s := .none) (v := u) (by simp only [Den])) hB
      rw [bindParams_cons]
      simp only [sel]
      refine ⟨this.1, fun e => ?_, this.2.2⟩
      subst e; simp at ha

theorem isErased_ok {e : LetValue .impure} (h : isErased e = true) : TL P ρ e .erased := by
  unfold isErased at h
  split at h
  · exact ⟨1, by simp only [evalLet]⟩
  · cases h

theorem bindA_ok : ∀ {ps : List FVarId} {ss : List Sa} {σ σ1 : Sub} {B B1 : List FVarId} {c' c1 : Cd} {vs : List IVal}
    {ρ ρ' : IEnv}, bindA ps ss σ B c' = some (σ1, B1, c1) → DenL ρ' ss vs → SOK ρ' σ ρ → DomB ρ' B →
    ∃ ρ1, Ext ρ' ρ1 ∧ DomB ρ1 B1 ∧ SOK ρ1 σ1 (bindParams ρ ps vs) ∧ (∀ w, T P' ρ1 c1 w → T P' ρ' c' w) ∧
      ∀ m, evalCode P' m ρ1 c1 = .timeout → evalCode P' m ρ' c' = .timeout
  | [], [], σ, σ1, B, B1, c', c1, vs, ρ, ρ', h, _, hS, hB => by
    simp only [bindA, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [bindParams_nil]
    exact ⟨ρ', Ext.refl _, hB, hS, fun _ h => h, fun _ h => h⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h, _, _, _ => by simp [bindA] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _, _ => by simp [bindA] at h
  | _ :: _, _ :: _, _, _, _, _, _, _, [], _, _, _, hd, _, _ => by simp only [DenL] at hd
  | p :: ps, s :: ss, σ, σ1, B, B1, c', c1, u :: vs, ρ, ρ', h, hd, hS, hB => by
    simp only [DenL] at hd
    rw [bindParams_cons]
    simp only [bindA] at h
    split at h
    · rename_i d' k'
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨hs, _⟩, he⟩, hy⟩ := hc
        have hu := isErasedSa_den hd.1 hs
        subst hu
        have e := Ext.cons hB hy .erased
        obtain ⟨ρ1, h1, h2, h3, h4, h5⟩ := bindA_ok (ρ := (p, .erased) :: ρ) h (DenL.ext e _ _ hd.2)
          ((hS.ext e).cons (by simp only [Den, argVal]; exact ofOption_some find?_cons_eq)) (hB.cons d'.fvarId .erased)
        exact ⟨ρ1, e.trans h1, h2, h3, fun w hw => T.let (isErased_ok he) (h4 w hw), fun m hm =>
          let_timeout (isErased_ok he) fun i hi => h5 i (LPure.evalCode_timeout_down hm (Nat.le_of_lt hi))⟩
      · exact bindA_ok h hd.2 (hS.cons hd.1) hB
    · exact bindA_ok h hd.2 (hS.cons hd.1) hB

/-! ## Alternatives -/

theorem chkAlts_ctorSel {f : Cd → Cd → Bool} {t : Nat} : ∀ {l l' : List (Alt .impure)}, chkAlts f l l' = true →
    (∀ b, l.findSome? (ctorSel t) = some b → ∃ b', l'.findSome? (ctorSel t) = some b' ∧ f b b' = true) ∧
    (l.findSome? (ctorSel t) = none → l'.findSome? (ctorSel t) = none)
  | [], [], _ => ⟨fun _ h => by simp at h, fun _ => rfl⟩
  | a :: l, a' :: l', h => by
    unfold chkAlts at h
    split at h
    · rename_i h1 h2; cases h1
    · rename_i i b _ m i' b' _ m' h1 h2
      cases h1; cases h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hi, hb⟩, hl⟩ := h
      have ih := chkAlts_ctorSel (t := t) hl
      simp only [List.findSome?_cons, ctorSel, ← hi]
      by_cases e : (i.cidx == t) = true
      · simp only [e, ite_true]
        exact ⟨fun c hc => ⟨b', rfl, by cases hc; exact hb⟩, fun hn => by cases hn⟩
      · simp only [e, Bool.false_eq_true, ite_false]
        exact ih
    · rename_i b m b' m' h1 h2
      cases h1; cases h2
      simp only [Bool.and_eq_true] at h
      simp only [List.findSome?_cons, ctorSel]
      exact chkAlts_ctorSel h.2
    · cases h
  | [], _ :: _, h => by simp [chkAlts] at h
  | _ :: _, [], h => by
    unfold chkAlts at h
    split at h <;> simp_all

theorem chkAlts_defSel {f : Cd → Cd → Bool} : ∀ {l l' : List (Alt .impure)}, chkAlts f l l' = true →
    ∀ b, l.findSome? defSel = some b → ∃ b', l'.findSome? defSel = some b' ∧ f b b' = true
  | [], [], _, _, h => by simp at h
  | a :: l, a' :: l', h, c, hc => by
    unfold chkAlts at h
    split at h
    · rename_i h1 h2; cases h1
    · rename_i i b _ m i' b' _ m' h1 h2
      cases h1; cases h2
      simp only [Bool.and_eq_true] at h
      simp only [List.findSome?_cons, defSel] at hc ⊢
      exact chkAlts_defSel h.2 c hc
    · rename_i b m b' m' h1 h2
      cases h1; cases h2
      simp only [Bool.and_eq_true] at h
      simp only [List.findSome?_cons, defSel, Option.some.injEq] at hc ⊢
      subst hc
      exact ⟨b', rfl, h.1⟩
    · cases h
  | [], _ :: _, h, _, _ => by simp [chkAlts] at h
  | _ :: _, [], h, _, _ => by
    unfold chkAlts at h
    split at h <;> simp_all

theorem chkAlts_ok {f : Cd → Cd → Bool} {l l' : List (Alt .impure)} {t : Nat} {c : Cd} (h : chkAlts f l l' = true)
    (hc : altForTag l t = some c) : ∃ c', altForTag l' t = some c' ∧ f c c' = true := by
  rw [altForTag_eq] at hc ⊢
  cases e : l.findSome? (ctorSel t) with
  | some b =>
    rw [e] at hc; cases hc
    obtain ⟨b', h1, h2⟩ := (chkAlts_ctorSel h).1 _ e
    exact ⟨b', by rw [h1]; rfl, h2⟩
  | none =>
    rw [e] at hc
    obtain ⟨b', h1, h2⟩ := chkAlts_defSel h _ hc
    exact ⟨b', by rw [(chkAlts_ctorSel h).2 e]; exact h1, h2⟩

end Middle.Inline.Hyd
