import Middle.Inline.Arity.Prog
import Middle.Inline.Spec.Sim

/-!
# Functions that match first and then return a function: the simulation

`AR T P v g vs` (the parameter `A` of the relation `W`): `v` is the partial application of `g` to `vs`, or `g` is the version of a function `f` of the table, the
call of `f` with the first of the `vs` returned a partial application, and `v` is that one with the rest of the `vs`.

The point of the proof is `ver_call`: the call of a version. The call of `f` in the source may be older than the application that is simulated, and it may have needed
more fuel. So its body cannot be simulated by the induction on the fuel. It is cheap: it calls no function, and `cheap_run` simulates it by an induction of its own.

* `arWith_num`: **the program with the versions returns the same number**, for every table.

It is not shown that a program that runs forever still does so. No theorem of the route asks for it.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Arity

open LcnfProof.Impure
open Middle.M4 (Prims NumPrims progP ofOption_eq_ok)
open Middle.LPure (find?_append)
open Middle.Known (find?_cons_eq find?_cons_ne)
open Middle.Inline.Spec (Bound evalLet_pap_ok evalLet_ctor_ok evalLet_ctor evalCode_cases bound_params params_none)

inductive AR (T : Table) (P : IProg) : PapA
  | same (f : Name) (us : List IVal) : AR T P (.pap f us) f us
  | ver {e : Entry} {us ws : List IVal} {g : Name} {zs : List IVal} {n : Nat} : e ∈ T → callDecl P n e.fn us = .ok (.pap g zs) →
      P.arity? g = some (zs.length + e.miss) → ws.length < e.miss → AR T P (.pap g (zs ++ ws)) e.name (us ++ ws)

/-- The body of a join point is rewritten, and no variable is dead. -/
def JA (T : Table) : BodyR := fun D _ b b' => (∀ x, ¬ D x) ∧ b' = arC T b

theorem ar_onlyPap {T : Table} {P : IProg} : OnlyPap (AR T P) := fun _ _ _ h => by
  cases h with
  | same _ _ => exact ⟨_, _, rfl⟩
  | ver _ _ _ _ => exact ⟨_, _, rfl⟩

section Sim

variable (T : Table) (pr : Prims) (ds : Array (Decl .impure))

abbrev WA : IVal → IVal → Prop := W (AR T (progP pr ds)) (JA T)
abbrev WAL : List IVal → List IVal → Prop := WL (AR T (progP pr ds)) (JA T)
abbrev WAE : IEnv → IEnv → Prop := EnvW (AR T (progP pr ds)) (JA T) noD

/-- What the check of the table gives. -/
structure TabOK : Prop where
  ent : ∀ e ∈ T, okEntry T (progP pr ds) e = true
  names : (T.map (·.name)).Nodup

variable {T pr ds}

theorem TabOK.new (hT : TabOK T pr ds) : ∀ e ∈ T, (progP pr ds).arity? e.name = none := fun e he => by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := okEntry_ok (hT.ent e he); exact h

theorem entryOf_ok {f : Name} {e : Entry} (h : entryOf T f = some e) : e ∈ T ∧ e.fn = f :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The run of a call of a function with a body. -/
theorem call_run {P : IProg} {n : Nat} {f : Name} {vs : List IVal} {w : IVal} {d : Decl .impure} {b : Cd} (hd : P.decl? f = some d)
    (hb : d.value = .code b) (h : callDecl P n f vs = .ok w) :
    d.params.size = vs.length ∧ ∃ k, evalCode P k (bindParams [] (declParams d) vs) b = .ok w := by
  cases n <;> grind [callDecl]

theorem ver_arity (hT : TabOK T pr ds) {e : Entry} (he : e ∈ T) {d : Decl .impure} (hd : (progP pr ds).decl? e.fn = some d) :
    (PA T pr ds).arity? e.name = some (d.params.size + e.miss) := by
  unfold IProg.arity?
  rw [decl?_ver hT.names he (hT.new e he) hd]
  simp [arDecl, verDecl, newPs]

/-! ## Alternatives -/

theorem altForTag_ar (t : Nat) (l : List (Alt .impure)) : altForTag (arAl T l) t = (altForTag l t).map (arC T) := by
  have h1 : ∀ l : List (Alt .impure), (arAl T l).findSome? (Middle.M4.Known.ctorSel t) =
      (l.findSome? (Middle.M4.Known.ctorSel t)).map (arC T) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases a with
      | alt n ps c h => cases h
      | ctorAlt i c h =>
        simp only [arAl, arA, List.findSome?_cons, Middle.M4.Known.ctorSel]
        by_cases e : (i.cidx == t) = true
        · simp [e]
        · simp only [e]; exact ih
      | default c => simp only [arAl, arA, List.findSome?_cons, Middle.M4.Known.ctorSel]; exact ih
  have h2 : ∀ l : List (Alt .impure), (arAl T l).findSome? Middle.M4.Known.defSel = (l.findSome? Middle.M4.Known.defSel).map (arC T) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases a with
      | alt n ps c h => cases h
      | ctorAlt i c h => simp only [arAl, arA, List.findSome?_cons, Middle.M4.Known.defSel]; exact ih
      | default c => simp only [arAl, arA, List.findSome?_cons, Middle.M4.Known.defSel, Option.map_some]
  rw [Middle.M4.Known.altForTag_eq, Middle.M4.Known.altForTag_eq, h1, h2]
  cases l.findSome? (Middle.M4.Known.ctorSel t) <;> rfl

theorem altForTag_eta (z : FVarId) (ys : List FVarId) (t : Nat) (l : List (Alt .impure)) :
    altForTag (etaAl z ys l) t = (altForTag l t).map (etaC z ys) := by
  have h1 : ∀ l : List (Alt .impure), (etaAl z ys l).findSome? (Middle.M4.Known.ctorSel t) =
      (l.findSome? (Middle.M4.Known.ctorSel t)).map (etaC z ys) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases a with
      | alt n ps c h => cases h
      | ctorAlt i c h =>
        simp only [etaAl, etaA, List.findSome?_cons, Middle.M4.Known.ctorSel]
        by_cases e : (i.cidx == t) = true
        · simp [e]
        · simp only [e]; exact ih
      | default c => simp only [etaAl, etaA, List.findSome?_cons, Middle.M4.Known.ctorSel]; exact ih
  have h2 : ∀ l : List (Alt .impure), (etaAl z ys l).findSome? Middle.M4.Known.defSel =
      (l.findSome? Middle.M4.Known.defSel).map (etaC z ys) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases a with
      | alt n ps c h => cases h
      | ctorAlt i c h => simp only [etaAl, etaA, List.findSome?_cons, Middle.M4.Known.defSel]; exact ih
      | default c => simp only [etaAl, etaA, List.findSome?_cons, Middle.M4.Known.defSel, Option.map_some]
  rw [Middle.M4.Known.altForTag_eq, Middle.M4.Known.altForTag_eq, h1, h2]
  cases l.findSome? (Middle.M4.Known.ctorSel t) <;> rfl

/-- The chosen alternative is cheap if all are. -/
theorem cheap_alt {P : IProg} {m : Nat} {ys R : List FVarId} {t : Nat} {c : Cd} : ∀ {l : List (Alt .impure)}, cheapAl T P m ys R l = true →
    altForTag l t = some c → cheapC T P m ys R c = true := by
  intro l h hc
  have key : ∀ (sel : Alt .impure → Option Cd), (∀ a c, sel a = some c → cheapA T P m ys R a = true → cheapC T P m ys R c = true) →
      ∀ l : List (Alt .impure), cheapAl T P m ys R l = true → l.findSome? sel = some c → cheapC T P m ys R c = true := by
    intro sel hsel l
    induction l with
    | nil => intro _ h; cases h
    | cons a l ih =>
      intro h hs
      simp only [cheapAl, Bool.and_eq_true] at h
      rw [List.findSome?_cons] at hs
      cases ha : sel a with
      | none => rw [ha] at hs; exact ih h.2 hs
      | some c' => rw [ha] at hs; cases hs; exact hsel a _ ha h.1
  rw [Middle.M4.Known.altForTag_eq] at hc
  cases h1 : l.findSome? (Middle.M4.Known.ctorSel t) with
  | some c' =>
    rw [h1] at hc; cases hc
    refine key _ ?_ l h h1
    intro a c h2 h3
    cases a with
    | alt _ _ _ hp => cases hp
    | ctorAlt i c' hp =>
      simp only [Middle.M4.Known.ctorSel] at h2
      split at h2
      · cases h2; simpa only [cheapA] using h3
      · cases h2
    | default _ => cases h2
  | none =>
    rw [h1] at hc
    refine key _ ?_ l h hc
    intro a c h2 h3
    cases a with
    | alt _ _ _ hp => cases hp
    | ctorAlt _ _ _ => cases h2
    | default c' => cases h2; simpa only [cheapA] using h3

/-! ## The result of a cheap body -/

/-- The variables of `R` are partial applications that miss `m` arguments. -/
def ResR (P : IProg) (m : Nat) (R : List FVarId) (ρ : IEnv) : Prop :=
  ∀ x ∈ R, ∃ g zs, ρ.find? x = some (.pap g zs) ∧ P.arity? g = some (zs.length + m)

theorem ResR.let {P : IProg} {m : Nat} {R : List FVarId} {ρ : IEnv} (h : ResR P m R ρ) {n : Nat} {x : FVarId} {v : LV} {a : IVal}
    (hv : evalLet P n ρ v = .ok a) : ResR P m (if missB P m v then x :: R else R.filter (· != x)) ((x, a) :: ρ) := by
  have old : ∀ y ∈ R, x ≠ y → ∃ g zs, IEnv.find? ((x, a) :: ρ) y = some (.pap g zs) ∧ P.arity? g = some (zs.length + m) := by
    intro y hy hne
    rw [find?_cons_ne hne]
    exact h y hy
  split
  · rename_i hm
    have new : ∃ g zs, a = .pap g zs ∧ P.arity? g = some (zs.length + m) := by
      cases v with
      | pap f as hp =>
        obtain ⟨us, rfl, hus⟩ := Middle.M4.Known.evalLet_pap hv
        refine ⟨f, us, rfl, ?_⟩
        rw [Middle.Known.argVals_length hus]
        simpa [missB] using hm
      | _ => cases hm
    intro y hy
    by_cases e : x = y
    · subst e
      obtain ⟨g, zs, rfl, ha⟩ := new
      exact ⟨g, zs, find?_cons_eq, ha⟩
    · rcases List.mem_cons.mp hy with h1 | hy
      · exact absurd h1.symm e
      · exact old y hy e
  · intro y hy
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
    exact old y h1 (by simpa using (bne_iff_ne.mp h2).symm)

theorem cheap_res {P : IProg} {m : Nat} {ys : List FVarId} : ∀ {k : Nat} {b : Cd} {R : List FVarId} {ρ : IEnv} {v : IVal},
    cheapC T P m ys R b = true → ResR P m R ρ → evalCode P k ρ b = .ok v → ∃ g zs, v = .pap g zs ∧ P.arity? g = some (zs.length + m)
  | 0, _, _, _, _, _, _, h => by simp [evalCode] at h
  | k + 1, b, R, ρ, v, hb, hR, h => by
    cases b with
    | «let» d c =>
      simp only [cheapC, Bool.and_eq_true] at hb
      simp only [evalCode] at h
      obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
      exact cheap_res hb.2 (hR.let h1) h2
    | cases cs =>
      obtain ⟨tn, rt, x, ⟨l⟩⟩ := cs
      simp only [cheapC, cheapAs] at hb
      rw [evalCode_cases] at h
      split at h
      · split at h
        · rename_i c hc
          exact cheap_res (cheap_alt hb hc) hR h
        · cases h
      · cases h
    | «return» x =>
      simp only [cheapC] at hb
      simp only [evalCode] at h
      obtain ⟨g, zs, e, ha⟩ := hR x (by simpa using hb)
      rw [e] at h
      cases h
      exact ⟨g, zs, rfl, ha⟩
    | _ => simp [cheapC] at hb

/-- The result of a function of the table. -/
theorem entry_res (hT : TabOK T pr ds) {e : Entry} (he : e ∈ T) {n : Nat} {us : List IVal} {v : IVal}
    (h : callDecl (progP pr ds) n e.fn us = .ok v) : ∃ g zs, v = .pap g zs ∧ (progP pr ds).arity? g = some (zs.length + e.miss) := by
  obtain ⟨d, b, hd, hb, hc, -⟩ := okEntry_ok (hT.ent e he)
  obtain ⟨-, k, hk⟩ := call_run hd hb h
  exact cheap_res hc (fun _ hx => by cases hx) hk

/-! ## `let` values without a call of a function with a body -/

/-- The value calls no function with a body, but those of the table. -/
def Basic (T : Table) (P : IProg) : LV → Prop
  | .fvar _ _ => False
  | .fap f _ _ => (∃ e, entryOf T f = some e) ∨ (entryOf T f = none ∧ P.decl? f = none)
  | _ => True

theorem let_pap (hT : TabOK T pr ds) {n : Nat} {ρ ρ' : IEnv} (hρ : WAE T pr ds ρ ρ') {f : Name} {as : Array Ar} {hp : (.impure : Purity) = .impure}
    {w : IVal} (h : evalLet (progP pr ds) n ρ (.pap f as hp) = .ok w) :
    ∃ us us', w = .pap f us ∧ WAL T pr ds us us' ∧ evalLet (PA T pr ds) 1 ρ' (.pap f as hp) = .ok (.pap f us') := by
  cases n with
  | zero => simp [evalLet] at h
  | succ n =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ (live_noD _) h1
    split at h2
    · rename_i a har
      split at h2
      · rename_i hlt
        cases h2
        exact ⟨vs, vs', rfl, hvs, evalLet_pap_ok e1 (arity?_ok hT.new har) (hvs.length ▸ hlt) 0⟩
      · cases h2
    · cases h2

/-- A call of a builtin. -/
theorem call_prim (hT : TabOK T pr ds) (hpr : NumPrims pr) {n : Nat} {f : Name} {vs vs' : List IVal} {w : IVal} (hd : (progP pr ds).decl? f = none)
    (hvs : WAL T pr ds vs vs') (h : callDecl (progP pr ds) n f vs = .ok w) :
    callDecl (PA T pr ds) 1 f vs' = .ok w ∧ WA T pr ds w w := by
  cases n with
  | zero => simp [callDecl] at h
  | succ n =>
    simp only [callDecl] at h
    rw [hd] at h
    cases hp : pr f with
    | none => simp [progP, hp] at h
    | some ag =>
      obtain ⟨a, g⟩ := ag
      have hn := decl?_none (T := T) hT.new hd (a := a) (by unfold IProg.arity?; rw [hd]; simp [progP, hp])
      simp only [progP, hp] at h
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨⟨ns, rfl⟩, k, rfl⟩ := hpr f a g hp _ w hg
        obtain rfl := hvs.nums ar_onlyPap.noNum
        refine ⟨?_, .num k⟩
        simp only [callDecl]
        rw [hn]
        simp only [progP, hp]
        rw [if_pos hl, hg]
        rfl
      · cases h

theorem let_basic (hT : TabOK T pr ds) (hpr : NumPrims pr) {n : Nat} {ρ ρ' : IEnv} (hρ : WAE T pr ds ρ ρ') {v : LV} (hb : Basic T (progP pr ds) v)
    {w : IVal} (h : evalLet (progP pr ds) n ρ v = .ok w) :
    ∃ m w', evalLet (PA T pr ds) m ρ' (arLV T v) = .ok w' ∧ WA T pr ds w w' := by
  obtain _ | n := n
  · simp [evalLet] at h
  cases v with
  | pap f as hp =>
    obtain ⟨us, us', rfl, hus, e⟩ := let_pap hT hρ h
    exact ⟨1, _, e, .pap hus (.same _ _)⟩
  | fvar _ _ => exact hb.elim
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | lit l =>
    simp only [evalLet] at h; cases h
    exact ⟨1, _, by simp only [arLV, evalLet], .lit l⟩
  | erased =>
    simp only [evalLet] at h; cases h
    exact ⟨1, _, by simp only [arLV, evalLet], .erased⟩
  | ctor i args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ (live_noD _) h1
    split at h2
    · rename_i hl
      cases h2
      exact ⟨1, _, evalLet_ctor_ok e1 (by rw [← hvs.length]; simpa using hl) 0, .ctor hvs⟩
    · cases h2
  | oproj i x hp =>
    simp only [evalLet] at h
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      obtain ⟨v', ex', hv⟩ := hρ.find id ex
      cases v with
      | ctor ci os sc =>
        obtain ⟨os', rfl, hos⟩ := hv.ctor_inv ar_onlyPap
        obtain ⟨u', eg, hu⟩ := hos.get (ofOption_eq_ok h)
        exact ⟨1, u', by simp only [arLV, evalLet, ex', eg]; rfl, hu⟩
      | _ => cases h
  | uproj i x hp =>
    simp only [evalLet] at h
    obtain ⟨e, hw⟩ := scalarAt_rel ar_onlyPap hρ id h
    exact ⟨1, w, by simp only [arLV, evalLet]; exact e, hw⟩
  | sproj m off x hp =>
    simp only [evalLet] at h
    obtain ⟨e, hw⟩ := scalarAt_rel ar_onlyPap hρ id h
    exact ⟨1, w, by simp only [arLV, evalLet]; exact e, hw⟩
  | fap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ (live_noD _) h1
    rcases hb with ⟨e, he⟩ | ⟨he, hd⟩
    · obtain ⟨hm, rfl⟩ := entryOf_ok he
      obtain ⟨d, b, hd, hb, -, -, hpos, -⟩ := okEntry_ok (hT.ent e hm)
      obtain ⟨g, zs, rfl, ha⟩ := entry_res hT hm h2
      obtain ⟨hl, -⟩ := call_run hd hb h2
      refine ⟨1, .pap e.name vs', ?_, .pap hvs ?_⟩
      · simp only [arLV, he]
        exact evalLet_pap_ok e1 (ver_arity hT hm hd) (by rw [← hvs.length]; omega) 0
      · simpa using AR.ver (ws := []) hm h2 ha hpos
    · obtain ⟨e2, hw⟩ := call_prim hT hpr hd hvs h2
      exact ⟨2, w, by simp only [arLV, he, evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem cheap_basic {P : IProg} {v : LV} (h : cheapV T P v = true) : Basic T P v := by
  cases v with
  | fvar _ _ => cases h
  | fap f as hp =>
    simp only [cheapV, Bool.or_eq_true] at h
    cases he : entryOf T f with
    | some e => exact .inl ⟨e, he⟩
    | none =>
      rw [he] at h
      rcases h with h | h
      · cases h
      · exact .inr ⟨he, by simpa using h⟩
  | _ => trivial

/-! ## The run of a version -/

/-- An application with exactly the arguments that are missing. -/
theorem applyVal_full {P : IProg} {M : Nat} {g : Name} {zs ys : List IVal} {r : IVal} (hy : ys ≠ [])
    (ha : P.arity? g = some (zs.length + ys.length)) (h : callDecl P M g (zs ++ ys) = .ok r) : applyVal P (M + 2) (.pap g zs) ys = .ok r := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hy
  simp only [applyVal, ha]
  rw [if_neg (by simp)]
  refine bind_eq_ok.mpr ⟨r, ?_, ?_⟩
  · rw [List.take_of_length_le (by simp)]; exact callDecl_mono h (Nat.le_succ _)
  · rw [List.drop_of_length_le (by simp)]; exact applyVal_nil _ _ _

theorem bound_args {ρ : IEnv} : ∀ {ys : List FVarId} {vs : List IVal}, Bound ρ ys vs → (ys.map Arg.fvar).mapM (argVal ρ) = .ok vs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Bound] at h
  | _ :: _, [], h => by simp [Bound] at h
  | y :: ys, v :: vs, h => by
    simp only [Bound, List.map_cons, List.cons.injEq] at h
    exact Spec.mapM_cons_ok (by simp only [argVal, h.1]; rfl) (bound_args h.2)

/-- The variables of `R` are partial applications of the same function on both sides. -/
def ResS (T : Table) (pr : Prims) (ds : Array (Decl .impure)) (m : Nat) (R : List FVarId) (ρ ρ' : IEnv) : Prop :=
  ∀ x ∈ R, ∃ g zs zs', ρ.find? x = some (.pap g zs) ∧ ρ'.find? x = some (.pap g zs') ∧ WAL T pr ds zs zs' ∧
    (progP pr ds).arity? g = some (zs.length + m)

/-- **The run of the body of a version.** The body of the function returned a partial application `pap g zs`; then the body of the version returns what the call of
`g` with the new arguments returns. -/
theorem cheap_run (hT : TabOK T pr ds) (hpr : NumPrims pr) {m : Nat} (hm : 0 < m) {z : FVarId} {ys : List FVarId} {yv : List IVal}
    (hyl : yv.length = m) : ∀ {k : Nat} {b : Cd} {R : List FVarId} {ρ ρ' : IEnv} {v : IVal}, cheapC T (progP pr ds) m ys R b = true →
    WAE T pr ds ρ ρ' → ResS T pr ds m R ρ ρ' → Bound ρ' ys yv → evalCode (progP pr ds) k ρ b = .ok v →
    ∃ g zs zs', v = .pap g zs ∧ WAL T pr ds zs zs' ∧ ∀ M r, callDecl (PA T pr ds) M g (zs' ++ yv) = .ok r →
      ∃ M', evalCode (PA T pr ds) M' ρ' (arC T (etaC z ys b)) = .ok r
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [evalCode] at h
  | k + 1, b, R, ρ, ρ', v, hb, hρ, hR, hy, h => by
    cases b with
    | «let» d c =>
      simp only [cheapC, Bool.and_eq_true] at hb
      obtain ⟨⟨hv, hx⟩, hc⟩ := hb
      simp only [evalCode] at h
      obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
      have hx : d.fvarId ∉ ys := by simpa using hx
      -- the value, with what `R` says of it
      have hlet : ∃ m1 a', evalLet (PA T pr ds) m1 ρ' (arLV T d.value) = .ok a' ∧ WA T pr ds a a' ∧ (missB (progP pr ds) m d.value = true →
          ∃ g zs zs', a = .pap g zs ∧ a' = .pap g zs' ∧ WAL T pr ds zs zs' ∧ (progP pr ds).arity? g = some (zs.length + m)) := by
        by_cases hmb : missB (progP pr ds) m d.value = true
        · cases hdv : d.value with
          | pap f as hp =>
            rw [hdv] at h1 hmb
            obtain ⟨us, us', rfl, hus, e⟩ := let_pap hT hρ h1
            refine ⟨1, _, e, .pap hus (.same _ _), fun _ => ⟨f, us, us', rfl, rfl, hus, ?_⟩⟩
            obtain ⟨us₁, e1, hus₁⟩ := Middle.M4.Known.evalLet_pap h1
            cases e1
            rw [Middle.Known.argVals_length hus₁]
            simpa [missB] using hmb
          | _ => rw [hdv] at hmb; cases hmb
        · obtain ⟨m1, a', e, ha⟩ := let_basic hT hpr hρ (cheap_basic hv) h1
          exact ⟨m1, a', e, ha, fun h => absurd h hmb⟩
      obtain ⟨m1, a', e1, ha, hmiss⟩ := hlet
      have old : ∀ y ∈ R, d.fvarId ≠ y → ∃ g zs zs', IEnv.find? ((d.fvarId, a) :: ρ) y = some (.pap g zs) ∧
          IEnv.find? ((d.fvarId, a') :: ρ') y = some (.pap g zs') ∧ WAL T pr ds zs zs' ∧ (progP pr ds).arity? g = some (zs.length + m) := by
        intro y hy hne
        rw [find?_cons_ne hne, find?_cons_ne hne]
        exact hR y hy
      have hR' : ResS T pr ds m (if missB (progP pr ds) m d.value then d.fvarId :: R else R.filter (· != d.fvarId))
          ((d.fvarId, a) :: ρ) ((d.fvarId, a') :: ρ') := by
        split
        · rename_i hmb
          intro y hy
          by_cases e : d.fvarId = y
          · subst e
            obtain ⟨g, zs, zs', rfl, rfl, hzs, har⟩ := hmiss hmb
            exact ⟨g, zs, zs', find?_cons_eq, find?_cons_eq, hzs, har⟩
          · rcases List.mem_cons.mp hy with h1 | hy
            · exact absurd h1.symm e
            · exact old y hy e
        · intro y hy
          obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
          exact old y h1 (bne_iff_ne.mp h2).symm
      have hy' : Bound ((d.fvarId, a') :: ρ') ys yv := hy.congr fun y hm => find?_cons_ne fun e => hx (e ▸ hm)
      obtain ⟨g, zs, zs', rfl, hzs, hrun⟩ := cheap_run hT hpr hm hyl hc (hρ.cons ha) hR' hy' h2
      refine ⟨g, zs, zs', rfl, hzs, fun M r hM => ?_⟩
      obtain ⟨m2, e2⟩ := hrun M r hM
      refine ⟨max m1 m2 + 1, ?_⟩
      simp only [etaC, arC, evalCode]
      exact bind_eq_ok.mpr ⟨a', Middle.M4.Glob.evalLet_mono e1 (Nat.le_max_left _ _), evalCode_mono e2 (Nat.le_max_right _ _)⟩
    | cases cs =>
      obtain ⟨tn, rt, x, ⟨l⟩⟩ := cs
      simp only [cheapC, cheapAs] at hb
      rw [evalCode_cases] at h
      cases ex : ρ.find? x with
      | none => rw [ex] at h; cases h
      | some u =>
        obtain ⟨u', ex', hu⟩ := hρ.find id ex
        rw [ex] at h
        split at h
        · rename_i t ht
          split at h
          · rename_i c hc
            obtain ⟨g, zs, zs', rfl, hzs, hrun⟩ := cheap_run (z := z) hT hpr hm hyl (cheap_alt hb hc) hρ hR hy h
            refine ⟨g, zs, zs', rfl, hzs, fun M r hM => ?_⟩
            obtain ⟨m2, e2⟩ := hrun M r hM
            refine ⟨m2 + 1, ?_⟩
            simp only [etaC, etaAs, arC, arAs]
            have ht' : (some u').bind tagOf = some t := by
              rw [← ht]; exact hu.tag ar_onlyPap
            rw [evalCode_cases, ex', ht']
            simp only
            rw [altForTag_ar, altForTag_eta, hc]
            exact e2
          · cases h
        · cases h
    | «return» x =>
      simp only [cheapC] at hb
      simp only [evalCode] at h
      obtain ⟨g, zs, zs', e, e', hzs, har⟩ := hR x (by simpa using hb)
      rw [e] at h
      cases h
      refine ⟨g, zs, zs', rfl, hzs, fun M r hM => ?_⟩
      have hne : yv ≠ [] := by intro h0; subst h0; simp at hyl; omega
      have h1 := applyVal_full hne (arity?_ok (T := T) hT.new (by rw [har, hzs.length, hyl])) hM
      refine ⟨M + 4, ?_⟩
      simp only [etaC, retApp, arC, arLV, evalCode]
      refine bind_eq_ok.mpr ⟨r, ?_, by rw [find?_cons_eq]; rfl⟩
      simp only [evalLet]
      refine bind_eq_ok.mpr ⟨yv, by simpa [argVals] using bound_args hy, ?_⟩
      rw [e']
      exact h1
    | _ => simp [cheapC] at hb

/-! ## The statements -/

variable (T pr ds)

def CodeSim (n : Nat) : Prop := ∀ ρ ρ' c w, WAE T pr ds ρ ρ' → evalCode (progP pr ds) n ρ c = .ok w →
  ∃ m w', evalCode (PA T pr ds) m ρ' (arC T c) = .ok w' ∧ WA T pr ds w w'

def LetSim (n : Nat) : Prop := ∀ ρ ρ' v w, WAE T pr ds ρ ρ' → evalLet (progP pr ds) n ρ v = .ok w →
  ∃ m w', evalLet (PA T pr ds) m ρ' (arLV T v) = .ok w' ∧ WA T pr ds w w'

def CallSim (n : Nat) : Prop := ∀ f vs vs' w, WAL T pr ds vs vs' → callDecl (progP pr ds) n f vs = .ok w →
  ∃ m w', callDecl (PA T pr ds) m f vs' = .ok w' ∧ WA T pr ds w w'

def ApplySim (n : Nat) : Prop := ∀ v v' vs vs' w, WA T pr ds v v' → WAL T pr ds vs vs' → applyVal (progP pr ds) n v vs = .ok w →
  ∃ m w', applyVal (PA T pr ds) m v' vs' = .ok w' ∧ WA T pr ds w w'

variable {T pr ds}

/-- **The call of a version**: the call of the function returned `pap g zs`, at any fuel, and the call of `g` with the further arguments returned `r`. -/
theorem ver_call (hT : TabOK T pr ds) (hpr : NumPrims pr) {n : Nat} (hc : CallSim T pr ds n) {e : Entry} (he : e ∈ T) {k : Nat} {us us' ys ys' zs : List IVal}
    {g : Name} {r : IVal} (h1 : callDecl (progP pr ds) k e.fn us = .ok (.pap g zs)) (hus : WAL T pr ds us us') (hys : WAL T pr ds ys ys')
    (hl : ys.length = e.miss) (h2 : callDecl (progP pr ds) n g (zs ++ ys) = .ok r) :
    ∃ m r', callDecl (PA T pr ds) m e.name (us' ++ ys') = .ok r' ∧ WA T pr ds r r' := by
  obtain ⟨d, b, hd, hb, hcheap, hnd, hpos, hnew⟩ := okEntry_ok (hT.ent e he)
  obtain ⟨hsz, k', hk⟩ := call_run hd hb h1
  have hpl : (declParams d).length = us.length := by simpa [declParams] using hsz
  have hpl' : (declParams d).length = us'.length := hpl.trans hus.length
  have hyl : ys'.length = e.miss := by rw [← hys.length, hl]
  have hnl : (newPs e).length = ys'.length := by rw [newPs_length, hyl]
  -- the environment of the version
  let ρ' : IEnv := ((declParams d ++ newPs e).zip (us' ++ ys')).reverse
  have hρ' : ρ' = ((newPs e).zip ys').reverse ++ ((declParams d).zip us').reverse := by
    simp only [ρ']; rw [List.zip_append hpl', List.reverse_append]
  have hbd : Bound ρ' (newPs e) ys' :=
    ((bound_params hnd (by simp [hpl', hnl])).append hpl'.symm).2
  have hE : WAE T pr ds (bindParams [] (declParams d) us) ρ' := by
    have h0 : WAE T pr ds (bindParams [] (declParams d) us) (bindParams [] (declParams d) us') := zip_rev hus hpl _ _ (EnvW.nil _)
    intro x hx
    by_cases hm : x ∈ declParams d
    · have h3 : x ∉ newPs e := fun h => (List.nodup_append.mp hnd).2.2 x hm x h rfl
      have h4 := h0 x hx
      rw [hρ', find?_append, params_none h3, Option.none_or]
      simpa [bindParams] using h4
    · simp only [bindParams, List.append_nil]
      rw [params_none hm]
      exact .none _
  obtain ⟨g', zs₁, zs', e1, hzs, hrun⟩ := cheap_run (z := newP e.name 0) hT hpr hpos hyl hcheap hE (fun _ hx => by cases hx) hbd hk
  cases e1
  obtain ⟨m, r', h3, hr⟩ := hc _ _ _ _ (hzs.append hys) h2
  obtain ⟨M, h4⟩ := hrun m r' h3
  refine ⟨M + 1, r', ?_, hr⟩
  have hp : declParams (arDecl T (verDecl d e)) = declParams d ++ newPs e := declParams_ver d e
  have hs : (arDecl T (verDecl d e)).params.size = (us' ++ ys').length := by
    have : (declParams (arDecl T (verDecl d e))).length = (us' ++ ys').length := by rw [hp]; simp [hpl', hnl]
    simpa [declParams] using this
  have hv : (arDecl T (verDecl d e)).value = .code (arC T (etaC (newP e.name 0) (newPs e) b)) := by simp [arDecl, verDecl, hb]
  simp only [callDecl, decl?_ver hT.names he hnew hd, hv, hp]
  rw [if_pos (by simpa using hs)]
  simpa only [bindParams, List.append_nil] using h4

theorem call_succ (hT : TabOK T pr ds) (hpr : NumPrims pr) {n : Nat} (hc : CodeSim T pr ds n) : CallSim T pr ds (n + 1) := by
  intro f vs vs' w hvs h
  cases hd : (progP pr ds).decl? f with
  | none =>
    obtain ⟨e, hw⟩ := call_prim hT hpr hd hvs h
    exact ⟨1, w, e, hw⟩
  | some d =>
    simp only [callDecl] at h
    rw [hd] at h
    simp only at h
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code b =>
      rw [hv] at h
      simp only at h
      split at h
      · rename_i hl
        have hl : (declParams d).length = vs.length := by simpa [declParams] using hl
        obtain ⟨m, w', e1, hw⟩ := hc _ _ b w (zip_rev hvs hl _ _ (EnvW.nil [])) h
        refine ⟨m + 1, w', ?_, hw⟩
        simp only [callDecl, decl?_some hd, arDecl, hv]
        rw [if_pos (by rw [← hvs.length, ← hl]; simp [declParams])]
        exact e1
      · cases h

theorem apply_succ (hT : TabOK T pr ds) (hpr : NumPrims pr) {n : Nat} (hc : CallSim T pr ds n) (ha : ApplySim T pr ds n) : ApplySim T pr ds (n + 1) := by
  intro v v' vs vs' w hv hvs h
  cases hvs with
  | nil =>
    simp only [applyVal] at h
    cases h
    exact ⟨1, v', applyVal_nil _ _ _, hv⟩
  | @cons a a' as as' h1 has =>
    have hvs : WAL T pr ds (a :: as) (a' :: as') := .cons h1 has
    cases hv with
    | @pap _ g us us' hus hA =>
      cases hA with
      | same f us =>
        simp only [applyVal] at h
        cases har : (progP pr ds).arity? g with
        | none => rw [har] at h; cases h
        | some a0 =>
          rw [har] at h
          simp only at h
          have har' := arity?_ok (T := T) hT.new har
          have hall := hus.append hvs
          have hl := hall.length
          split at h
          · rename_i hlt
            cases h
            refine ⟨1, _, ?_, .pap hall (.same _ _)⟩
            simp only [applyVal, har']
            rw [if_pos (hl ▸ hlt)]
          · rename_i hlt
            obtain ⟨r, h2, h3⟩ := bind_eq_ok.mp h
            obtain ⟨m1, r', e1, hr⟩ := hc _ _ _ _ (hall.take a0) h2
            obtain ⟨m2, w', e2, hw⟩ := ha _ _ _ _ _ hr (hall.drop a0) h3
            refine ⟨max m1 m2 + 1, w', ?_, hw⟩
            simp only [applyVal, har']
            rw [if_neg (hl ▸ hlt)]
            exact bind_eq_ok.mpr ⟨r', callDecl_mono e1 (Nat.le_max_left _ _), applyVal_mono e2 (Nat.le_max_right _ _)⟩
      | @ver e u ws g₀ zs k he hcall har hws =>
        obtain ⟨d, b, hd, hb, -, -, hpos, -⟩ := okEntry_ok (hT.ent e he)
        obtain ⟨hsz, -⟩ := call_run hd hb hcall
        have har' := ver_arity hT he hd
        -- the arguments of the call and the others, on the side of the target
        obtain ⟨u', ws', rfl, hu, hws'⟩ : ∃ u' ws', us' = u' ++ ws' ∧ WAL T pr ds u u' ∧ WAL T pr ds ws ws' := by
          refine ⟨us'.take u.length, us'.drop u.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
          · simpa using hus.take u.length
          · simpa using hus.drop u.length
        have hrest := hws'.append hvs
        have hlu := hu.length
        have hlr := hrest.length
        simp only [applyVal, har] at h
        split at h
        · rename_i hlt
          cases h
          refine ⟨1, .pap e.name (u' ++ ws' ++ a' :: as'), ?_, ?_⟩
          · simp only [applyVal, har']
            rw [if_pos (by simp only [List.length_append, List.length_cons] at hlt hlr ⊢; omega)]
          · rw [List.append_assoc, List.append_assoc]
            refine .pap (hu.append hrest) (.ver he hcall har ?_)
            simp only [List.length_append, List.length_cons] at hlt ⊢; omega
        · rename_i hlt
          obtain ⟨r, h2, h3⟩ := bind_eq_ok.mp h
          have t1 : (zs ++ ws ++ a :: as).take (zs.length + e.miss) = zs ++ (ws ++ a :: as).take e.miss := by
            rw [List.append_assoc, List.take_length_add_append]
          have t2 : (zs ++ ws ++ a :: as).drop (zs.length + e.miss) = (ws ++ a :: as).drop e.miss := by
            rw [List.append_assoc, List.drop_length_add_append]
          have hsu : d.params.size + e.miss = u'.length + e.miss := by rw [hsz, hlu]
          have t3 : (u' ++ ws' ++ a' :: as').take (d.params.size + e.miss) = u' ++ (ws' ++ a' :: as').take e.miss := by
            rw [hsu, List.append_assoc, List.take_length_add_append]
          have t4 : (u' ++ ws' ++ a' :: as').drop (d.params.size + e.miss) = (ws' ++ a' :: as').drop e.miss := by
            rw [hsu, List.append_assoc, List.drop_length_add_append]
          rw [t1] at h2
          rw [t2] at h3
          obtain ⟨m1, r', e1, hr⟩ := ver_call hT hpr hc he hcall hu (hrest.take e.miss)
            (by simp only [List.length_append, List.length_cons, List.length_take] at hlt ⊢; omega) h2
          obtain ⟨m2, w', e2, hw⟩ := ha _ _ _ _ _ hr (hrest.drop e.miss) h3
          refine ⟨max m1 m2 + 1, w', ?_, hw⟩
          simp only [applyVal, har']
          rw [if_neg (by simp only [List.length_append, List.length_cons] at hlt hlr ⊢; omega), t3, t4]
          exact bind_eq_ok.mpr ⟨r', callDecl_mono e1 (Nat.le_max_left _ _), applyVal_mono e2 (Nat.le_max_right _ _)⟩
    | _ => simp [applyVal] at h

theorem let_succ (hT : TabOK T pr ds) (hpr : NumPrims pr) {n : Nat} (hc : CallSim T pr ds n) (ha : ApplySim T pr ds n) : LetSim T pr ds (n + 1) := by
  intro ρ ρ' v w hρ h
  cases v with
  | fvar y args =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ (live_noD _) h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find id ey
      obtain ⟨m, w', e2, hw⟩ := ha _ _ _ _ _ hv0 hvs h2
      exact ⟨m + 1, w', by simp only [arLV, evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩, hw⟩
  | fap f args hp =>
    cases he : entryOf T f with
    | some e => exact let_basic (v := .fap f args hp) hT hpr hρ (Or.inl ⟨e, he⟩) h
    | none =>
      simp only [evalLet] at h
      obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
      obtain ⟨vs', e1, hvs⟩ := args_rel hρ (live_noD _) h1
      obtain ⟨m, w', e2, hw⟩ := hc _ _ _ _ hvs h2
      exact ⟨m + 1, w', by simp only [arLV, he, evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  | _ => exact let_basic hT hpr hρ (by exact True.intro) h

theorem code_succ {n : Nat} (hc : CodeSim T pr ds n) (hl : LetSim T pr ds n) : CodeSim T pr ds (n + 1) := by
  intro ρ ρ' c w hρ h
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨m1, a', e1, ha⟩ := hl _ _ _ _ hρ h1
    obtain ⟨m2, w', e2, hw⟩ := hc _ _ _ _ (hρ.cons ha) h2
    refine ⟨max m1 m2 + 1, w', ?_, hw⟩
    simp only [arC, evalCode]
    exact bind_eq_ok.mpr ⟨a', Middle.M4.Glob.evalLet_mono e1 (Nat.le_max_left _ _), evalCode_mono e2 (Nat.le_max_right _ _)⟩
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    have hj : WA T pr ds (.jp ρ (ps.toList.map (·.fvarId)) v) (.jp ρ' (ps.toList.map (·.fvarId)) (arC T v)) := .jp hρ ⟨fun _ => id, rfl⟩
    obtain ⟨m, w', e, hw⟩ := hc _ _ _ _ (hρ.cons hj) h
    exact ⟨m + 1, w', by simp only [arC, evalCode]; exact e, hw⟩
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ (live_noD _) h1
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find id ej
      cases v0 with
      | jp env ps body =>
        obtain ⟨D, env', b', rfl, hE, hD, rfl⟩ := hv0.jp_inv ar_onlyPap
        simp only at h2
        split at h2
        · rename_i hlen
          have hE' : WAE T pr ds env env' := fun x _ => hE x (hD x)
          obtain ⟨m, w', e2, hw⟩ := hc _ _ _ _ (zip_rev hvs (by simpa using hlen) _ _ hE') h2
          refine ⟨m + 1, w', ?_, hw⟩
          simp only [arC, evalCode]
          refine bind_eq_ok.mpr ⟨vs', e1, ?_⟩
          simp only [ej']
          rw [if_pos (by rw [← hvs.length]; exact hlen)]
          exact e2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, x, ⟨l⟩⟩ := cs
    rw [evalCode_cases] at h
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some u =>
      obtain ⟨u', ex', hu⟩ := hρ.find id ex
      rw [ex] at h
      split at h
      · rename_i t ht
        split at h
        · rename_i c hcode
          obtain ⟨m, w', e, hw⟩ := hc _ _ _ _ hρ h
          refine ⟨m + 1, w', ?_, hw⟩
          have ht' : (some u').bind tagOf = some t := by rw [← ht]; exact hu.tag ar_onlyPap
          simp only [arC, arAs]
          rw [evalCode_cases, ex', ht']
          simp only
          rw [altForTag_ar, hcode]
          exact e
        · cases h
      · cases h
  | «return» x =>
    simp only [evalCode] at h
    obtain ⟨v', ex', hv⟩ := hρ.find id (ofOption_eq_ok h)
    exact ⟨1, v', by simp only [arC, evalCode, ex']; rfl, hv⟩
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', e1, hρ₁⟩ := setScalar_rel ar_onlyPap hρ id id h1
    obtain ⟨m, w', e2, hw⟩ := hc _ _ _ _ hρ₁ h2
    exact ⟨m + 1, w', by simp only [arC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', e1, hρ₁⟩ := setScalar_rel ar_onlyPap hρ id id h1
    obtain ⟨m, w', e2, hw⟩ := hc _ _ _ _ hρ₁ h2
    exact ⟨m + 1, w', by simp only [arC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

theorem sim (hT : TabOK T pr ds) (hpr : NumPrims pr) : ∀ n : Nat, CodeSim T pr ds n ∧ LetSim T pr ds n ∧ CallSim T pr ds n ∧ ApplySim T pr ds n
  | 0 => ⟨fun _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ h => by simp [evalLet] at h,
      fun _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := sim hT hpr n
    exact ⟨code_succ h1 h2, let_succ hT hpr h3 h4, call_succ hT hpr h1, apply_succ hT hpr h3 h4⟩

end Sim

/-- **The main theorem: the program with the versions has the same value**, for every table `T`, every program and every declaration `f` of it. The premise on the
builtins (they read and return numbers) holds for those of the release, `natPrimsB_num`. -/
theorem arWith_num {pr : Prims} (hpr : NumPrims pr) (T : Table) (ds : Array (Decl .impure)) {f : Name} {n : Nat}
    (h : ∃ k, evalDecl (progP pr ds) k f = .ok (.num n)) :
    ∃ k, evalDecl (progP pr (arWith T (progP pr ds) ds)) k f = .ok (.num n) := by
  unfold arWith
  split
  · rename_i hok
    obtain ⟨h1, -, h3⟩ := okTable_ok hok
    have hT : TabOK T pr ds := ⟨h1, h3⟩
    obtain ⟨k, h⟩ := h
    unfold evalDecl at h
    cases hd : (progP pr ds).decl? f with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only at h
      cases hv : d.value with
      | extern _ => rw [hv] at h; cases h
      | code b =>
        rw [hv] at h
        simp only at h
        split at h
        · rename_i he
          obtain ⟨m, w', e, hw⟩ := (sim hT hpr k).1 [] [] b _ (EnvW.nil _) h
          obtain rfl := hw.num_inv ar_onlyPap
          refine ⟨m, ?_⟩
          have hd' := decl?_some (T := T) hd
          simp only [evalDecl, hd', arDecl, hv]
          rw [if_pos he]
          exact e
        · cases h
  · exact h

end Middle.Inline.Arity
