import Middle.Inline.Dpe.Defs
import Middle.Inline.Arity.Rel
import Middle.Inline.Spec.Sim
import Middle.Inline.Hyd.Rel

/-!
# Dead parameters and equal functions: the simulation

The relation is `W` of `Inline/Arity/Rel.lean`. Its parameter `A` is `DR T`: a partial application `pap f us` of the source is `pap g ws` in the target if `g ws` stands for `f us`
(`Rep`): `g = f` and `ws = us`, or the table has an entry that sends `f` to `g`, and `ws` are the `us` at the places that stay. The variables of the
list `L` are dead: the target need not bind them.

* `dpeWith_num`: **the target returns the same number**, for every table and every target program, since `dpeWith` checks both.

It is not shown that a program that runs forever still does so. No theorem of the route asks for it.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Dpe

open LcnfProof.Impure
open Middle.M4 (Prims NumPrims progP ofOption_eq_ok)
open Middle.Known (find?_cons_eq find?_cons_ne)
open Middle.Inline.Hyd (asEq ciEq ivEq asEq_ok ciEq_ok ivEq_ok bindParams_cons)
open Middle.Inline.Arity
open Middle.Inline.Spec (evalLet_pap_ok evalLet_ctor_ok evalCode_cases)

/-! ## The places that stay -/

/-- The number of places that go. -/
def gone (m : List Bool) : Nat := m.count false

theorem gone_le (m : List Bool) : gone m ≤ m.length := List.count_le_length

theorem keepL_length {α : Type} : ∀ {m : List Bool} {l : List α}, m.length ≤ l.length → (keepL m l).length + gone m = l.length
  | [], _, _ => by simp [keepL, gone]
  | b :: m, [], h => by simp at h
  | b :: m, a :: l, h => by
    have ih := keepL_length (m := m) (l := l) (by simpa using h)
    cases b <;> simp [keepL, gone] at ih ⊢ <;> omega

theorem keepL_append {α : Type} : ∀ {m : List Bool} {l : List α} (l' : List α), m.length ≤ l.length → keepL m (l ++ l') = keepL m l ++ l'
  | [], _, _, _ => rfl
  | b :: m, [], _, h => by simp at h
  | b :: m, a :: l, l', h => by
    have ih := keepL_append (m := m) (l := l) l' (by simpa using h)
    cases b <;> simp [keepL, ih]

theorem keepL_split {α : Type} : ∀ {m : List Bool} {l : List α} {a : Nat}, m.length ≤ a → a ≤ l.length →
    (keepL m l).take (a - gone m) = keepL m (l.take a) ∧ (keepL m l).drop (a - gone m) = l.drop a
  | [], _, _, _, _ => by simp [keepL, gone]
  | b :: m, _, 0, h, _ => by simp at h
  | b :: m, [], a + 1, _, h => by simp at h
  | b :: m, x :: l, a + 1, h, h' => by
    have hm : m.length ≤ a := by simpa using h
    obtain ⟨h1, h2⟩ := keepL_split (m := m) (l := l) hm (by simpa using h')
    have hg := gone_le m
    cases b with
    | true =>
      have e : a + 1 - gone (true :: m) = (a - gone m) + 1 := by simp [gone] at hg ⊢; omega
      simp [keepL, e, h1, h2]
    | false =>
      have e : a + 1 - gone (false :: m) = a - gone m := by simp [gone]
      simp [keepL, e, h1, h2]

theorem keepL_mapM {ρ : IEnv} : ∀ {m : List Bool} {l : List Ar} {vs : List IVal}, l.mapM (argVal ρ) = .ok vs →
    (keepL m l).mapM (argVal ρ) = .ok (keepL m vs)
  | [], _, _, h => h
  | b :: m, [], _, h => by cases h; rfl
  | b :: m, a :: l, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    have ih := keepL_mapM (m := m) h3
    cases b with
    | false => exact ih
    | true => simp only [keepL, List.mapM_cons]; exact bind_eq_ok.mpr ⟨v, h1, bind_eq_ok.mpr ⟨_, ih, rfl⟩⟩

theorem mapM_length {ρ : IEnv} : ∀ {l : List Ar} {vs : List IVal}, l.mapM (argVal ρ) = .ok vs → vs.length = l.length
  | [], _, h => by cases h; rfl
  | a :: l, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, -, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    simp [mapM_length h3]

section Rel

variable {A : PapA} {J : BodyR} {D : FVarId → Prop}

/-- A dead variable is bound in the source only. -/
theorem consDead {ρ ρ' : IEnv} (h : EnvW A J D ρ ρ') {x : FVarId} (hx : D x) (v : IVal) : EnvW A J D ((x, v) :: ρ) ρ' := by
  intro y hy
  have hne : x ≠ y := fun e => hy (e ▸ hx)
  rw [find?_cons_ne hne]
  exact h y hy

/-- The parameters, where the target has only those that stay. -/
theorem zip_keep : ∀ {m : List Bool} {ps : List FVarId} {vs vs' : List IVal}, WL A J (keepL m vs) vs' → ps.length = vs.length →
    (∀ p ∈ dropL m ps, D p) → ∀ (ρ ρ' : IEnv), EnvW A J D ρ ρ' → EnvW A J D (bindParams ρ ps vs) (bindParams ρ' (keepL m ps) vs')
  | [], _, _, _, h, hl, _, ρ, ρ', hρ => zip_rev h hl ρ ρ' hρ
  | b :: m, [], [], _, h, _, _, ρ, ρ', hρ => by cases h; simpa [bindParams, keepL] using hρ
  | b :: m, [], _ :: _, _, _, hl, _, _, _, _ => by cases hl
  | b :: m, _ :: _, [], _, _, hl, _, _, _, _ => by cases hl
  | true :: m, p :: ps, v :: vs, _, h, hl, hd, ρ, ρ', hρ => by
    cases h with
    | cons hv h =>
      simp only [keepL, bindParams_cons]
      exact zip_keep h (Nat.succ.inj hl) (fun q hq => hd q hq) _ _ (hρ.cons hv)
  | false :: m, p :: ps, v :: vs, _, h, hl, hd, ρ, ρ', hρ => by
    simp only [keepL, bindParams_cons]
    exact zip_keep (m := m) (ps := ps) (vs := vs) h (Nat.succ.inj hl) (fun q hq => hd q (List.mem_cons_of_mem _ hq)) _ _
      (consDead hρ (hd p List.mem_cons_self) v)

end Rel

/-! ## The relation -/

/-- `g ws` stands for `f vs`. A partial application is replaced only if it has all arguments that go. -/
def Rep (T : Table) (pap : Bool) (f : Name) (vs : List IVal) (g : Name) (ws : List IVal) : Prop :=
  (g = f ∧ ws = vs) ∨ ∃ e ∈ T, e.fn = f ∧ e.name = g ∧ (pap = true → e.keep.length ≤ vs.length) ∧ ws = keepL e.keep vs

def DR (T : Table) : PapA := fun v g ws => ∃ f us, v = .pap f us ∧ Rep T true f us g ws

def inL (L : List FVarId) : FVarId → Prop := (· ∈ L)

/-- The body of a join point passes the checker. -/
def JD (T : Table) : BodyR := fun D ps b b' => ∃ L, D = inL L ∧ (∀ p ∈ ps, p ∉ L) ∧ chk T L b b' = true

theorem dr_onlyPap {T : Table} : OnlyPap (DR T) := fun _ _ _ ⟨f, us, h, _⟩ => ⟨f, us, h⟩

/-- What the check of the program gives. -/
structure ProgOK (T : Table) (P P' : IProg) : Prop where
  prim : P'.prim? = P.prim?
  none : ∀ f a, P.decl? f = none → P.arity? f = some a → P'.decl? f = none
  old : ∀ f d, P.decl? f = some d → ∃ d', P'.decl? f = some d' ∧ chkDecl T (deadOf T f) [] d d' = true
  ent : ∀ e ∈ T, ∃ d d', P.decl? e.fn = some d ∧ P'.decl? e.name = some d' ∧ chkDecl T e.dead e.keep d d' = true

theorem entryOf_ok {T : Table} {f : Name} {e : Entry} (h : entryOf T f = some e) : e ∈ T ∧ e.fn = f :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

section Sim

variable {T : Table} {P P' : IProg}

/-- The declaration that a call of `f` reaches, and the one of the function that stands for it. -/
theorem Rep.decl (hP : ProgOK T P P') {pap : Bool} {f g : Name} {vs ws : List IVal} (h : Rep T pap f vs g ws) {d : Decl .impure} (hd : P.decl? f = some d) :
    ∃ L m d', P'.decl? g = some d' ∧ chkDecl T L m d d' = true ∧ ws = keepL m vs ∧ (pap = true → m.length ≤ vs.length) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl, h1, rfl⟩
  · obtain ⟨d', h1, h2⟩ := hP.old _ d hd
    exact ⟨_, [], d', h1, h2, rfl, fun _ => Nat.zero_le _⟩
  · obtain ⟨d₀, d', h2, h3, h4⟩ := hP.ent e he
    rw [hd] at h2; cases h2
    exact ⟨_, _, d', h3, h4, rfl, h1⟩

/-- A builtin has no other name. -/
theorem Rep.prim (hP : ProgOK T P P') {pap : Bool} {f g : Name} {vs ws : List IVal} (h : Rep T pap f vs g ws) (hd : P.decl? f = none) : g = f ∧ ws = vs := by
  rcases h with h | ⟨e, he, rfl, -, -, -⟩
  · exact h
  · obtain ⟨d₀, _, h2, -⟩ := hP.ent e he
    rw [hd] at h2; cases h2

theorem chkDecl_params {L : List FVarId} {m : List Bool} {d d' : Decl .impure} (h : chkDecl T L m d d' = true) :
    m.length ≤ d.params.size ∧ d'.params.size + gone m = d.params.size := by
  unfold chkDecl at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h
    have h3 : (declParams d').length = d'.params.size := by simp [declParams]
    have h4 : (declParams d).length = d.params.size := by simp [declParams]
    refine ⟨h2, ?_⟩
    rw [← h3, h1, ← h4]
    exact keepL_length (by rw [h4]; exact h2)
  · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp [gone, h]
  · cases h

theorem prim_arity (hP : ProgOK T P P') {f : Name} {a : Nat} (hd : P.decl? f = none) (h : P.arity? f = some a) : P'.arity? f = some a := by
  have := hP.none f a hd h
  unfold IProg.arity? at h ⊢
  rw [hd] at h
  rw [this, hP.prim]
  exact h

/-- The arity of the function that stands for `f`. -/
theorem Rep.arity (hP : ProgOK T P P') {f g : Name} {vs ws : List IVal} (h : Rep T true f vs g ws) {a : Nat} (ha : P.arity? f = some a) :
    ∃ m : List Bool, P'.arity? g = some (a - gone m) ∧ m.length ≤ a ∧ m.length ≤ vs.length ∧ ws = keepL m vs ∧
      ∀ us, Rep T true f (vs ++ us) g (ws ++ us) ∧ (a ≤ (vs ++ us).length → Rep T false f ((vs ++ us).take a) g ((ws ++ us).take (a - gone m)) ∧
        (ws ++ us).drop (a - gone m) = (vs ++ us).drop a) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl, h1, rfl⟩
  · refine ⟨[], ?_, Nat.zero_le _, Nat.zero_le _, rfl, fun us => ⟨.inl ⟨rfl, rfl⟩, fun _ => ⟨.inl ⟨rfl, by simp [gone]⟩, by simp [gone]⟩⟩⟩
    cases hd : P.decl? g with
    | none => simpa [gone] using prim_arity hP hd ha
    | some d =>
      obtain ⟨d', h1, h2⟩ := hP.old _ d hd
      have h3 := (chkDecl_params h2).2
      unfold IProg.arity? at ha ⊢
      rw [hd] at ha
      rw [h1]
      cases ha
      simp [gone] at h3 ⊢; exact h3
  · obtain ⟨d, d', h2, h3, h4⟩ := hP.ent e he
    obtain ⟨h5, h6⟩ := chkDecl_params h4
    have ha' : d.params.size = a := by unfold IProg.arity? at ha; rw [h2] at ha; exact Option.some.inj ha
    subst ha'
    have h1 := h1 rfl
    refine ⟨e.keep, ?_, h5, h1, rfl, fun us => ⟨.inr ⟨e, he, rfl, rfl, fun _ => ?_, (keepL_append us h1).symm⟩, fun hl => ?_⟩⟩
    · unfold IProg.arity?; rw [h3]; simp; omega
    · rw [List.length_append]; exact Nat.le_add_right_of_le h1
    · rw [← keepL_append us h1]
      obtain ⟨h7, h8⟩ := keepL_split (m := e.keep) (l := vs ++ us) h5 hl
      exact ⟨.inr ⟨e, he, rfl, rfl, fun h => (Bool.false_ne_true h).elim, h7⟩, h8⟩

/-! ## Arguments -/

theorem WL.keep {A : PapA} {J : BodyR} : ∀ {m : List Bool} {vs vs' : List IVal}, WL A J vs vs' → WL A J (keepL m vs) (keepL m vs')
  | [], _, _, h => h
  | _ :: _, [], [], .nil => .nil
  | true :: m, _ :: _, _ :: _, .cons hv h => .cons hv (WL.keep (m := m) h)
  | false :: m, _ :: _, _ :: _, .cons _ h => WL.keep (m := m) h

theorem live_iff {L : List FVarId} {x : FVarId} (h : (!L.contains x) = true) : ¬ inL L x := by simpa [inL] using h

theorem chkAs_ok {A : PapA} {J : BodyR} {L : List FVarId} {ρ ρ' : IEnv} (hρ : EnvW A J (inL L) ρ ρ') {as as' : List Ar} (h : chkAs L as as' = true)
    {vs : List IVal} (hv : as.mapM (argVal ρ) = .ok vs) : ∃ vs', as'.mapM (argVal ρ') = .ok vs' ∧ WL A J vs vs' := by
  simp only [chkAs, Bool.and_eq_true, List.all_eq_true] at h
  rw [← asEq_ok h.1]
  exact args_rel hρ (fun x hx => live_iff (h.2 _ hx)) hv

theorem chkFn_ok {A : PapA} {J : BodyR} {L : List FVarId} {ρ ρ' : IEnv} (hρ : EnvW A J (inL L) ρ ρ') {pap : Bool} {f f' : Name} {as as' : List Ar}
    (h : chkFn T L pap f f' as as' = true) {vs : List IVal} (hv : as.mapM (argVal ρ) = .ok vs) :
    ∃ ws vs', Rep T pap f vs f' ws ∧ as'.mapM (argVal ρ') = .ok vs' ∧ WL A J ws vs' := by
  simp only [chkFn, Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨vs', h1, h2⟩ := chkAs_ok hρ h.2 hv
    exact ⟨vs, vs', .inl ⟨h.1.symm, rfl⟩, h1, h2⟩
  · split at h
    · rename_i e he
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨vs', h4, h5⟩ := chkAs_ok hρ h3 (keepL_mapM hv)
      obtain ⟨hm, hf⟩ := entryOf_ok he
      exact ⟨_, vs', .inr ⟨e, hm, hf, h1, fun hp => by rw [mapM_length hv]; simpa [hp] using h2, rfl⟩, h4, h5⟩
    · cases h

/-! ## Alternatives -/

theorem altForTag_chk {L : List FVarId} {t : Nat} {l l' : List (Alt .impure)} (h : chkAl T L l l' = true) {c : Cd} (hc : altForTag l t = some c) :
    ∃ c', altForTag l' t = some c' ∧ chk T L c c' = true := by
  have key : ∀ (sel : Alt .impure → Option Cd), (∀ a a', chkA T L a a' = true → (sel a = none ∧ sel a' = none) ∨
      ∃ c c', sel a = some c ∧ sel a' = some c' ∧ chk T L c c' = true) → ∀ l l' : List (Alt .impure), chkAl T L l l' = true →
      (l.findSome? sel = none ∧ l'.findSome? sel = none) ∨ ∃ c c', l.findSome? sel = some c ∧ l'.findSome? sel = some c' ∧ chk T L c c' = true := by
    intro sel hsel l
    induction l with
    | nil => intro l' h; cases l' with
      | nil => exact .inl ⟨rfl, rfl⟩
      | cons _ _ => simp [chkAl] at h
    | cons a l ih => intro l' h; cases l' with
      | nil => simp [chkAl] at h
      | cons a' l' =>
        simp only [chkAl, Bool.and_eq_true] at h
        rw [List.findSome?_cons, List.findSome?_cons]
        rcases hsel a a' h.1 with ⟨h1, h2⟩ | ⟨c, c', h1, h2, h3⟩
        · rw [h1, h2]; exact ih l' h.2
        · rw [h1, h2]; exact .inr ⟨c, c', rfl, rfl, h3⟩
  have h1 := key (Middle.M4.Known.ctorSel t) (by
    intro a a' h
    cases a with
    | alt _ _ _ hp => cases hp
    | ctorAlt i c hp =>
      cases a' with
      | ctorAlt i' c' hp' =>
        simp only [chkA, Bool.and_eq_true, beq_iff_eq] at h
        simp only [Middle.M4.Known.ctorSel, ← h.1]
        by_cases e : (i.cidx == t) = true
        · simp only [e]; exact .inr ⟨c, c', rfl, rfl, h.2⟩
        · simp only [e]; exact .inl ⟨rfl, rfl⟩
      | _ => simp [chkA] at h
    | default c =>
      cases a' with
      | default c' => exact .inl ⟨rfl, rfl⟩
      | _ => simp [chkA] at h) l l' h
  have h2 := key Middle.M4.Known.defSel (by
    intro a a' h
    cases a with
    | alt _ _ _ hp => cases hp
    | ctorAlt i c hp =>
      cases a' with
      | ctorAlt i' c' hp' => exact .inl ⟨rfl, rfl⟩
      | _ => simp [chkA] at h
    | default c =>
      cases a' with
      | default c' => simp only [chkA] at h; exact .inr ⟨c, c', rfl, rfl, h⟩
      | _ => simp [chkA] at h) l l' h
  rw [Middle.M4.Known.altForTag_eq] at hc ⊢
  rcases h1 with ⟨e1, e2⟩ | ⟨c1, c2, e1, e2, e3⟩
  · rw [e1] at hc
    rw [e2]
    rcases h2 with ⟨e4, -⟩ | ⟨c1, c2, e4, e5, e6⟩
    · rw [e4] at hc; cases hc
    · rw [e4] at hc; cases hc; exact ⟨c2, by rw [e5]; rfl, e6⟩
  · rw [e1] at hc; cases hc
    exact ⟨c2, by rw [e2]; rfl, e3⟩

/-! ## The statements -/

variable (T P P')

abbrev V : IVal → IVal → Prop := W (DR T) (JD T)
abbrev VL : List IVal → List IVal → Prop := WL (DR T) (JD T)
abbrev VE (L : List FVarId) : IEnv → IEnv → Prop := EnvW (DR T) (JD T) (inL L)

def CodeSim (n : Nat) : Prop := ∀ L ρ ρ' c c' w, VE T L ρ ρ' → chk T L c c' = true → evalCode P n ρ c = .ok w → ∃ m w', evalCode P' m ρ' c' = .ok w' ∧ V T w w'

def LetSim (n : Nat) : Prop := ∀ L ρ ρ' v v' w, VE T L ρ ρ' → chkV T L v v' = true → evalLet P n ρ v = .ok w → ∃ m w', evalLet P' m ρ' v' = .ok w' ∧ V T w w'

def CallSim (n : Nat) : Prop := ∀ f vs g ws vs' w, Rep T false f vs g ws → VL T ws vs' → callDecl P n f vs = .ok w → ∃ m w', callDecl P' m g vs' = .ok w' ∧ V T w w'

def ApplySim (n : Nat) : Prop := ∀ v v' vs vs' w, V T v v' → VL T vs vs' → applyVal P n v vs = .ok w → ∃ m w', applyVal P' m v' vs' = .ok w' ∧ V T w w'

variable {T P P'}

theorem call_succ (hP : ProgOK T P P') (hpr : NumPrims P.prim?) {n : Nat} (hc : CodeSim T P P' n) : CallSim T P P' (n + 1) := by
  intro f vs g ws vs' w hr hvs h
  simp only [callDecl] at h
  cases hd : P.decl? f with
  | none =>
    obtain ⟨rfl, rfl⟩ := hr.prim hP hd
    rw [hd] at h
    simp only at h
    split at h
    · rename_i a k hp
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨⟨ns, rfl⟩, r, rfl⟩ := hpr g a k hp _ w hg
        obtain rfl := hvs.nums dr_onlyPap.noNum
        have hn := hP.none g a hd (by unfold IProg.arity?; rw [hd, hp]; rfl)
        refine ⟨1, _, ?_, .num r⟩
        simp only [callDecl, hn, hP.prim, hp]
        rw [if_pos hl, hg]; rfl
      · cases h
    · cases h
  | some d =>
    obtain ⟨L, m, d', hd', hk, rfl, -⟩ := hr.decl hP hd
    have hsz := chkDecl_params hk
    rw [hd] at h
    simp only at h
    unfold chkDecl at hk
    split at hk
    · rename_i b b' hb hb'
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at hk
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
      rw [hb] at h
      simp only at h
      split at h
      · rename_i hl
        have hl : d.params.size = vs.length := by simpa using hl
        have hl' : (declParams d).length = vs.length := by simpa [declParams] using hl
        obtain ⟨j, w', e, hw⟩ := hc L _ _ _ _ _ (zip_keep (D := inL L) hvs hl' h3 _ _ (EnvW.nil [])) h4 h
        refine ⟨j + 1, w', ?_, hw⟩
        have h5 := keepL_length (m := m) (l := vs) (by omega)
        have h6 := hvs.length
        simp only [callDecl, hd', hb', h1]
        rw [if_pos (by simp; omega)]
        exact e
      · cases h
    · rename_i hb _
      rw [hb] at h; cases h
    · cases hk

theorem apply_succ (hP : ProgOK T P P') {n : Nat} (hc : CallSim T P P' n) (ha : ApplySim T P P' n) : ApplySim T P P' (n + 1) := by
  intro v v' vs vs' w hv hvs h
  cases hvs with
  | nil =>
    simp only [applyVal] at h
    cases h
    exact ⟨1, v', applyVal_nil _ _ _, hv⟩
  | @cons a a' as as' h1 has =>
    have hvs : VL T (a :: as) (a' :: as') := .cons h1 has
    cases hv with
    | @pap _ g ws us' hus hA =>
      obtain ⟨f, us, rfl, hr⟩ := hA
      simp only [applyVal] at h
      cases har : P.arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        simp only at h
        obtain ⟨m, har', hma, hmu, hws, hrep⟩ := hr.arity hP har
        obtain ⟨r1, r2⟩ := hrep (a :: as)
        have hall := hus.append hvs
        have hl : (us' ++ a' :: as').length + gone m = (us ++ a :: as).length := by
          have h2 := keepL_length (m := m) (l := us) hmu
          have h3 := hall.length
          subst hws
          simp only [List.length_append] at h3 ⊢; omega
        have hg := gone_le m
        split at h
        · rename_i hlt
          cases h
          refine ⟨1, _, ?_, .pap hall ⟨f, _, rfl, r1⟩⟩
          simp only [applyVal, har']
          rw [if_pos (by omega)]
        · rename_i hlt
          obtain ⟨r, h2, h3⟩ := bind_eq_ok.mp h
          obtain ⟨r3, r4⟩ := r2 (by omega)
          obtain ⟨m1, r', e1, hr'⟩ := hc _ _ _ _ _ _ r3 (hall.take _) h2
          have hdrop := hall.drop (a0 - gone m)
          rw [r4] at hdrop
          obtain ⟨m2, w', e2, hw⟩ := ha _ _ _ _ _ hr' hdrop h3
          refine ⟨max m1 m2 + 1, w', ?_, hw⟩
          simp only [applyVal, har']
          rw [if_neg (by omega)]
          exact bind_eq_ok.mpr ⟨r', callDecl_mono e1 (Nat.le_max_left _ _), applyVal_mono e2 (Nat.le_max_right _ _)⟩
    | _ => simp [applyVal] at h

theorem let_succ (hP : ProgOK T P P') {n : Nat} (hc : CallSim T P P' n) (ha : ApplySim T P P' n) : LetSim T P P' (n + 1) := by
  intro L ρ ρ' v v' w hρ hk h
  unfold chkV at hk
  split at hk
  · -- lit
    rename_i l l'
    simp only [evalLet] at h; cases h
    exact ⟨1, litVal l', by simp only [evalLet], by rw [← ivEq_ok hk]; exact .lit _⟩
  · -- erased
    simp only [evalLet] at h; cases h
    exact ⟨1, _, by simp only [evalLet], .erased⟩
  · -- ctor
    simp only [Bool.and_eq_true] at hk
    obtain rfl := ciEq_ok hk.1
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := chkAs_ok hρ hk.2 h1
    split at h2
    · rename_i hl
      cases h2
      exact ⟨1, _, evalLet_ctor_ok e1 (by rw [← hvs.length]; simpa using hl) 0, .ctor hvs⟩
    · cases h2
  · -- oproj
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨rfl, rfl⟩, hx⟩ := hk
    simp only [evalLet] at h
    split at h
    · rename_i ex
      obtain ⟨v', ex', hv⟩ := hρ.find (live_iff hx) ex
      obtain ⟨os', rfl, hos⟩ := hv.ctor_inv dr_onlyPap
      obtain ⟨u', eg, hu⟩ := hos.get (ofOption_eq_ok h)
      exact ⟨1, u', by simp only [evalLet, ex', eg]; rfl, hu⟩
    · cases h
  · -- uproj
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨rfl, rfl⟩, hx⟩ := hk
    simp only [evalLet] at h
    obtain ⟨e, hw⟩ := scalarAt_rel dr_onlyPap hρ (live_iff hx) h
    exact ⟨1, w, by simp only [evalLet]; exact e, hw⟩
  · -- sproj
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hx⟩ := hk
    simp only [evalLet] at h
    obtain ⟨e, hw⟩ := scalarAt_rel dr_onlyPap hρ (live_iff hx) h
    exact ⟨1, w, by simp only [evalLet]; exact e, hw⟩
  · -- fap
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, vs', hr, e1, hvs⟩ := chkFn_ok hρ hk h1
    obtain ⟨m, w', e2, hw⟩ := hc _ _ _ _ _ _ hr hvs h2
    exact ⟨m + 1, w', by simp only [evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  · -- pap
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, vs', hr, e1, hvs⟩ := chkFn_ok hρ hk h1
    split at h2
    · rename_i a har
      split at h2
      · rename_i hlt
        cases h2
        obtain ⟨m, har', hma, hmu, rfl, -⟩ := hr.arity hP har
        have h3 := keepL_length (m := m) (l := vs) hmu
        have h4 := hvs.length
        exact ⟨1, _, evalLet_pap_ok e1 har' (by omega) 0, .pap hvs ⟨_, _, rfl, hr⟩⟩
      · cases h2
    · cases h2
  · -- application
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨rfl, hx⟩, has⟩ := hk
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := chkAs_ok hρ has h1
    split at h2
    · rename_i v0 ey
      obtain ⟨v0', ey', hv0⟩ := hρ.find (live_iff hx) ey
      obtain ⟨m, w', e2, hw⟩ := ha _ _ _ _ _ hv0 hvs h2
      exact ⟨m + 1, w', by simp only [evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩, hw⟩
    · cases h2
  · cases hk

theorem code_succ {n : Nat} (hc : CodeSim T P P' n) (hl : LetSim T P P' n) : CodeSim T P P' (n + 1) := by
  intro L ρ ρ' c c' w hρ hk h
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    unfold chk at hk
    split at hk
    · rename_i hx
      exact hc L _ _ _ _ _ (consDead hρ (by simpa [inL] using hx) a) hk h2
    · split at hk
      · rename_i d' k' _
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨⟨hx, hv⟩, hk⟩ := hk
        obtain ⟨m1, a', e1, ha⟩ := hl L _ _ _ _ _ hρ hv h1
        obtain ⟨m2, w', e2, hw⟩ := hc L _ _ _ _ _ (hρ.cons ha) hk h2
        refine ⟨max m1 m2 + 1, w', ?_, hw⟩
        simp only [evalCode, ← hx]
        exact bind_eq_ok.mpr ⟨a', Middle.M4.Glob.evalLet_mono e1 (Nat.le_max_left _ _), evalCode_mono e2 (Nat.le_max_right _ _)⟩
      · cases hk
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    unfold chk at hk
    split at hk
    · rename_i j' _ ps' _ v' k'
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
      obtain ⟨⟨⟨⟨⟨rfl, hj⟩, hps⟩, hlive⟩, hv⟩, hk⟩ := hk
      simp only [evalCode] at h
      have hj : V T (.jp ρ (pIds ps) v) (.jp ρ' (pIds ps') v') := by
        rw [← hps]; exact .jp hρ ⟨L, rfl, fun p hp => live_iff (hlive p hp), hv⟩
      obtain ⟨m, w', e, hw⟩ := hc L _ _ _ _ _ (hρ.cons hj) hk h
      exact ⟨m + 1, w', by simp only [evalCode]; exact e, hw⟩
    · cases hk
  | jmp j as =>
    unfold chk at hk
    split at hk
    · simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨⟨rfl, hj⟩, has⟩ := hk
      simp only [evalCode] at h
      obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
      obtain ⟨vs', e1, hvs⟩ := chkAs_ok hρ has h1
      split at h2
      · rename_i env ps body ej
        obtain ⟨v0', ej', hv0⟩ := hρ.find (live_iff hj) ej
        obtain ⟨D, env', b', rfl, hE, L', rfl, -, hb⟩ := hv0.jp_inv dr_onlyPap
        split at h2
        · rename_i hlen
          obtain ⟨m, w', e2, hw⟩ := hc L' _ _ _ _ _ (zip_rev hvs (by simpa using hlen) _ _ hE) hb h2
          refine ⟨m + 1, w', ?_, hw⟩
          simp only [evalCode]
          refine bind_eq_ok.mpr ⟨vs', e1, ?_⟩
          simp only [ej']
          rw [if_pos (by rw [← hvs.length]; exact hlen)]
          exact e2
        · cases h2
      · cases h2
    · cases hk
  | cases cs =>
    obtain ⟨tn, rt, x, ⟨l⟩⟩ := cs
    unfold chk at hk
    split at hk
    · rename_i tn' rt' x' alts'
      obtain ⟨l'⟩ := alts'
      simp only [Bool.and_eq_true, beq_iff_eq, chkArr] at hk
      obtain ⟨⟨rfl, hx⟩, hal⟩ := hk
      rw [evalCode_cases] at h
      cases ex : ρ.find? x with
      | none => rw [ex] at h; cases h
      | some u =>
        obtain ⟨u', ex', hu⟩ := hρ.find (live_iff hx) ex
        rw [ex] at h
        split at h
        · rename_i t ht
          split at h
          · rename_i c hcode
            obtain ⟨c', hcode', hch⟩ := altForTag_chk hal hcode
            obtain ⟨m, w', e, hw⟩ := hc L _ _ _ _ _ hρ hch h
            refine ⟨m + 1, w', ?_, hw⟩
            have ht' : (some u').bind tagOf = some t := by rw [← ht]; exact hu.tag dr_onlyPap
            rw [evalCode_cases, ex', ht']
            simp only
            rw [hcode']
            exact e
          · cases h
        · cases h
    · cases hk
  | «return» x =>
    unfold chk at hk
    split at hk
    · simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨rfl, hx⟩ := hk
      simp only [evalCode] at h
      obtain ⟨v', ex', hv⟩ := hρ.find (live_iff hx) (ofOption_eq_ok h)
      exact ⟨1, v', by simp only [evalCode, ex']; rfl, hv⟩
    · cases hk
  | uset x i y k hp =>
    unfold chk at hk
    split at hk
    · simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hx⟩, hy⟩, hk⟩ := hk
      simp only [evalCode] at h
      obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
      obtain ⟨ρ₁', e1, hρ₁⟩ := setScalar_rel dr_onlyPap hρ (live_iff hx) (live_iff hy) h1
      obtain ⟨m, w', e2, hw⟩ := hc L _ _ _ _ _ hρ₁ hk h2
      exact ⟨m + 1, w', by simp only [evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
    · cases hk
  | sset x i off y ty k hp =>
    unfold chk at hk
    split at hk
    · simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hx⟩, hy⟩, hk⟩ := hk
      simp only [evalCode] at h
      obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
      obtain ⟨ρ₁', e1, hρ₁⟩ := setScalar_rel dr_onlyPap hρ (live_iff hx) (live_iff hy) h1
      obtain ⟨m, w', e2, hw⟩ := hc L _ _ _ _ _ hρ₁ hk h2
      exact ⟨m + 1, w', by simp only [evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
    · cases hk
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

theorem sim (hP : ProgOK T P P') (hpr : NumPrims P.prim?) : ∀ n : Nat, CodeSim T P P' n ∧ LetSim T P P' n ∧ CallSim T P P' n ∧ ApplySim T P P' n
  | 0 => ⟨fun _ _ _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ _ _ _ h => by simp [evalLet] at h,
      fun _ _ _ _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := sim hP hpr n
    exact ⟨code_succ h1 h2, let_succ hP h3 h4, call_succ hP hpr h1, apply_succ hP h3 h4⟩

end Sim

/-! ## The program -/

theorem okProg_ok {T : Table} {pr : Prims} {ds ds' : Array (Decl .impure)}
    (h : okProg T (fun f => (pr f).isSome) (lookIn ds) (lookIn ds') ds ds' = true) : ProgOK T (progP pr ds) (progP pr ds') := by
  simp only [okProg, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨rfl, fun f a hf ha => ?_, fun f d hf => ?_, fun e he => ?_⟩
  · -- a builtin
    cases hf' : (progP pr ds').decl? f with
    | none => rfl
    | some d' =>
      have hm : d' ∈ ds' := Array.mem_of_find?_eq_some hf'
      have hn : d'.name = f := by simpa using Array.find?_some hf'
      have h4 := h3 d' hm
      have h5 : (lookIn ds f) = none := hf
      have h6 : (pr f).isSome = true := by
        unfold IProg.arity? at ha
        rw [hf] at ha
        cases hp : pr f with
        | none => simp [progP, hp] at ha
        | some _ => rfl
      rw [hn, h5, h6] at h4
      cases h4
  · have hm : d ∈ ds := Array.mem_of_find?_eq_some hf
    have hn : d.name = f := by simpa using Array.find?_some hf
    have h4 := h2 d hm
    unfold okOld at h4
    rw [hn] at h4
    split at h4
    · rename_i d' hd'; exact ⟨d', hd', h4⟩
    · cases h4
  · have h4 := h1 e he
    unfold okEntry at h4
    split at h4
    · rename_i d d' hd hd'; exact ⟨d, d', hd, hd', h4⟩
    · cases h4

/-- **The main theorem: the target has the same value**, for every table `T`, every target `ds'`, every program and every declaration `f` of it. The premise on the builtins
(they read and return numbers) holds for those of the release, `natPrimsB_num`. -/
theorem dpeWith_num {pr : Prims} (hpr : NumPrims pr) (T : Table) (ds ds' : Array (Decl .impure)) {f : Name} {n : Nat}
    (h : ∃ k, evalDecl (progP pr ds) k f = .ok (.num n)) : ∃ k, evalDecl (progP pr (dpeWith T pr ds ds')) k f = .ok (.num n) := by
  unfold dpeWith
  split
  · rename_i hok
    have hP := okProg_ok hok
    obtain ⟨k, h⟩ := h
    unfold evalDecl at h
    split at h
    · rename_i d hd
      split at h
      · rename_i b hb
        split at h
        · rename_i he
          obtain ⟨d', hd', hk⟩ := hP.old f d hd
          have hsz := (chkDecl_params hk).2
          unfold chkDecl at hk
          split at hk
          · rename_i b₁ b' hb₁ hb'
            rw [hb] at hb₁; cases hb₁
            simp only [Bool.and_eq_true] at hk
            obtain ⟨m, w', e, hw⟩ := (sim hP hpr k).1 _ [] [] _ _ _ (EnvW.nil _) hk.2 h
            obtain rfl := hw.num_inv dr_onlyPap
            refine ⟨m, ?_⟩
            have he' : d'.params.isEmpty = true := by
              simp only [Array.isEmpty_iff_size_eq_zero, decide_eq_true_eq, gone] at he hsz ⊢; simp at hsz; omega
            simp only [evalDecl, hd', hb']
            rw [if_pos he']
            exact e
          · rename_i hb₁ _; rw [hb] at hb₁; cases hb₁
          · cases hk
        · cases h
      · cases h
    · cases h
  · exact h

end Middle.Inline.Dpe
