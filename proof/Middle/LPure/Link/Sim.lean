import E2E.NatWrapSim
import Middle.LPure.Link.Chain
import Middle.LPure.Rel
import Middle.M4.KnownSim

/-!
# The boxes and the removal of declarations keep the value

`Kept ds ds' S`: the program `ds'` has the declarations of `ds` with a name in `S`, translated by `boxDecl`, and `S` is closed.
Then a run of `ds` from a name of `S` is simulated by a run of `ds'` with some fuel (`stmt_all`). No multiple of the source's fuel is
enough: an application to `m` arguments is one step in the source and `m` steps in the target. The values are related by `VS S`, which is equality except in the code of join points, and
which says that each partial application is one of a name in `S`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.LPure.Link

open LcnfProof.Impure
open LcnfProof.PassB.N (natPrimsB)
open Middle.Known (argsMention argVals_cons_ne find?_cons_eq find?_cons_ne)
open Middle.M4 (progP natPrimsB_num ofOption_eq_ok)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

/-- A partial application of a name in `S`, with the same arguments. -/
def ppS (S : List Name) : PapR := fun f a b => f ∈ S ∧ b = a

/-- The body of a join point is translated by `boxC`, and refers to names in `S`. -/
def JB (S : List Name) : JInv := fun G _ _ _ body body' =>
  G = noG ∧ (∃ U, body' = boxC U body) ∧ ∀ g ∈ refsC body, g ∈ S

/-- The relation of the values. -/
abbrev VS (S : List Name) : IVal → IVal → Prop := V (ppS S) (JB S)
abbrev VSL (S : List Name) : List IVal → List IVal → Prop := VL (ppS S) (JB S)
abbrev EnvS (S : List Name) : IEnv → IEnv → Prop := EnvV (ppS S) (JB S) noG

/-- The programs that `stmt_all` relates. -/
structure Kept (ds ds' : Array (Decl .impure)) (S : List Name) : Prop where
  decl : ∀ f ∈ S, ∀ d, ds.find? (·.name == f) = some d → ds'.find? (·.name == f) = some (boxDecl d)
  prim : ∀ f, (natPrimsB f).isSome = true → ds.find? (·.name == f) = none ∧ ds'.find? (·.name == f) = none
  closed : ∀ f ∈ S, ∀ d, ds.find? (·.name == f) = some d → ∀ g ∈ refsD d, g ∈ S

variable {ds ds' : Array (Decl .impure)} {S : List Name}

theorem evalLet_mono {P : IProg} {n m : Nat} {ρ : IEnv} {e : LetValue .impure} {r : IVal}
    (h : evalLet P n ρ e = .ok r) (hnm : n ≤ m) : evalLet P m ρ e = .ok r := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (fuel_step P _).2.1 _ _ _ ih

theorem not_noG (x : FVarId) : ¬ noG x := id

/-! ## Lookups of declarations -/

theorem Kept.arity (hK : Kept ds ds' S) {f : Name} (hf : f ∈ S) {a : Nat}
    (h : (progP natPrimsB ds).arity? f = some a) : (progP natPrimsB ds').arity? f = some a := by
  unfold IProg.arity? at h ⊢
  simp only [progP] at h ⊢
  cases hd : ds.find? (·.name == f) with
  | some d =>
    rw [hd] at h
    rw [hK.decl f hf d hd]
    simpa [boxDecl] using h
  | none =>
    rw [hd] at h
    have hp : (natPrimsB f).isSome = true := by
      cases hp : natPrimsB f with
      | none => simp [hp] at h
      | some _ => rfl
    rw [(hK.prim f hp).2]
    exact h

/-! ## Alternatives -/

theorem findSome?_ctorSel_box (U : List FVarId) (t : Nat) : ∀ l : List (Alt .impure),
    (boxAl U l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (boxC U)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [boxAl, boxA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact findSome?_ctorSel_box U t l
    | default c =>
      simp only [boxAl, boxA, List.findSome?_cons, ctorSel]
      exact findSome?_ctorSel_box U t l

theorem findSome?_defSel_box (U : List FVarId) : ∀ l : List (Alt .impure),
    (boxAl U l).findSome? defSel = (l.findSome? defSel).map (boxC U)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [boxAl, boxA, List.findSome?_cons, defSel]
      exact findSome?_defSel_box U l
    | default c => simp only [boxAl, boxA, List.findSome?_cons, defSel, Option.map_some]

theorem altForTag_box (U : List FVarId) (l : List (Alt .impure)) (t : Nat) :
    altForTag (boxAl U l) t = (altForTag l t).map (boxC U) := by
  rw [altForTag_eq, altForTag_eq, findSome?_ctorSel_box, findSome?_defSel_box]
  cases l.findSome? (ctorSel t) <;> rfl

theorem refs_ctorSel {t : Nat} : ∀ {l : List (Alt .impure)} {code : Code .impure},
    l.findSome? (ctorSel t) = some code → ∀ g ∈ refsC code, g ∈ refsAl l
  | [], _, h => by simp at h
  | a :: l, code, h => by
    intro g hg
    simp only [List.findSome?_cons] at h
    simp only [refsAl, List.mem_append]
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c hp =>
      simp only [ctorSel] at h
      by_cases e : (i.cidx == t) = true
      · simp only [e, if_true] at h; cases h; exact .inl hg
      · simp only [e] at h; exact .inr (refs_ctorSel h g hg)
    | default c => simp only [ctorSel] at h; exact .inr (refs_ctorSel h g hg)

theorem refs_defSel : ∀ {l : List (Alt .impure)} {code : Code .impure},
    l.findSome? defSel = some code → ∀ g ∈ refsC code, g ∈ refsAl l
  | [], _, h => by simp at h
  | a :: l, code, h => by
    intro g hg
    simp only [List.findSome?_cons] at h
    simp only [refsAl, List.mem_append]
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c hp => simp only [defSel] at h; exact .inr (refs_defSel h g hg)
    | default c => simp only [defSel] at h; cases h; exact .inl hg

theorem refs_alt {l : List (Alt .impure)} {t : Nat} {code : Code .impure} (h : altForTag l t = some code) :
    ∀ g ∈ refsC code, g ∈ refsAl l := by
  rw [altForTag_eq] at h
  cases e : l.findSome? (ctorSel t) with
  | some c => rw [e] at h; cases h; exact refs_ctorSel e
  | none => rw [e] at h; exact refs_defSel h

/-! ## The run of a box -/

theorem sub_ne {x : FVarId} {s t : String} (h : s ≠ t) : sub x s ≠ sub x t := by
  intro e
  simp only [sub, FVarId.mk.injEq, Name.str.injEq, true_and] at e
  exact h e

/-- The scalar of a Boolean. -/
def bn (b : Bool) : Nat := if b then 1 else 0

/-- A `let` value depends only on the variables that it mentions. -/
theorem evalLet_fap_cons {P : IProg} {n : Nat} {x : FVarId} {w : IVal} {ρ : IEnv} {f : Name}
    {as : Array (Arg .impure)} (h : argsMention x as = false) :
    evalLet P n ((x, w) :: ρ) (.fap f as) = evalLet P n ρ (.fap f as) := by
  cases n with
  | zero => simp [evalLet]
  | succ n => simp only [evalLet, argVals_cons_ne h]

/-- **A boxed comparison**: the code after it runs with the number `0`/`1` at its variable. -/
theorem evalCode_boxLet {P : IProg} {n : Nat} {ρ : IEnv} {x : FVarId} {f : Name} {as : Array (Arg .impure)}
    {k : Code .impure} {b : Bool} {r : IVal} (hj : argsMention (sub x "j") as = false)
    (hc : evalLet P (n + 4) ρ (.fap f as) = .ok (.num (bn b)))
    (hk : evalCode P (n + 1) ((x, .num (bn b)) :: ρ) k = .ok r) :
    evalCode P (n + 6) ρ (boxLet x f as k) = .ok r := by
  have h1 : sub x "s" ≠ sub x "j" := sub_ne (by decide)
  have h2 : sub x "f" ≠ sub x "j" := sub_ne (by decide)
  have h3 : sub x "t" ≠ sub x "j" := sub_ne (by decide)
  rw [← evalLet_fap_cons (w := .jp ρ [x] k) hj] at hc
  unfold boxLet
  simp only [evalCode, jpParams, FunDecl.params, FunDecl.value, FunDecl.fvarId, mkLet, mkParam, List.map_cons, List.map_nil]
  refine bind_eq_ok.mpr ⟨_, hc, ?_⟩
  cases b <;>
    simp [evalCode, evalLet, Cases.discr, Cases.alts, find?_cons_eq, find?_cons_ne, h1, h2, h3, tagOf, altForTag, boxAlt, mkLet, E2E.NatW.boolAltInfo, bn,
      litVal, argVals, argVal, bindParams, LcnfProof.Res.ofOption, bind, LcnfProof.Res.bind, pure] at hk ⊢ <;> exact hk

/-! ## The simulation -/

/-- The simulation of the runs of the source with the fuel `n`. -/
def Stmt (ds ds' : Array (Decl .impure)) (S : List Name) (n : Nat) : Prop :=
  (∀ U ρ ρ' c w, EnvS S ρ ρ' → (∀ g ∈ refsC c, g ∈ S) → evalCode (progP natPrimsB ds) n ρ c = .ok w →
      ∃ m w', evalCode (progP natPrimsB ds') m ρ' (boxC U c) = .ok w' ∧ VS S w w') ∧
  (∀ ρ ρ' e w, EnvS S ρ ρ' → (∀ g ∈ refV e, g ∈ S) → evalLet (progP natPrimsB ds) n ρ e = .ok w →
      ∃ m w', evalLet (progP natPrimsB ds') m ρ' (boxV e) = .ok w' ∧ VS S w w') ∧
  (∀ f vs vs' w, f ∈ S → VSL S vs vs' → callDecl (progP natPrimsB ds) n f vs = .ok w →
      ∃ m w', callDecl (progP natPrimsB ds') m f vs' = .ok w' ∧ VS S w w') ∧
  (∀ v v' vs vs' w, VS S v v' → VSL S vs vs' → applyVal (progP natPrimsB ds) n v vs = .ok w →
      ∃ m w', applyVal (progP natPrimsB ds') m v' vs' = .ok w' ∧ VS S w w')

theorem stmt_zero : Stmt ds ds' S 0 :=
  ⟨fun _ _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ _ h => by simp [evalLet] at h,
    fun _ _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩

/-- Numbers are related only to themselves. -/
theorem VSL.nums {ns : List Nat} : ∀ {vs' : List IVal}, VSL S (ns.map IVal.num) vs' → vs' = ns.map IVal.num := by
  induction ns with
  | nil => intro _ h; cases h; rfl
  | cons n ns ih =>
    intro _ h
    cases h with
    | cons h1 h2 => cases h1; rw [ih h2]; rfl

theorem call_succ (hK : Kept ds ds' S) {n : Nat} (ih : Stmt ds ds' S n) :
    ∀ f vs vs' w, f ∈ S → VSL S vs vs' → callDecl (progP natPrimsB ds) (n + 1) f vs = .ok w →
      ∃ m w', callDecl (progP natPrimsB ds') m f vs' = .ok w' ∧ VS S w w' := by
  intro f vs vs' w hf hvs h
  -- it is enough to give the fuel of the body
  suffices ∃ m w', callDecl (progP natPrimsB ds') (m + 1) f vs' = .ok w' ∧ VS S w w' by
    obtain ⟨m, w', h⟩ := this; exact ⟨m + 1, w', h⟩
  simp only [callDecl] at h ⊢
  cases hd : ds.find? (·.name == f) with
  | none =>
    simp only [progP, hd] at h ⊢
    cases hp : natPrimsB f with
    | none => rw [hp] at h; cases h
    | some ag =>
      obtain ⟨a, g⟩ := ag
      rw [(hK.prim f (by rw [hp]; rfl)).2]
      rw [hp] at h
      simp only at h ⊢
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := natPrimsB_num f a g hp _ _ hg
        obtain rfl := VSL.nums hvs
        rw [if_pos hl, hg]
        exact ⟨0, _, rfl, .num m⟩
      · cases h
  | some d =>
    have hd' := hK.decl f hf d hd
    have hc := hK.closed f hf d hd
    simp only [progP, hd, hd'] at h ⊢
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code b =>
      rw [hv] at h
      have e1 : (boxDecl d).value = .code (boxC [] b) := by simp [boxDecl, hv]
      have e2 : (boxDecl d).params.size = d.params.size := by simp [boxDecl]
      have e3 : declParams (boxDecl d) = declParams d := by
        simp [declParams, boxDecl, boxP, Function.comp_def]
      simp only [e1, e2, e3, ← VL.length hvs] at h ⊢
      split at h
      · rename_i hl
        simp only [hl, ite_true]
        exact ih.1 [] _ _ b w (EnvV.bindParams EnvV.nil hvs) (by simpa [refsD, hv] using hc) h
      · cases h

theorem apply_succ (hK : Kept ds ds' S) {n : Nat} (ih : Stmt ds ds' S n) :
    ∀ v v' vs vs' w, VS S v v' → VSL S vs vs' → applyVal (progP natPrimsB ds) (n + 1) v vs = .ok w →
      ∃ m w', applyVal (progP natPrimsB ds') m v' vs' = .ok w' ∧ VS S w w' := by
  intro v v' vs vs' w hv hvs h
  suffices ∃ m w', applyVal (progP natPrimsB ds') (m + 1) v' vs' = .ok w' ∧ VS S w w' by
    obtain ⟨m, w', h⟩ := this; exact ⟨m + 1, w', h⟩
  cases hvs with
  | nil =>
    simp only [applyVal] at h ⊢
    cases h
    exact ⟨0, v', rfl, hv⟩
  | @cons a a' as as' ha has =>
    cases hv with
    | @pap f us us' us'' hus e =>
      obtain ⟨hf, rfl⟩ := e
      simp only [applyVal] at h ⊢
      cases har : (progP natPrimsB ds).arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        rw [hK.arity hf har]
        simp only at h ⊢
        have hall := VL.append hus (.cons ha has)
        have hl := VL.length hall
        split at h
        · rename_i hlt
          cases h
          simp only [show (us'' ++ a' :: as').length < a0 from hl ▸ hlt, ite_true]
          exact ⟨0, _, rfl, .pap hall ⟨hf, rfl⟩⟩
        · rename_i hlt
          simp only [show ¬ (us'' ++ a' :: as').length < a0 from hl ▸ hlt, ite_false]
          obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
          obtain ⟨m1, r', e1, hr⟩ := ih.2.2.1 _ _ _ _ hf (hall.take a0) h1
          obtain ⟨m2, w', e2, hw⟩ := ih.2.2.2 _ _ _ _ _ hr (hall.drop a0) h2
          exact ⟨m1 + m2, w', bind_eq_ok.mpr ⟨r', callDecl_mono e1 (by omega), applyVal_mono e2 (by omega)⟩, hw⟩
    | _ => simp [applyVal] at h

theorem litVal_boxLit (l : LitValue) : litVal (boxLit l) = litVal l := by
  cases l <;> rfl

theorem let_succ (hK : Kept ds ds' S) {n : Nat} (ih : Stmt ds ds' S n) :
    ∀ ρ ρ' e w, EnvS S ρ ρ' → (∀ g ∈ refV e, g ∈ S) → evalLet (progP natPrimsB ds) (n + 1) ρ e = .ok w →
      ∃ m w', evalLet (progP natPrimsB ds') m ρ' (boxV e) = .ok w' ∧ VS S w w' := by
  intro ρ ρ' e w hρ hS h
  suffices ∃ m w', evalLet (progP natPrimsB ds') (m + 1) ρ' (boxV e) = .ok w' ∧ VS S w w' by
    obtain ⟨m, w', h⟩ := this; exact ⟨m + 1, w', h⟩
  cases e with
  | lit l =>
    simp only [evalLet] at h; cases h
    exact ⟨0, _, by simp only [boxV, evalLet, litVal_boxLit], V.litVal l⟩
  | erased =>
    simp only [evalLet] at h; cases h
    exact ⟨0, _, by simp only [boxV, evalLet], .erased⟩
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i args hp =>
    simp only [boxV, evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel₀ hρ h1
    split at h2
    · rename_i hl
      cases h2
      exact ⟨0, .ctor i vs' [], bind_eq_ok.mpr ⟨vs', e1, by rw [← VL.length hvs, if_pos hl]⟩, .ctor hvs⟩
    · cases h2
  | oproj i x hp =>
    simp only [boxV, evalLet] at h ⊢
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      obtain ⟨v', ex', hv⟩ := hρ.find_some (not_noG x) ex
      rw [ex']
      cases hv with
      | @ctor ci objs objs' sc hobjs =>
        simp only at h ⊢
        obtain ⟨u', eg', hu⟩ := hobjs.get (ofOption_eq_ok h)
        rw [eg']
        exact ⟨0, u', rfl, hu⟩
      | _ => cases h
  | uproj i x hp =>
    simp only [boxV, evalLet] at h ⊢
    exact ⟨0, scalarAt_rel hρ (not_noG x) h⟩
  | sproj m off x hp =>
    simp only [boxV, evalLet] at h ⊢
    exact ⟨0, scalarAt_rel hρ (not_noG x) h⟩
  | fap f args hp =>
    simp only [boxV, evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel₀ hρ h1
    obtain ⟨m, w', e2, hw⟩ := ih.2.2.1 _ _ _ _ (hS f (by simp [refV])) hvs h2
    exact ⟨m, w', bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  | pap f args hp =>
    simp only [boxV, evalLet] at h ⊢
    have hf : f ∈ S := hS f (by simp [refV])
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel₀ hρ h1
    cases har : (progP natPrimsB ds).arity? f with
    | none => rw [har] at h2; cases h2
    | some a0 =>
      rw [har] at h2
      rw [hK.arity hf har]
      simp only at h2
      split at h2
      · rename_i hlt
        cases h2
        exact ⟨0, .pap f vs', bind_eq_ok.mpr ⟨vs', e1, if_pos (VL.length hvs ▸ hlt)⟩, .pap hvs ⟨hf, rfl⟩⟩
      · cases h2
  | fvar y args =>
    simp only [boxV, evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel₀ hρ h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some (not_noG y) ey
      obtain ⟨m, w', e2, hw⟩ := ih.2.2.2 _ _ _ _ _ hv0 hvs h2
      exact ⟨m, w', bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩, hw⟩
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem cmpOf?_some {e : LetValue .impure} {f : Name} {as : Array (Arg .impure)} (h : cmpOf? e = some (f, as)) :
    ∃ hp, e = .fap f as hp ∧ f ∈ E2E.NatW.boolOps := by
  unfold cmpOf? at h
  split at h
  · split at h
    · rename_i hb
      cases h
      exact ⟨_, rfl, by simpa using hb⟩
    · cases h
  · cases h

/-- The value of a comparison is a scalar `0`/`1`. -/
theorem cmp_val (hK : Kept ds ds' S) {n : Nat} {ρ : IEnv} {f : Name} {as : Array (Arg .impure)} {w : IVal}
    (hf : f ∈ E2E.NatW.boolOps) (h : evalLet (progP natPrimsB ds) n ρ (.fap f as) = .ok w) : ∃ b, w = .num (bn b) := by
  cases n with
  | zero => simp [evalLet] at h
  | succ n =>
    simp only [evalLet] at h
    obtain ⟨vs, -, h2⟩ := bind_eq_ok.mp h
    cases n with
    | zero => simp [callDecl] at h2
    | succ n =>
      simp only [callDecl, progP] at h2
      cases hp : natPrimsB f with
      | none =>
        have : ∀ f ∈ E2E.NatW.boolOps, (natPrimsB f).isSome = true := by decide
        have := this f hf
        rw [hp] at this; cases this
      | some ag =>
        obtain ⟨a, g⟩ := ag
        rw [(hK.prim f (by rw [hp]; rfl)).1, hp] at h2
        simp only at h2
        split at h2
        · obtain ⟨-, b, -, -, -, hb, -⟩ := E2E.NatW.prim3B' hf hp (ofOption_eq_ok h2)
          exact ⟨b, hb⟩
        · cases h2

theorem code_succ (hK : Kept ds ds' S) {n : Nat} (ih : Stmt ds ds' S n) :
    ∀ U ρ ρ' c w, EnvS S ρ ρ' → (∀ g ∈ refsC c, g ∈ S) → evalCode (progP natPrimsB ds) (n + 1) ρ c = .ok w →
      ∃ m w', evalCode (progP natPrimsB ds') m ρ' (boxC U c) = .ok w' ∧ VS S w w' := by
  intro U ρ ρ' c w hρ hS h
  have IC := ih.1
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    have hS1 : ∀ g ∈ refV d.value, g ∈ S := fun g hg => hS g (by simp [refsC, hg])
    have hS2 : ∀ g ∈ refsC k, g ∈ S := fun g hg => hS g (by simp [refsC, hg])
    obtain ⟨m1, a', e1, ha⟩ := ih.2.1 _ _ _ _ hρ hS1 h1
    have plain : ∀ (U' : List FVarId) (d' : LetDecl .impure), d'.fvarId = d.fvarId → d'.value = boxV d.value →
        ∃ m w', evalCode (progP natPrimsB ds') m ρ' (.let d' (boxC U' k)) = .ok w' ∧ VS S w w' := by
      intro U' d' hx hv
      obtain ⟨m2, w', e2, hw⟩ := IC U' _ _ _ _ (hρ.cons (x := d.fvarId) ha) hS2 h2
      refine ⟨m1 + m2 + 1, w', ?_, hw⟩
      simp only [evalCode, hx, hv]
      exact bind_eq_ok.mpr ⟨a', evalLet_mono e1 (by omega), evalCode_mono e2 (by omega)⟩
    simp only [boxC]
    split
    · rename_i f as hc
      obtain ⟨hp, he, hf⟩ := cmpOf?_some hc
      split
      · exact plain _ _ rfl (by rw [he]; rfl)
      · split
        · exact plain _ _ rfl (by rw [he]; rfl)
        · rename_i hj
          simp only [Bool.not_eq_true] at hj
          rw [he] at h1 e1
          obtain ⟨b, rfl⟩ := cmp_val hK hf h1
          cases ha
          obtain ⟨m2, w', e2, hw⟩ := IC (U.erase d.fvarId) _ _ _ _ (hρ.cons (x := d.fvarId) (.num (bn b))) hS2 h2
          exact ⟨m1 + m2 + 6, w', evalCode_boxLet hj (evalLet_mono e1 (by omega)) (evalCode_mono e2 (by omega)), hw⟩
    · split
      · rename_i y as hap
        split
        · rename_i hok
          have hv : boxV d.value = .fvar y as.toArray := by
            unfold apOf? at hap
            split at hap
            · rename_i he
              split at hap
              · cases hap; rw [he]; rfl
              · cases hap
            · cases hap
          rw [hv] at e1
          obtain ⟨m2, w', e2, hw⟩ := IC (U.erase d.fvarId) _ _ _ _ (hρ.cons (x := d.fvarId) ha) hS2 h2
          obtain ⟨m, e3⟩ := evalCode_apLet hok e1 e2
          exact ⟨m, w', e3, hw⟩
        · exact plain _ _ rfl rfl
      · exact plain _ _ rfl rfl
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    have hS1 : ∀ g ∈ refsC v, g ∈ S := fun g hg => hS g (by simp [refsC, hg])
    have hS2 : ∀ g ∈ refsC k, g ∈ S := fun g hg => hS g (by simp [refsC, hg])
    have hps : jpParams (.mk x nm (ps.map boxP) (objTy t) (boxC U v)) = jpParams (.mk x nm ps t v) := by
      simp [jpParams, FunDecl.params, boxP, Function.comp_def]
    obtain ⟨m, w', e, hw⟩ := IC U _ _ _ _ (hρ.cons (x := x) (V.jp (ps := jpParams (.mk x nm ps t v)) (G := noG)
      (fun y hy => hρ y hy) ⟨rfl, ⟨U, rfl⟩, hS1⟩)) hS2 h
    refine ⟨m + 1, w', ?_, hw⟩
    simp only [boxC, evalCode, hps]
    exact e
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel₀ hρ h1
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some (not_noG j) ej
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨rfl, ⟨U', rfl⟩, hb⟩ := hJ
        simp only at h2
        split at h2
        · rename_i hl
          obtain ⟨m, w', e2, hw⟩ := IC U' _ _ _ _ (EnvV.bindParams hE hvs) hb h2
          refine ⟨m + 1, w', ?_, hw⟩
          simp only [boxC, evalCode]
          refine bind_eq_ok.mpr ⟨vs', e1, ?_⟩
          simp only [ej']
          rw [if_pos (by rw [← VL.length hvs]; exact hl)]
          exact e2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, ⟨l⟩⟩ := cs
    simp only [evalCode] at h
    suffices ∃ m w', evalCode (progP natPrimsB ds') (m + 1) ρ' (boxC U (.cases ⟨tn, rt, dsc, ⟨l⟩⟩)) = .ok w' ∧ VS S w w' by
      obtain ⟨m, w', h⟩ := this; exact ⟨m + 1, w', h⟩
    simp only [boxC, boxAs, evalCode]
    have tg := find_bind_tagOf hρ (not_noG dsc)
    have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
    have d2 : (Cases.mk (if U.contains dsc then ``UInt8 else `passB) rt dsc
      ({ toList := boxAl U l } : Array _)).discr = dsc := rfl
    have a1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
    have a2 : (Cases.mk (if U.contains dsc then ``UInt8 else `passB) rt dsc
      ({ toList := boxAl U l } : Array _)).alts.toList = boxAl U l := rfl
    rw [d2, tg, a2]
    rw [d1, a1] at h
    cases ht : (ρ.find? dsc).bind tagOf with
    | none => rw [ht] at h; cases h
    | some t =>
      rw [ht] at h
      simp only [altForTag_box] at h ⊢
      cases hc : altForTag l t with
      | none => rw [hc] at h; cases h
      | some code =>
        rw [hc] at h
        exact IC U _ _ _ _ hρ (fun g hg => hS g (by simpa [refsC, refsAs] using refs_alt hc g hg)) h
  | «return» x =>
    simp only [evalCode] at h
    obtain ⟨v', ex', hv⟩ := hρ.find_some (not_noG x) (ofOption_eq_ok h)
    exact ⟨1, v', by simp only [boxC, evalCode, ex']; rfl, hv⟩
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, e1, hρ₁, -⟩ := setScalar_env hρ (not_noG x) (not_noG y) h1
    obtain ⟨m, w', e2, hw⟩ := IC U _ _ _ _ hρ₁ (fun g hg => hS g (by simpa [refsC] using hg)) h2
    exact ⟨m + 1, w', by simp only [boxC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, e1, hρ₁, -⟩ := setScalar_env hρ (not_noG x) (not_noG y) h1
    obtain ⟨m, w', e2, hw⟩ := IC U _ _ _ _ hρ₁ (fun g hg => hS g (by simpa [refsC] using hg)) h2
    exact ⟨m + 1, w', by simp only [boxC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

/-- **The simulation**, for every fuel. -/
theorem stmt_all (hK : Kept ds ds' S) : ∀ n, Stmt ds ds' S n
  | 0 => stmt_zero
  | n + 1 => by
    have ih := stmt_all hK n
    exact ⟨code_succ hK ih, let_succ hK ih, call_succ hK ih, apply_succ hK ih⟩

end Middle.LPure.Link
