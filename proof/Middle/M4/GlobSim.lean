import Middle.M4.GlobStatic
import Middle.M4.KnownSim

/-!
# Constants as shared values with builtins: simulation

The simulation of the pass `globDsP pr ds` for the programs `progP pr ds` with builtins `pr` that
read and return numbers (`NumPrims`). A builtin
call of the source is the same builtin call on the same numbers in the target, without leading
parameters (`extE_of_decl_none`). `globDs_evalDecl`: the entry of `progP pr ds` and the entry of
`progP pr (globDsP pr ds)` return related values (`GRel`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Glob

open Middle.Glob Middle.M4

open LcnfProof.Impure
open Middle.Known (find?_cons_eq find?_cons_ne find?_append_notin argVals_append argVals_length)
open Middle.M4.Known (ctorSel defSel altForTag_eq)
open Middle.Uncurry (find?_append)

variable {pr : Prims} {ds : Array (Decl .impure)}

/-- The values of the constants. -/
abbrev GV (pr : Prims) (ds : Array (Decl .impure)) : Name → IVal := gval (PS pr ds)

theorem evalLet_mono {P : IProg} {n m : Nat} {ρ : IEnv} {e : LetValue .impure} {r : IVal}
    (h : evalLet P n ρ e = .ok r) (hnm : n ≤ m) : evalLet P m ρ e = .ok r := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (fuel_step P _).2.1 _ _ _ ih

/-! ## Alternatives -/

theorem findSome?_ctorSel_g (K E : List Name) (t : Nat) :
    ∀ l : List (Alt .impure),
      (gAl K E l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (gC K E)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [gAl, gA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact findSome?_ctorSel_g K E t l
    | default c =>
      simp only [gAl, gA, List.findSome?_cons, ctorSel]
      exact findSome?_ctorSel_g K E t l

theorem findSome?_defSel_g (K E : List Name) :
    ∀ l : List (Alt .impure), (gAl K E l).findSome? defSel = (l.findSome? defSel).map (gC K E)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [gAl, gA, List.findSome?_cons, defSel]
      exact findSome?_defSel_g K E l
    | default c => simp only [gAl, gA, List.findSome?_cons, defSel, Option.map_some]

theorem altForTag_g (K E : List Name) (l : List (Alt .impure)) (t : Nat) :
    altForTag (gAl K E l) t = (altForTag l t).map (gC K E) := by
  rw [altForTag_eq, altForTag_eq, findSome?_ctorSel_g, findSome?_defSel_g]
  cases l.findSome? (ctorSel t) <;> rfl

theorem bOK_ctorSel (t : Nat) : ∀ (l : List (Alt .impure)), bOKAl l = true →
    ∀ {code : Code .impure}, l.findSome? (ctorSel t) = some code → bOKC code = true
  | [], _, _, h => by simp at h
  | a :: l, hl, code, h => by
    simp only [bOKAl, Bool.and_eq_true] at hl
    cases a with
    | alt n ps c hh => cases hh
    | ctorAlt i c hh =>
      simp only [List.findSome?_cons, ctorSel] at h
      by_cases e : (i.cidx == t) = true
      · simp only [e, if_true] at h
        cases h
        simpa [bOKA] using hl.1
      · simp only [e] at h; exact bOK_ctorSel t l hl.2 h
    | default c =>
      simp only [List.findSome?_cons, ctorSel] at h
      exact bOK_ctorSel t l hl.2 h

theorem bOK_defSel : ∀ (l : List (Alt .impure)), bOKAl l = true →
    ∀ {code : Code .impure}, l.findSome? defSel = some code → bOKC code = true
  | [], _, _, h => by simp at h
  | a :: l, hl, code, h => by
    simp only [bOKAl, Bool.and_eq_true] at hl
    cases a with
    | alt n ps c hh => cases hh
    | ctorAlt i c hh =>
      simp only [List.findSome?_cons, defSel] at h
      exact bOK_defSel l hl.2 h
    | default c =>
      simp only [List.findSome?_cons, defSel, Option.some.injEq] at h
      cases h
      simpa [bOKA] using hl.1

theorem bOK_altForTag {l : List (Alt .impure)} (hl : bOKAl l = true) {t : Nat}
    {code : Code .impure} (h : altForTag l t = some code) : bOKC code = true := by
  rw [altForTag_eq] at h
  cases e : l.findSome? (ctorSel t) with
  | some c => rw [e] at h; cases h; exact bOK_ctorSel t l hl e
  | none => rw [e] at h; exact bOK_defSel l hl h

/-! ## Environments -/

variable {K E : List Name} {gv : Name → IVal}

theorem EnvR.appendG {ρ ρ' Γ : IEnv} (h : EnvR K E gv ρ ρ') (hΓ : ∀ q ∈ Γ, isG q.1 = true) :
    EnvR K E gv ρ (Γ ++ ρ') := by
  refine ⟨fun x hx => ?_, h.2⟩
  rw [find?_append_notin (fun q hq e => by have := hΓ q hq; rw [e, hx] at this; cases this)]
  exact h.1 x hx

theorem GEnv.appendLeft {Γ : IEnv} (h : GEnv K gv Γ) (ρ : IEnv) : GEnv K gv (Γ ++ ρ) := by
  intro c hc
  rw [find?_append, h c hc]
  rfl

theorem gEnv_keys (K : List Name) (gv : Name → IVal) :
    ∀ q ∈ ((K.map gOf).zip (K.map gv)).reverse, isG q.1 = true := by
  intro q hq
  have h1 := (List.of_mem_zip (List.mem_reverse.mp hq)).1
  obtain ⟨c, -, e⟩ := List.mem_map.mp h1
  rw [← e]; exact isG_gOf c

theorem bindParams_append (ρ : IEnv) {A B : List FVarId} {X Y : List IVal}
    (h : A.length = X.length) :
    LcnfProof.Impure.bindParams ρ (A ++ B) (X ++ Y) =
      LcnfProof.Impure.bindParams (LcnfProof.Impure.bindParams ρ A X) B Y := by
  unfold LcnfProof.Impure.bindParams
  rw [List.zip_append h, List.reverse_append, List.append_assoc]

theorem nG_of_find {ρ ρ' : IEnv} (hρ : EnvR K E gv ρ ρ') {x : FVarId} {v : IVal}
    (e : ρ.find? x = some v) : ¬ gG x := fun hx => by rw [hρ.2 x hx] at e; cases e

theorem setScalar_rel {ρ ρ' : IEnv} (hρ : EnvR K E gv ρ ρ') {x y : FVarId} {key : Nat}
    {ρ₁ : IEnv} (h : setScalar ρ x y key = .ok ρ₁) :
    ∃ w w', setScalar ρ' x y key = .ok ((x, w') :: ρ') ∧ ρ₁ = (x, w) :: ρ ∧ R K E gv w w' := by
  have hxy : (∃ v, ρ.find? x = some v) ∧ ∃ v, ρ.find? y = some v := by
    unfold setScalar at h
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some vx =>
      cases ey : ρ.find? y with
      | none => rw [ex, ey] at h; cases vx <;> cases h
      | some vy => exact ⟨⟨vx, rfl⟩, ⟨vy, rfl⟩⟩
  obtain ⟨⟨_, ex⟩, ⟨_, ey⟩⟩ := hxy
  obtain ⟨ρ₁', w, w', e, hw, rfl, rfl⟩ :=
    LPure.setScalar_rel hρ.toV (nG_of_find hρ ex) (nG_of_find hρ ey) h
  exact ⟨w, w', e, rfl, hw⟩

theorem scalarAt_rel {ρ ρ' : IEnv} (hρ : EnvR K E gv ρ ρ') {x : FVarId}
    {key : Nat} {w : IVal} (h : scalarAt (ρ.find? x) key = .ok w) :
    ∃ w', scalarAt (ρ'.find? x) key = .ok w' ∧ R K E gv w w' := by
  cases e : ρ.find? x with
  | none => rw [e] at h; cases h
  | some v => exact LPure.scalarAt_rel hρ.toV (nG_of_find hρ e) h

theorem find_bind_tagOf {ρ ρ' : IEnv} (hρ : EnvR K E gv ρ ρ') (x : FVarId) {t : Nat}
    (h : (ρ.find? x).bind tagOf = some t) : (ρ'.find? x).bind tagOf = some t := by
  cases e : ρ.find? x with
  | none => rw [e] at h; cases h
  | some v => rw [LPure.find_bind_tagOf hρ.toV (nG_of_find hρ e)]; exact h

/-! ## The bodies of the program -/

theorem okB_decl (hok : okB ds = true) {f : Name} {d : Decl .impure}
    (hd : (PS pr ds).decl? f = some d) : bOKD d = true := by
  unfold okB at hok
  exact Array.all_eq_true_iff_forall_mem.mp hok d (decl?_mem hd)

theorem bOKD_params {d : Decl .impure} (h : bOKD d = true) : ∀ p ∈ declParams d, isG p = false := by
  unfold bOKD at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact h.1 q hq

theorem bOKD_body {d : Decl .impure} (h : bOKD d = true) {b : Code .impure}
    (hb : d.value = .code b) : bOKC b = true := by
  unfold bOKD at h
  rw [hb] at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- The entry's prelude evaluates the constants of `L` in order. -/
theorem init_eval {L : List Name} (hL : ∀ c ∈ L, c ∈ kOfP pr ds) : ∀ (ρ : IEnv) (code : Code .impure)
    (w : IVal) (m0 : Nat),
    evalCode (PT pr ds) m0 (((L.map gOf).zip (L.map (GV pr ds))).reverse ++ ρ) code = .ok w →
    ∃ m, evalCode (PT pr ds) m ρ (initCode L code) = .ok w := by
  induction L with
  | nil => intro ρ code w m0 h; exact ⟨m0, h⟩
  | cons c L ih =>
    intro ρ code w m0 h
    have hc : c ∈ kOfP pr ds := hL c List.mem_cons_self
    have e : (((c :: L).map gOf).zip ((c :: L).map (GV pr ds))).reverse ++ ρ =
        ((L.map gOf).zip (L.map (GV pr ds))).reverse ++ ((gOf c, GV pr ds c) :: ρ) := by
      simp [List.zip_cons_cons, List.reverse_cons, List.append_assoc]
    rw [e] at h
    obtain ⟨m1, h1⟩ := ih (fun c' hc' => hL c' (List.mem_cons_of_mem _ hc')) _ code w m0 h
    have hlet : evalLet (PT pr ds) (initFuel + 1) ρ (.fap c #[]) = .ok (GV pr ds c) := by
      simp only [evalLet]
      exact bind_eq_ok.mpr ⟨[], rfl, gval_spec' hc⟩
    refine ⟨max m1 (initFuel + 1) + 1, ?_⟩
    simp only [initCode, LcnfProof.PassB.letV, evalCode]
    exact bind_eq_ok.mpr ⟨_, evalLet_mono hlet (Nat.le_max_right _ _),
      evalCode_mono h1 (Nat.le_max_left _ _)⟩

/-! ## The declarations without the leading parameters -/

theorem eOf_closed (ds : Array (Decl .impure)) : eClosed ds (kOfP pr ds) (eOfP pr ds) = true := by
  unfold eOfP
  dsimp only
  split
  · rename_i h; exact h
  · unfold eClosed
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro d hd
    have hm : (ds.toList.map (·.name)).contains d.name = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨d, Array.mem_toList_iff.mpr hd, rfl⟩)
    simp only [hm, Bool.or_true, Bool.true_or]

theorem uses_noE {f : Name} {d : Decl .impure} (hd : (PS pr ds).decl? f = some d)
    (hx : ext (kOfP pr ds) f = true) (hE : (eOfP pr ds).contains f = false) {b : Code .impure}
    (hb : d.value = .code b) : usesC (kOfP pr ds) (eOfP pr ds) b = false := by
  have h := Array.all_eq_true_iff_forall_mem.mp (eOf_closed (pr := pr) ds) d (decl?_mem hd)
  have hn := decl?_name hd
  rw [hn, hx, hE] at h
  simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
  unfold usesD at h
  rw [hb] at h
  exact h

theorem uses_ctorSel (K E : List Name) (t : Nat) : ∀ (l : List (Alt .impure)),
    ∀ {code : Code .impure}, l.findSome? (ctorSel t) = some code → usesC K E code = true →
      usesAl K E l = true
  | [], _, h, _ => by simp at h
  | a :: l, code, h, hu => by
    cases a with
    | alt n ps c hh => cases hh
    | ctorAlt i c hh =>
      simp only [List.findSome?_cons, ctorSel] at h
      by_cases e : (i.cidx == t) = true
      · simp only [e, if_true] at h
        cases h
        simp [usesAl, usesA, hu]
      · simp only [e] at h
        simp [usesAl, uses_ctorSel K E t l h hu]
    | default c =>
      simp only [List.findSome?_cons, ctorSel] at h
      simp [usesAl, uses_ctorSel K E t l h hu]

theorem uses_defSel (K E : List Name) : ∀ (l : List (Alt .impure)),
    ∀ {code : Code .impure}, l.findSome? defSel = some code → usesC K E code = true →
      usesAl K E l = true
  | [], _, h, _ => by simp at h
  | a :: l, code, h, hu => by
    cases a with
    | alt n ps c hh => cases hh
    | ctorAlt i c hh =>
      simp only [List.findSome?_cons, defSel] at h
      simp [usesAl, uses_defSel K E l h hu]
    | default c =>
      simp only [List.findSome?_cons, defSel, Option.some.injEq] at h
      cases h
      simp [usesAl, usesA, hu]

theorem uses_altForTag {K E : List Name} {l : List (Alt .impure)} {t : Nat} {code : Code .impure}
    (h : altForTag l t = some code) (hu : usesC K E code = true) : usesAl K E l = true := by
  rw [altForTag_eq] at h
  cases e : l.findSome? (ctorSel t) with
  | some c => rw [e] at h; cases h; exact uses_ctorSel K E t l e hu
  | none => rw [e] at h; exact uses_defSel K E l h hu

/-! ## The simulation -/

/-- The simulation at fuel `n`, with an existential target fuel. -/
def Stmt (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ ρ ρ' c w, EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) ρ ρ' →
      (usesC (kOfP pr ds) (eOfP pr ds) c = true → GEnv (kOfP pr ds) (GV pr ds) ρ') → bOKC c = true →
      evalCode (PS pr ds) n ρ c = .ok w →
      ∃ m w', evalCode (PT pr ds) m ρ' (gC (kOfP pr ds) (eOfP pr ds) c) = .ok w' ∧ R (kOfP pr ds) (eOfP pr ds) (GV pr ds) w w') ∧
  (∀ ρ ρ' e w, EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) ρ ρ' →
      (usesLV (kOfP pr ds) (eOfP pr ds) e = true → GEnv (kOfP pr ds) (GV pr ds) ρ') →
      evalLet (PS pr ds) n ρ e = .ok w →
      ∃ m w', evalLet (PT pr ds) m ρ' (gLV (kOfP pr ds) (eOfP pr ds) e) = .ok w' ∧ R (kOfP pr ds) (eOfP pr ds) (GV pr ds) w w') ∧
  (∀ f vs vs' w, RL (kOfP pr ds) (eOfP pr ds) (GV pr ds) vs vs' → callDecl (PS pr ds) n f vs = .ok w →
      ∃ m w', callDecl (PT pr ds) m f
        (if extE (kOfP pr ds) (eOfP pr ds) f then (kOfP pr ds).map (GV pr ds) ++ vs' else vs') = .ok w' ∧
        R (kOfP pr ds) (eOfP pr ds) (GV pr ds) w w') ∧
  (∀ v v' vs vs' w, R (kOfP pr ds) (eOfP pr ds) (GV pr ds) v v' → RL (kOfP pr ds) (eOfP pr ds) (GV pr ds) vs vs' →
      applyVal (PS pr ds) n v vs = .ok w →
      ∃ m w', applyVal (PT pr ds) m v' vs' = .ok w' ∧ R (kOfP pr ds) (eOfP pr ds) (GV pr ds) w w')

theorem stmt_zero (pr : Prims) (ds : Array (Decl .impure)) : Stmt pr ds 0 :=
  ⟨fun _ _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ _ h => by simp [evalLet] at h,
    fun _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩

section Succ

variable {B : Prop} (hpr : Middle.MachineFrag.FOPrims B pr) (ds : Array (Decl .impure)) (hok : okB ds = true)
  (n : Nat) (ih : Stmt pr ds n) (hBox : B → Middle.MachineFrag.BoxId (Middle.Glob.ppG (kOfP pr ds) (eOfP pr ds) (GV pr ds)))
include hpr hok ih

include hBox in
theorem call_succ : ∀ f vs vs' w, RL (kOfP pr ds) (eOfP pr ds) (GV pr ds) vs vs' →
    callDecl (PS pr ds) (n + 1) f vs = .ok w →
    ∃ m w', callDecl (PT pr ds) m f
      (if extE (kOfP pr ds) (eOfP pr ds) f then (kOfP pr ds).map (GV pr ds) ++ vs' else vs') = .ok w' ∧
      R (kOfP pr ds) (eOfP pr ds) (GV pr ds) w w' := by
  intro f vs vs' w hvs h
  have h0 := h
  simp only [callDecl] at h
  cases hd : (PS pr ds).decl? f with
  | none =>
    rw [hd] at h
    cases hp : pr f with
    | none => simp [progP, hp] at h
    | some ag =>
      obtain ⟨a, g⟩ := ag
      simp only [progP, hp] at h
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨hfo, hwo⟩ := hpr f a g hp _ w hg
        have e := LPure.VL.fo_eq (fun v hv => Middle.MachineFrag.FOI.mono hBox (hfo v hv)) hvs
        subst e
        have hx : extE (kOfP pr ds) (eOfP pr ds) f = false := extE_of_decl_none hd
        refine ⟨n + 1, w, ?_, LPure.V.fo_refl (Middle.MachineFrag.FOI.mono hBox hwo)⟩
        rw [hx]
        simp only [Bool.false_eq_true, if_false, callDecl]
        rw [decl?_glob, hd]
        simp only [Option.map_none]
        show (match pr f with
          | some (ar, g) => if ar == List.length _ then LcnfProof.Res.ofOption (g _) else _
          | none => _) = _
        rw [hp]
        simp only
        rw [if_pos hl, hg]
        rfl
      · cases h
  | some d =>
    rw [hd] at h
    simp only at h
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      simp only at h
      split at h
      · rename_i hl
        have hn := decl?_name hd
        have hbd := okB_decl hok hd
        have hps := bOKD_params hbd
        have hbody := bOKD_body hbd hv
        by_cases hK : f ∈ kOfP pr ds
        · rw [extE_of_mem hK]
          simp only [Bool.false_eq_true, if_false]
          obtain ⟨-, d0, b0, hd0, hp0, -, -, -⟩ := kOf_good pr ds f hK
          rw [hd] at hd0
          cases hd0
          have hvs0 : vs = [] := by
            simp only [beq_iff_eq] at hl; rw [hp0] at hl
            exact List.length_eq_zero_iff.mp hl.symm
          subst hvs0
          cases hvs
          refine ⟨n + 1, w, ?_, ?_⟩
          · rw [← (static_agree ds (n + 1)).2.2 f hK []]; exact h0
          · exact FOv.refl ((static_fo ds (n + 1)).2.2 f hK [] w h0)
        · have hc0 : (kOfP pr ds).contains f = false := by
            cases e : (kOfP pr ds).contains f with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp e) hK
          by_cases hm : f = LcnfProof.PassB.mainName
          · -- the entry: the prelude, then the translated body
            have he : extE (kOfP pr ds) (eOfP pr ds) f = false := by rw [hm]; exact extE_main _ _
            rw [he]
            simp only [Bool.false_eq_true, if_false]
            have hEnv : EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) (LcnfProof.Impure.bindParams [] (declParams d) vs)
                ((((kOfP pr ds).map gOf).zip ((kOfP pr ds).map (GV pr ds))).reverse ++
                  LcnfProof.Impure.bindParams [] (declParams d) vs') :=
              EnvR.appendG (EnvR.bindParams EnvR.nil hps hvs) (gEnv_keys _ _)
            have hG := GEnv.appendLeft (GEnv.gParams (kOfP pr ds) (GV pr ds))
              (LcnfProof.Impure.bindParams [] (declParams d) vs')
            obtain ⟨m1, w', e1, hw⟩ := ih.1 _ _ body w hEnv (fun _ => hG) hbody h
            obtain ⟨m2, e2⟩ := init_eval (L := kOfP pr ds) (fun c hc => hc) _ _ _ _ e1
            refine ⟨m2 + 1, w', ?_, hw⟩
            simp only [callDecl]
            rw [decl?_glob, hd, Option.map_some, gDecl_main (hn ▸ hK) (hn ▸ hm)]
            simp only [hv]
            rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
            exact e2
          · have hx : ext (kOfP pr ds) f = true := by
              unfold ext; rw [hc0]; simpa using hm
            cases hE : (eOfP pr ds).contains f with
            | false =>
            -- a declaration outside `E`: no parameters, and its body reads none
            have he : extE (kOfP pr ds) (eOfP pr ds) f = false := by unfold extE; rw [hE]; rfl
            rw [he]
            simp only [Bool.false_eq_true, if_false]
            have hEnv : EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds)
                (LcnfProof.Impure.bindParams [] (declParams d) vs)
                (LcnfProof.Impure.bindParams [] (declParams d) vs') :=
              EnvR.bindParams EnvR.nil hps hvs
            have hfree := uses_noE hd hx hE hv
            obtain ⟨m1, w', e1, hw⟩ := ih.1 _ _ body w hEnv
              (fun hu => by rw [hfree] at hu; cases hu) hbody h
            refine ⟨m1 + 1, w', ?_, hw⟩
            simp only [callDecl]
            rw [decl?_glob, hd, Option.map_some, gDecl_noE (hn ▸ hx) (hn ▸ hE)]
            simp only [hv]
            rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
            exact e1
            | true =>
            -- a declaration with the leading parameters
            have he : extE (kOfP pr ds) (eOfP pr ds) f = true := by unfold extE; rw [hE, hx]; rfl
            rw [he]
            simp only [if_true]
            have hp' : declParams (gDecl (kOfP pr ds) (eOfP pr ds) d) = (kOfP pr ds).map gOf ++ declParams d := by
              rw [gDecl_ext (hn ▸ he)]
              simp [declParams, gParams, LcnfProof.PassB.mkParam]
            have hlen : ((kOfP pr ds).map gOf).length = ((kOfP pr ds).map (GV pr ds)).length := by simp
            have hEnv : EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) (LcnfProof.Impure.bindParams [] (declParams d) vs)
                (LcnfProof.Impure.bindParams
                  (LcnfProof.Impure.bindParams [] ((kOfP pr ds).map gOf) ((kOfP pr ds).map (GV pr ds)))
                  (declParams d) vs') := by
              apply EnvR.bindParams _ hps hvs
              unfold LcnfProof.Impure.bindParams
              exact EnvR.appendG EnvR.nil (gEnv_keys _ _)
            have hG : GEnv (kOfP pr ds) (GV pr ds) (LcnfProof.Impure.bindParams
                (LcnfProof.Impure.bindParams [] ((kOfP pr ds).map gOf) ((kOfP pr ds).map (GV pr ds)))
                (declParams d) vs') := by
              apply GEnv.bindParams _ hps
              unfold LcnfProof.Impure.bindParams
              exact GEnv.appendLeft (GEnv.gParams _ _) []
            obtain ⟨m1, w', e1, hw⟩ := ih.1 _ _ body w hEnv (fun _ => hG) hbody h
            refine ⟨m1 + 1, w', ?_, hw⟩
            simp only [callDecl]
            rw [decl?_glob, hd, Option.map_some]
            have hv' : (gDecl (kOfP pr ds) (eOfP pr ds) d).value = .code (gC (kOfP pr ds) (eOfP pr ds) body) := by
              rw [gDecl_ext (hn ▸ he)]; simp [hv]
            simp only [hv']
            have hsz : (gDecl (kOfP pr ds) (eOfP pr ds) d).params.size = (kOfP pr ds).length + d.params.size := by
              rw [gDecl_ext (hn ▸ he)]; simp [gParams_size]
            rw [if_pos (by
              simp only [hsz, List.length_append, List.length_map, beq_iff_eq]
              simp only [beq_iff_eq] at hl
              rw [hl, LPure.VL.length hvs])]
            rw [hp', bindParams_append [] hlen]
            exact e1
      · cases h

omit hok in
theorem apply_succ : ∀ v v' vs vs' w, R (kOfP pr ds) (eOfP pr ds) (GV pr ds) v v' → RL (kOfP pr ds) (eOfP pr ds) (GV pr ds) vs vs' →
    applyVal (PS pr ds) (n + 1) v vs = .ok w →
    ∃ m w', applyVal (PT pr ds) m v' vs' = .ok w' ∧ R (kOfP pr ds) (eOfP pr ds) (GV pr ds) w w' := by
  intro v v' vs vs' w hv hvs h
  cases hvs with
  | nil =>
    simp only [applyVal] at h
    cases h
    exact ⟨1, v', by simp [applyVal], hv⟩
  | @cons a a' as as' ha has =>
    cases hv with
    | @pap f us us' us'' hus e =>
      cases e
      simp only [applyVal] at h
      cases har : (PS pr ds).arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        simp only at h
        have hall := LPure.VL.append hus (LPure.VL.cons ha has)
        have hl := LPure.VL.length hall
        have har' := arity?_glob (pr := pr) (ds := ds) f
        rw [har, Option.map_some] at har'
        cases he : extE (kOfP pr ds) (eOfP pr ds) f with
        | true =>
          simp only [he, if_true] at har' ⊢
          have hG : ((kOfP pr ds).map (GV pr ds)).length = (kOfP pr ds).length := by simp
          split at h
          · rename_i hlt
            cases h
            refine ⟨n + 1, .pap f ((kOfP pr ds).map (GV pr ds) ++ us' ++ a' :: as'), ?_, ?_⟩
            · simp only [applyVal, har']
              rw [if_pos (by rw [List.append_assoc, List.length_append, hG, ← hl]; omega)]
            · have := R.pap (K := kOfP pr ds) (E := eOfP pr ds) (gv := GV pr ds) (f := f) hall
              rw [he, if_pos rfl] at this
              rw [List.append_assoc]; exact this
          · rename_i hlt
            obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
            obtain ⟨m1, r', e1, hr⟩ := ih.2.2.1 _ _ _ _ (hall.take a0) h1
            rw [he, if_pos rfl] at e1
            obtain ⟨m2, w', e2, hw⟩ := ih.2.2.2 _ _ _ _ _ hr (hall.drop a0) h2
            refine ⟨max m1 m2 + 1, w', ?_, hw⟩
            simp only [applyVal, har']
            rw [if_neg (by rw [List.append_assoc, List.length_append, hG, ← hl]; omega)]
            have et : ((kOfP pr ds).map (GV pr ds) ++ us' ++ a' :: as').take ((kOfP pr ds).length + a0) =
                (kOfP pr ds).map (GV pr ds) ++ (us' ++ a' :: as').take a0 := by
              rw [List.append_assoc, ← hG, List.take_length_add_append]
            have ed : ((kOfP pr ds).map (GV pr ds) ++ us' ++ a' :: as').drop ((kOfP pr ds).length + a0) =
                (us' ++ a' :: as').drop a0 := by
              rw [List.append_assoc, ← hG, List.drop_length_add_append]
            rw [et, ed]
            exact bind_eq_ok.mpr ⟨r', callDecl_mono e1 (Nat.le_max_left _ _),
              applyVal_mono e2 (Nat.le_max_right _ _)⟩
        | false =>
          simp only [he, Bool.false_eq_true, if_false] at har' ⊢
          split at h
          · rename_i hlt
            cases h
            refine ⟨n + 1, .pap f (us' ++ a' :: as'), ?_, ?_⟩
            · simp only [applyVal, har']
              rw [if_pos (by rw [← hl]; exact hlt)]
            · have := R.pap (K := kOfP pr ds) (E := eOfP pr ds) (gv := GV pr ds) (f := f) hall
              rw [he] at this
              exact this
          · rename_i hlt
            obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
            obtain ⟨m1, r', e1, hr⟩ := ih.2.2.1 _ _ _ _ (hall.take a0) h1
            rw [he] at e1
            simp only [Bool.false_eq_true, if_false] at e1
            obtain ⟨m2, w', e2, hw⟩ := ih.2.2.2 _ _ _ _ _ hr (hall.drop a0) h2
            refine ⟨max m1 m2 + 1, w', ?_, hw⟩
            simp only [applyVal, har']
            rw [if_neg (by rw [← hl]; exact hlt)]
            exact bind_eq_ok.mpr ⟨r', callDecl_mono e1 (Nat.le_max_left _ _),
              applyVal_mono e2 (Nat.le_max_right _ _)⟩
    | _ => simp [applyVal] at h

omit hok in
theorem let_succ : ∀ ρ ρ' e w, EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) ρ ρ' →
    (usesLV (kOfP pr ds) (eOfP pr ds) e = true → GEnv (kOfP pr ds) (GV pr ds) ρ') →
    evalLet (PS pr ds) (n + 1) ρ e = .ok w →
    ∃ m w', evalLet (PT pr ds) m ρ' (gLV (kOfP pr ds) (eOfP pr ds) e) = .ok w' ∧ R (kOfP pr ds) (eOfP pr ds) (GV pr ds) w w' := by
  intro ρ ρ' e w hρ hG h
  cases e with
  | lit l =>
    simp only [evalLet] at h; cases h
    exact ⟨1, _, by simp only [gLV, evalLet], LPure.V.litVal l⟩
  | erased =>
    simp only [evalLet] at h; cases h
    exact ⟨1, _, by simp only [gLV, evalLet], .erased⟩
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    simp only [gLV, evalLet]
    refine ⟨1, .ctor i vs' [], bind_eq_ok.mpr ⟨vs', e1, ?_⟩, ?_⟩
    · rw [← LPure.VL.length hvs]
      revert h2; split
      · intro _; rfl
      · intro h2; cases h2
    · revert h2; split
      · intro h2; cases h2; exact .ctor hvs
      · intro h2; cases h2
  | oproj i x hp =>
    simp only [evalLet] at h
    refine ⟨1, ?_⟩
    simp only [gLV, evalLet]
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      obtain ⟨v', ex', hv⟩ := hρ.find_some ex
      rw [ex']
      cases hv with
      | @ctor ci objs objs' sc hobjs =>
        simp only at h ⊢
        cases eg : objs[i]? with
        | none => rw [eg] at h; cases h
        | some u =>
          rw [eg] at h
          cases h
          obtain ⟨u', eg', hu⟩ := hobjs.get eg
          rw [eg']
          exact ⟨u', rfl, hu⟩
      | _ => cases h
  | uproj i x hp =>
    simp only [evalLet] at h
    exact ⟨1, by simp only [gLV, evalLet]; exact scalarAt_rel hρ h⟩
  | sproj m off x hp =>
    simp only [evalLet] at h
    exact ⟨1, by simp only [gLV, evalLet]; exact scalarAt_rel hρ h⟩
  | fap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    by_cases hc : args.isEmpty = true ∧ f ∈ kOfP pr ds
    · -- a use of a constant: the copy of its parameter
      have hc' : (args.isEmpty && (kOfP pr ds).contains f) = true := by
        simp only [Bool.and_eq_true, List.contains_iff_mem]; exact hc
      have hvs0 : vs = [] := by
        have := argVals_length h1
        rw [Array.isEmpty_iff_size_eq_zero.mp hc.1] at this
        exact List.length_eq_zero_iff.mp this
      subst hvs0
      have hw := gval_eq hc.2 h2
      subst hw
      refine ⟨2, GV pr ds f, ?_, FOv.refl (gval_fo hc.2)⟩
      have eg : gLV (kOfP pr ds) (eOfP pr ds) (.fap f args hp) = .fvar (gOf f) #[] := by
        simp only [gLV, if_pos hc']
      rw [eg]
      simp only [evalLet]
      exact bind_eq_ok.mpr ⟨[], rfl, by
        rw [hG (by simp only [usesLV, hc', Bool.true_or]) f hc.2]; rfl⟩
    · have hc' : (args.isEmpty && (kOfP pr ds).contains f) = false := by
        simp only [Bool.and_eq_false_iff, List.contains_iff_mem]
        by_cases h1 : args.isEmpty = true
        · exact .inr (by simpa using fun h2 => hc ⟨h1, h2⟩)
        · exact .inl (by simpa using h1)
      obtain ⟨m, w', e2, hw⟩ := ih.2.2.1 _ _ _ _ hvs h2
      refine ⟨m + 1, w', ?_, hw⟩
      cases he : extE (kOfP pr ds) (eOfP pr ds) f with
      | true =>
        rw [he, if_pos rfl] at e2
        have eg : gLV (kOfP pr ds) (eOfP pr ds) (.fap f args hp) = .fap f (gArgs (kOfP pr ds) ++ args) hp := by
          simp only [gLV, hc', he, Bool.false_eq_true, if_false, if_true]
        rw [eg]
        simp only [evalLet]
        exact bind_eq_ok.mpr ⟨_, argVals_append
          (argVals_gArgs (hG (by simp only [usesLV, he, Bool.or_true]))) e1, e2⟩
      | false =>
        rw [he] at e2
        simp only [Bool.false_eq_true, if_false] at e2
        have eg : gLV (kOfP pr ds) (eOfP pr ds) (.fap f args hp) = .fap f args hp := by
          simp only [gLV, hc', he, Bool.false_eq_true, if_false]
        rw [eg]
        simp only [evalLet]
        exact bind_eq_ok.mpr ⟨vs', e1, e2⟩
  | pap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    have har' := arity?_glob (pr := pr) (ds := ds) f
    cases har : (PS pr ds).arity? f with
    | none => rw [har] at h2; cases h2
    | some a0 =>
      rw [har] at h2
      rw [har, Option.map_some] at har'
      simp only at h2
      by_cases hlt : vs.length < a0
      · rw [if_pos hlt] at h2
        cases h2
        have hR := R.pap (K := kOfP pr ds) (E := eOfP pr ds) (gv := GV pr ds) (f := f) hvs
        cases he : extE (kOfP pr ds) (eOfP pr ds) f with
        | true =>
          rw [he, if_pos rfl] at hR
          simp only [he, if_true] at har'
          refine ⟨1, _, ?_, hR⟩
          have eg : gLV (kOfP pr ds) (eOfP pr ds) (.pap f args hp) = .pap f (gArgs (kOfP pr ds) ++ args) hp := by
            simp only [gLV, he, if_true]
          rw [eg]
          simp only [evalLet]
          refine bind_eq_ok.mpr ⟨_, argVals_append
            (argVals_gArgs (hG (by simp only [usesLV, he]))) e1, ?_⟩
          simp only [har']
          rw [if_pos (by simp only [List.length_append, List.length_map]; rw [← LPure.VL.length hvs]; omega)]
        | false =>
          rw [he] at hR
          simp only [he, Bool.false_eq_true, if_false] at har' hR
          refine ⟨1, _, ?_, hR⟩
          have eg : gLV (kOfP pr ds) (eOfP pr ds) (.pap f args hp) = .pap f args hp := by
            simp only [gLV, he, Bool.false_eq_true, if_false]
          rw [eg]
          simp only [evalLet]
          refine bind_eq_ok.mpr ⟨vs', e1, ?_⟩
          simp only [har']
          rw [if_pos (by rwa [← LPure.VL.length hvs])]
      · rw [if_neg hlt] at h2; cases h2
  | fvar y args =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      simp only at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some ey
      obtain ⟨m, w', e2, hw⟩ := ih.2.2.2 _ _ _ _ _ hv0 hvs h2
      refine ⟨m + 1, w', ?_, hw⟩
      simp only [gLV, evalLet]
      exact bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

omit hok in
theorem code_succ : ∀ ρ ρ' c w, EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) ρ ρ' →
    (usesC (kOfP pr ds) (eOfP pr ds) c = true → GEnv (kOfP pr ds) (GV pr ds) ρ') →
    bOKC c = true → evalCode (PS pr ds) (n + 1) ρ c = .ok w →
    ∃ m w', evalCode (PT pr ds) m ρ' (gC (kOfP pr ds) (eOfP pr ds) c) = .ok w' ∧ R (kOfP pr ds) (eOfP pr ds) (GV pr ds) w w' := by
  intro ρ ρ' c w hρ hG hb h
  have IC := ih.1
  cases c with
  | «let» d k =>
    simp only [bOKC, Bool.and_eq_true, Bool.not_eq_true'] at hb
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨m1, a', e1, ha⟩ := ih.2.1 _ _ _ _ hρ (fun hu => hG (by simp [usesC, hu])) h1
    obtain ⟨m2, w', e2, hw⟩ := IC _ _ _ _ (hρ.cons hb.1 ha)
      (fun hu => (hG (by simp [usesC, hu])).cons hb.1 a') hb.2 h2
    refine ⟨max m1 m2 + 1, w', ?_, hw⟩
    simp only [gC, evalCode]
    exact bind_eq_ok.mpr ⟨a', evalLet_mono e1 (Nat.le_max_left _ _),
      evalCode_mono e2 (Nat.le_max_right _ _)⟩
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [bOKC, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hb
    obtain ⟨⟨⟨hx, hps⟩, hv⟩, hk⟩ := hb
    simp only [evalCode] at h
    have hps' : ∀ p ∈ jpParams (FunDecl.mk x nm ps t v), isG p = false := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hps q hq
    have hJ := R.jp (K := kOfP pr ds) (E := eOfP pr ds) (gv := GV pr ds) (body := v) hρ.1 hρ.2
      (fun hu => hG (by simp [usesC, hu])) hv hps'
    obtain ⟨m, w', e, hw⟩ := IC _ _ _ _ (hρ.cons hx hJ)
      (fun hu => (hG (by simp [usesC, hu])).cons hx _) hk h
    refine ⟨m + 1, w', ?_, hw⟩
    simp only [gC, evalCode]
    exact e
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some ej
      cases hv0 with
      | @jp G1 env env' ps body body' hE1' hJ =>
        obtain ⟨rfl, hE2, hGE, hbody, hps, rfl⟩ := hJ
        have hE1 : ∀ x, isG x = false → OptR (kOfP pr ds) (eOfP pr ds) (GV pr ds) (env.find? x)
            (env'.find? x) := fun x hx => hE1' x (Bool.eq_false_iff.mp hx)
        simp only at h2
        split at h2
        · rename_i hl
          obtain ⟨m, w', e2, hw⟩ := IC _ _ _ _ (EnvR.bindParams ⟨hE1, hE2⟩ hps hvs)
            (fun hu => (hGE hu).bindParams hps vs') hbody h2
          refine ⟨m + 1, w', ?_, hw⟩
          simp only [gC, evalCode]
          refine bind_eq_ok.mpr ⟨vs', e1, ?_⟩
          simp only [ej']
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact e2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [bOKC, bOKAs] at hb
    simp only [evalCode] at h
    revert h
    split
    · rename_i t ht
      have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
      rw [d1] at ht
      have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
      rw [e']
      cases hc : altForTag l t with
      | none => intro h; cases h
      | some code =>
        intro h
        obtain ⟨m, w', e, hw⟩ := IC _ _ _ _ hρ
          (fun hu => hG (by simpa [usesC, usesAs] using uses_altForTag hc hu)) (bOK_altForTag hb hc) h
        refine ⟨m + 1, w', ?_, hw⟩
        simp only [gC, gAs, evalCode]
        have d2 : (Cases.mk tn rt dsc ({ toList := gAl (kOfP pr ds) (eOfP pr ds) l } : Array _)).discr = dsc := rfl
        rw [d2, find_bind_tagOf hρ dsc ht]
        simp only
        have e2 : (Cases.mk tn rt dsc ({ toList := gAl (kOfP pr ds) (eOfP pr ds) l } : Array _)).alts.toList =
            gAl (kOfP pr ds) (eOfP pr ds) l := rfl
        rw [e2, altForTag_g, hc]
        exact e
    · intro h; cases h
  | «return» x =>
    simp only [evalCode] at h
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      cases h
      obtain ⟨v', ex', hv⟩ := hρ.find_some ex
      exact ⟨1, v', by simp only [gC, evalCode, ex']; rfl, hv⟩
  | uset x i y k hp =>
    simp only [bOKC, Bool.and_eq_true, Bool.not_eq_true'] at hb
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', e1, rfl, hu⟩ := setScalar_rel hρ h1
    obtain ⟨m, w', e2, hw⟩ := IC _ _ _ _ (hρ.cons hb.1 hu)
      (fun hu' => (hG (by simp [usesC, hu'])).cons hb.1 u') hb.2 h2
    refine ⟨m + 1, w', ?_, hw⟩
    simp only [gC, evalCode]
    exact bind_eq_ok.mpr ⟨_, e1, e2⟩
  | sset x i off y ty k hp =>
    simp only [bOKC, Bool.and_eq_true, Bool.not_eq_true'] at hb
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', e1, rfl, hu⟩ := setScalar_rel hρ h1
    obtain ⟨m, w', e2, hw⟩ := IC _ _ _ _ (hρ.cons hb.1 hu)
      (fun hu' => (hG (by simp [usesC, hu'])).cons hb.1 u') hb.2 h2
    refine ⟨m + 1, w', ?_, hw⟩
    simp only [gC, evalCode]
    exact bind_eq_ok.mpr ⟨_, e1, e2⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

end Succ

theorem stmt_allF {B : Prop} (hpr : Middle.MachineFrag.FOPrims B pr) {ds : Array (Decl .impure)} (hok : okB ds = true)
    (hBox : B → Middle.MachineFrag.BoxId (Middle.Glob.ppG (kOfP pr ds) (eOfP pr ds) (GV pr ds))) : ∀ n, Stmt pr ds n
  | 0 => stmt_zero pr ds
  | n + 1 =>
    have ih := stmt_allF hpr hok hBox n
    ⟨code_succ hpr ds n ih, let_succ hpr ds n ih, call_succ hpr ds hok n ih hBox, apply_succ hpr ds n ih⟩

theorem stmt_all (hpr : NumPrims pr) {ds : Array (Decl .impure)} (hok : okB ds = true) :
    ∀ n, Stmt pr ds n :=
  stmt_allF (Middle.MachineFrag.NumPrims.fo hpr False) hok False.elim

/-! ## The entry -/

/-- The relation of the pass: `R` if the check on the binders holds, otherwise equality. -/
def GRel (pr : Prims) (ds : Array (Decl .impure)) (w w' : IVal) : Prop :=
  if okB ds then R (kOfP pr ds) (eOfP pr ds) (GV pr ds) w w' else w' = w

/-- **Constants as shared values preserve the result of the entry**: if the entry of the source
program returns `w` at fuel `n`, the entry of the translated program returns a related value at
some fuel. -/
theorem globDs_evalDeclF {B : Prop} (hpr : Middle.MachineFrag.FOPrims B pr) {ds : Array (Decl .impure)} {n : Nat}
    {w : IVal} (hBox : B → Middle.MachineFrag.BoxId (Middle.Glob.ppG (kOfP pr ds) (eOfP pr ds) (GV pr ds)))
    (h : evalDecl (PS pr ds) n LcnfProof.PassB.mainName = .ok w) :
    ∃ m w', evalDecl (progP pr (globDsP pr ds)) m LcnfProof.PassB.mainName = .ok w' ∧
      GRel pr ds w w' := by
  unfold GRel globDsP
  cases hok : okB ds with
  | false => exact ⟨n, w, h, rfl⟩
  | true =>
    simp only [if_true]
    show ∃ m w', evalDecl (PT pr ds) m LcnfProof.PassB.mainName = .ok w' ∧ R (kOfP pr ds) (eOfP pr ds) (GV pr ds) w w'
    unfold evalDecl at h ⊢
    rw [decl?_glob]
    cases hd : (PS pr ds).decl? LcnfProof.PassB.mainName with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only [Option.map_some] at h ⊢
      have hn := decl?_name hd
      have hK : d.name ∉ kOfP pr ds := by
        intro hm
        exact (kOf_good pr ds _ hm).1 hn
      rw [gDecl_main hK hn]
      cases hv : d.value with
      | extern _ => rw [hv] at h; cases h
      | code body =>
        rw [hv] at h
        simp only at h ⊢
        split at h
        · rename_i he
          simp only [he, if_true]
          have hbd := okB_decl hok hd
          have hEnv : EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) [] ((((kOfP pr ds).map gOf).zip ((kOfP pr ds).map (GV pr ds))).reverse ++ []) :=
            EnvR.appendG EnvR.nil (gEnv_keys _ _)
          have hG := GEnv.appendLeft (GEnv.gParams (kOfP pr ds) (GV pr ds)) []
          obtain ⟨m1, w', e1, hw⟩ := (stmt_allF hpr hok hBox n).1 _ _ body w hEnv (fun _ => hG)
            (bOKD_body hbd hv) h
          obtain ⟨m2, e2⟩ := init_eval (L := kOfP pr ds) (fun c hc => hc) _ _ _ _ e1
          exact ⟨m2, w', e2, hw⟩
        · rename_i he
          simp only [he, Bool.false_eq_true, if_false]
          cases h
          refine ⟨0, _, rfl, ?_⟩
          have := R.pap (K := kOfP pr ds) (E := eOfP pr ds) (gv := GV pr ds) (f := LcnfProof.PassB.mainName) LPure.VL.nil
          rw [extE_main] at this
          exact this

theorem globDs_evalDecl (hpr : NumPrims pr) {ds : Array (Decl .impure)} {n : Nat} {w : IVal}
    (h : evalDecl (PS pr ds) n LcnfProof.PassB.mainName = .ok w) :
    ∃ m w', evalDecl (progP pr (globDsP pr ds)) m LcnfProof.PassB.mainName = .ok w' ∧
      GRel pr ds w w' :=
  globDs_evalDeclF (Middle.MachineFrag.NumPrims.fo hpr False) False.elim h

end Middle.M4.Glob
