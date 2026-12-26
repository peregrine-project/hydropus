import Middle.M4.UncurryProg
import Middle.MachineFrag.FOPrims

/-!
# Uncurrying and fixpoint specialization with builtins: simulation

The simulation for the programs `progP pr ds` with builtins
`pr` that read and return numbers and do not have the names of specialized globals (`UPrims`),
and the pass `uncurryDsP pr spec ds`. A builtin call of the source is the same builtin call on
the same numbers in the target (`decl?_T_none`). `uncurryDs_evalDecl`: the entry of
the translated program returns a related value at the same fuel.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Uncurry

open Middle.Uncurry Middle.M4

open LcnfProof.Impure
open Middle.Known (argsMention find?_cons_eq find?_cons_ne argVals_cons_ne argVals_length
  argVals_append)
open Middle.M4.Known (evalLet_pap applyVal_sat altForTag_eq ctorSel defSel)

variable {pr : Prims} {spec : Bool} {ds : Array (Decl .impure)}

theorem lookupK_mem {K : KEnv} {y : FVarId} {e : KE} (h : lookupK K y = some e) :
    e ∈ K ∧ e.y = y := by
  unfold lookupK at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem spv_length (sp : Option (Nat × Name)) (us : List IVal) : (spv sp us).length = us.length := by
  cases sp with
  | none => rfl
  | some p => obtain ⟨i, h⟩ := p; simp [spv]

/-! ## Alternatives -/

theorem findSome?_ctorSel (P : IProg) (S : STab) (K : KEnv) (t : Nat) :
    ∀ l : List (Alt .impure),
      (trAl P S K l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (trC P S K)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [trAl, trA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact findSome?_ctorSel P S K t l
    | default c =>
      simp only [trAl, trA, List.findSome?_cons, ctorSel]
      exact findSome?_ctorSel P S K t l

theorem findSome?_defSel (P : IProg) (S : STab) (K : KEnv) :
    ∀ l : List (Alt .impure),
      (trAl P S K l).findSome? defSel = (l.findSome? defSel).map (trC P S K)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [trAl, trA, List.findSome?_cons, defSel]
      exact findSome?_defSel P S K l
    | default c => simp only [trAl, trA, List.findSome?_cons, defSel, Option.map_some]

theorem altForTag_tr (P : IProg) (S : STab) (K : KEnv) (l : List (Alt .impure)) (t : Nat) :
    altForTag (trAl P S K l) t = (altForTag l t).map (trC P S K) := by
  rw [altForTag_eq, altForTag_eq, findSome?_ctorSel, findSome?_defSel]
  cases l.findSome? (ctorSel t) <;> rfl

/-! ## Environment steps -/

/-! ## The entries -/

/-- The value bound by `let y := v` is the known value of `entryOf`. -/
theorem entryOf_val {P : IProg} {S : STab} (hS : ∀ e ∈ S, validEntry P e = true)
    {K : KEnv} {ρ : IEnv} (hK : Inv P S K ρ)
    {v : LetValue .impure} {f : Name} {zs : Array (Arg .impure)} {sp : Option (Nat × Name)}
    (he : entryOf P S K v = some (f, zs, sp)) {n : Nat} {a : IVal} (h : evalLet P n ρ v = .ok a) :
    ∃ us, a = .pap f (spv sp us) ∧ argVals ρ zs = .ok us ∧ SpOK P S f sp us := by
  cases v with
  | pap g zs' hp =>
    simp only [entryOf, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨us, rfl, hus⟩ := evalLet_pap h
    exact ⟨us, rfl, hus, trivial⟩
  | fap g zs' hp =>
    simp only [entryOf] at he
    cases hw : wrapOf P S g with
    | none => rw [hw] at he; cases he
    | some W =>
      rw [hw] at he
      simp only at he
      split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        cases n with
        | zero => simp [evalLet] at h
        | succ m =>
          simp only [evalLet] at h
          obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
          exact wrap_call hw h2 h1
      · cases he
  | fvar x args =>
    simp only [entryOf] at he
    cases hl : lookupK K x with
    | none => rw [hl] at he; cases he
    | some e =>
      rw [hl] at he
      obtain ⟨y0, f0, zs0, sp0⟩ := e
      cases sp0 with
      | some ih0 =>
        obtain ⟨i, h0⟩ := ih0
        simp only at he
        split at he
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          obtain ⟨hpos, har⟩ := hc
          cases hw : wrapOf P S f0 with
          | none => rw [hw] at he; cases he
          | some W =>
            rw [hw] at he
            obtain ⟨ps, g₂, zs₂, spW⟩ := W
            cases spW with
            | some _ => simp at he
            | none =>
              simp only at he
              cases hpi : propIdx ps i zs₂ with
              | none => rw [hpi] at he; cases he
              | some i' =>
                rw [hpi] at he
                simp only at he
                split at he
                · rename_i hc2
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc2
                  obtain ⟨⟨hsz, hnm⟩, hSf⟩ := hc2
                  simp only [Option.some.injEq, Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl, rfl⟩ := he
                  obtain ⟨hm, hy⟩ := lookupK_mem hl
                  obtain ⟨us0, e1, e2, hsp0⟩ := hK _ hm
                  simp only at hy e1 e2 hsp0
                  subst hy
                  obtain ⟨hi0, hf0, a0, ha0, ha00⟩ := hsp0
                  cases n with
                  | zero => simp [evalLet] at h
                  | succ m =>
                    simp only [evalLet] at h
                    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
                    rw [e1] at h2
                    have hvl := argVals_length h1
                    have hul := argVals_length e2
                    have hne : vs ≠ [] := by
                      intro e; rw [e] at hvl; simp at hvl; omega
                    cases m with
                    | zero => simp [applyVal] at h2
                    | succ m =>
                      have har' : P.arity? f0 =
                          some ((spv (some (i, h0)) us0).length + vs.length) := by
                        rw [spv_length, hul, hvl]; exact har
                      have hc := applyVal_sat h2 hne har'
                      obtain ⟨d, u, hd, hps, ha, hu, -⟩ := wrap_call0 hw hc
                      simp only at hps ha hu
                      obtain ⟨p, hpp, hzi⟩ := propIdx_spec hpi
                      obtain ⟨d', hd', -, -, hlast, -, -, -⟩ :=
                        validEntry_spec (hS _ (List.mem_of_find?_eq_some hf0))
                      simp only at hd' hlast
                      rw [hd] at hd'
                      cases hd'
                      rw [← hps, hpp] at hlast
                      simp only [Option.getD_some] at hlast
                      have hiL : i < (us0 ++ vs).length := by simp; omega
                      have hL : spv (some (i, h0)) us0 ++ vs = (us0 ++ vs).set i (.pap h0 []) := by
                        simp only [spv]; rw [List.set_append_left _ _ hi0]
                      rw [hL] at hu
                      have hpF : IEnv.find? (LcnfProof.Impure.bindParams [] ps
                          ((us0 ++ vs).set i (.pap h0 []))) p = some (.pap h0 []) := by
                        simp only [LcnfProof.Impure.bindParams, List.append_nil]
                        exact find?_zip_rev_last hpp hlast hiL
                      obtain ⟨u'', e3, rfl, hi''⟩ := argVals_set_at hpF hzi hu
                      have hset : (zs₂.set! i' .erased).toList = zs₂.toList.set i' .erased := by
                        simp [Array.set!, Array.toList_setIfInBounds]
                      have e3' : argVals (LcnfProof.Impure.bindParams [] ps
                          ((us0 ++ vs).set i (.pap h0 []))) (zs₂.set! i' .erased) = .ok u'' := by
                        unfold argVals; rw [hset]; exact e3
                      have hnm' : argsMention p (zs₂.set! i' .erased) = false := by
                        rw [hpp] at hnm; exact hnm
                      have e4 : argVals (LcnfProof.Impure.bindParams [] ps (us0 ++ vs))
                          (zs₂.set! i' .erased) = .ok u'' := by
                        rw [← e3']
                        apply argVals_congr
                        intro x hx
                        have hxp : p ≠ x := fun e => by subst e; rw [hnm'] at hx; cases hx
                        simp only [LcnfProof.Impure.bindParams, List.append_nil]
                        exact (find?_zip_rev_set hpp hxp).symm
                      refine ⟨u'', ?_, argVals_subst (argVals_append e2 h1) e4, hi'', ?_, a0, ha0, ha00⟩
                      · rw [ha]; rfl
                      · exact hSf
                · cases he
        · cases he
      | none =>
        simp only at he
        split at he
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          obtain ⟨hpos, har⟩ := hc
          cases hw : wrapOf P S f0 with
          | none => rw [hw] at he; cases he
          | some W =>
            rw [hw] at he
            simp only at he
            split at he
            · simp only [Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl, rfl⟩ := he
              obtain ⟨hm, hy⟩ := lookupK_mem hl
              obtain ⟨us0, e1, e2, -⟩ := hK _ hm
              simp only at hy e1 e2
              subst hy
              cases n with
              | zero => simp [evalLet] at h
              | succ m =>
                simp only [evalLet] at h
                obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
                rw [e1] at h2
                simp only [spv] at h2
                have hvl := argVals_length h1
                have hul := argVals_length e2
                have hne : vs ≠ [] := by
                  intro e; rw [e] at hvl; simp at hvl; omega
                cases m with
                | zero => simp [applyVal] at h2
                | succ m =>
                  have har' : P.arity? f0 = some (us0.length + vs.length) := by
                    rw [hul, hvl]; exact har
                  exact wrap_call hw (applyVal_sat h2 hne har') (argVals_append e2 h1)
            · cases he
        · cases he
  | _ => simp [entryOf] at he

theorem Inv.extendK {P : IProg} {S : STab} (hS : ∀ e ∈ S, validEntry P e = true) {K : KEnv}
    {ρ : IEnv} (hK : Inv P S K ρ) (x : FVarId)
    (v : LetValue .impure) {n : Nat} {a : IVal} (h : evalLet P n ρ v = .ok a) :
    Inv P S (Uncurry.extendK P S K x v) ((x, a) :: ρ) := by
  unfold Uncurry.extendK
  cases he : entryOf P S K v with
  | none => exact hK.kill x a
  | some r =>
    obtain ⟨f, zs, sp⟩ := r
    simp only
    split
    · exact hK.kill x a
    · rename_i hz
      simp only [Bool.not_eq_true] at hz
      obtain ⟨us, rfl, hus, hsp⟩ := entryOf_val hS hK he h
      intro e hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨us, find?_cons_eq, by rw [argVals_cons_ne hz]; exact hus, hsp⟩
      · exact hK.kill x _ e hm

/-! ## The simulation -/

def Stmt (pr : Prims) (spec : Bool) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ ρ ρ' K c w, EnvR (PS pr ds) (stabOfP pr spec ds) ρ ρ' → Inv (PS pr ds) (stabOfP pr spec ds) K ρ →
      evalCode (PS pr ds) n ρ c = .ok w →
      ∃ w', evalCode (PT pr spec ds) n ρ' (trC (PS pr ds) (stabOfP pr spec ds) K c) = .ok w' ∧
        VR (PS pr ds) (stabOfP pr spec ds) w w') ∧
  (∀ ρ ρ' K e w, EnvR (PS pr ds) (stabOfP pr spec ds) ρ ρ' → Inv (PS pr ds) (stabOfP pr spec ds) K ρ →
      evalLet (PS pr ds) n ρ e = .ok w →
      ∃ w', evalLet (PT pr spec ds) n ρ' (trLV (PS pr ds) K e) = .ok w' ∧ VR (PS pr ds) (stabOfP pr spec ds) w w') ∧
  (∀ f vs vs' w, VRL (PS pr ds) (stabOfP pr spec ds) vs vs' → callDecl (PS pr ds) n f vs = .ok w →
      ∃ w', callDecl (PT pr spec ds) n f vs' = .ok w' ∧ VR (PS pr ds) (stabOfP pr spec ds) w w') ∧
  (∀ v v' vs vs' w, VR (PS pr ds) (stabOfP pr spec ds) v v' → VRL (PS pr ds) (stabOfP pr spec ds) vs vs' →
      applyVal (PS pr ds) n v vs = .ok w →
      ∃ w', applyVal (PT pr spec ds) n v' vs' = .ok w' ∧ VR (PS pr ds) (stabOfP pr spec ds) w w')

theorem stmt_zero (pr : Prims) (spec : Bool) (ds : Array (Decl .impure)) : Stmt pr spec ds 0 :=
  ⟨fun _ _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ _ _ h => by simp [evalLet] at h,
    fun _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩

/-- `UPrims` for builtins on first-order values: every builtin reads and
returns first-order values, and none has the name of a specialized global. -/
structure UPrimsF (pr : Prims) : Prop where
  fo : Middle.MachineFrag.FOPrims (Middle.MachineFrag.BoxId LPure.eqP) pr
  noSpec : NoSpecPrims pr

theorem UPrims.toF {pr : Prims} (h : UPrims pr) : UPrimsF pr :=
  ⟨Middle.MachineFrag.NumPrims.fo h.num _, h.noSpec⟩

section Succ

variable (hpr : UPrimsF pr) (spec : Bool) (ds : Array (Decl .impure)) (n : Nat)
  (ih : ∀ m, m ≤ n → Stmt pr spec ds m)
include hpr ih

theorem call_succ : ∀ f vs vs' w, VRL (PS pr ds) (stabOfP pr spec ds) vs vs' →
    callDecl (PS pr ds) (n + 1) f vs = .ok w →
    ∃ w', callDecl (PT pr spec ds) (n + 1) f vs' = .ok w' ∧ VR (PS pr ds) (stabOfP pr spec ds) w w' := by
  intro f vs vs' w hvs h
  simp only [callDecl] at h ⊢
  cases hd : (PS pr ds).decl? f with
  | none =>
    rw [hd] at h
    cases hp : pr f with
    | none => simp [progP, hp] at h
    | some ag =>
      obtain ⟨a, g⟩ := ag
      rw [decl?_T_none hpr.noSpec hd hp]
      simp only [progP, hp] at h ⊢
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨hfo, hwo⟩ := hpr.fo f a g hp _ w hg
        have e := LPure.VL.fo_eq hfo hvs
        subst e
        rw [if_pos hl, hg]
        exact ⟨_, rfl, LPure.V.fo_refl hwo⟩
      · cases h
  | some d =>
    rw [hd] at h
    rw [decl?_T hd]
    simp only at h ⊢
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      have hv' : (trDecl (PS pr ds) (stabOfP pr spec ds) d).value =
          .code (trC (PS pr ds) (stabOfP pr spec ds) [] body) := by
        simp [trDecl, hv]
      rw [hv']
      simp only at h ⊢
      rw [trDecl_params, ← LPure.VL.length hvs]
      split at h
      · rename_i hl
        rw [if_pos hl]
        exact (ih n (Nat.le_refl _)).1 _ _ [] body w
          (EnvR.bindParams EnvR.nil hvs) (Inv.nil _) h
      · cases h

theorem apply_succ : ∀ v v' vs vs' w, VR (PS pr ds) (stabOfP pr spec ds) v v' →
    VRL (PS pr ds) (stabOfP pr spec ds) vs vs' →
    applyVal (PS pr ds) (n + 1) v vs = .ok w →
    ∃ w', applyVal (PT pr spec ds) (n + 1) v' vs' = .ok w' ∧ VR (PS pr ds) (stabOfP pr spec ds) w w' := by
  intro v v' vs vs' w hv hvs h
  cases hvs with
  | nil =>
    simp only [applyVal] at h ⊢
    cases h
    exact ⟨v', rfl, hv⟩
  | @cons a a' as as' ha has =>
    cases hv with
    | @pap f us us' us'' hus e =>
      cases e
      simp only [applyVal] at h ⊢
      cases har : (PS pr ds).arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        rw [arity?_T hpr.noSpec har]
        simp only at h ⊢
        have hall := LPure.VL.append hus (.cons ha has)
        have hl := LPure.VL.length hall
        split at h
        · rename_i hlt
          cases h
          rw [if_pos (hl ▸ hlt)]
          exact ⟨_, rfl, .pap hall rfl⟩
        · rename_i hlt
          rw [if_neg (hl ▸ hlt)]
          obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
          obtain ⟨r', e1, hr⟩ := (ih n (Nat.le_refl _)).2.2.1 _ _ _ _ (hall.take a0) h1
          obtain ⟨w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.2 _ _ _ _ _ hr (hall.drop a0) h2
          exact ⟨w', bind_eq_ok.mpr ⟨r', e1, e2⟩, hw⟩
    | _ => simp [applyVal] at h

/-- The call of a specialized global. -/
theorem spec_call {f : Name} {i : Nat} {h : Name}
    (hf : (stabOfP pr spec ds).find? (·.1 == f) = some (f, i, h))
    {a : Nat} (ha : (PS pr ds).arity? h = some a) (ha0 : 0 < a)
    {us us' vs vs' : List IVal} (hi : i < us.length)
    (hus : VRL (PS pr ds) (stabOfP pr spec ds) us us') (hvs : VRL (PS pr ds) (stabOfP pr spec ds) vs vs')
    {w : IVal} (hc : callDecl (PS pr ds) n f (us.set i (.pap h []) ++ vs) = .ok w) :
    ∃ w', callDecl (PT pr spec ds) (n + 1) (specName f) (us' ++ vs') = .ok w' ∧
      VR (PS pr ds) (stabOfP pr spec ds) w w' := by
  obtain ⟨d, b, hd, hb, hip, hlast, hT⟩ := decl?_spec hf
  cases n with
  | zero => simp [callDecl] at hc
  | succ k =>
    simp only [callDecl, hd, hb] at hc
    split at hc
    · rename_i hl
      cases k with
      | zero => simp [evalCode] at hc
      | succ j =>
      have hall := LPure.VL.append hus hvs
      have hlen := LPure.VL.length hall
      simp only [callDecl, hT]
      have hv' : (trDecl (PS pr ds) (stabOfP pr spec ds) (specDecl0 d i h)).value =
          .code (trC (PS pr ds) (stabOfP pr spec ds) [] (specBody d i h b)) := by
        simp [trDecl, specDecl0, hb]
      rw [hv']
      have hl' : ((trDecl (PS pr ds) (stabOfP pr spec ds) (specDecl0 d i h)).params.size ==
          (us' ++ vs').length) = true := by
        show (d.params.size == (us' ++ vs').length) = true
        simp only [List.length_append, List.length_set] at hl hlen ⊢
        simpa [← hlen] using hl
      simp only
      rw [if_pos hl']
      have hdp : declParams (trDecl (PS pr ds) (stabOfP pr spec ds) (specDecl0 d i h)) = declParams d := rfl
      rw [hdp]
      -- the body: `let p_i := pap h []` then the translated body
      let pi : FVarId := (declParams d)[i]?.getD ⟨.anonymous⟩
      have hpi : (d.params[i]?.map (·.fvarId)).getD ⟨.anonymous⟩ = pi := by
        simp [pi, declParams]
      simp only [specBody, trC, hpi, trLV]
      have hK1 : Uncurry.extendK (PS pr ds) (stabOfP pr spec ds) [] pi (.pap h #[] rfl) =
          [⟨pi, h, #[], none⟩] := by
        simp [Uncurry.extendK, entryOf, argsMention, kill]
      rw [hK1]
      simp only [evalCode]
      have hpap : evalLet (PT pr spec ds) (j + 1) (LcnfProof.Impure.bindParams [] (declParams d) (us' ++ vs'))
          (.pap h #[] rfl) = .ok (.pap h []) := by
        have hT := arity?_T hpr.noSpec (spec := spec) ha
        simp only [evalLet, argVals, List.mapM_nil]
        show (match (PT pr spec ds).arity? h with
          | some ar => if ([] : List IVal).length < ar then LcnfProof.Res.ok (IVal.pap h [])
            else LcnfProof.Res.stuck
          | none => LcnfProof.Res.stuck) = _
        rw [hT]
        simp [ha0]
      have hsrc : evalCode (PS pr ds) (j + 1)
          (LcnfProof.Impure.bindParams [] (declParams d) (us.set i (.pap h []) ++ vs)) b = .ok w := hc
      have hpi_get : (declParams d)[i]? = some pi := by
        simp only [pi, declParams]
        rw [List.getElem?_map]
        have : d.params.toList[i]? = some d.params[i] := by
          rw [Array.getElem?_toList]; exact Array.getElem?_eq_getElem hip
        rw [this]; rfl
      have hiL : i < (us ++ vs).length := by simp; omega
      have hset : us.set i (.pap h []) ++ vs = (us ++ vs).set i (.pap h []) := by
        rw [List.set_append_left _ _ hi]
      have hER : EnvR (PS pr ds) (stabOfP pr spec ds)
          (LcnfProof.Impure.bindParams [] (declParams d) (us.set i (.pap h []) ++ vs))
          ((pi, .pap h []) :: LcnfProof.Impure.bindParams [] (declParams d) (us' ++ vs')) := by
        intro x _
        simp only [LcnfProof.Impure.bindParams, List.append_nil, hset]
        by_cases ex : pi = x
        · subst ex
          rw [find?_zip_rev_last hpi_get hlast hiL, find?_cons_eq]
          exact .some (.pap .nil rfl)
        · rw [find?_zip_rev_set hpi_get ex, find?_cons_ne ex]
          exact EnvR.zip_rev hall x id
      have hInv : Inv (PS pr ds) (stabOfP pr spec ds) [⟨pi, h, #[], none⟩]
          (LcnfProof.Impure.bindParams [] (declParams d) (us.set i (.pap h []) ++ vs)) := by
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        refine ⟨[], ?_, rfl, trivial⟩
        simp only [LcnfProof.Impure.bindParams, List.append_nil, hset]
        exact find?_zip_rev_last hpi_get hlast hiL
      obtain ⟨w', e', hw⟩ := (ih (j + 1) (by omega)).1 _ _ _ _ _ hER hInv hsrc
      exact ⟨w', bind_eq_ok.mpr ⟨_, hpap, e'⟩, hw⟩
    · cases hc

theorem let_succ : ∀ ρ ρ' K e w, EnvR (PS pr ds) (stabOfP pr spec ds) ρ ρ' → Inv (PS pr ds) (stabOfP pr spec ds) K ρ →
    evalLet (PS pr ds) (n + 1) ρ e = .ok w →
    ∃ w', evalLet (PT pr spec ds) (n + 1) ρ' (trLV (PS pr ds) K e) = .ok w' ∧ VR (PS pr ds) (stabOfP pr spec ds) w w' := by
  intro ρ ρ' K e w hρ hK h
  cases e with
  | lit l =>
    simp only [evalLet] at h; cases h
    exact ⟨_, by simp only [trLV, evalLet], LPure.V.litVal l⟩
  | erased =>
    simp only [evalLet] at h; cases h
    exact ⟨_, by simp only [trLV, evalLet], .erased⟩
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    simp only [trLV, evalLet]
    refine ⟨.ctor i vs' [], bind_eq_ok.mpr ⟨vs', e1, ?_⟩, ?_⟩
    · rw [← LPure.VL.length hvs]
      revert h2; split
      · intro _; rfl
      · intro h2; cases h2
    · revert h2; split
      · intro h2; cases h2; exact .ctor hvs
      · intro h2; cases h2
  | oproj i x hp =>
    simp only [evalLet] at h
    simp only [trLV, evalLet]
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
    simp only [trLV, evalLet]
    exact LPure.scalarAt_rel hρ id h
  | sproj m off x hp =>
    simp only [evalLet] at h
    simp only [trLV, evalLet]
    exact LPure.scalarAt_rel hρ id h
  | fap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    obtain ⟨w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.1 _ _ _ _ hvs h2
    simp only [trLV, evalLet]
    exact ⟨w', bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  | pap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    simp only [trLV, evalLet]
    cases har : (PS pr ds).arity? f with
    | none => rw [har] at h2; cases h2
    | some a0 =>
      rw [har] at h2
      rw [arity?_T hpr.noSpec har]
      simp only at h2
      by_cases hlt : vs.length < a0
      · rw [if_pos hlt] at h2
        cases h2
        refine ⟨.pap f vs', bind_eq_ok.mpr ⟨vs', e1, ?_⟩, .pap hvs rfl⟩
        simp only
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
      have dflt : ∃ w', evalLet (PT pr spec ds) (n + 1) ρ' (.fvar y args) = .ok w' ∧ VR (PS pr ds) (stabOfP pr spec ds) w w' := by
        obtain ⟨w', e2, hw⟩ := (ih n (Nat.le_refl _)).2.2.2 _ _ _ _ _ hv0 hvs h2
        refine ⟨w', ?_, hw⟩
        simp only [evalLet]
        exact bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩
      simp only [trLV]
      cases hk : lookupK K y with
      | none => exact dflt
      | some e =>
        simp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          obtain ⟨hpos, har⟩ := hc
          obtain ⟨hm, hey⟩ := lookupK_mem hk
          obtain ⟨us, hfy, hzs, hsp⟩ := hK e hm
          rw [hey, ey] at hfy
          cases hfy
          have hvl := argVals_length h1
          have hul := argVals_length hzs
          have hne : vs ≠ [] := by
            intro e; rw [e] at hvl; simp at hvl; omega
          cases n with
          | zero => simp [applyVal] at h2
          | succ m =>
            have har' : (PS pr ds).arity? e.f = some ((spv e.sp us).length + vs.length) := by
              rw [spv_length, hul, hvl]; exact har
            have hc := applyVal_sat h2 hne har'
            obtain ⟨us', ezs, hus⟩ := argVals_rel hρ hzs
            obtain ⟨y0, f, zs, sp⟩ := e
            cases sp with
            | none =>
              obtain ⟨w', e2, hw⟩ := (ih m (Nat.le_succ _)).2.2.1 _ _ _ _ (hus.append hvs) hc
              refine ⟨w', ?_, hw⟩
              simp only [evalLet, callee]
              exact bind_eq_ok.mpr ⟨us' ++ vs', argVals_append ezs e1,
                LcnfProof.Impure.callDecl_mono e2 (Nat.le_succ _)⟩
            | some ih' =>
              obtain ⟨i, h0⟩ := ih'
              obtain ⟨hi, hf, a, ha, ha0⟩ := hsp
              obtain ⟨w', e2, hw⟩ := spec_call hpr spec ds m (fun k hk => ih k (by omega)) hf ha ha0 hi
                hus hvs hc
              refine ⟨w', ?_, hw⟩
              simp only [evalLet, callee]
              exact bind_eq_ok.mpr ⟨us' ++ vs', argVals_append ezs e1, e2⟩
        · exact dflt
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem code_succ : ∀ ρ ρ' K c w, EnvR (PS pr ds) (stabOfP pr spec ds) ρ ρ' → Inv (PS pr ds) (stabOfP pr spec ds) K ρ →
    evalCode (PS pr ds) (n + 1) ρ c = .ok w →
    ∃ w', evalCode (PT pr spec ds) (n + 1) ρ' (trC (PS pr ds) (stabOfP pr spec ds) K c) = .ok w' ∧ VR (PS pr ds) (stabOfP pr spec ds) w w' := by
  intro ρ ρ' K c w hρ hK h
  have IC := (ih n (Nat.le_refl _)).1
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨a', e1, ha⟩ := (ih n (Nat.le_refl _)).2.1 _ _ _ _ _ hρ hK h1
    have hK' := Inv.extendK (fun e he => mem_stabOf he) hK d.fvarId d.value h1
    obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ (hρ.cons ha) hK' h2
    refine ⟨w', ?_, hw⟩
    simp only [trC, evalCode]
    exact bind_eq_ok.mpr ⟨a', e1, e2⟩
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    simp only [trC, evalCode]
    exact IC _ _ _ _ _ (hρ.cons (VR.jp hρ hK)) (hK.kill _ _) h
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    simp only [trC, evalCode]
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some ej
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨hG1, K0, hK0, rfl⟩ := hJ
        have hE : EnvR (PS pr ds) (stabOfP pr spec ds) env env' := fun x _ => hE x (hG1 x)
        simp only at h2
        split at h2
        · rename_i hl
          obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ (EnvR.bindParams hE hvs) (hK0.killAll ps vs) h2
          refine ⟨w', bind_eq_ok.mpr ⟨vs', e1, ?_⟩, hw⟩
          simp only [ej']
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact e2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    simp only [trC, trAs, evalCode]
    rw [LPure.find_bind_tagOf hρ id]
    revert h
    split
    · rename_i t ht
      have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
      have d2 : (Cases.mk tn rt dsc ({ toList := trAl (PS pr ds) (stabOfP pr spec ds) K l } : Array _)).discr =
          dsc := rfl
      rw [d1] at ht
      rw [d2, ht]
      simp only
      have e : (Cases.mk tn rt dsc ({ toList := trAl (PS pr ds) (stabOfP pr spec ds) K l } : Array _)).alts.toList =
          trAl (PS pr ds) (stabOfP pr spec ds) K l := rfl
      have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
      rw [e, e', altForTag_tr]
      cases hc : altForTag l t with
      | none => intro h; cases h
      | some code => intro h; exact IC _ _ _ _ _ hρ hK h
    · intro h; cases h
  | «return» x =>
    simp only [evalCode] at h ⊢
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      cases h
      obtain ⟨v', ex', hv⟩ := hρ.find_some ex
      simp only [trC, evalCode, ex']
      exact ⟨v', rfl, hv⟩
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ hρ₁ (hK.kill x u) h2
    simp only [trC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨ρ₁', e1, e2⟩, hw⟩
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, e1, hρ₁, rfl⟩ := LPure.setScalar_env hρ id id h1
    obtain ⟨w', e2, hw⟩ := IC _ _ _ _ _ hρ₁ (hK.kill x u) h2
    simp only [trC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨ρ₁', e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

end Succ

theorem stmt_allF (hpr : UPrimsF pr) (spec : Bool) (ds : Array (Decl .impure)) :
    ∀ n, Stmt pr spec ds n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact stmt_zero pr spec ds
    | succ n =>
      have ih' : ∀ m, m ≤ n → Stmt pr spec ds m := fun m hm => ih m (Nat.lt_succ_of_le hm)
      exact ⟨code_succ hpr spec ds n ih', let_succ hpr spec ds n ih', call_succ hpr spec ds n ih',
        apply_succ hpr spec ds n ih'⟩

theorem stmt_all (hpr : UPrims pr) (spec : Bool) (ds : Array (Decl .impure)) :
    ∀ n, Stmt pr spec ds n :=
  stmt_allF hpr.toF spec ds

/-- **Uncurrying and fixpoint specialization preserve the result of the entry**: if the entry `c`
of the source program returns `w` at fuel `n`, the entry of the translated program returns a
related value at the same fuel. -/
theorem uncurryDs_evalDeclF (hpr : UPrimsF pr) {spec : Bool} {ds : Array (Decl .impure)} {n : Nat}
    {c : Name} {w : IVal} (h : evalDecl (PS pr ds) n c = .ok w) :
    ∃ w', evalDecl (PT pr spec ds) n c = .ok w' ∧ VR (PS pr ds) (stabOfP pr spec ds) w w' := by
  unfold evalDecl at h ⊢
  cases hd : (PS pr ds).decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    rw [decl?_T hd]
    simp only at h ⊢
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code body =>
      rw [hv] at h
      have hv' : (trDecl (PS pr ds) (stabOfP pr spec ds) d).value =
          .code (trC (PS pr ds) (stabOfP pr spec ds) [] body) := by
        simp [trDecl, hv]
      rw [hv', trDecl_params]
      simp only at h ⊢
      split at h
      · rename_i he
        rw [if_pos he]
        exact (stmt_allF hpr spec ds n).1 _ _ [] body w EnvR.nil (Inv.nil _) h
      · rename_i he
        rw [if_neg he]
        cases h
        exact ⟨_, rfl, .pap .nil rfl⟩

theorem uncurryDs_evalDecl (hpr : UPrims pr) {spec : Bool} {ds : Array (Decl .impure)} {n : Nat}
    {c : Name} {w : IVal} (h : evalDecl (PS pr ds) n c = .ok w) :
    ∃ w', evalDecl (PT pr spec ds) n c = .ok w' ∧ VR (PS pr ds) (stabOfP pr spec ds) w w' :=
  uncurryDs_evalDeclF hpr.toF h

end Middle.M4.Uncurry
