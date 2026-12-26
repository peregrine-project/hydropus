import Middle.M4.GlobSim
import Middle.LPure.Fuel
import Middle.M4.DeadDiv

/-!
# Constants as shared values: divergence

The pass replaces a use `fap c []` of a selected constant by the copy `fvar (gOf c) []` of a
parameter, adds the parameters to the calls of the declarations of `E`, and evaluates the
constants once in a prelude of the entry (`initCode`). Apart from the prelude the target is never
deeper than the source; a use of a constant in the source runs the constant's body, which returns
a value at fuel `initFuel` (`gval_spec`: the selection checks it), so a source run at a fuel
above `initFuel` never runs out of fuel in a use of a constant. The timeout clause (`TStmt`) has
the bound `N ≥ n + gD`, `gD = initFuel + 2`: an additive constant, as CertiRocq's `inline_bound`
has one for the local steps (`bounds.v`). The prelude of the target runs out of fuel, or returns
the values of the constants and leaves `n - |K|` levels to the body (`init_timeout`).

`globDs_timeout`: the entry of the source out of fuel at `n + gD` gives the entry of the target
out of fuel at `n`; `globDs_diverges`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Glob

open Middle.Glob Middle.M4

open LcnfProof.Impure
open Middle.Known (find?_cons_eq find?_cons_ne find?_append_notin argVals_append argVals_length)
open Middle.M4.Known (ctorSel defSel altForTag_eq)
open Middle.LPure (bind_eq_timeout bind_timeout_of_ne argVals_ne_timeout setScalar_ne_timeout
  scalarAt_ne_timeout ofOption_ne_timeout ok_ne_timeout evalLet_of_ok_any callDecl_of_ok_any)

variable {pr : Prims} {ds : Array (Decl .impure)}

/-- The additive constant of the bound. -/
def gD : Nat := initFuel + 2

/-- A use of a selected constant above `initFuel` returns its value. -/
theorem callDecl_const {c : Name} (hc : c ∈ kOfP pr ds) {N : Nat} (hN : initFuel ≤ N) :
    callDecl (PS pr ds) N c [] = .ok (gval (PS pr ds) c) :=
  ((Middle.LPure.callDecl_le hN).eq (by rw [gval_spec hc]; exact ok_ne_timeout)).trans (gval_spec hc)

/-- **The prelude**: it runs out of fuel, or it binds the values of the constants and leaves the
rest of the fuel to the body. -/
theorem init_timeout {L : List Name} (hL : ∀ c ∈ L, c ∈ kOfP pr ds) : ∀ (n : Nat) (ρ : IEnv)
    (code : Code .impure),
    evalCode (PT pr ds) (n - L.length) (((L.map gOf).zip (L.map (GV pr ds))).reverse ++ ρ) code =
      .timeout →
    evalCode (PT pr ds) n ρ (initCode L code) = .timeout := by
  induction L with
  | nil => intro n ρ code h; simp only [initCode]; simpa using h
  | cons c L ih =>
    intro n ρ code h
    have hc : c ∈ kOfP pr ds := hL c List.mem_cons_self
    cases n with
    | zero => simp [evalCode]
    | succ k =>
      have e : (((c :: L).map gOf).zip ((c :: L).map (GV pr ds))).reverse ++ ρ =
          ((L.map gOf).zip (L.map (GV pr ds))).reverse ++ ((gOf c, GV pr ds c) :: ρ) := by
        simp [List.zip_cons_cons, List.reverse_cons, List.append_assoc]
      rw [e] at h
      have hk : k + 1 - (c :: L).length = k - L.length := by simp
      rw [hk] at h
      have hlet : evalLet (PT pr ds) (initFuel + 1) ρ (.fap c #[]) = .ok (GV pr ds c) := by
        simp only [evalLet]
        exact bind_eq_ok.mpr ⟨[], rfl, gval_spec' hc⟩
      simp only [initCode, LcnfProof.PassB.letV, evalCode]
      rcases evalLet_of_ok_any hlet k with e1 | e1
      · rw [e1]; rfl
      · rw [e1]
        exact ih (fun c' hc' => hL c' (List.mem_cons_of_mem _ hc')) k _ code h

/-! ## The timeout clause -/

/-- The timeout clause at target fuel `n`, for source fuels `N ≥ n + gD`. -/
def TStmt (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ N ρ ρ' c, n + gD ≤ N → EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) ρ ρ' →
      (usesC (kOfP pr ds) (eOfP pr ds) c = true → GEnv (kOfP pr ds) (GV pr ds) ρ') →
      bOKC c = true → evalCode (PS pr ds) N ρ c = .timeout →
      evalCode (PT pr ds) n ρ' (gC (kOfP pr ds) (eOfP pr ds) c) = .timeout) ∧
  (∀ N ρ ρ' e, n + gD ≤ N → EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) ρ ρ' →
      (usesLV (kOfP pr ds) (eOfP pr ds) e = true → GEnv (kOfP pr ds) (GV pr ds) ρ') →
      evalLet (PS pr ds) N ρ e = .timeout →
      evalLet (PT pr ds) n ρ' (gLV (kOfP pr ds) (eOfP pr ds) e) = .timeout) ∧
  (∀ N f vs vs', n + gD ≤ N → RL (kOfP pr ds) (eOfP pr ds) (GV pr ds) vs vs' →
      callDecl (PS pr ds) N f vs = .timeout →
      callDecl (PT pr ds) n f
        (if extE (kOfP pr ds) (eOfP pr ds) f then (kOfP pr ds).map (GV pr ds) ++ vs' else vs') =
        .timeout) ∧
  (∀ N v v' vs vs', n + gD ≤ N → R (kOfP pr ds) (eOfP pr ds) (GV pr ds) v v' →
      RL (kOfP pr ds) (eOfP pr ds) (GV pr ds) vs vs' → applyVal (PS pr ds) N v vs = .timeout →
      applyVal (PT pr ds) n v' vs' = .timeout)

theorem tstmt_zero (pr : Prims) (ds : Array (Decl .impure)) : TStmt pr ds 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ => by simp [evalCode], fun _ _ _ _ _ _ _ _ => by simp [evalLet],
    fun _ _ _ _ _ _ _ => by simp [callDecl], fun _ _ _ _ _ _ _ _ _ => by simp [applyVal]⟩

section Succ

variable (hpr : NumPrims pr) (ds : Array (Decl .impure)) (hok : okB ds = true) (m : Nat)
  (ih : ∀ k, k ≤ m → TStmt pr ds k)
include hpr hok ih

theorem tcall_succ : ∀ N f vs vs', m + 1 + gD ≤ N →
    RL (kOfP pr ds) (eOfP pr ds) (GV pr ds) vs vs' → callDecl (PS pr ds) N f vs = .timeout →
    callDecl (PT pr ds) (m + 1) f
      (if extE (kOfP pr ds) (eOfP pr ds) f then (kOfP pr ds).map (GV pr ds) ++ vs' else vs') =
      .timeout := by
  intro N f vs vs' hN hvs h
  have hgD : gD = initFuel + 2 := rfl
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have h0 := h
  simp only [callDecl] at h
  cases hd : (PS pr ds).decl? f with
  | none =>
    exfalso
    rw [hd] at h
    revert h
    simp only [progP]
    split
    · split
      · exact ofOption_ne_timeout _
      · exact fun h => by cases h
    · exact fun h => by cases h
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
        · exfalso
          obtain ⟨-, d0, b0, hd0, hp0, -, -, -⟩ := kOf_good pr ds f hK
          rw [hd] at hd0
          cases hd0
          have hvs0 : vs = [] := by
            simp only [beq_iff_eq] at hl; rw [hp0] at hl
            exact List.length_eq_zero_iff.mp hl.symm
          subst hvs0
          rw [callDecl_const hK (by omega)] at h0
          cases h0
        · have hc0 : (kOfP pr ds).contains f = false := by
            cases e : (kOfP pr ds).contains f with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp e) hK
          by_cases hm : f = LcnfProof.PassB.mainName
          · have he : extE (kOfP pr ds) (eOfP pr ds) f = false := by
              rw [hm]; exact extE_main _ _
            rw [he]
            simp only [Bool.false_eq_true, if_false]
            have hEnv : EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds)
                (LcnfProof.Impure.bindParams [] (declParams d) vs)
                ((((kOfP pr ds).map gOf).zip ((kOfP pr ds).map (GV pr ds))).reverse ++
                  LcnfProof.Impure.bindParams [] (declParams d) vs') :=
              EnvR.appendG (EnvR.bindParams EnvR.nil hps hvs) (gEnv_keys _ _)
            have hG := GEnv.appendLeft (GEnv.gParams (kOfP pr ds) (GV pr ds))
              (LcnfProof.Impure.bindParams [] (declParams d) vs')
            simp only [callDecl]
            rw [decl?_glob, hd, Option.map_some, gDecl_main (hn ▸ hK) (hn ▸ hm)]
            simp only [hv]
            rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
            apply init_timeout (L := kOfP pr ds) (fun c hc => hc)
            exact (ih (m - (kOfP pr ds).length) (by omega)).1 N' _ _ body (by omega) hEnv
              (fun _ => hG) hbody h
          · have hx : ext (kOfP pr ds) f = true := by
              unfold ext; rw [hc0]; simpa using hm
            cases hE : (eOfP pr ds).contains f with
            | false =>
              have he : extE (kOfP pr ds) (eOfP pr ds) f = false := by unfold extE; rw [hE]; rfl
              rw [he]
              simp only [Bool.false_eq_true, if_false]
              have hEnv : EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds)
                  (LcnfProof.Impure.bindParams [] (declParams d) vs)
                  (LcnfProof.Impure.bindParams [] (declParams d) vs') :=
                EnvR.bindParams EnvR.nil hps hvs
              have hfree := uses_noE hd hx hE hv
              simp only [callDecl]
              rw [decl?_glob, hd, Option.map_some, gDecl_noE (hn ▸ hx) (hn ▸ hE)]
              simp only [hv]
              rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
              exact (ih m (Nat.le_refl _)).1 N' _ _ body (by omega) hEnv
                (fun hu => by rw [hfree] at hu; cases hu) hbody h
            | true =>
              have he : extE (kOfP pr ds) (eOfP pr ds) f = true := by
                unfold extE; rw [hE, hx]; rfl
              rw [he]
              simp only [if_true]
              have hp' : declParams (gDecl (kOfP pr ds) (eOfP pr ds) d) =
                  (kOfP pr ds).map gOf ++ declParams d := by
                rw [gDecl_ext (hn ▸ he)]
                simp [declParams, gParams, LcnfProof.PassB.mkParam]
              have hlen : ((kOfP pr ds).map gOf).length = ((kOfP pr ds).map (GV pr ds)).length := by
                simp
              have hEnv : EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds)
                  (LcnfProof.Impure.bindParams [] (declParams d) vs)
                  (LcnfProof.Impure.bindParams
                    (LcnfProof.Impure.bindParams [] ((kOfP pr ds).map gOf)
                      ((kOfP pr ds).map (GV pr ds)))
                    (declParams d) vs') := by
                apply EnvR.bindParams _ hps hvs
                unfold LcnfProof.Impure.bindParams
                exact EnvR.appendG EnvR.nil (gEnv_keys _ _)
              have hG : GEnv (kOfP pr ds) (GV pr ds) (LcnfProof.Impure.bindParams
                  (LcnfProof.Impure.bindParams [] ((kOfP pr ds).map gOf)
                    ((kOfP pr ds).map (GV pr ds)))
                  (declParams d) vs') := by
                apply GEnv.bindParams _ hps
                unfold LcnfProof.Impure.bindParams
                exact GEnv.appendLeft (GEnv.gParams _ _) []
              simp only [callDecl]
              rw [decl?_glob, hd, Option.map_some]
              have hv' : (gDecl (kOfP pr ds) (eOfP pr ds) d).value =
                  .code (gC (kOfP pr ds) (eOfP pr ds) body) := by
                rw [gDecl_ext (hn ▸ he)]; simp [hv]
              simp only [hv']
              have hsz : (gDecl (kOfP pr ds) (eOfP pr ds) d).params.size =
                  (kOfP pr ds).length + d.params.size := by
                rw [gDecl_ext (hn ▸ he)]; simp [gParams_size]
              rw [if_pos (by
                simp only [hsz, List.length_append, List.length_map, beq_iff_eq]
                simp only [beq_iff_eq] at hl
                rw [hl, LPure.VL.length hvs])]
              rw [hp', bindParams_append [] hlen]
              exact (ih m (Nat.le_refl _)).1 N' _ _ body (by omega) hEnv (fun _ => hG) hbody h
      · cases h

theorem tapply_succ : ∀ N v v' vs vs', m + 1 + gD ≤ N → R (kOfP pr ds) (eOfP pr ds) (GV pr ds) v v' →
    RL (kOfP pr ds) (eOfP pr ds) (GV pr ds) vs vs' → applyVal (PS pr ds) N v vs = .timeout →
    applyVal (PT pr ds) (m + 1) v' vs' = .timeout := by
  intro N v v' vs vs' hN hv hvs h
  have hgD : gD = initFuel + 2 := rfl
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases hvs with
  | nil => simp [applyVal] at h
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
        split at h
        · cases h
        · rename_i hlt
          rcases bind_eq_timeout h with h1 | ⟨r, h1, h2⟩
          · have e1 := (ih m (Nat.le_refl _)).2.2.1 N' _ _ _ (by omega) (hall.take a0) h1
            cases he : extE (kOfP pr ds) (eOfP pr ds) f with
            | true =>
              rw [he, if_pos rfl] at e1
              simp only [he, if_true] at har' ⊢
              have hG : ((kOfP pr ds).map (GV pr ds)).length = (kOfP pr ds).length := by simp
              simp only [applyVal, har']
              rw [if_neg (by rw [List.append_assoc, List.length_append, hG, ← hl]; omega)]
              have et : ((kOfP pr ds).map (GV pr ds) ++ us' ++ a' :: as').take
                  ((kOfP pr ds).length + a0) =
                  (kOfP pr ds).map (GV pr ds) ++ (us' ++ a' :: as').take a0 := by
                rw [List.append_assoc, ← hG, List.take_length_add_append]
              rw [et, e1]; rfl
            | false =>
              rw [he] at e1
              simp only [Bool.false_eq_true, if_false] at e1
              simp only [he, Bool.false_eq_true, if_false] at har' ⊢
              simp only [applyVal, har']
              rw [if_neg (by rw [← hl]; exact hlt)]
              rw [e1]; rfl
          · obtain ⟨m1, r', e1, hr⟩ := (stmt_all hpr hok N').2.2.1 _ _ _ _ (hall.take a0) h1
            cases he : extE (kOfP pr ds) (eOfP pr ds) f with
            | true =>
              rw [he, if_pos rfl] at e1
              simp only [he, if_true] at har' ⊢
              have hG : ((kOfP pr ds).map (GV pr ds)).length = (kOfP pr ds).length := by simp
              simp only [applyVal, har']
              rw [if_neg (by rw [List.append_assoc, List.length_append, hG, ← hl]; omega)]
              have et : ((kOfP pr ds).map (GV pr ds) ++ us' ++ a' :: as').take
                  ((kOfP pr ds).length + a0) =
                  (kOfP pr ds).map (GV pr ds) ++ (us' ++ a' :: as').take a0 := by
                rw [List.append_assoc, ← hG, List.take_length_add_append]
              have ed : ((kOfP pr ds).map (GV pr ds) ++ us' ++ a' :: as').drop
                  ((kOfP pr ds).length + a0) = (us' ++ a' :: as').drop a0 := by
                rw [List.append_assoc, ← hG, List.drop_length_add_append]
              rw [et, ed]
              rcases callDecl_of_ok_any e1 m with e2 | e2
              · rw [e2]; rfl
              · rw [e2]
                exact (ih m (Nat.le_refl _)).2.2.2 N' _ _ _ _ (by omega) hr (hall.drop a0) h2
            | false =>
              rw [he] at e1
              simp only [Bool.false_eq_true, if_false] at e1
              simp only [he, Bool.false_eq_true, if_false] at har' ⊢
              simp only [applyVal, har']
              rw [if_neg (by rw [← hl]; exact hlt)]
              rcases callDecl_of_ok_any e1 m with e2 | e2
              · rw [e2]; rfl
              · rw [e2]
                exact (ih m (Nat.le_refl _)).2.2.2 N' _ _ _ _ (by omega) hr (hall.drop a0) h2
    | _ => simp [applyVal] at h

theorem tlet_succ : ∀ N ρ ρ' e, m + 1 + gD ≤ N → EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) ρ ρ' →
    (usesLV (kOfP pr ds) (eOfP pr ds) e = true → GEnv (kOfP pr ds) (GV pr ds) ρ') →
    evalLet (PS pr ds) N ρ e = .timeout →
    evalLet (PT pr ds) (m + 1) ρ' (gLV (kOfP pr ds) (eOfP pr ds) e) = .timeout := by
  intro N ρ ρ' e hN hρ hG h
  have hgD : gD = initFuel + 2 := rfl
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases e with
  | fap f args hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    by_cases hc : args.isEmpty = true ∧ f ∈ kOfP pr ds
    · exfalso
      have hvs0 : vs = [] := by
        have := argVals_length h1
        rw [Array.isEmpty_iff_size_eq_zero.mp hc.1] at this
        exact List.length_eq_zero_iff.mp this
      subst hvs0
      rw [callDecl_const hc.2 (by omega)] at h2
      cases h2
    · have hc' : (args.isEmpty && (kOfP pr ds).contains f) = false := by
        simp only [Bool.and_eq_false_iff, List.contains_iff_mem]
        by_cases h1 : args.isEmpty = true
        · exact .inr (by simpa using fun h2 => hc ⟨h1, h2⟩)
        · exact .inl (by simpa using h1)
      have e2 := (ih m (Nat.le_refl _)).2.2.1 N' _ _ _ (by omega) hvs h2
      cases he : extE (kOfP pr ds) (eOfP pr ds) f with
      | true =>
        rw [he, if_pos rfl] at e2
        have eg : gLV (kOfP pr ds) (eOfP pr ds) (.fap f args hp) =
            .fap f (gArgs (kOfP pr ds) ++ args) hp := by
          simp only [gLV, hc', he, Bool.false_eq_true, if_false, if_true]
        rw [eg]
        simp only [evalLet]
        rw [argVals_append (argVals_gArgs (hG (by simp only [usesLV, he, Bool.or_true]))) e1]
        exact e2
      | false =>
        rw [he] at e2
        simp only [Bool.false_eq_true, if_false] at e2
        have eg : gLV (kOfP pr ds) (eOfP pr ds) (.fap f args hp) = .fap f args hp := by
          simp only [gLV, hc', he, Bool.false_eq_true, if_false]
        rw [eg]
        simp only [evalLet]
        rw [e1]
        exact e2
  | fvar y args =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      simp only at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some ey
      simp only [gLV, evalLet]
      rw [e1]
      show (match ρ'.find? y with
        | some v => applyVal (PT pr ds) m v vs'
        | none => .stuck) = .timeout
      rw [ey']
      exact (ih m (Nat.le_refl _)).2.2.2 N' _ _ _ _ (by omega) hv0 hvs h2
  | lit _ => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | erased => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | ctor _ _ _ => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | oproj _ _ _ => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | uproj _ _ _ => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | sproj _ _ _ _ => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | pap _ _ _ => exact absurd h (Middle.M4.Dead.evalLet_simple_ne_timeout trivial)
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem tcode_succ : ∀ N ρ ρ' c, m + 1 + gD ≤ N → EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) ρ ρ' →
    (usesC (kOfP pr ds) (eOfP pr ds) c = true → GEnv (kOfP pr ds) (GV pr ds) ρ') →
    bOKC c = true → evalCode (PS pr ds) N ρ c = .timeout →
    evalCode (PT pr ds) (m + 1) ρ' (gC (kOfP pr ds) (eOfP pr ds) c) = .timeout := by
  intro N ρ ρ' c hN hρ hG hb h
  have hgD : gD = initFuel + 2 := rfl
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have IC := (ih m (Nat.le_refl _)).1
  cases c with
  | «let» d k =>
    simp only [bOKC, Bool.and_eq_true, Bool.not_eq_true'] at hb
    simp only [evalCode] at h
    simp only [gC, evalCode]
    rcases bind_eq_timeout h with h1 | ⟨a, h1, h2⟩
    · rw [(ih m (Nat.le_refl _)).2.1 N' _ _ _ (by omega) hρ
        (fun hu => hG (by simp [usesC, hu])) h1]; rfl
    · obtain ⟨m1, a', e1, ha⟩ := (stmt_all hpr hok N').2.1 _ _ _ _ hρ
        (fun hu => hG (by simp [usesC, hu])) h1
      rcases evalLet_of_ok_any e1 m with e2 | e2
      · rw [e2]; rfl
      · rw [e2]
        exact IC N' _ _ _ (by omega) (hρ.cons hb.1 ha)
          (fun hu => (hG (by simp [usesC, hu])).cons hb.1 a') hb.2 h2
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
    simp only [gC, evalCode]
    exact IC N' _ _ _ (by omega) (hρ.cons hx hJ)
      (fun hu => (hG (by simp [usesC, hu])).cons hx _) hk h
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_timeout_of_ne (argVals_ne_timeout _ _) h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ h1
    simp only [gC, evalCode]
    rw [e1]
    show (match ρ'.find? j with
      | some (.jp ρ'' ps body) =>
        if ps.length == vs'.length then evalCode (PT pr ds) m (bindParams ρ'' ps vs') body
        else .stuck
      | _ => .stuck) = .timeout
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some ej
      rw [ej']
      cases hv0 with
      | @jp G1 env env' ps body body' hE1' hJ =>
        obtain ⟨rfl, hE2, hGE, hbody, hps, rfl⟩ := hJ
        have hE1 : ∀ x, isG x = false → OptR (kOfP pr ds) (eOfP pr ds) (GV pr ds) (env.find? x)
            (env'.find? x) := fun x hx => hE1' x (Bool.eq_false_iff.mp hx)
        simp only at h2 ⊢
        split at h2
        · rename_i hl
          rw [if_pos (by rw [← LPure.VL.length hvs]; exact hl)]
          exact IC N' _ _ _ (by omega) (EnvR.bindParams ⟨hE1, hE2⟩ hps hvs)
            (fun hu => (hGE hu).bindParams hps vs') hbody h2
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
        simp only [gC, gAs, evalCode]
        have d2 : (Cases.mk tn rt dsc
            ({ toList := gAl (kOfP pr ds) (eOfP pr ds) l } : Array _)).discr = dsc := rfl
        rw [d2, find_bind_tagOf hρ dsc ht]
        simp only
        have e2 : (Cases.mk tn rt dsc
            ({ toList := gAl (kOfP pr ds) (eOfP pr ds) l } : Array _)).alts.toList =
            gAl (kOfP pr ds) (eOfP pr ds) l := rfl
        rw [e2, altForTag_g, hc]
        exact IC N' _ _ _ (by omega) hρ
          (fun hu => hG (by simpa [usesC, usesAs] using uses_altForTag hc hu))
          (bOK_altForTag hb hc) h
    · intro h; cases h
  | «return» x => simp only [evalCode] at h; exact absurd h (ofOption_ne_timeout _)
  | uset x i y k hp =>
    simp only [bOKC, Bool.and_eq_true, Bool.not_eq_true'] at hb
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨u, u', e1, rfl, hu⟩ := setScalar_rel hρ h1
    simp only [gC, evalCode]
    rw [e1]
    exact IC N' _ _ _ (by omega) (hρ.cons hb.1 hu)
      (fun hu' => (hG (by simp [usesC, hu'])).cons hb.1 u') hb.2 h2
  | sset x i off y ty k hp =>
    simp only [bOKC, Bool.and_eq_true, Bool.not_eq_true'] at hb
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_timeout_of_ne (setScalar_ne_timeout _ _ _ _) h
    obtain ⟨u, u', e1, rfl, hu⟩ := setScalar_rel hρ h1
    simp only [gC, evalCode]
    rw [e1]
    exact IC N' _ _ _ (by omega) (hρ.cons hb.1 hu)
      (fun hu' => (hG (by simp [usesC, hu'])).cons hb.1 u') hb.2 h2
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

end Succ

theorem tstmt_all (hpr : NumPrims pr) {ds : Array (Decl .impure)} (hok : okB ds = true) :
    ∀ n, TStmt pr ds n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact tstmt_zero pr ds
    | succ m =>
      have ih' : ∀ k, k ≤ m → TStmt pr ds k := fun k hk => ih k (Nat.lt_succ_of_le hk)
      exact ⟨tcode_succ hpr ds hok m ih', tlet_succ hpr ds hok m ih', tcall_succ hpr ds hok m ih',
        tapply_succ hpr ds hok m ih'⟩

/-- **The timeout clause of constants as shared values**: the entry of the source out of fuel at
`n + gD` gives the entry of the target out of fuel at `n`. -/
theorem globDs_timeout (hpr : NumPrims pr) {ds : Array (Decl .impure)} {n : Nat}
    (h : evalDecl (PS pr ds) (n + gD) LcnfProof.PassB.mainName = .timeout) :
    evalDecl (progP pr (globDsP pr ds)) n LcnfProof.PassB.mainName = .timeout := by
  unfold globDsP
  cases hok : okB ds with
  | false => exact LPure.evalDecl_timeout_down h (Nat.le_add_right _ _)
  | true =>
    simp only [if_true]
    show evalDecl (PT pr ds) n LcnfProof.PassB.mainName = .timeout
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
          have hEnv : EnvR (kOfP pr ds) (eOfP pr ds) (GV pr ds) []
              ((((kOfP pr ds).map gOf).zip ((kOfP pr ds).map (GV pr ds))).reverse ++ []) :=
            EnvR.appendG EnvR.nil (gEnv_keys _ _)
          have hG := GEnv.appendLeft (GEnv.gParams (kOfP pr ds) (GV pr ds)) []
          apply init_timeout (L := kOfP pr ds) (fun c hc => hc)
          exact (tstmt_all hpr hok (n - (kOfP pr ds).length)).1 _ _ _ body (by omega) hEnv
            (fun _ => hG) (bOKD_body hbd hv) h
        · cases h

/-- **Constants as shared values preserve divergence** (of the entry). -/
theorem globDs_diverges (hpr : NumPrims pr) {ds : Array (Decl .impure)}
    (h : ∀ N, evalDecl (PS pr ds) N LcnfProof.PassB.mainName = .timeout) :
    ∀ n, evalDecl (progP pr (globDsP pr ds)) n LcnfProof.PassB.mainName = .timeout :=
  fun n => globDs_timeout hpr (h _)

end Middle.M4.Glob
