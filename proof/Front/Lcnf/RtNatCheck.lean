import LcnfProof.Keq.SimVar

/-!
# Run-time numbers, decided

`RtNat P N Γ d` (`SimVar.lean`): the run-time values of `d` are numbers wherever the variables of
`N` hold numbers. A signature `S` lists declarations with a mask of number parameters;
`sigOKB S P F` checks that the code of each returns a number (`retNatB`) when its masked
parameters are numbers: `return` of a number variable, a `let` of a literal, `Nat.zero`,
`Nat.succ` of a number variable or a call of a declaration of `S` on numbers (which makes the
variable a number), `cases` (the field of `Nat.succ` of a number discriminant is a number).
`rt_call`: a call of a declaration of `S` on numbers returns a number, by induction on the
evaluation clock (`rt_main`). `rtNat_of_B` gives `RtNat` for a denotation that passes the check
`rtNatB`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF
open LcnfProof LcnfProof.Keq

namespace Front.Lcnf.Check

/-- Declarations with the mask of their number parameters. -/
abbrev Sig := List (Name × List Bool)

def sigFind (S : Sig) (g : Name) : Option (List Bool) := (S.find? (·.1 == g)).map (·.2)

def argInB (G : List FVarId) : Arg .pure → Bool
  | .fvar x => G.contains x
  | _ => false

/-- The masked arguments are variables of `G`. -/
def maskedB (G : List FVarId) (mask : List Bool) (args : List (Arg .pure)) : Bool :=
  args.length == mask.length && (mask.zip args).all fun ba => !ba.1 || argInB G ba.2

/-- The value of a `let` is a number when the variables of `G` are. -/
def natLetB (S : Sig) (G : List FVarId) : LetValue .pure → Bool
  | .lit (.nat _) => true
  | .const c _ args _ =>
    (c == ``Nat.zero && args.isEmpty) ||
    (c == ``Nat.succ && (match args.toList with | [a] => argInB G a | _ => false)) ||
    (match sigFind S c with | some mask => maskedB G mask args.toList | none => false)
  | _ => false

/-- The number variables of an alternative. -/
def altG (dn : Bool) (k : Name) (ps : List FVarId) (G : List FVarId) : List FVarId :=
  if dn && k == ``Nat.succ then
    match ps with
    | [y] => y :: G.filter fun x => !ps.contains x
    | _ => G.filter fun x => !ps.contains x
  else G.filter fun x => !ps.contains x

/-- The code returns a number when the variables of `G` are numbers (fuel `n`). -/
def retNatB (S : Sig) : Nat → List FVarId → Code .pure → Bool
  | 0, _, _ => false
  | _ + 1, G, .return x => G.contains x
  | n + 1, G, .let d k =>
    retNatB S n (if natLetB S G d.value then d.fvarId :: G else G.filter (· != d.fvarId)) k
  | n + 1, G, .cases cs => cs.alts.toList.all fun a => match a with
    | .alt k ps code _ =>
      retNatB S n (altG (G.contains cs.discr) k (ps.toList.map (·.fvarId)) G) code
    | .default code => retNatB S n G code
    | _ => false
  | _ + 1, _, _ => false

/-- The masked parameters. -/
def maskG (mask : List Bool) (ps : List FVarId) : List FVarId :=
  ((ps.zip mask).filter (·.2)).map (·.1)

/-- The signature is valid: each entry is a declaration with parameters as the mask whose code
returns a number. -/
def sigOKB (S : Sig) (P : Prog) (F : Nat) : Bool :=
  S.all fun gm => match P.ctor? gm.1, P.decl? gm.1 with
    | none, some d => match d.value with
      | .code body => d.params.size == gm.2.length && 0 < gm.2.length &&
          decide (declParams d).Nodup && retNatB S F (maskG gm.2 (declParams d)) body
      | _ => false
    | _, _ => false

/-- The masked values are numbers. -/
def MaskNat (mask : List Bool) (ws : List Val) : Prop :=
  ws.length = mask.length ∧ ∀ (i : Nat) (w : Val), mask[i]? = some true → ws[i]? = some w → ∃ m, w = .nat m

/-! ## Lemmas -/

theorem altFor_mem' {alts : List (Alt .pure)} {k : Name} {ps : List FVarId} {code : Code .pure}
    (h : LcnfProof.altFor alts k = some (ps, code)) :
    (∃ ps' info, Alt.alt k ps' code info ∈ alts ∧ ps = ps'.toList.map (·.fvarId)) ∨
      (Alt.default code ∈ alts ∧ ps = []) := by
  unfold LcnfProof.altFor Option.orElse at h
  split at h
  · rename_i r h1
    cases h
    obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h1
    refine .inl ?_
    cases a with
    | alt n ps' code' info =>
      simp only at hf
      split at hf
      · rename_i hn
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        simp only [beq_iff_eq] at hn
        subst hn
        exact ⟨ps', info, ha, rfl⟩
      · cases hf
    | _ => simp at hf
  · obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
    refine .inr ?_
    cases a with
    | default code' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨ha, rfl⟩
    | _ => simp at hf

theorem onlyAlt_mem {alts : List (Alt .pure)} {ps : List FVarId} {code : Code .pure}
    (h : onlyAlt alts = some (ps, code)) :
    (∃ k ps' info, alts = [Alt.alt k ps' code info] ∧ ps = ps'.toList.map (·.fvarId)) ∨
      (alts = [Alt.default code] ∧ ps = []) := by
  unfold onlyAlt at h
  split at h
  · rename_i k ps' code' info
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨k, ps', info, rfl, rfl⟩
  · rename_i code'
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨rfl, rfl⟩
  · cases h

theorem natEnv_filter {G : List FVarId} {ρ : Env} (h : NatEnv G ρ) (ps : List FVarId) (vs : List Val) :
    NatEnv (G.filter fun x => !ps.contains x) (bindParams ρ ps vs) := by
  intro p hp
  simp only [List.mem_filter] at hp
  have hnp : p ∉ ps := by simpa using hp.2
  obtain ⟨k, hk⟩ := h p hp.1
  refine ⟨k, ?_⟩
  unfold Env.find? bindParams
  rw [lk_bind_notin ps vs ρ hnp]
  exact hk

theorem natEnv_altG {G : List FVarId} {ρ : Env} (h : NatEnv G ρ) (dn : Bool) (k : Name)
    (ps : List FVarId) (vs : List Val)
    (hsucc : dn = true → k = ``Nat.succ → ∀ y, ps = [y] → ∃ m, vs = [.nat m]) :
    NatEnv (altG dn k ps G) (bindParams ρ ps vs) := by
  unfold altG
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    split
    · rename_i y
      obtain ⟨m, rfl⟩ := hsucc hc.1 hc.2 y rfl
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨m, by simp [Env.find?, bindParams]⟩
      · exact natEnv_filter h [y] [.nat m] p hp
    · exact natEnv_filter h ps vs
  · exact natEnv_filter h ps vs

theorem natEnv_cons {G : List FVarId} {ρ : Env} (h : NatEnv G ρ) (x : FVarId) (w : Val) :
    NatEnv (G.filter (· != x)) ((x, w) :: ρ) := by
  intro p hp
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
  obtain ⟨k, hk⟩ := h p hp.1
  exact ⟨k, by rw [Env.find?_cons_ne hp.2]; exact hk⟩

theorem natEnv_cons_nat {G : List FVarId} {ρ : Env} (h : NatEnv G ρ) (x : FVarId) (m : Nat) :
    NatEnv (x :: G) ((x, .nat m) :: ρ) := by
  intro p hp
  by_cases hpx : p = x
  · subst hpx; exact ⟨m, Env.find?_cons_eq⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact absurd rfl hpx
    · obtain ⟨k, hk⟩ := h p hp
      exact ⟨k, by rw [Env.find?_cons_ne hpx]; exact hk⟩

theorem argVals_cons {ρ : Env} {a : Arg .pure} {as : List (Arg .pure)} {vs : List Val}
    (h : (a :: as).mapM (argVal ρ) = .ok vs) :
    ∃ v vs', argVal ρ a = .ok v ∧ as.mapM (argVal ρ) = .ok vs' ∧ vs = v :: vs' := by
  rw [List.mapM_cons] at h
  cases ha : argVal ρ a with
  | «ok» v =>
    rw [ha] at h
    cases has : as.mapM (argVal ρ) with
    | «ok» vs' =>
      rw [has] at h
      cases h
      exact ⟨v, vs', rfl, rfl, rfl⟩
    | stuck => rw [has] at h; cases h
    | timeout => rw [has] at h; cases h
  | stuck => rw [ha] at h; cases h
  | timeout => rw [ha] at h; cases h

theorem maskNat_of_B {G : List FVarId} {ρ : Env} (hG : NatEnv G ρ) :
    ∀ {mask : List Bool} {args : List (Arg .pure)} {vs : List Val},
      maskedB G mask args = true → args.mapM (argVal ρ) = .ok vs → MaskNat mask vs
  | [], [], vs, _, h => by
    simp only [List.mapM_nil] at h; cases h; exact ⟨rfl, fun _ _ h => by simp at h⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [maskedB] at h
  | b :: mask, a :: args, vs, h, hv => by
    obtain ⟨v, vs', ha, has, rfl⟩ := argVals_cons hv
    simp only [maskedB, List.length_cons, beq_iff_eq, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hl, hb, hrest⟩ := h
    have ih := maskNat_of_B hG (mask := mask) (args := args) (vs := vs')
      (by simp only [maskedB, Bool.and_eq_true, beq_iff_eq]; exact ⟨hl, hrest⟩) has
    refine ⟨by simp [ih.1], ?_⟩
    intro i w hm hw
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm hw
      subst hm hw
      rcases hb with hb | hb
      · cases hb
      · cases a with
        | fvar x =>
          simp only [argInB, List.contains_iff_mem] at hb
          obtain ⟨k, hk⟩ := hG x hb
          simp only [argVal, hk, Res.ofOption] at ha
          cases ha; exact ⟨k, rfl⟩
        | _ => simp [argInB] at hb
    | succ i => exact ih.2 i w (by simpa using hm) (by simpa using hw)

theorem bindParams_find_mask {ps : List FVarId} {mask : List Bool} {ws : List Val}
    (hnd : ps.Nodup) (hl : ps.length = mask.length) (hm : MaskNat mask ws) :
    NatEnv (maskG mask ps) (bindParams [] ps ws) := by
  intro p hp
  unfold maskG at hp
  obtain ⟨⟨q, b⟩, hmem, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hz, hb⟩ := List.mem_filter.mp hmem
  simp only at hb
  subst hb
  obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hz
  have hjp : j < ps.length := by simp at hj; omega
  have hjm : j < mask.length := by simp at hj; omega
  have hjw : j < ws.length := by rw [hm.1]; exact hjm
  have hz2 : (ps.zip mask)[j] = (ps[j]'hjp, mask[j]'hjm) := List.getElem_zip
  rw [hjz] at hz2
  simp only [Prod.mk.injEq] at hz2
  obtain ⟨k, hk⟩ := hm.2 j ws[j] (by rw [List.getElem?_eq_getElem hjm, ← hz2.2]) (by simp [hjw])
  refine ⟨k, ?_⟩
  unfold Env.find? bindParams
  rw [lk_bind_mem ps ws [] hnd j q ws[j] (by rw [List.getElem?_eq_getElem hjp, hz2.1])
    (by simp [hjw]), hk]

theorem sigOK_spec {S : Sig} {P : Prog} {F : Nat} (h : sigOKB S P F = true) {g : Name}
    {mask : List Bool} (hg : sigFind S g = some mask) :
    ∃ d body, P.ctor? g = none ∧ P.decl? g = some d ∧ d.value = .code body ∧
      d.params.size = mask.length ∧ 0 < mask.length ∧ (declParams d).Nodup ∧
      retNatB S F (maskG mask (declParams d)) body = true := by
  unfold sigFind at hg
  cases hf : S.find? (·.1 == g) with
  | none => rw [hf] at hg; cases hg
  | some gm =>
    rw [hf] at hg
    simp only [Option.map_some, Option.some.injEq] at hg
    have hm := List.mem_of_find?_eq_some hf
    have hn : gm.1 = g := by simpa using List.find?_some hf
    have := List.all_eq_true.mp h gm hm
    rw [hn, hg] at this
    split at this
    · rename_i d hc hd
      split at this
      · rename_i body hv
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
        exact ⟨d, body, hc, hd, hv, h1, h2, h3, h4⟩
      · cases this
    · cases this

/-! ## The induction on the clock -/

section
variable {S : Sig} {P : Prog} {F : Nat} (hsig : sigOKB S P F = true)
  (hz : P.ctor? ``Nat.zero = some (0, 0))
  (hs : ∀ w0 k w, constApp P k ``Nat.succ [w0] = .ok w → ∃ n, w0 = .nat n ∧ w = .nat (n + 1))
include hsig hz hs

omit hsig in
/-- The value of a `let` that `natLetB` accepts is a number, given the calls at smaller clocks. -/
theorem rt_let {n : Nat}
    (ih : ∀ m < n, ∀ g mask ws w, sigFind S g = some mask → MaskNat mask ws →
      constApp P m g ws = .ok w → ∃ k, w = .nat k)
    {ρ : Env} {G : List FVarId} {v : LetValue .pure} {w : Val} (hb : natLetB S G v = true)
    (hG : NatEnv G ρ) (h : evalLet P n ρ v = .ok w) : ∃ k, w = .nat k := by
  cases n with
  | zero => simp [evalLet] at h
  | succ n =>
    cases v with
    | lit l =>
      cases l with
      | nat k =>
        simp only [evalLet] at h
        injection h with h
        exact ⟨k, h.symm⟩
      | _ => simp [natLetB] at hb
    | const c us args hp =>
      rw [evalLet_const] at h
      cases hav : argVals ρ args with
      | stuck => rw [hav] at h; cases h
      | timeout => rw [hav] at h; cases h
      | «ok» vs =>
        rw [hav] at h
        change constApp P n c vs = .ok w at h
        simp only [natLetB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with (⟨rfl, he⟩ | ⟨rfl, ha⟩) | hb
        · have : args.toList = [] := by simpa using he
          unfold argVals at hav
          rw [this] at hav
          simp only [List.mapM_nil] at hav
          cases hav
          unfold constApp at h
          rw [hz] at h
          simp [mkCtor] at h
          exact ⟨0, h.symm⟩
        · revert ha
          unfold argVals at hav
          cases hl : args.toList with
          | nil => simp
          | cons a rest =>
            cases rest with
            | cons => simp
            | nil =>
              intro ha
              rw [hl] at hav
              obtain ⟨v0, vs', hv0, hvs, rfl⟩ := argVals_cons hav
              simp only [List.mapM_nil] at hvs
              cases hvs
              obtain ⟨k, -, rfl⟩ := hs v0 n w h
              exact ⟨k + 1, rfl⟩
        · cases hm : sigFind S c with
          | none => rw [hm] at hb; cases hb
          | some mask =>
            rw [hm] at hb
            exact ih n (Nat.lt_succ_self n) c mask vs w hm (maskNat_of_B hG hb hav) h
    | _ => simp [natLetB] at hb

theorem rt_main : ∀ n,
    (∀ f ρ G code w, retNatB S f G code = true → NatEnv G ρ → evalCode P n ρ code = .ok w →
      ∃ k, w = .nat k) ∧
    (∀ g mask ws w, sigFind S g = some mask → MaskNat mask ws → constApp P n g ws = .ok w →
      ∃ k, w = .nat k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hcode : ∀ f ρ G code w, retNatB S f G code = true → NatEnv G ρ →
        evalCode P n ρ code = .ok w → ∃ k, w = .nat k := by
      intro f ρ G code w hb hG h
      induction f generalizing n ρ G code w with
      | zero => simp [retNatB] at hb
      | succ f ihf =>
        cases n with
        | zero => simp [evalCode] at h
        | succ n =>
          cases code with
          | «return» x =>
            simp only [retNatB, List.contains_iff_mem] at hb
            simp only [evalCode] at h
            obtain ⟨k, hk⟩ := hG x hb
            rw [hk] at h; simp only [Res.ofOption] at h; cases h; exact ⟨k, rfl⟩
          | «let» d k =>
            simp only [retNatB] at hb
            simp only [evalCode] at h
            cases hl : evalLet P n ρ d.value with
            | stuck => rw [hl] at h; cases h
            | timeout => rw [hl] at h; cases h
            | «ok» v =>
              rw [hl] at h
              change evalCode P n ((d.fvarId, v) :: ρ) k = .ok w at h
              have ih' : ∀ m < n + 1, (∀ f ρ G code w, retNatB S f G code = true →
                  NatEnv G ρ → evalCode P m ρ code = .ok w → ∃ k, w = .nat k) ∧
                  (∀ g mask ws w, sigFind S g = some mask → MaskNat mask ws →
                    constApp P m g ws = .ok w → ∃ k, w = .nat k) := ih
              split at hb
              · rename_i hn
                obtain ⟨m, rfl⟩ := rt_let hz hs (n := n)
                  (fun m hm => (ih m (by omega)).2) hn hG hl
                exact ihf n (fun m hm => ih m (by omega)) _ _ _ _ hb
                  (natEnv_cons_nat hG _ m) h
              · exact ihf n (fun m hm => ih m (by omega)) _ _ _ _ hb (natEnv_cons hG _ v) h
          | cases cs =>
            simp only [retNatB, List.all_eq_true] at hb
            have ihn := fun m (hm : m < n) => ih m (by omega)
            simp only [evalCode] at h
            cases hd : ρ.find? cs.discr with
            | none => rw [hd] at h; cases h
            | some dv =>
              rw [hd] at h
              have hdn : cs.discr ∈ G → ∃ k, dv = .nat k := fun hm => by
                obtain ⟨k, hk⟩ := hG _ hm; rw [hd] at hk; cases hk; exact ⟨k, rfl⟩
              cases dv with
              | ctor ctor args =>
                simp only at h
                cases ha : LcnfProof.altFor cs.alts.toList ctor with
                | none => rw [ha] at h; cases h
                | some pc =>
                  obtain ⟨ps, code⟩ := pc
                  cases hpc : P.ctor? ctor with
                  | none => rw [ha, hpc] at h; cases h
                  | some npf =>
                    obtain ⟨np, nf⟩ := npf
                    rw [ha, hpc] at h
                    simp only at h
                    rw [evalCode_cases_bind] at h
                    have hdnF : (G.contains cs.discr) = false := by
                      cases hc : G.contains cs.discr
                      · rfl
                      · obtain ⟨k, hk⟩ := hdn (by simpa using hc); cases hk
                    rcases altFor_mem' ha with ⟨ps', info, hm, rfl⟩ | ⟨hm, rfl⟩
                    · have hb' := hb _ hm
                      simp only at hb'
                      refine ihf n ihn _ _ _ _ hb' (natEnv_altG hG _ _ _ _ ?_) h
                      intro h1; rw [hdnF] at h1; cases h1
                    · have hb' := hb _ hm
                      simp only at hb'
                      refine ihf n ihn _ _ _ _ hb' ?_ h
                      simpa [bindParams] using hG
              | nat m =>
                cases m with
                | zero =>
                  simp only at h
                  cases ha : LcnfProof.altFor cs.alts.toList ``Nat.zero with
                  | none => rw [ha] at h; cases h
                  | some pc =>
                    obtain ⟨ps, code⟩ := pc
                    rw [ha] at h
                    simp only at h
                    rcases altFor_mem' ha with ⟨ps', info, hm, rfl⟩ | ⟨hm, rfl⟩
                    · have hb' := hb _ hm
                      simp only at hb'
                      have := natEnv_altG hG (G.contains cs.discr) ``Nat.zero
                        (ps'.toList.map (·.fvarId)) [] (fun _ h => absurd h (by decide))
                      simp only [bindParams, List.zip_nil_right, List.reverse_nil,
                        List.nil_append] at this
                      exact ihf n ihn _ _ _ _ hb' this h
                    · exact ihf n ihn _ _ _ _ (hb _ hm) hG h
                | succ m =>
                  simp only at h
                  cases ha : LcnfProof.altFor cs.alts.toList ``Nat.succ with
                  | none => rw [ha] at h; cases h
                  | some pc =>
                    obtain ⟨ps, code⟩ := pc
                    rw [ha] at h
                    simp only at h
                    rcases altFor_mem' ha with ⟨ps', info, hm, rfl⟩ | ⟨hm, rfl⟩
                    · have hb' := hb _ hm
                      simp only at hb'
                      exact ihf n ihn _ _ _ _ hb'
                        (natEnv_altG hG _ _ _ _ fun _ _ y hy => ⟨m, rfl⟩) h
                    · have hb' := hb _ hm
                      simp only at hb'
                      refine ihf n ihn _ _ _ _ hb' ?_ h
                      simpa [bindParams] using hG
              | erased =>
                simp only at h
                cases ha : onlyAlt cs.alts.toList with
                | none => rw [ha] at h; cases h
                | some pc =>
                  obtain ⟨ps, code⟩ := pc
                  rw [ha] at h
                  simp only at h
                  have hdnF : (G.contains cs.discr) = false := by
                    cases hc : G.contains cs.discr
                    · rfl
                    · obtain ⟨k, hk⟩ := hdn (by simpa using hc); cases hk
                  rcases onlyAlt_mem ha with ⟨k', ps', info, hal, rfl⟩ | ⟨hal, rfl⟩
                  · have hb' := hb (.alt k' ps' code info) (by rw [hal]; simp)
                    simp only at hb'
                    refine ihf n ihn _ _ _ _ hb' (natEnv_altG hG _ _ _ _ ?_) h
                    intro h1; rw [hdnF] at h1; cases h1
                  · have hb' := hb (.default code) (by rw [hal]; simp)
                    simp only at hb'
                    refine ihf n ihn _ _ _ _ hb' ?_ h
                    simpa [bindParams] using hG
              | _ => simp only at h; cases h
          | _ => simp [retNatB] at hb
    refine ⟨hcode, ?_⟩
    intro g mask ws w hg hm h
    obtain ⟨d, body, hc, hd, hv, hsz, hpos, hnd, hb⟩ := sigOK_spec hsig hg
    unfold constApp at h
    rw [hc, hd] at h
    simp only [hv] at h
    have hne : d.params.isEmpty = false := by
      cases hpe : d.params.isEmpty
      · rfl
      · simp only [Array.isEmpty_iff] at hpe
        rw [hpe] at hsz; simp at hsz; omega
    rw [hne] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases n with
    | zero => simp [applyVal] at h
    | succ n =>
      have hwl : ws.length = d.params.size := by rw [hm.1, hsz]
      cases ws with
      | nil => simp at hwl; omega
      | cons w0 ws' =>
        simp only [applyVal, List.nil_append, hd, hv] at h
        have hlt : ¬ (w0 :: ws').length < d.params.size := by omega
        simp only [hlt, ↓reduceIte] at h
        cases hr : evalCode P n (bindParams [] (declParams d) ((w0 :: ws').take d.params.size)) body with
        | stuck => rw [hr] at h; cases h
        | timeout => rw [hr] at h; cases h
        | «ok» r =>
          rw [hr] at h
          have hdrop : (w0 :: ws').drop d.params.size = [] := by
            rw [List.drop_eq_nil_iff]; omega
          change applyVal P n r ((w0 :: ws').drop d.params.size) = .ok w at h
          rw [hdrop] at h
          cases n with
          | zero => simp [applyVal] at h
          | succ n =>
            simp only [applyVal] at h
            injection h with h
            subst h
            have htake : (w0 :: ws').take d.params.size = w0 :: ws' := by
              rw [List.take_eq_self_iff]; omega
            rw [htake] at hr
            have hpl : (declParams d).length = mask.length := by
              simp [declParams, hsz]
            exact (ih (n + 1) (by omega)).1 F _ _ body r hb
              (bindParams_find_mask hnd hpl hm) hr

/-- **A call of a declaration of the signature on numbers returns a number.** -/
theorem rt_call {g : Name} {mask : List Bool} {ws : List Val} {w : Val} {n : Nat}
    (hg : sigFind S g = some mask) (hm : MaskNat mask ws) (h : constApp P n g ws = .ok w) :
    ∃ k, w = .nat k :=
  (rt_main hsig hz hs n).2 g mask ws w hg hm h

end

/-- `NatDen`, decided. -/
def natDenB (N : List FVarId) : Den → Bool
  | .var p => N.contains p
  | .lit (.nat _) => true
  | .const c [] => c == ``Nat.zero
  | .const c [d] => c == ``Nat.succ && natDenB N d
  | _ => false

theorem natDen_of_B {N : List FVarId} : ∀ {d : Den}, natDenB N d = true → NatDen N d
  | .var p, h => .var (by simpa [natDenB] using h)
  | .lit (.nat n), _ => .lit n
  | .const c [], h => by
    simp only [natDenB, beq_iff_eq] at h; subst h; exact .zero
  | .const c [d], h => by
    simp only [natDenB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .succ (natDen_of_B h)
  | .const _ (_ :: _ :: _), h => by simp [natDenB] at h
  | .lit (.str _), h | .erased, h | .proj .., h | .app .., h | .clo .., h | .either .., h => by
    simp [natDenB] at h

/-- `RtNat`, decided (fuel `k`): a number denotation, or a call of a declaration of the signature
whose masked arguments pass, recursively. -/
def rtNatK (S : Sig) (N : List FVarId) : Nat → Den → Bool
  | 0, d => natDenB N d
  | k + 1, d => natDenB N d || match d with
    | .const g ds => match sigFind S g with
      | some mask => ds.length == mask.length &&
          (mask.zip ds).all fun bd => !bd.1 || rtNatK S N k bd.2
      | none => false
    | _ => false

/-- `RtNat`, decided, with nesting depth 4. -/
def rtNatB (S : Sig) (N : List FVarId) (d : Den) : Bool := rtNatK S N 4 d

theorem rtNat_of_K {σ : EvalEnv} {S : Sig} {P : Prog} {F : Nat} (hN : NatOK σ P)
    (hsig : sigOKB S P F = true) {N : List FVarId} {Γ : List (FVarId × LcnfProof.Total.RTy)} :
    ∀ (k : Nat) {d : Den}, rtNatK S N k d = true → RtNat P N Γ d
  | 0, d, h => fun ρ w hne _ hdw => natDen_val hN hne (natDen_of_B h) hdw
  | k + 1, d, h => by
    intro ρ w hne hty hdw
    simp only [rtNatK, Bool.or_eq_true] at h
    rcases h with h | h
    · exact natDen_val hN hne (natDen_of_B h) hdw
    · cases d with
      | const g ds =>
        cases hg : sigFind S g with
        | none => simp [hg] at h
        | some mask =>
          simp only [hg, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          obtain ⟨hl, hall⟩ := h
          cases hdw with
          | const hdl hc =>
            refine rt_call hsig hN.pzero hN.psucc hg ⟨?_, ?_⟩ hc
            · rw [← DenValL.length_eq hdl, hl]
            · intro i w' hm hw'
              have hi : i < ds.length := by
                have := (List.getElem?_eq_some_iff.mp hw').1
                rw [← DenValL.length_eq hdl] at this; exact this
              have him : i < mask.length := by rw [← hl]; exact hi
              have hb : (mask[i], ds[i]) ∈ mask.zip ds := by
                have := List.getElem_mem (l := mask.zip ds) (n := i) (by simp; omega)
                rw [List.getElem_zip] at this; exact this
              have hmi : mask[i] = true := by
                rw [List.getElem?_eq_getElem him] at hm; simpa using hm
              have hnd := hall _ hb
              simp only [hmi, Bool.not_true, Bool.false_or] at hnd
              obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdl (k := i) (d := ds[i]) (by simp [hi])
              rw [hw'] at hwj; cases hwj
              exact rtNat_of_K hN hsig k hnd ρ _ hne hty hdj
      | _ => simp at h

theorem rtNat_of_B {σ : EvalEnv} {S : Sig} {P : Prog} {F : Nat} (hN : NatOK σ P)
    (hsig : sigOKB S P F = true) {N : List FVarId} {Γ : List (FVarId × LcnfProof.Total.RTy)} {d : Den}
    (h : rtNatB S N d = true) : RtNat P N Γ d :=
  rtNat_of_K hN hsig 4 h

/-! ## The signature of a program -/

/-- One round: the entries whose code returns a number assuming the signature. -/
def sigStep (P : Prog) (F : Nat) (S : Sig) : Sig :=
  S.filter fun gm => match P.ctor? gm.1, P.decl? gm.1 with
    | none, some d => match d.value with
      | .code body => d.params.size == gm.2.length && 0 < gm.2.length &&
          decide (declParams d).Nodup && retNatB S F (maskG gm.2 (declParams d)) body
      | _ => false
    | _, _ => false

/-- The candidates: the declarations with parameters, the parameters of LCNF type `Nat`
masked. -/
def sigCands (P : Prog) (names : List Name) : Sig :=
  names.filterMap fun g => match P.decl? g with
    | some d =>
      if d.params.isEmpty then none
      else some (g, d.params.toList.map fun p => exprEqB p.type (.const ``Nat []))
    | none => none

/-- The signature: `k` rounds from the candidates. -/
def sigOf (P : Prog) (F : Nat) (names : List Name) : Nat → Sig
  | 0 => sigCands P names
  | k + 1 => sigStep P F (sigOf P F names k)

end Front.Lcnf.Check
