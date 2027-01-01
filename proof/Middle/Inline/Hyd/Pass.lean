import Middle.Inline.Hyd.Defs
import Middle.Inline.Hyd.Div
import Middle.Inline.KcSim

/-!
# The checked optimiser

* `acceptDs_eval`, `acceptDs_div`: one checked round, **for every proposal** and every table of builtins.
* `optSteps_ind`: what holds after every checked step holds after the passes of the optimiser. `optDs_eval`, `optDs_div`: the optimiser.
* `hydDs o ds`: the shrink reducer and then the rounds; `ds`, if the result fails `wcheck`. `hydDs_num`, `hydDs_wcheck`: it keeps the number
  that the program returns, and `wcheck`. This is what the end theorems with reference counting ask for.
-/

open Lean Lean.Compiler.LCNF
open Pipeline E2E.NatE2E

namespace Middle.Inline.Hyd

open LcnfProof.Impure
open Middle.M4 (Prims progP)

/-! ## One checked round -/

theorem pairP_all_length : ∀ {ps : List FVarId} {qs : List (Param .impure)} {σ : Sub} {B : List FVarId}
    {r : List Bool × Sub × List FVarId}, pairP true ps qs σ B = some r → ps.length = qs.length
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h => by simp [pairP] at h
  | _ :: _, [], _, _, _, h => by simp [pairP] at h
  | p :: ps, q :: qs, σ, B, r, h => by
    simp only [pairP, Bool.true_or, ite_true] at h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨r', h, _⟩ := h
      simp [pairP_all_length h]

theorem chkDecl_size {P : IProg} {g : Nat} {d d' : Decl .impure} (h : chkDecl P g d d' = true) :
    d'.params.size = d.params.size := by
  unfold chkDecl at h
  split at h
  · split at h
    · rename_i hp
      simpa [declParams] using (pairP_all_length hp).symm
    · cases h
  · cases h

theorem accept_name (P : IProg) (g : Nat) (prop : Option (Decl .impure)) (d : Decl .impure) :
    (accept P g prop d).name = d.name := by
  unfold accept
  split
  · split <;> rfl
  · rfl

theorem accept_ok (P : IProg) (g : Nat) (prop : Option (Decl .impure)) (d : Decl .impure) :
    (accept P g prop d).params.size = d.params.size ∧
      (accept P g prop d = d ∨ ∃ i, chkDecl P i d (accept P g prop d) = true) := by
  cases prop with
  | none => exact ⟨rfl, .inl rfl⟩
  | some d' =>
    by_cases h : chkDecl P g d (withBody d d') = true
    · simp only [accept, h, ite_true]
      exact ⟨chkDecl_size h, .inr ⟨g, h⟩⟩
    · simp only [accept, h]
      exact ⟨rfl, .inl rfl⟩

/-- **A checked round gives a program that the simulation accepts**, for every proposal. -/
theorem acceptDs_ok (pr : Prims) (g : Nat) (prop : Name → Option (Decl .impure)) (ds : Array (Decl .impure)) :
    ProgOK (progP pr ds) (progP pr (acceptDs pr g prop ds)) := by
  have hf : ∀ f, (progP pr (acceptDs pr g prop ds)).decl? f =
      ((progP pr ds).decl? f).map fun d => accept (progP pr ds) (fuelOf g d) (prop d.name) d := by
    intro f
    simp only [progP, acceptDs, Array.find?_map]
    congr 1
    congr 1
    funext d
    simp only [Function.comp, accept_name]
  refine ⟨rfl, fun f h => by rw [hf, h]; rfl, fun f d h => ?_⟩
  obtain ⟨h1, h2⟩ := accept_ok (progP pr ds) (fuelOf g d) (prop d.name) d
  exact ⟨_, by rw [hf, h]; rfl, h1, h2⟩

/-- **One checked round keeps the value**, for every proposal and every table of builtins. -/
theorem acceptDs_eval {pr : Prims} {g : Nat} {prop : Name → Option (Decl .impure)} {ds : Array (Decl .impure)} {f : Name}
    {v : IVal} (h : ∃ n, evalDecl (progP pr ds) n f = .ok v) : ∃ n, evalDecl (progP pr (acceptDs pr g prop ds)) n f = .ok v := by
  obtain ⟨n, h⟩ := h
  exact evalDecl_ok (acceptDs_ok pr g prop ds) h

/-- **One checked round keeps divergence**, for every proposal and every table of builtins. -/
theorem acceptDs_div {pr : Prims} {g : Nat} {prop : Name → Option (Decl .impure)} {ds : Array (Decl .impure)} {f : Name}
    (h : ∀ n, evalDecl (progP pr ds) n f = .timeout) : ∀ n, evalDecl (progP pr (acceptDs pr g prop ds)) n f = .timeout :=
  evalDecl_div (acceptDs_ok pr g prop ds) h

/-! ## The passes, one after the other -/

section
variable {step : Opt.Opts → Array (Decl .impure) → Array (Decl .impure)} {M : Array (Decl .impure) → Prop}

theorem simplify1_ind (h : ∀ o ds, M ds → M (step o ds)) (o : Opt.Opts) {ds : Array (Decl .impure)} (hd : M ds) : M (simplify1 step o ds) :=
  h _ _ (h _ _ (h _ _ hd))

/-- **What every step keeps, the passes keep.** -/
theorem simplifyN_ind (h : ∀ o ds, M ds → M (step o ds)) (o : Opt.Opts) (root : Name) :
    ∀ (n : Nat) {ds : Array (Decl .impure)}, M ds → M (simplifyN step o root n ds)
  | 0, _, hd => hd
  | n + 1, ds, hd => by
    unfold simplifyN
    dsimp only
    split
    · exact simplify1_ind h o hd
    · exact simplifyN_ind h o root n (simplify1_ind h o hd)

/-- **What every step keeps, the optimiser before `selftail` keeps.** -/
theorem optSteps_ind (h : ∀ o ds, M ds → M (step o ds)) (o : Opt.Opts) (root : Name) {ds : Array (Decl .impure)} (hd : M ds) :
    M (optSteps step o root ds) := by
  have h' := simplifyN_ind h o root o.rounds hd
  unfold optSteps shareN
  split
  · exact h _ _ (h _ _ (h _ _ h'))
  · exact h'

end

/-- **The optimiser keeps the value of the program.** -/
theorem optRounds_eval {o : Opt.Opts} {ds : Array (Decl .impure)} {v : IVal} (h : PureNL.Eval ds v) :
    PureNL.Eval (optRounds o ds) v :=
  acceptDs_eval (optSteps_ind (M := fun ds => PureNL.Eval ds v) (fun _ _ h => acceptDs_eval h) _ _ h)

theorem optRounds_div {o : Opt.Opts} {ds : Array (Decl .impure)} (h : PureNL.Diverges ds) :
    PureNL.Diverges (optRounds o ds) :=
  acceptDs_div (optSteps_ind (M := PureNL.Diverges) (fun _ _ h => acceptDs_div h) _ _ h)

theorem optDs_eval {o : Opt.Opts} {ds : Array (Decl .impure)} {v : IVal} (h : PureNL.Eval ds v) :
    PureNL.Eval (optDs o ds) v := by
  unfold optDs
  dsimp only
  split
  · exact optRounds_eval h
  · exact h

theorem optDs_div {o : Opt.Opts} {ds : Array (Decl .impure)} (h : PureNL.Diverges ds) : PureNL.Diverges (optDs o ds) := by
  unfold optDs
  dsimp only
  split
  · exact optRounds_div h
  · exact h

theorem optDs_wcheck {o : Opt.Opts} {ds : Array (Decl .impure)} (h : E2E.NatW.wcheck ds = true) :
    E2E.NatW.wcheck (optDs o ds) = true := by
  unfold optDs
  dsimp only
  split
  · assumption
  · exact h

/-! ## With the shrink reducer, before the reference counting -/

/-- **The stage of the driver between λpure and the reference counting**: the shrink reducer and the checked rounds. -/
def hydDs (o : Opt.Opts) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let ds' := optRounds o (shrinkDs ds)
  if E2E.NatW.wcheck ds' then ds' else ds

/-- The shrink reducer (known constructors, then dead lets) keeps a number. -/
theorem shrinkDs_num {ds : Array (Decl .impure)} {n : Nat} (h : PureNL.Eval ds (.num n)) :
    PureNL.Eval (shrinkDs ds) (.num n) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨w, e, hr⟩ := kcDs_evalDecl Middle.M4.natPrimsB_num (pr := Middle.M4.PB) hk
  obtain rfl : w = .num n := by cases hr; rfl
  obtain ⟨w', e', hr'⟩ := Middle.M4.Dead.deadDs_evalDecl Middle.M4.natPrimsB_num (pr := Middle.M4.PB) e
  obtain rfl : w' = .num n := by cases hr'; rfl
  exact ⟨_, e'⟩

/-- **The stage keeps the number that the program returns.** -/
theorem hydDs_num {o : Opt.Opts} {ds : Array (Decl .impure)} {n : Nat} (h : PureNL.Eval ds (.num n)) :
    PureNL.Eval (hydDs o ds) (.num n) := by
  unfold hydDs
  dsimp only
  split
  · exact optRounds_eval (shrinkDs_num h)
  · exact h

theorem hydDs_wcheck {o : Opt.Opts} {ds : Array (Decl .impure)} (h : E2E.NatW.wcheck ds = true) :
    E2E.NatW.wcheck (hydDs o ds) = true := by
  unfold hydDs
  dsimp only
  split
  · assumption
  · exact h

end Middle.Inline.Hyd
