import PureVeir.Proof.RcFront.Prog
import PureVeir.Proof.Gate.UniqRun
import Hydropus.IO.Check

/-!
# The values of observations, from the front's λpure program to the program of the gate

* `ValObs P a v`: the value of an observation in a program of pure-veir. `SimObs`: a relation of values that calls of `main` and applications keep.
* `valObs_src`: a number of an observation of `ds` (`PureNum`) is its number in `progC (srcOf ds)`. Each step on the way has a relation that holds
  for closures: the wrappers (`wrap_sim`), the pass `nmP` (`uq_aux`), the functions that `main` reaches (`agree_aux`) and the bound
  erased arguments (`sub_aux`).
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs)
open E2E.NatW (wrapDs wcheck)

namespace Hydropus.IO

/-- The value of an observation in a program of pure-veir. -/
inductive ValObs (P : IProg) : Obs → IVal → Prop where
  | main {k v} : callDecl P k LcnfProof.PassB.mainName List.nil = .ok v → ValObs P .main v
  | num {n} : ValObs P (.num n) (.num n)
  | app {f x vf vx k v} : ValObs P f vf → ValObs P x vx → applyVal P k vf (List.cons vx List.nil) = .ok v → ValObs P (.app f x) v

/-- A relation of values that calls of `main` and applications keep. -/
structure SimObs (T : IVal → IVal → Prop) (P P' : IProg) : Prop where
  main : ∀ k v, callDecl P k LcnfProof.PassB.mainName List.nil = .ok v →
    ∃ m v', callDecl P' m LcnfProof.PassB.mainName List.nil = .ok v' ∧ T v v'
  app : ∀ k f f' x x' v, T f f' → T x x' → applyVal P k f (List.cons x List.nil) = .ok v →
    ∃ m v', applyVal P' m f' (List.cons x' List.nil) = .ok v' ∧ T v v'
  num : ∀ n, T (.num n) (.num n)

theorem SimObs.obs {T : IVal → IVal → Prop} {P P' : IProg} (S : SimObs T P P') {a : Obs} {v : IVal} (h : ValObs P a v) :
    ∃ v', ValObs P' a v' ∧ T v v' := by
  induction h with
  | main h => obtain ⟨m, v', e, hr⟩ := S.main _ _ h; exact ⟨v', .main e, hr⟩
  | num => exact ⟨_, .num, S.num _⟩
  | app _ _ h ihf ihx =>
    obtain ⟨f', hf, rf⟩ := ihf
    obtain ⟨x', hx, rx⟩ := ihx
    obtain ⟨m, v', e, hr⟩ := S.app _ _ _ _ _ _ rf rx h
    exact ⟨v', .app hf hx e, hr⟩

/-! ## Each step -/

/-- Programs that agree on the names that `main` reaches. -/
theorem simObs_agree {S : Name → Prop} {P P' : IProg} (h : Agree S P P') (hm : S LcnfProof.PassB.mainName) :
    SimObs (fun v v' => v' = v ∧ VIn S v) P P' where
  main k v e := by
    obtain ⟨h1, h2⟩ := (agree_aux h k).2.2.1 _ _ _ hm (by simp) e
    exact ⟨k, v, h1, rfl, h2⟩
  app k f f' x x' v hf hx e := by
    obtain ⟨rfl, hf⟩ := hf
    obtain ⟨rfl, hx⟩ := hx
    obtain ⟨h1, h2⟩ := (agree_aux h k).2.2.2 _ _ _ hf (by simpa using hx) e
    exact ⟨k, v, h1, rfl, h2⟩
  num n := ⟨rfl, .num n⟩

/-- **The pass `nmP`** on the front's program. No condition on `ds`. -/
theorem simObs_nm (ds : List (Decl .impure)) : SimObs Gate.VU (IProg.ofDeclsP ds) (IProg.ofDeclsP (Uniq.nmP ds)) := by
  have H := Gate.uq_aux (Q := IProg.ofDeclsP ds) (Q' := IProg.ofDeclsP (Uniq.nmP ds)) (Gate.nmP_decl ds) rfl fun f ar g hp => by
    simp only [IProg.ofDeclsP, primsP] at hp
    split at hp
    · exact Gate.gvu_impure hp
    · cases hp
  exact {
    main := fun k v e => (H k).2.2.1 _ _ _ _ .nil e
    app := fun k f f' x x' v hf hx e => (H k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) e
    num := .num }

/-- The program without the unreached functions, and with a variable for the erased arguments. -/
theorem simObs_sub {e : FVarId} {ds : List (Decl .impure)} {R : List Name} (h : (keep R ds).all (okD e) = true) :
    SimObs (VR e) (progC (keep R ds)) (progC (dsOf e R ds)) := by
  have hok : ∀ (f : Name) (d : Decl .impure), (progC (keep R ds)).decl? f = some d → okD e d = true := fun f d hd =>
    List.all_eq_true.1 h d (List.mem_of_find?_eq_some hd)
  have H := sub_aux (Q := progC (keep R ds)) (Q' := progC (dsOf e R ds)) (dsOf_decl (e := e)) rfl (primNum_progC _).rel hok
  exact {
    main := fun k _ e => by
      obtain ⟨v', h1, h2⟩ := (H k).2.2.1 _ _ _ _ .nil e
      exact ⟨_, v', h1, h2⟩
    app := fun k _ _ _ _ _ hf hx e => by
      obtain ⟨v', h1, h2⟩ := (H k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) e
      exact ⟨_, v', h1, h2⟩
    num := .num }

/-- The declarations of `ds` at the names in `R`. -/
theorem keep_decl {R : List Name} {ds : List (Decl .impure)} {f : Name} (hf : f ∈ R) :
    (progC ds).decl? f = (progC (keep R ds)).decl? f := by
  show ds.find? _ = (ds.filter _).find? _
  rw [List.find?_filter]
  congr 1
  funext d
  by_cases h : d.name = f
  · subst h; simp [hf]
  · simp [h]

/-- The builtins of the front's program are those of `progC` on the names that a checked program reaches. -/
theorem agree_front {e : FVarId} {root : Name} {ds : List (Decl .impure)} (h : srcB e root ds = true) :
    Agree (· ∈ reachD root ds) (IProg.ofDeclsP ds) (progC ds) := by
  obtain ⟨-, -, h3, -, h5⟩ := srcB_sound h
  have hA : Agree (· ∈ reachD root ds) (progFull ds) (progC ds) := agree_progC (fun _ _ => rfl) h5 h3
  have hp : ∀ f, f ∈ reachD root ds → (progC ds).decl? f = none → (IProg.ofDeclsP ds).prim? f = (progFull ds).prim? f := fun f hf hn => by
    simp only [IProg.ofDeclsP, primsP, natPrimsC_spec f (h3 f hf hn), ite_true, progFull]
  exact { decl := fun _ _ => rfl, prim := fun f hf hn => (hp f hf hn).trans (hA.prim f hf hn), closed := hA.closed,
          res := fun f hf hn ar g hg vs w hw => hA.res f hf hn ar g (by rw [← hp f hf hn]; exact hg) vs w hw }

/-- The functions that the root reaches agree with the whole program. -/
theorem agree_keep {e : FVarId} {root : Name} {ds : List (Decl .impure)} (h : srcB e root ds = true) :
    Agree (· ∈ reachD root ds) (progC ds) (progC (keep (reachD root ds) ds)) where
  decl _ hf := keep_decl hf
  prim _ _ _ := rfl
  closed := (srcB_sound h).2.2.2.2
  res f _ _ ar g hg vs w _ hw := by
    obtain ⟨-, m, rfl⟩ := primNum_progC ds f ar g hg vs w hw
    exact .num m

/-! ## The front's program -/

/-- The gate of the λpure program, with the parts that are used here. -/
theorem gate_parts {K : Kd} {ds : Array (Decl .impure)} (hk : Middle.Inline.Tag.rcCheckB K ds = true) :
    srcB eV LcnfProof.PassB.mainName (srcDs ds) = true ∧
      cntGate LcnfProof.PassB.mainName (Middle.RouteRR.RcR.cntR K ds) = true ∧
        fwdB (Middle.RouteRR.RcR.fuelR (Middle.RouteRR.RcR.cntR K ds)) (srcOf ds) (Middle.RouteRR.RcR.cntR K ds).dr
          (Middle.RouteRR.RcR.cntR K ds).ss = true := by
  have h0 := (Middle.RouteRR.RcR.rcCheckR0_parts hk).1
  simp only [rcCheckR, Bool.and_eq_true] at h0
  exact ⟨h0.1.1, h0.1.2, h0.2⟩

/-- **`main` is a function without parameters in the checked program.** -/
theorem main_params {K : Kd} {ds : Array (Decl .impure)} (hk : Middle.Inline.Tag.rcCheckB K ds = true) :
    ∃ d b, (progC (srcOf ds)).decl? LcnfProof.PassB.mainName = some d ∧ d.value = .code b ∧ d.params.size = 0 := by
  obtain ⟨h1, h2, h3⟩ := gate_parts hk
  obtain ⟨d, d', b, b', e1, e2, e3, -, -, e4, -⟩ := (fwdB_sound h3).decl _ (srcB_sound h1).2.2.2.1
  refine ⟨d, b, e1, e3, ?_⟩
  have G := (cntGate_sound h2).root_ar
  rw [← e4]
  unfold Live.Reu.arR at G
  simpa [IProg.arity?, e2] using G

/-- A number of an observation of the wrapped program is its number in the program of the gate. -/
theorem valObs_wrap {ds : Array (Decl .impure)} {a : Obs} {n : Nat} (hs : srcB eV LcnfProof.PassB.mainName (srcDs ds) = true)
    (h : ValObs (IProg.ofDeclsP (wrapDs ds)) a (.num n)) : ValObs (progC (srcOf ds)) a (.num n) := by
  have hm := (srcB_sound hs).1
  obtain ⟨_, h1, hv⟩ := (simObs_nm (wrapDs ds)).obs h
  cases hv
  obtain ⟨_, h2, rfl, -⟩ := (simObs_agree (agree_front hs) hm).obs h1
  obtain ⟨_, h3, rfl, -⟩ := (simObs_agree (agree_keep hs) hm).obs h2
  obtain ⟨_, h4, hv⟩ := (simObs_sub (srcB_sound hs).2.1).obs h3
  cases hv
  exact h4

/-- `main` has no parameters in the front's program. -/
theorem main_wrap {K : Kd} {ds : Array (Decl .impure)} (hk : Middle.Inline.Tag.rcCheckB K ds = true) {d : Decl .impure}
    (hd : (progC (wrapDs ds)).decl? LcnfProof.PassB.mainName = some d) : d.params.size = 0 := by
  obtain ⟨d₀, b, e, -, h0⟩ := main_params hk
  have hs := (gate_parts hk).1
  have e' : (progC (srcOf ds)).decl? LcnfProof.PassB.mainName = Option.map (subD eV) ((progC (srcDs ds)).decl? LcnfProof.PassB.mainName) := by
    exact (dsOf_decl _).trans (by rw [← keep_decl (srcB_sound hs).1])
  have e2 : (progC (srcDs ds)).decl? LcnfProof.PassB.mainName = some (Gate.nmD d) := (Gate.nmP_decl _ _).trans (by rw [hd]; rfl)
  rw [e', e2] at e
  cases e
  have hp : ∀ d₁ : Decl .impure, (subD eV d₁).params.size = d₁.params.size := fun d₁ => by unfold subD; split <;> rfl
  rw [hp, Gate.nmD, Gate.uqD_size, Gate.apD_params] at h0
  exact h0

/-- The value of an observation of the front's program, in the wrapped program. -/
theorem obs_wrap {K : Kd} {ds : Array (Decl .impure)} (hw : wcheck ds = true) (hk : Middle.Inline.Tag.rcCheckB K ds = true) {a : Obs}
    {v : LcnfProof.Impure.IVal} (h : PureObs (LcnfProof.PassB.N.progOfDecls ds) a v) :
    E2E.NatW.GoodV v ∧ ValObs (IProg.ofDeclsP (wrapDs ds)) a (E2E.NatW.tv v) := by
    induction h with
    | @main k v h =>
      unfold LcnfProof.Impure.evalDecl at h
      split at h
      · rename_i d hd
        have hp : d.params.size = 0 := main_wrap (d := E2E.NatW.wrapDecl d) hk (E2E.NatW.decl_QW hd)
        split at h
        · rename_i body hv
          rw [ite_eq_left (by simpa using hp)] at h
          have h' : LcnfProof.Impure.callDecl (LcnfProof.PassB.N.progOfDecls ds) (k + 1) LcnfProof.PassB.mainName List.nil = .ok v := by
            simp only [LcnfProof.Impure.callDecl, hd, hv, hp]
            simpa [LcnfProof.Impure.declParams, LcnfProof.Impure.bindParams] using h
          obtain ⟨h1, -, m, h2⟩ := (E2E.NatW.wrap_sim hw (k + 1)).2.2.1 _ _ _ (by decide +kernel) (by simp) h'
          exact ⟨h1, .main h2⟩
        · cases h
      · cases h
    | num => exact ⟨.num _, by rw [E2E.NatW.tv_num]; exact .num⟩
    | @app _ _ _ _ k _ _ _ h ihf ihx =>
      obtain ⟨g1, h1⟩ := ihf
      obtain ⟨g2, h2⟩ := ihx
      obtain ⟨g3, m, h3⟩ := (E2E.NatW.wrap_sim hw k).2.2.2 _ _ _ g1 (by simpa using g2) h
      exact ⟨g3, .app h1 h2 h3⟩

/-- **A number of an observation of the front's program is its number in the program of the gate.** -/
theorem valObs_src {K : Kd} {ds : Array (Decl .impure)} (hw : wcheck ds = true) (hk : Middle.Inline.Tag.rcCheckB K ds = true) {a : Obs} {n : Nat}
    (h : PureNum ds a n) : ValObs (progC (srcOf ds)) a (.num n) := by
  have h1 := (obs_wrap hw hk h).2
  rw [E2E.NatW.tv_num] at h1
  exact valObs_wrap (gate_parts hk).1 h1

end Hydropus.IO
