import Hydropus.IO.ReturnsText
import Hydropus.IO.ReturnsPrim
import PureVeir.Proof.RcFrontRT.ApplyRule
import PureVeir.Proof.RcFrontRT.PapLim

/-!
# Code that builds and applies closures returns within its cost

The simulation of `RcFrontRT/{OwnDeriv,Join}.lean` gives a closure the price `2^64`. Here `pap` costs the bytes of its object, and an application costs
what `pg_apply_1` requests and the run of the function in the closure, as in `CostObs`.

* **`sim_own`**: checked code that evaluates returns within its cost. An unknown function is known at the run: the value of the variable is `pap g us`
  with `g ∈ Cs`, and the call of `g` has less fuel.
* **`specX_one`**: the declarations of a checked program and the applications of its closures, if each closure lacks exactly one argument (`oneB`).

A call of a reuse function costs the bytes of a new object, whether it allocates or not (`xR ss`). A cell that a closure has captured is shared, so its reset
does not take it; the rules of the tokens of `RcFrontRT/RulesT.lean` cover both cases.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Impure PureVeir.Proof
open PureVeir.Proof.RcMain (TEnv LetOK bind_ok_inv let_inv applyVal_pap1)
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcMain.Free.Reu (altRB altRB_inc altRB_dec altRB_cases altRB_jp altRB_initK CntR)
open PureVeir.Proof.RcMain.Live.Reu (Sp OSyn spOf stepZ rdV JCtx crJ entJ ownJ tokJ entJ_cons CValP VTy TypR letOK_valR cval_own stepO_ty hYΓ_params)
open PureVeir.Proof.RcMain.Live.Bor (pfT takeL_sound rdB stepO lbC lbC_le initK argsVars_eq rdB_mono Dom)
open Hydropus.IO (frameB stepsB bytesCode bytesLet bytesApply bytesCall bytes_mono bytesCall_det Cl NoClo noCloC noCloL noCloC_alt oneCl oneB PrimCost)

namespace PureVeir.Proof.RcRet.Tok

attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
set_option linter.concreteInstances false

/-! ## Costs -/

-- The price of the primitives, and the extra bytes of a call.
variable [PrimCost] (xt : Name → List IVal → Nat)

/-- The cost of a code. -/
def bC (P : IProg) (n : Nat) (ρ : IEnv) (c : Code .impure) : Bud := ⟨costCode P n ρ c, bytesCode xt P n ρ c⟩

/-- The cost of a `let`. -/
def bL (P : IProg) (n : Nat) (ρ : IEnv) (d : LetDecl .impure) : Bud := ⟨costLet P n ρ d, bytesLet xt P n ρ d.value⟩

open Classical in
/-- The cost of a call that returns, at any fuel. -/
noncomputable def bX (P : IProg) (f : Name) (vs : List IVal) : Bud :=
  if h : ∃ n w, callDecl P n f vs = .ok w then ⟨costCall P h.choose f vs, bytesCall xt P h.choose f vs⟩ else 0

open Classical in
/-- The cost of a body that returns, at any fuel. -/
noncomputable def bJ (P : IProg) (ρ : IEnv) (c : Code .impure) : Bud := if h : ∃ n w, evalCode P n ρ c = .ok w then bC xt P h.choose ρ c else 0

section
variable {xt} {P : IProg} {n m : Nat} {ρ : IEnv} {c k : Code .impure} {v w : IVal}

theorem bX_eq {f : Name} {vs : List IVal} (h : callDecl P n f vs = .ok w) : bX xt P f vs = ⟨costCall P n f vs, bytesCall xt P n f vs⟩ := by
  have he : ∃ n w, callDecl P n f vs = .ok w := ⟨n, w, h⟩
  obtain ⟨w', h'⟩ := he.choose_spec
  rw [bX, dite_eq_left he, bytesCall_det h' h, costCall_eq_costF P (by rw [h']; simp), costCall_eq_costF P (by rw [h]; simp)]

/-- A call that returns costs its extra bytes. -/
theorem bX_ge {f : Name} {vs : List IVal} (h : callDecl P n f vs = .ok w) : xt f vs ≤ (bX xt P f vs).b := by
  rw [bX_eq h]
  cases n with
  | zero => simp [callDecl] at h
  | succ n => simp only [bytesCall]; omega

/-- The value and the cost of a code do not depend on the fuel. -/
theorem ev_det (h : evalCode P n ρ c = .ok v) (h' : evalCode P m ρ c = .ok w) : v = w ∧ bC xt P n ρ c = bC xt P m ρ c := by
  have h1 := evalCode_mono P h (by simp) (Nat.le_max_left n m)
  rw [evalCode_mono P h' (by simp) (Nat.le_max_right n m)] at h1
  cases h1
  simp only [bC, ← costCode_mono P (show evalCode P n ρ c ≠ .timeout by rw [h]; simp) (Nat.le_max_left n m),
    ← costCode_mono P (show evalCode P m ρ c ≠ .timeout by rw [h']; simp) (Nat.le_max_right n m),
    (bytes_mono xt P n _ (Nat.le_max_left n m)).1 ρ c _ h, (bytes_mono xt P m _ (Nat.le_max_right n m)).1 ρ c _ h', true_and]

theorem bJ_eq (h : evalCode P n ρ c = .ok w) : bJ xt P ρ c = bC xt P n ρ c := by
  have he : ∃ n w, evalCode P n ρ c = .ok w := ⟨n, w, h⟩
  rw [bJ, dite_eq_left he, (ev_det he.choose_spec.choose_spec h).2]

theorem fuel_pos (h : evalCode P n ρ c = .ok w) : ∃ k, n = k + 1 := by
  cases n with
  | zero => simp [evalCode] at h
  | succ k => exact ⟨k, rfl⟩

/-- The value of a `let`, its continuation, and the cost of the two. -/
theorem let_invX {d : LetDecl .impure} (he : evalCode P n ρ (.let d k) = .ok w) : ∃ n' v, evalLet P (n' + 1) ρ d.value = .ok v ∧
    evalCode P (n' + 1) ((d.fvarId, v) :: ρ) k = .ok w ∧ bC xt P n ρ (.let d k) = bL xt P (n' + 1) ρ d + bC xt P (n' + 1) ((d.fvarId, v) :: ρ) k ∧
    n = n' + 2 := by
  obtain ⟨n', v, h1, h2, h3, rfl⟩ := let_inv he
  exact ⟨n', v, h1, h2, by simp only [bC, bL, h3, bytesCode, h1]; rfl, rfl⟩

theorem initK_invX {lv : LetValue .impure} {y : FVarId} (h : evalCode P n ρ (initK lv y k) = .ok w) :
    ∃ n', n' ≤ n ∧ evalCode P n' ρ k = .ok w ∧ bC xt P n' ρ k = bC xt P n ρ (initK lv y k) := by
  unfold initK at h ⊢
  split at h
  · obtain ⟨n, rfl⟩ := fuel_pos h
    simp only [RC.mkInit, evalCode] at h
    exact ⟨n, Nat.le_succ n, h, by simp only [RC.mkInit, bC, costCode, bytesCode]⟩
  · exact ⟨n, Nat.le_refl n, h, rfl⟩

theorem cases_invX {cs : Cases .impure} (he : evalCode P (n + 1) ρ (.cases cs) = .ok w) : ∃ v t code, ρ.find? cs.discr = some v ∧ tagOf v = some t ∧
    altForTag cs.alts.toList t = some code ∧ evalCode P n ρ code = .ok w ∧ bC xt P (n + 1) ρ (.cases cs) = bC xt P n ρ code := by
  simp only [evalCode] at he
  split at he <;> try cases he
  rename_i t ht
  split at he <;> try cases he
  rename_i code hc
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 ht
  exact ⟨v, t, code, hv, h, hc, he, by simp only [bC, costCode, bytesCode, ht, hc]⟩
end

/-! ## The callees -/

/-- The call returns with a fuel below `N`, on values of the fragment. -/
def PreX [Cl] (P : IProg) (Cs : List Name) (ar : Name → Nat) (N : Nat) (f : Name) (vs : List IVal) : Prop :=
  (∃ n w, n < N ∧ callDecl P n f vs = .ok w) ∧ ∀ v ∈ vs, CValP Cs ar v ∧ NoClo v

/-- The budget of an application that gives the last argument is its cost. -/
theorem app_full {xt : Name → List IVal → Nat} {P : IProg} {n : Nat} {g : Name} {us : List IVal} {x v : IVal}
    (har : P.arity? g = some (us.length + 1)) (hc : callDecl P n g (us ++ [x]) = .ok v) :
    appBud (bX xt P g) (.pap g us) x = ⟨costApply1 P (n + 1) (.pap g us) x, bytesApply xt P (n + 1) (.pap g us) (.cons x .nil)⟩ := by
  have ht : (us ++ [x]).take (us.length + 1) = us ++ [x] := List.take_of_length_le (by simp)
  have hd : (us ++ [x]).drop (us.length + 1) = .nil := List.drop_of_length_le (by simp)
  have h0 : ∀ r, bytesApply xt P n r .nil = 0 := fun r => by cases n <;> simp [bytesApply]
  simp [appBud, bX_eq hc, costApply1, bytesApply, stepsB, har, ht, hd, hc, h0, Bud.eq_iff, Bud.add_r, Bud.add_b, frameB]

/-- The cost of an application that leaves a closure: a reference to each captured argument, and the new object. -/
def partBud : IVal → IVal → Bud
  | .pap _ us, _ => ⟨us.length, Hydropus.IO.closB (us.length + 1)⟩
  | _, _ => 0

/-- The structure lemmas on `InvP` have this count as a parameter; at the fuel 0 it is not used. -/
local instance noXB : XtraB := ⟨fun _ _ => 0⟩

/-- Some syntactic lemmas have this parameter, which they do not use. -/
local instance liveSim : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

section
variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB] [Lm : LimB] {xt : Name → List IVal → Nat}

/-- **What the code needs from its callees**, for calls that return with a fuel below `N`. An application is priced by the function in the closure. `part` is
the application that leaves a closure. -/
structure SpecX [Cl] (xt : Name → List IVal → Nat) (R : RtCtx) (Pg : IProg) (F : Name → List Bool) (call : CallOracle) (Cs Bs : List Name)
    (sp : Name → Option Sp) (ar : Name → Nat) (N : Nat) (S : List ByteArray) : Prop where
  calls : ∀ f fd ps, SigT Pg f fd ps .obj → sp f = none → CallSpecS S R Pg call f (F f) (bX xt Pg f) (PreX Pg Cs ar N f)
  resets : ∀ f n M, sp f = some (.reset n M) → ResetSpecC call f n M
  reuses : ∀ f t n, sp f = some (.reuse t n) → ReuseSpecC R call f t n
  bytes : ∀ f t n, sp f = some (.reuse t n) → ∀ vs, cell (ctorBytes n 0 0) ≤ xt f vs
  app : ∀ g ∈ Cs, ApplySpecT Lm R Pg call (appBud (bX xt Pg g))
    (fun vc vx => ∃ us, vc = .pap g us ∧ us.length + 1 = ar g ∧ PreX Pg Cs ar N g (us ++ [vx])) S
  part : ∀ g ∈ Cs, ApplySpecT Lm R Pg call partBud
    (fun vc vx => ∃ us, vc = .pap g us ∧ Cl.clo g us.length ∧ us.length + 1 < ar g ∧ (∀ u ∈ us, CValP Cs ar u) ∧ CValP Cs ar vx) S
  prims : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecA (PrimCost.b f) R Pg call f ps rt
  clo : ∀ g ∈ Cs, R.cloSym g = sym (mangle (nameStr g) ++ "._clo") ∧ R.arity g = ar g ∧ ar g < 2 ^ 16
  syms : ∀ g ∈ Cs, R.cloSym g ∈ S
  types : TypR Pg F Cs Bs sp ar

section
variable [BorB] {Φ : List MBlock → Prop} {R : RtCtx} [NoKinds R] {Pg : IProg} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv} {O O' V : List FVarId}
  {W W' : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {Tx : List Nat} {B : Bud} {Q : RuntimeValue → MemoryState → Prop} {g : GenM Unit}

omit [NoKinds R] in
/-- The facts on the projections may be forgotten. -/
theorem noZ (h : CTripleJ ctx T call Φ g (CntPreE R M env ρ O V W Tx B) Q) : CTripleJ ctx T call Φ g (CntPreZ R M env ρ O V W Z Tx B) Q :=
  CTripleJ.conseq h (fun _ _ _ _ h => h.drop) (fun _ _ h => h)

/-- The order of the owned variables and of the tokens does not matter, and a rule for each universe of counted objects is enough. -/
theorem toP (hp : O.Perm O') (h : ∀ U, CTripleJ ctx T call Φ g (CntPre R M U env ρ O' V W' Tx B) Q) (hw : W.Perm W' := by exact .refl _) :
    CTripleJ ctx T call Φ g (CntPreE R M env ρ O V W Tx B) Q :=
  CTripleJ.conseq (CTripleJ.liftU h) (fun _ _ _ _ ⟨U, h1, h2⟩ => ⟨U, h1, (h2.perm hp).permW hw⟩) (fun _ _ h => h)

/-- A readable variable is owned or accessible, after an access when it is borrowed. -/
theorem read_of (hTx : ∀ a ∈ BorB.T0, a ∈ Tx) {x : FVarId} (h : rdB BorB.Y O V x = true) {q : String} {v : IVal}
    (hq : env.vars[x]? = some (q, .obj)) (hv : ρ.find? x = some v) (hfc : IVal.FirstClass v)
    (hc : ∀ V', (∀ z ∈ V, z ∈ V') → (∀ z ∈ V', z ∈ V ∨ z = x) → (x ∈ O ∨ x ∈ V') →
      CTripleJ ctx T call Φ g (CntPreE R M env ρ O V' W Tx B) Q) : CTripleJ ctx T call Φ g (CntPreE R M env ρ O V W Tx B) Q := by
  simp only [rdB, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · exact hc V (fun _ h => h) (fun _ h => .inl h) (.inl h)
  · exact hc V (fun _ h => h) (fun _ h => .inl h) (.inr h)
  · exact CTripleJ.conseq (hc (x :: V) (fun _ h => List.mem_cons_of_mem _ h) (fun z hz => (List.mem_cons.1 hz).symm) (.inr List.mem_cons_self))
      (fun _ _ _ _ ⟨U, hnb, hinv⟩ => ⟨U, hnb, hinv.access hTx h hq hv hfc⟩) (fun _ _ h => h)

omit [NoKinds R] in
theorem toU (h : CTripleJ ctx T call Φ g (CntPreE R M env ρ O V W Tx B) Q) (U : List CEnt) :
    CTripleJ ctx T call Φ g (CntPre R M U env ρ O V W Tx B) Q := CTripleJ.conseq h (fun _ _ _ _ h => ⟨U, h⟩) (fun _ _ h => h)

omit [NoKinds R] in
/-- The alternatives of `cases`: only the one that is taken has a precondition that holds. -/
theorem alts_of {U : List CEnt} {cs : Cases .impure} {code : Code .impure}
    (h : CTripleJ ctx T call Φ (genCode env code) (CntPreE R M env ρ O V W Tx B) Q) (j : Nat) (hj : j < cs.alts.size) :
    CTripleJ ctx T call Φ (genCode env cs.alts[j].getCode)
      (fun bs n regs m => CntPre R M U env ρ O V W Tx B bs n regs m ∧ cs.alts[j].getCode = code) Q := by
  by_cases hj0 : cs.alts[j].getCode = code
  · rw [hj0]
    exact CTripleJ.conseq (CTripleJ.frameStatic (code = code) h) (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) (fun _ _ h => h.1)
  · exact CTripleJ.conseq (CTripleJ.of_CTriple (genCode_struct _ env _)) (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
end

omit [NumM] [LiveB] Lm in
theorem stepO_nY {Pg : IProg} {F : Name → List Bool} {Cs Bs : List Name} {Γ : TEnv} {Y O V : List FVarId} {y : FVarId} {v : LetValue .impure} {t : RTy}
    {r : List FVarId × List FVarId × Nat} (hl : RcMain.LetOK Pg (pfT Pg) Cs Bs Γ v t) (h : stepO Pg F Y O V y v t = some r) :
    (∃ i x, v = .oproj i x) ∨ y ∉ Y := by
  by_cases hy : y ∈ Y
  · cases hl with
    | oproj i x => exact .inl ⟨i, x, rfl⟩
    | _ => simp [stepO, hy] at h
  · exact .inr hy

/-- Each join point in scope is an entry of `Js` that accepts a jump that returns with a fuel of at most `N`, within the cost of the body and
    the units that the join point reserves. -/
def JpsX [Cl] (xt : Name → List IVal → Nat) (P : IProg) (Cs : List Name) (ar : Name → Nat) (N : Nat) (K : JCtx) (Js : List JpR)
    (env : Compiler.Env) (ρ : IEnv) : Prop :=
  ∀ j ρ₁ xs b, ρ.find? j = some (.jp ρ₁ xs b) → ∃ s ∈ Js, JOk P Cs ar 0 K env ρ s j ρ₁ xs b ∧
    ∀ vs, (∀ v ∈ vs, CValP Cs ar v ∧ NoClo v) → xs.length = vs.length → (∃ m w, m ≤ N ∧ evalCode P m (bindParams ρ₁ xs vs) b = .ok w) →
      s.Pre vs ∧ s.Bj vs ≤ bJ xt P (bindParams ρ₁ xs vs) b + (((crJ K j).length : Nat) : Bud)

section
variable [Cl] {xt : Name → List IVal → Nat} {P : IProg} {Cs : List Name} {ar : Name → Nat} {N : Nat} {K : JCtx} {Js : List JpR} {Γ : TEnv}
  {env : Compiler.Env} {ρ : IEnv}

omit [NumM] [LiveB] Lm in
/-- The join points after `let y`. -/
theorem JpsX.insert (hj : JpsX xt P Cs ar N K Js env ρ) (h : InvP P Cs ar 0 K Js Γ env ρ ρ) {y : FVarId} {t : RTy} {v : IVal}
    (hy : Γ.find y = none) (hv : VTy Cs ar t v) {r : String} {env' : Compiler.Env} (h1 : env'.vars = env.vars.insert y (r, t))
    (h2 : env'.jps = env.jps) : JpsX xt P Cs ar N K Js env' ((y, v) :: ρ) := by
  have hne : ∀ z e, env.vars[z]? = some e → (y == z) = false := fun z e hz => beq_false_of_ne fun hyz => by
    subst hyz; rw [h.none hy] at hz; cases hz
  intro j ρ₁ xs b hx
  rw [IEnv.find?_cons] at hx
  split at hx
  · cases hx; exact hv.firstClass.elim
  · rename_i hb
    have hb' : (y == j) = false := by simpa using hb
    obtain ⟨s, hs, hok, hp⟩ := hj j ρ₁ xs b hx
    exact ⟨s, hs, hok.step (fun z e hz => by rw [h1, Std.HashMap.getElem?_insert, hne z e hz]; exact hz)
      (fun z e hz => by rw [IEnv.find?_cons, hne z e hz]; rfl) (by rw [IEnv.find?_cons, hb']; rfl) (by rw [h2]) rfl, hp⟩

omit [NumM] [LiveB] Lm in
/-- The join points in the body of a join point: object parameters bound. -/
theorem JpsX.params : ∀ (pl : List (Param .impure)) (names : List String) (ts : List RTy) (vs : List IVal) {Γ : TEnv} {env : Compiler.Env}
    {ρ : IEnv}, JpsX xt P Cs ar N K Js env ρ → InvP P Cs ar 0 K Js Γ env ρ ρ → names.length = pl.length → ts.length = pl.length →
    vs.length = pl.length → (pl.map (·.fvarId)).Nodup → (∀ p ∈ pl.map (·.fvarId), Γ.find p = none) → (∀ t ∈ ts, t = .obj) →
    (∀ v ∈ vs, CValP Cs ar v) →
    JpsX xt P Cs ar N K Js { env with vars := foldVars (pl.zip (names.zip ts)) env.vars } (bindParams ρ (pl.map (·.fvarId)) vs)
  | [], _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _ => by simpa [bindParams, foldVars] using hj
  | p :: pl, n :: names, t :: ts, v :: vs, Γ, env, ρ, hj, h, h1, h2, h3, hnd, hf, ht, hv => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases ht t List.mem_cons_self
    have hp := hf p.fvarId (by simp)
    have hv0 := hv v List.mem_cons_self
    have := JpsX.params pl names ts vs (hj.insert h (r := n) (t := .obj) (env' := { env with vars := env.vars.insert p.fvarId (n, .obj) }) hp hv0 rfl rfl)
      (h.insert (r := n) (t := .obj) (env' := { env with vars := env.vars.insert p.fvarId (n, .obj) }) hp hv0 rfl rfl)
      (by simpa using h1) (by simpa using h2) (by simpa using h3) hnd.2 (fun q hq => by
        rw [TEnv.find_cons, show (p.fvarId == q) = false from beq_false_of_ne fun e => hnd.1 (e ▸ hq)]
        exact hf q (List.mem_cons_of_mem _ hq))
      (fun t' h' => ht t' (List.mem_cons_of_mem _ h')) (fun v' h' => hv v' (List.mem_cons_of_mem _ h'))
    simpa [bindParams, foldVars] using this
  | _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _ => by simp at h

omit [NumM] [LiveB] Lm in
/-- The join points after the definition of a join point that reserves `fl.length` units. -/
theorem JpsX.jp (hj : JpsX xt P Cs ar N K Js env ρ) (h : InvP P Cs ar 0 K Js Γ env ρ ρ) {j : FVarId} {l : String} {ps : List RTy}
    {xs : List FVarId} {b : Code .impure} {own : List FVarId} {Wj : List (FVarId × Nat)} {fl : List Bool} {Bj : List IVal → Bud}
    {Pre : List IVal → Prop} (hjn : Γ.find j = none) (hps : ∀ t ∈ ps, t = .obj) (hpl : ps.length = xs.length) (hfl : ∀ b ∈ fl, b = true)
    (hnd : own.Nodup) (hown : ∀ z ∈ own, InEnv env z) (hWj : ∀ w ∈ Wj, InEnv env w.1)
    (hp : ∀ vs, (∀ v ∈ vs, CValP Cs ar v ∧ NoClo v) → xs.length = vs.length → (∃ m w, m ≤ N ∧ evalCode P m (bindParams ρ xs vs) b = .ok w) →
      Pre vs ∧ Bj vs ≤ bJ xt P (bindParams ρ xs vs) b + ((fl.length : Nat) : Bud)) :
    JpsX xt P Cs ar N ((j, fl, own, Wj) :: K) ((⟨⟨j, l, env, ρ, xs, b, own, Bj, Pre⟩, Wj⟩ : JpR) :: Js)
      { env with jps := env.jps.insert j (l, ps) } ((j, .jp ρ xs b) :: ρ) := by
  have hne' : ∀ z e, env.vars[z]? = some e → (j == z) = false := fun z e hz => beq_false_of_ne fun hyz => by
    subst hyz; rw [h.none hjn] at hz; cases hz
  intro j' ρ₁ xs' b' hx
  rw [IEnv.find?_cons] at hx
  split at hx
  · rename_i hb
    have : j = j' := by simpa using hb
    subst this
    cases hx
    refine ⟨_, List.mem_cons_self, ⟨by rw [IEnv.find?_cons]; simp, rfl, ⟨ps, by simp, hps, hpl⟩, fun z q t hz => hz, hown, fun x v hx' hfc => ?_, hWj,
      by simp [ownJ, entJ_cons], by simp [tokJ, entJ_cons], by simpa [crJ, entJ_cons] using hfl, hnd, fun vs hvs => ?_⟩, ?_⟩
    · obtain ⟨t, ht, -⟩ := h.val x v hx' hfc
      obtain ⟨q, hq⟩ := h.some ht
      exact ⟨by rw [IEnv.find?_cons, hne' x _ hq]; exact hx', _, hq⟩
    · obtain ⟨-, -, ⟨m, u, hm, he⟩, -⟩ := hvs
      rw [Nat.le_zero.1 hm] at he; simp [evalCode] at he
    · simpa [crJ, entJ_cons] using hp
  · rename_i hb
    have hb' : (j == j') = false := by simpa using hb
    obtain ⟨s, hs, hok, hp'⟩ := hj j' ρ₁ xs' b' hx
    have hcr : crJ ((j, fl, own, Wj) :: K) j' = crJ K j' := by simp [crJ, entJ_cons, hb']
    exact ⟨s, List.mem_cons_of_mem _ hs, hok.step (fun _ _ hz => hz) (fun z e hz => by rw [IEnv.find?_cons, hne' z e hz]; rfl)
      (by rw [IEnv.find?_cons, hb']; rfl) (by rw [Std.HashMap.getElem?_insert, hb']; rfl) (by rw [entJ_cons, hb']; rfl), by rw [hcr]; exact hp'⟩
end

omit [NumM] [LiveB] Lm in
theorem noCloC_initK [Cl] {v : LetValue .impure} {y : FVarId} {k : Code .impure} (h : noCloC (initK v y k) = true) : noCloC k = true := by
  unfold initK at h; split at h <;> [rwa [RC.mkInit, noCloC] at h; exact h]

omit [NumM] [LiveB] Lm in
/-- The invariant without variables. -/
theorem invP_nil {P : IProg} {Cs : List Name} {ar : Name → Nat} (N : Nat) : InvP P Cs ar N .nil .nil (.nil : TEnv) ({} : Compiler.Env) .nil .nil :=
  ⟨fun x => (by simp [TEnv.find]), fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ _ _ h => (by cases h), fun j z h => (by cases h)⟩

/-- **Checked code that evaluates returns within its cost**, with closures: `B` pays for the evaluation, and `Bk` is left. -/
theorem sim_own [BorB] {sg8 sg sg16 : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : Veir.LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) [NoArr] (ho : NumM.old = false) (hinc : RunsAt T call "pg_inc" incFnLit) (hdec : RunsAt T call "pg_dec" decM)
    (hfree : FreeOK call) (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hret : ctx.selfRet = .obj) (hloop : ctx.loop = none)
    (hap : ctx.applyN = false) {R : RtCtx} [NoKinds R] [CntR R] {Pg : IProg} (hprog : ctx.prog = Pg) {Tx : List Nat} {M : MemoryState}
    (hE : EntryOK BorB.G0 BorB.T0) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx) {F : Name → List Bool} {Cs Bs : List Name} {sp : Name → Option Sp} {ar : Name → Nat}
    {N : Nat} {S : List ByteArray} [Cl] (hS : SpecX xt R Pg F call Cs Bs sp ar N S) (hM : SymIn S M)
    (hLk : ∀ n ρ (v : LetValue .impure) r, (∀ p ∈ ρ, NoClo p.2) → noCloL v = true → evalLet Pg n ρ v = .ok r → NoClo r)
    {K : JCtx} {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat} {c : Code .impure}
    (hd : OSyn Pg F Cs Bs sp BorB.Y K Γ O V W Z σ δ c) : altRB c = true → noCloC c = true →
    ∀ (n : Nat) (w : IVal) (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (B : Bud) (V₁ : List FVarId),
      n ≤ N → (∀ z ∈ V, z ∈ V₁) → (∀ z ∈ V₁, Γ.find z ≠ none) → (∀ y ∈ BorB.Y, ∀ t, Γ.find y = some t → t = .obj) →
      InvP Pg Cs ar 0 K Js Γ env ρ ρ → JpsX xt Pg Cs ar N K Js env ρ → Dom Γ ρ → (∀ p ∈ ρ, NoClo p.2) →
      evalCode Pg n ρ c = .ok w → bC xt Pg n ρ c + σ ≤ B + δ → ∀ Bk,
      CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env c) (CntPreZ R M env ρ O V₁ W Z Tx (B + Bk))
        (CntPostE R BorB.K0 BorB.G0 BorB.T0 M Tx Bk w) := by
  have hYo : ∀ {Γ : TEnv} {y : FVarId}, (∀ y ∈ BorB.Y, ∀ t, Γ.find y = some t → t = .obj) →
      ∀ z ∈ BorB.Y, ∀ t, TEnv.find ((y, .obj) :: Γ) z = some t → t = .obj := fun hYΓ z hz t ht => by
    rw [TEnv.find_cons] at ht
    split at ht
    · cases ht; rfl
    · exact hYΓ z hz t ht
  induction hd with
  | ret K Γ V Z σ δ x hx =>
    intro _ _ n w Js env ρ B V₁ _ _ _ _ hinv _ hdm _ he _ Bk
    obtain ⟨n, rfl⟩ := fuel_pos he
    obtain ⟨v, hr⟩ := hdm x (by rw [hx]; simp)
    simp only [evalCode, hr] at he; cases he
    obtain ⟨q, hq⟩ := hinv.some hx
    exact noZ <| CTripleJ.liftU fun U => CTripleJ.conseq (CTripleJ.of_CTriple (sim_ret_cnt (U := U) (V := V₁) (B := B + Bk) hret hq hr (hinv.look hr hx).2.2))
      (fun _ _ _ _ h => h) (fun rv m h => ⟨U, h.budget (by bomega)⟩)
  | inc K Γ O V W Z σ δ x N' cc pp k h hx hrd hm hN _ ih =>
    intro hnb hcl n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hjp hdm hlk he hB Bk
    rw [noCloC] at hcl
    obtain ⟨n, rfl⟩ := fuel_pos he
    simp only [evalCode] at he
    rw [show bC xt Pg (n + 1) ρ (.inc x N' cc pp k h) = bC xt Pg n ρ k by simp only [bC, costCode, bytesCode]] at hB
    have hlb : lbC k ≤ (bC xt Pg n ρ k).r := lbC_le k n ρ w he
    obtain ⟨q, hq⟩ := hinv.some hx
    obtain ⟨v, hv⟩ := hdm x (by rw [hx]; simp)
    refine noZ <| read_of hTx (rdB_mono hV hrd) hq hv (hinv.look hv hx).2.2 fun V₂ h1 h2 hacc => ?_
    refine CTripleJ.liftU fun U => sim_inc_cntJ hT hinc hq hacc (by bomega : N' ≤ B + Bk) hm ?_
    rw [show B + Bk - N' = B - N' + Bk by bomega]
    exact toU (ih (altRB_inc hnb) hcl n w Js env ρ (B - N') V₂ (by omega) (fun z hz => h1 z (hV z hz))
      (fun z hz => (h2 z hz).elim (hV1 z) (by rintro rfl; rw [hx]; simp)) hYΓ hinv hjp hdm hlk he (by bomega) Bk) U
  | dec K Γ O O' V W Z σ δ x N' cc pp o k h hx hO _ ih =>
    intro hnb hcl n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hjp hdm hlk he hB Bk
    rw [noCloC] at hcl
    obtain ⟨n, rfl⟩ := fuel_pos he
    simp only [evalCode] at he
    rw [show bC xt Pg (n + 1) ρ (.dec x N' cc pp o k h) = bC xt Pg n ρ k by simp only [bC, costCode, bytesCode]] at hB
    obtain ⟨q, hq⟩ := hinv.some hx
    refine noZ <| toP hO fun U => sim_dec_cntJ hT8 hT hT16 hTp ho hdec hfree (V' := []) hq (fun _ h => by cases h) hTx ?_
    rw [show B + Bk + N' = B + N' + Bk by bomega]
    exact toU (ih (altRB_dec hnb) hcl n w Js env ρ (B + N') .nil (by omega) (fun _ h => by cases h) (fun _ h => by cases h) hYΓ hinv hjp hdm
      hlk he (by bomega) Bk) U
  | decTok K Γ O V W W' Z σ δ x n₀ cc pp o k h hx hW _ ih =>
    intro hnb hcl n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hjp hdm hlk he hB Bk
    rw [noCloC] at hcl
    obtain ⟨n, rfl⟩ := fuel_pos he
    simp only [evalCode] at he
    rw [show bC xt Pg (n + 1) ρ (.dec x 1 cc pp o k h) = bC xt Pg n ρ k by simp only [bC, costCode, bytesCode]] at hB
    obtain ⟨q, hq⟩ := hinv.some hx
    exact noZ <| toP (.refl _) (fun U => sim_decTok_cntJ ho hT8 hT hT16 hTp hdec hfree (V' := []) hq (fun _ h => by cases h) hTx
      (toU (ih (altRB_dec hnb) hcl n w Js env ρ B .nil (by omega) (fun _ h => by cases h) (fun _ h => by cases h) hYΓ hinv hjp hdm hlk he hB Bk) U)) hW
  | reset K Γ O V O' zs W Z σ δ n₀ Mk d k f x fd hdv hsp hs hty hx hy hyO hyV hyY hyW hO hzs hn0 hδ _ ih =>
    intro hnb hcl n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hjp hdm hlk he hB Bk
    rw [noCloC, Bool.and_eq_true] at hcl
    obtain ⟨n, v, hl, hk, hcost, rfl⟩ := let_invX he
    have hlk1 := NoClo.cons hlk (x := d.fvarId) (hLk _ _ _ _ hlk hcl.1 hl)
    rw [hcost] at hB
    rw [hdv] at hl
    simp only [evalLet] at hl
    obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
    have hc1 : 1 ≤ (bL xt Pg (n + 1) ρ d).r := by
      simp only [bL, costLet, hdv, hvs]
      show 1 ≤ 1 + _
      omega
    obtain ⟨rfl, v₀, rfl, hv₀⟩ := hS.types.spv.reset f n₀ Mk hsp _ _ _ hl
    cases argVals_fvars_inv (xs := [x]) (by simpa [argVals] using hvs) with
    | cons hrx _ =>
      obtain ⟨q, hq⟩ := hinv.some hx
      have hzx : d.fvarId ∉ zs := fun h => by
        obtain ⟨i, -, -, hzV⟩ := listRel_mem_right' hzs h
        exact hyV hzV
      exact CTripleJ.conseq (sim_resetM_cntJ (Bk := B - (⟨zs.length, 0⟩ : Bud) + Bk) (V' := []) hprog hloop hdv hty hs (hS.resets f n₀ Mk hsp) hq hrx
        (RcMain.Live.Reu.CValP.rarg (hinv.look hrx hx).1 hv₀) (listRel_imp_mem hzs fun z _ i h => ⟨h.1, hV z h.2⟩) hTx (fun z u _ => (sok_of_invP hinv hYΓ).1 z u) (fun _ h => by cases h)
        (fun h => hyO (hO.mem_iff.2 (List.mem_cons_of_mem _ h))) hzx hyY hyW (by bomega) fun r =>
          ih (by simpa only [altRB] using hnb) hcl.2 _ w Js { env with vars := env.vars.insert d.fvarId (r, .obj) } _ (B - (⟨zs.length, 0⟩ : Bud)) .nil (by omega) (fun _ h => by cases h) (fun _ h => by cases h) (hYo hYΓ)
            (hinv.insert (t := .obj) hy .erased rfl rfl) (hjp.insert hinv (t := .obj) hy .erased rfl rfl) (hdm.cons _ _ _) hlk1 hk (by bomega) Bk) (fun _ _ _ _ h => h.perm hO) (fun _ _ h => h)
  | reuse K Γ O V O' ys W W' Z σ δ t n₀ d k f args x fd ps hdv hsp hs hps hlen ha hty hx hyn hy hyO hyV hyY hyW hW hO hδ _ ih =>
    intro hnb hcl n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hjp hdm hlk he hB Bk
    rw [noCloC, Bool.and_eq_true] at hcl
    obtain ⟨n, v, hl, hk, hcost, rfl⟩ := let_invX he
    have hlk1 := NoClo.cons hlk (x := d.fvarId) (hLk _ _ _ _ hlk hcl.1 hl)
    rw [hcost] at hB
    have hsz' : args.size = n₀ + 1 := by rw [args_size_eq ha]; simp [hyn]
    rw [hdv] at hl
    simp only [evalLet, argVals, ha] at hl
    obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
    have hc1 : (⟨n₀ + 1, cell (ctorBytes n₀ 0 0)⟩ : Bud) ≤ bL xt Pg (n + 1) ρ d := by
      have h1 := bX_ge (xt := xt) hl
      rw [bX_eq hl] at h1
      refine ⟨?_, ?_⟩
      · simp only [bL, costLet, hdv, argVals, ha, hvs, hsz']; omega
      · simp only [bL, bytesLet, hdv, argVals, ha, hvs]; exact (hS.bytes f t n₀ hsp vs).trans h1
    have hcc : ctorCost (RCB.reuseCI t n₀) = (⟨1, cell (ctorBytes n₀ 0 0)⟩ : Bud) := rfl
    obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
    cases hr with
    | cons hrx hry =>
      rename_i vw us
      obtain ⟨ht, hval⟩ := hS.types.spv.reuse f t n₀ hsp
      cases hval _ _ _ _ hl
      have hvt : VTy Cs ar .obj (.ctor (RCB.reuseCI t n₀) us .nil) := .ctor _ _ ht rfl rfl fun o ho => hvc o (List.mem_cons_of_mem _ ho)
      refine noZ <| toP hO (fun U => sim_reuse_cntJ hprog hloop hdv hty ha hs hps hlen (hS.reuses f t n₀ hsp) hry (fun z hz => hinv.some (hx z hz)) hyn
        rfl rfl rfl rfl hTx ((SVals_iff us).mpr fun u hu => (hvc u (List.mem_cons_of_mem _ hu)).sval) (fun z u _ => (sok_of_invP hinv hYΓ).1 z u)
        (fun h => hyO (hO.mem_iff.2 (List.mem_append_right _ h))) (fun h => hV1 _ h hy) hyY
        (fun h => hyW ((hW.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _ h))) (by rw [hcc]; bomega) fun r => ?_) hW
      rw [show B + Bk - ctorCost (RCB.reuseCI t n₀) = B - ctorCost (RCB.reuseCI t n₀) + Bk by rw [hcc]; bomega]
      exact ih (by simpa only [altRB] using hnb) hcl.2 _ w Js { env with vars := env.vars.insert d.fvarId (r, .obj) } _ _ V₁ (by omega) hV (fun z hz => by rw [TEnv.find_cons]; split <;> simp [hV1 z hz]) (hYo hYΓ)
        (hinv.insert (t := .obj) hy hvt rfl rfl) (hjp.insert hinv (t := .obj) hy hvt rfl rfl) (hdm.cons _ _ _) hlk1 hk (by rw [hcc]; bomega) Bk
  | «let» K Γ O V O' V' W Z σ δ a d k t hsp hv hty hy hyO hyV hyW hrdV hst hδ _ ih =>
    intro hnb hcl n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hjp hdm hlk he hB Bk
    rw [noCloC, Bool.and_eq_true] at hcl
    obtain ⟨n, v, hl, hk, hcost, rfl⟩ := let_invX he
    obtain ⟨n₁, hn₁, hk1, hcost1⟩ := initK_invX hk
    have hlk1 := NoClo.cons hlk (x := d.fvarId) (hLk _ _ _ _ hlk hcl.1 hl)
    have hRC : ∀ z u, z ∈ O' ∨ z ∈ BorB.Y → ρ.find? z = some u → IVal.FirstClass u → SVal u := fun z u _ => (sok_of_invP hinv hYΓ).1 z u
    have hvt : VTy Cs ar t v := letOK_valR hS.types (cval_own hS.types n).2.1 (cval_own hS.types n).2.2 (fun hr ho => (hinv.argsO hr ho).2) hv hsp hl
    rw [hcost, ← hcost1] at hB
    have hyV1 : d.fvarId ∉ V₁ := fun h => hV1 _ h hy
    have hdY := stepO_ty hv hst
    have next : ∀ (r : String) (env' : Compiler.Env) (Bq : Bud) (V₂ : List FVarId),
        env'.vars = env.vars.insert d.fvarId (r, t) → env'.jps = env.jps → (∀ z ∈ V', z ∈ V₂) → (∀ z ∈ V₂, z = d.fvarId ∨ Γ.find z ≠ none) →
        Bk ≤ Bq → bC xt Pg n₁ ((d.fvarId, v) :: ρ) k + ((σ + a : Nat) : Bud) + Bk ≤ Bq + δ →
        CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env' k)
          (CntPreZ R M env' ((d.fvarId, v) :: ρ) O' V₂ W (stepZ BorB.Y O Z d.fvarId d.value) Tx Bq)
          (CntPostE R BorB.K0 BorB.G0 BorB.T0 M Tx Bk w) := fun r env' Bq V₂ h1 h2 h3 h4 h5 h6 => by
      have hk := ih (altRB_initK hnb) (noCloC_initK hcl.2) n₁ w Js env' _ (Bq - Bk) V₂ (by omega) h3 (fun z hz => by
          rw [TEnv.find_cons]
          rcases h4 z hz with rfl | h
          · simp
          · split <;> simp [h]) (fun y hyy t' ht => by
          rw [TEnv.find_cons] at ht
          split at ht
          · rename_i he; cases ht; exact hdY ((show d.fvarId = y by simpa using he) ▸ hyy)
          · exact hYΓ y hyy t' ht) (hinv.insert hy hvt h1 h2) (hjp.insert hinv hy hvt h1 h2) (hdm.cons _ _ _) hlk1 hk1 (by bomega) Bk
      rwa [show Bq - Bk + Bk = Bq by bomega] at hk
    clear hdY
    have nY := stepO_nY hv hst
    have no : ∀ {L O₁ : List FVarId}, O.Perm (L ++ O₁) → d.fvarId ∉ O₁ := fun hp h => hyO (hp.mem_iff.2 (List.mem_append_right _ h))
    generalize bC xt Pg n₁ ((d.fvarId, v) :: ρ) k = Ck at hB next
    generalize hdv : d.value = dv at hv hl hst hsp hrdV next nY ⊢
    have old : ∀ z ∈ V₁, z = d.fvarId ∨ Γ.find z ≠ none := fun z hz => .inr (hV1 z hz)
    cases hv with
      try (simp only [reduceCtorEq, exists_false, false_or] at nY
           simp only [stepO, List.contains_eq_mem, nY, decide_false, Bool.false_eq_true, ite_false] at hst
           refine noZ ?_)
    | oproj i x hx =>
      simp only [bL, costLet, bytesLet, hdv] at hB
      simp only [stepO] at hst
      split at hst <;> [rename_i hc; cases hst]
      cases hst
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
      obtain ⟨u, hr⟩ := hdm x (by rw [hx]; simp)
      obtain ⟨hcv, -, hfc⟩ := hinv.look hr hx
      obtain ⟨q, hq⟩ := hinv.some hx
      cases hcv with
      | ctor ci objs hlt _ _ hobjs =>
        have hw : objs[i]? = some v := by
          simp only [evalLet, hr] at hl
          cases h : objs[i]? <;> rw [h] at hl <;> cases hl
          rfl
        by_cases hz : (O.contains x && !BorB.Y.contains d.fvarId && Z.all (fun t => t.1 != d.fvarId && t.2.1 != d.fvarId)) = true
        · simp only [stepZ, hz, ite_true] at next
          simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.all_eq_true, bne_iff_ne] at hz
          exact sim_oprojZ_cntJ hTp hdv hty hq hr hlt hw hvt.firstClass hz.1.1 hyO hyV1 (by simpa using hz.1.2) hyW hz.2 fun r =>
            next r _ (B + Bk) (d.fvarId :: V₁) rfl rfl (fun z hz => List.mem_cons.2 ((List.mem_cons.1 hz).imp id (hV z)))
              (fun z hz => (List.mem_cons.1 hz).imp id (hV1 z)) (by bomega) (by bomega)
        simp only [stepZ, hz] at next
        refine noZ <| read_of hTx (rdB_mono hV hc.1) hq hr hfc fun V₂ h1 h2 hacc => ?_
        have h3 : ∀ z ∈ V₂, Γ.find z ≠ none := fun z hz => (h2 z hz).elim (hV1 z) (by rintro rfl; rw [hx]; simp)
        refine CTripleJ.liftU fun U => sim_oproj_cntJ hTp hdv hty hq hr hlt hw hacc hyO (fun h => h3 _ h hy) hE
          (fun hyY => hc.2.elim (fun h => by simp [hyY] at h) id) hyW fun r => CTripleJ.conseq (next r _ (B + Bk) (d.fvarId :: V₂) rfl rfl
            (fun z hz => ?_) (fun z hz => (List.mem_cons.1 hz).imp id (h3 z)) (by bomega) (by bomega)) (fun _ _ _ _ h => ⟨U, h⟩) (fun _ _ h => h)
        exact List.mem_cons.2 ((List.mem_cons.1 hz).imp id fun h => h1 z (hV z h))
      | _ => simp [evalLet, hr] at hl
    | ctor ci args xs ha hx hsz hlt h256 hpos hus hss =>
      have hne : (ci.size == 0) = false := by simp; omega
      have hc1 : bL xt Pg (n + 1) ρ d = args.size + ctorCost ci := by
        simp [bL, costLet, bytesLet, hdv, ctorB, show ¬ ci.size = 0 by omega, ctorCost, Bud.eq_iff, Bud.add_r, Bud.add_b]
      rw [hc1] at hB
      simp only [hne, argsVars_eq ha, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at hst
      obtain ⟨O₁, hO₁, hst⟩ := hst
      cases hst
      have hp := takeL_sound hO₁
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      split at hl <;> cases hl
      rw [show initK (.ctor ci args) d.fvarId k = RC.mkInit d.fvarId (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k by
        simp only [initK, RC.initHdr, hne, Bool.false_and, Bool.false_eq_true, ite_false]]
      exact toP hp fun U => sim_ctor_cntJ hcall hdv hty ha (hinv.argsO (argVals_fvars_inv hvs) hx).1 (fun x h => hinv.some (hx x h)) hsz hlt h256 hpos
        hus hss (no hp) hyV1 nY hyW (by bomega) fun r => next r _ _ V₁ rfl rfl hV old (by bomega) (by bomega)
    | ctor0 ci args ha hsz hus hss hlt =>
      have hsz0 : args.size = 0 := by rw [← Array.length_toList, ha]; rfl
      simp only [bL, costLet, bytesLet, hdv, hsz0, ctorB, hsz, ite_true] at hB
      simp only [hsz, beq_self_eq_true, ite_true] at hst
      simp [evalLet, argVals, ha, hsz, bind, PureVeir.Res.bind, pure] at hl
      cases hst; cases hl
      rw [show initK (.ctor ci args) d.fvarId k = k by simp [initK, RC.initHdr, hsz, hus, hss]]
      exact CTripleJ.liftU fun U => sim_ctor0_cntJ hdv hty (by rw [hsz0, hsz]) (by simp [hsz, hus, hss]) (by omega) hyO hyV1 nY hyW (by bomega)
        fun r => next r _ _ V₁ rfl rfl hV old (by bomega) (by bomega)
    | erased =>
      simp only [bL, costLet, bytesLet, hdv] at hB
      cases hst; cases hl
      exact CTripleJ.liftU fun U => sim_boxLet_cntJ (v := .erased) (kb := 0) (by decide) (fun i a h h' => by rw [hdv] at h'; cases h')
        (fun f a h h' => by rw [hdv] at h'; cases h') (by rw [hdv]; exact genLet_erased_box) rv_erased_box hty hyO hyV1 nY hyW (by bomega)
        fun r => next r _ _ V₁ rfl rfl hV old (by bomega) (by bomega)
    | lit m hm =>
      simp only [bL, costLet, bytesLet, hdv, hty] at hB
      simp only [evalLet, litVal] at hl
      cases hst; cases hl
      exact CTripleJ.liftU fun U => sim_boxLet_cntJ (v := .num m) hm (fun i a h h' => by rw [hdv] at h'; cases h')
        (fun f a h h' => by rw [hdv] at h'; cases h') (by rw [hdv]; exact genLet_lit_box hm) (fun _ => rv_box hm) hty hyO hyV1 nY hyW (by bomega)
        fun r => next r _ _ V₁ rfl rfl hV old (by bomega) (by bomega)
    | slit l m wd hlit =>
      simp only [reduceCtorEq, ite_false] at hst
      simp only [evalLet, (litUInt_spec hlit).2] at hl
      cases hst; cases hl
      exact CTripleJ.liftU fun U => sim_slit_cntJ hdv hlit hty hyO hyV1 nY hyW fun r => CTripleJ.conseq
        (next r _ (B + Bk) V₁ rfl rfl hV old (by bomega) (by bomega)) (fun _ _ _ _ h => ⟨U, h⟩) (fun _ _ h => h)
    | call f args xs fd ps fl ha hx hs hps hlen hfl hflt =>
      have hsz' := args_size_eq ha
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      have hlv := NoClo.args hlk (args := args) (by unfold argVals; rw [ha]; exact hvs)
      have hc1 : bL xt Pg (n + 1) ρ d = args.size + bX xt Pg f vs := by
        rw [bX_eq hl]; simp [bL, costLet, bytesLet, hdv, argVals, ha, hvs, Bud.eq_iff, Bud.add_r, Bud.add_b]
      rw [hc1] at hB
      simp only [hs.1, argsVars_eq ha] at hst
      split at hst <;> try cases hst
      rename_i O₁ hO₁
      split at hst <;> [rename_i hc; cases hst]
      cases hst
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
      have hp := takeL_sound hO₁
      exact toP hp fun U => sim_fapS_cntJ (Bk := B + Bk - bX xt Pg f vs) hprog hloop hdv hty ha hr (fun x h => hinv.some (hx x h)) hs hps hlen
        (hS.calls f fd ps hs (by simpa [spOf] using hsp)) hM ⟨⟨n, v, by omega, hl⟩, fun u hu => ⟨hvc u hu, hlv u hu⟩⟩ hl (by omega) (fun x h => by simpa [rdB] using hc.2 x h)
        (fun z u h => hRC z u (h.imp (List.mem_cons_of_mem _) id)) hTx (no hp) nY hyW (by bomega)
        fun r => next r _ _ .nil rfl rfl (fun _ h => h) (fun _ h => by cases h) (by bomega) (by bomega)
    | prim f args xs ps rt ha hpos hx hf hs hpn =>
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hq⟩ := hinv.args (argVals_fvars_inv hvs) hx
      have hrd' := acc_of (prim_read hinv hV (by
        simpa only [rdV, argsVars_eq ha, hs.1, Option.isSome_none, Bool.false_or, List.all_eq_true] using hrdV) hx)
      have hc1 : (⟨args.size, PrimCost.b f vs⟩ : Bud) ≤ bL xt Pg (n + 1) ρ d := by
        cases n with
        | zero => simp [callDecl] at hl
        | succ n => constructor <;> simp [bL, costLet, bytesLet, bytesCall, hdv, argVals, ha, hvs, hs.1]
      simp only [hs.1] at hst
      cases t <;> cases hst
      · exact CTripleJ.liftU fun U => sim_primOA hprog hloop hdv hty ha hq hr hrd' hTx hs (hS.prims f hf ps _ hs) ⟨n, hl⟩ hyO hyV1 nY hyW (by bomega)
          fun r => next r _ _ V₁ rfl rfl hV old (by bomega) (by bomega)
      · exact CTripleJ.liftU fun U => sim_primSA hprog hloop hdv hty ha hq hr hrd' hTx hs (hS.prims f hf ps _ hs) ⟨n, hl⟩ hyO hyV1 nY hyW (by bomega)
          fun r => next r _ _ V₁ rfl rfl hV old (by bomega) (by bomega)
    | pap g args xs fd ps ha hx hg hs hlt =>
      have hsz' := args_size_eq ha
      have hc1 : bL xt Pg (n + 1) ρ d = args.size + papCost xs.length := by
        simp [bL, costLet, bytesLet, hdv, hsz', Bud.eq_iff, Bud.add_r, Bud.add_b, papCost, Hydropus.IO.closB, cloObjOff]
      rw [hc1] at hB
      simp only [argsVars_eq ha, Option.map_eq_some_iff] at hst
      obtain ⟨O₁, hO₁, hst⟩ := hst
      cases hst
      have hp := takeL_sound hO₁
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨-, -, har, hsg⟩ := hS.types.clos g hg
      obtain ⟨h1, h2, h3⟩ := hS.clo g hg
      have hap := hsg fd ps hs
      simp only [har] at hl
      split at hl <;> cases hl
      exact toP hp fun U => sim_pap_cntJ hcall hprog hdv hty hs h1 (by rw [h2, hap]) (by omega) (hM _ (hS.syms g hg)) ha
        (hinv.argsO (argVals_fvars_inv hvs) hx).1 (fun x h => hinv.some (hx x h)) hlt (no hp) hyV1 nY hyW (by bomega)
        fun r => next r _ _ V₁ rfl rfl hV old (by bomega) (by bomega)
    | app h x hh hx =>
      simp only [argsVars_eq (show (#[.fvar x] : Array (Arg .impure)).toList = [x].map Arg.fvar from rfl), Option.map_eq_some_iff] at hst
      obtain ⟨O₁, hO₁, hst⟩ := hst
      cases hst
      have hp := takeL_sound hO₁
      obtain ⟨vx, hr1⟩ := hdm x (by rw [hx]; simp)
      obtain ⟨vh, hvh⟩ := hdm h (by rw [hh]; simp)
      obtain ⟨hcx, -, hfx⟩ := hinv.look hr1 hx
      obtain ⟨hch, -, hfh⟩ := hinv.look hvh hh
      have hvs : argVals ρ #[.fvar x] = .ok (.cons vx .nil) := by simp [argVals, argVal, hr1, PureVeir.Res.ofOption, bind, PureVeir.Res.bind, pure]
      simp only [evalLet, hvs, hvh, PureVeir.Res.bind_ok] at hl
      have hc1 : bL xt Pg (n + 1) ρ d = ⟨2 + costApply1 Pg n vh vx, bytesApply xt Pg n vh (.cons vx .nil)⟩ := by
        simp only [bL, costLet, bytesLet, hdv, hvs, hvh]
      -- the value of `h` is a closure, so the function is known here
      have key : ∃ Bf Pre, ApplySpecT Lm R Pg call Bf Pre S ∧ Pre vh vx ∧ 2 + Bf vh vx ≤ bL xt Pg (n + 1) ρ d := by
        rw [hc1]
        cases n with
        | zero => simp [applyVal] at hl
        | succ n =>
          cases hch with
          | pap g us hg hlt hus =>
            obtain ⟨-, -, har, -⟩ := hS.types.clos g hg
            obtain ⟨hclo, hlu⟩ : Cl.clo g us.length ∧ ∀ u ∈ us, NoClo u := by cases NoClo.find hlk hvh with | pap _ _ h1 h2 => exact ⟨h1, h2⟩
            rcases applyVal_pap1 har hlt hl with ⟨hlt', -⟩ | ⟨heq, hc⟩
            · exact ⟨_, _, hS.part g hg, ⟨us, rfl, hclo, hlt', hus, hcx⟩, by
                simp [costApply1, bytesApply, partBud, stepsB, har, hlt', Bud.le_iff, Bud.add_r, Bud.add_b]
                exact ⟨Nat.le_refl _, rfl⟩⟩
            · refine ⟨_, _, hS.app g hg, ⟨us, rfl, heq, ⟨n, v, by omega, hc⟩, fun u hu => ?_⟩, ?_⟩
              · exact (List.mem_append.1 hu).elim (fun h => ⟨hus u h, hlu u h⟩) fun h => List.mem_singleton.1 h ▸ ⟨hcx, NoClo.find hlk hr1⟩
              · rw [app_full (by rw [har, heq]) hc]; simp only [Bud.le_iff, Bud.add_r, Bud.add_b, Bud.ofNat_r, Bud.ofNat_b]; omega
          | _ => simp [applyVal] at hl
      obtain ⟨Bf, Pre, hspec, hpre, hle⟩ := key
      exact toP hp fun U => sim_appS_cntJ (Bk := B + Bk - Bf vh vx) hap hdv hty (hinv.some hh) (hinv.some hx) hvh hfh hr1 hfx hspec hM hpre hl
        (fun z u h => hRC z u (h.imp (List.mem_cons_of_mem _) id)) hTx (no (L := [h, x]) hp) nY hyW (by bomega)
        fun r => next r _ _ .nil rfl rfl (fun _ h => h) (fun _ h => by cases h) (by bomega) (by bomega)
  | casesO K Γ O V W Z σ δ cs hx hrd htags _ ih =>
    intro hnb hcl n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hjp hdm hlk he hB Bk
    obtain ⟨hnt, hna⟩ := altRB_cases hnb
    obtain ⟨n, rfl⟩ := fuel_pos he
    obtain ⟨v, t, code, hr, ht, hc, he, e⟩ := cases_invX he
    obtain ⟨hcv, -, hfc⟩ := hinv.look hr hx
    obtain ⟨q, hq⟩ := hinv.some hx
    obtain ⟨a, ha, rfl⟩ := altForTag_mem hc
    refine noZ <| read_of hTx (rdB_mono hV hrd) hq hr hfc fun V₂ h1 h2 hacc => CTripleJ.liftU fun U => ?_
    have hk := ih a ha (hna a ha) (noCloC_alt hcl ha) n w Js env ρ B V₂ (by omega) (fun z hz => h1 z (hV z hz))
      (fun z hz => (h2 z hz).elim (hV1 z) (by rintro rfl; rw [hx]; simp)) hYΓ hinv hjp hdm hlk he (e ▸ hB) Bk
    cases hcv with
    | ctor ci os hlt _ _ _ =>
      cases ht
      exact sim_casesG_cntJ hT8 hq hr trivial (fun _ _ hinv _ h => tagAt_of_rv hinv h) htags hc hacc (alts_of hk)
    | num m =>
      cases ht
      exact sim_casesG_cntJ hT8 hq hr trivial tagAt_numM htags (by rw [altForTag_tagM fun _ => hnt]; exact hc) hacc (alts_of hk)
    | _ => cases ht
  | casesS K Γ O V W Z σ δ cs wd hx htags _ ih =>
    intro hnb hcl n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hjp hdm hlk he hB Bk
    obtain ⟨n, rfl⟩ := fuel_pos he
    obtain ⟨v, t, code, hr, ht, hc, he, e⟩ := cases_invX he
    obtain ⟨⟨m, rfl⟩, -, -⟩ := hinv.look hr hx
    obtain ⟨q, hq⟩ := hinv.some hx
    obtain ⟨a, ha, rfl⟩ := altForTag_mem hc
    cases ht
    exact noZ <| CTripleJ.liftU fun U => sim_scases_cntJ hq hr htags hc
      (alts_of (ih a ha ((altRB_cases hnb).2 a ha) (noCloC_alt hcl ha) n w Js env ρ B V₁ (by omega) hV hV1 hYΓ hinv hjp hdm hlk he (e ▸ hB) Bk))
  | jp K Γ O V own W Wj Z σ δ cr d k ps hps hpo hnd hpn hj hond hoΓ hWΓ hYp _ _ ihb ihk =>
    intro hnb hcl n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hjp hdm hlk he hB Bk
    rw [noCloC, Bool.and_eq_true] at hcl
    obtain ⟨n, rfl⟩ := fuel_pos he
    have he0 := he
    simp only [evalCode] at he
    simp only [bC, costCode, bytesCode] at hB
    have hpl : ps.length = d.params.size := by simpa using mapM_rtyOf_length _ _ hps
    refine noZ <| CTripleJ.conseq (sim_jp_cntJ (own := own) (Wj := Wj) (V := V₁) (Bj := fun vs => bJ xt Pg (bindParams ρ (jpParams d) vs) d.value + ((cr : Nat) : Bud))
      (Pre := fun vs => (∀ v ∈ vs, CValP Cs ar v ∧ NoClo v) ∧ (jpParams d).length = vs.length ∧
        ∃ m u, m ≤ N ∧ evalCode Pg m (bindParams ρ (jpParams d) vs) d.value = .ok u) hps hpo hnd
      (fun z hz hzp => by have := hpn z hzp; rw [hoΓ z hz] at this; cases this)
      (fun w hw hwp => by have := hpn _ hwp; rw [hWΓ w hw] at this; cases this) hYp (fun l => ?_) ?_) (fun _ _ _ _ h => h)
      (fun rv m ⟨w', ⟨kf, h1⟩, h2⟩ => by cases (ev_det (xt := xt) h1 he0).1; exact h2)
    · refine CTripleJ.conseq (ihk (altRB_jp hnb).2 hcl.2 n w _ _ _ B V₁ (by omega) hV hV1 hYΓ
        (hinv.jp (fl := List.replicate cr true) hj hpo (by rw [hpl]; simp [jpParams]) (fun _ h => List.eq_of_mem_replicate h) hond
          (fun z hz => hinv.some (hoΓ z hz)) (fun w hw => hinv.some (hWΓ w hw)) fun vs hvs => ?_)
        (hjp.jp hinv (fl := List.replicate cr true) hj hpo (by rw [hpl]; simp [jpParams]) (fun _ h => List.eq_of_mem_replicate h) hond
          (fun z hz => hinv.some (hoΓ z hz)) (fun w hw => hinv.some (hWΓ w hw)) fun vs h1 h2 h3 => ⟨⟨h1, h2, h3⟩, by
            rw [List.length_replicate]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
        (hdm.jp _ _) (NoClo.cons hlk (.jp _ _ _ hlk hcl.1)) he hB Bk) (fun _ _ _ _ h => h) (fun _ _ h => ⟨w, ⟨n, he⟩, h⟩)
      obtain ⟨-, -, ⟨m, u, hm, h⟩, -⟩ := hvs
      rw [Nat.le_zero.1 hm] at h; simp [evalCode] at h
    · intro names vs Bk' hn ⟨hcv, hlen, m, u, hmN, hm⟩
      refine CTripleJ.conseq (ihb (altRB_jp hnb).1 hcl.1 m u Js _ _ _ .nil hmN (fun _ h => h) (fun _ h => by cases h) (hYΓ_params hYp hYΓ)
        (InvP.params d.params.toList names ps vs hinv (by simpa using hn) (by simpa using hpl) (by rw [← hlen]; simp [jpParams]) hnd hpn hpo fun v hv => (hcv v hv).1)
        (JpsX.params d.params.toList names ps vs hjp hinv (by simpa using hn) (by simpa using hpl) (by rw [← hlen]; simp [jpParams]) hnd hpn hpo fun v hv => (hcv v hv).1)
        (hdm.params hlen) (NoClo.bind hlk _ fun v hv => (hcv v hv).2) hm (by rw [bJ_eq hm]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) Bk') (fun _ _ _ _ h => h) (fun _ _ h => ⟨u, ⟨m, hm⟩, h⟩)
  | jmp K Γ O V W Z σ δ j args xs ha hx hO hδ hW =>
    intro _ _ n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hjp hdm hlk he hB Bk
    obtain ⟨n, rfl⟩ := fuel_pos he
    have he0 := he
    simp only [evalCode, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    have hlv := NoClo.args hlk (args := args) (by unfold argVals; rw [ha]; exact hvs)
    obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
    split at he <;> try cases he
    rename_i ρ₁ ps b hj
    split at he <;> try cases he
    rename_i hl
    obtain ⟨s, hs, hok, hgood⟩ := hjp j ρ₁ ps b hj
    cases hj.symm.trans hok.find
    have hl' : s.xs.length = vs.length := by simpa using hl
    simp only [bC, costCode, bytesCode, argVals, ha, hvs, hj, hl, ite_true] at hB
    obtain ⟨hpre, hbj⟩ := hgood vs (fun v hv => ⟨hvc v hv, hlv v hv⟩) hl' ⟨n, w, by omega, he⟩
    simp only [bJ_eq he, bC] at hbj
    obtain ⟨ts, hts, hto, htl⟩ := hok.label
    have hxl : xs.length = vs.length := listRel_length hr
    have hsz' := args_size_eq ha
    rw [hok.jpFV] at hO
    rw [hok.jpW] at hW
    exact noZ <| CTripleJ.conseq (toP hO (fun U => sim_jmp_cntJ hs hts hto (by omega) ha (fun x h => hinv.some (hx x h)) hr hok.find hl' hpre (by bomega)
      hok.henv hok.own hok.ownW hok.sub) hW) (fun _ _ _ _ h => h) (fun rv m ⟨w', ⟨kf, h1⟩, h2⟩ => by cases (ev_det (xt := xt) h1 he0).1; exact h2)
end

/-! ## The declarations of a program -/

section
open PureVeir.Proof.RcMain.Free.Reu (rtRN tabR_none tagsRB tagsRB_sound)
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skArity skFn semF skOK callDecl_sem callDecl_sem_inv spR spR_reset spR_reuse spR_none progR progR_decl arR
  compCR compBR namesR tableR tableR_fst rcFragR rcFragR_sound typR_of_check)
open PureVeir.Proof.RcNumR (limI limP limP_runsInc limP_runsDec limP_alloc limP_tab idealB_mono limI_freeOK limI_cnt limI_keepF KeepF MonoC)
open PureVeir.Proof.RcMain (rcNames_sound)
open PureVeir.Proof.RcMain.Free.Reu (tabR_look)
open Hydropus.IO (limIA limIA_freeOK limIA_keepF idealBA_mono arrPrimCost numCost)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart cntMode

variable {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name}

omit [PrimCost] in
/-- What the code of a function of the table returns, the limit over any run-time functions returns at its symbol (as `limI_run`). -/
theorem limP_run {T : MTy → TypeAttr} {rt : Nat → CallOracle} (hr : MonoC rt) (hfr : PureVeir.Proof.RcMain.Live.Reu.FragR dr ss F Yv Cs Bs) {s : String} {fn : MFunc}
    (hs : s ∈ namesR dr ss Cs Bs) (hm : (sym s, fn) ∈ tableR dr ss Cs Bs) {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : runFuncCFG T (limP rt T (tableR dr ss Cs Bs)) 0 fn a m = .ok r) : limP rt T (tableR dr ss Cs Bs) (sym s) a m = .ok r := by
  obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.names _ hs).1
  exact limP_tab hr n1 n2 n3 n4 (fun N => tabR_look hfr (tableR_fst dr ss Cs Bs) N hm) h

omit [PrimCost] in
/-- The table of a checked program has no run-time function. -/
theorem tableR_none (h : rcFragR dr ss F Yv Cs Bs = true) (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs) : ∀ s ∈ "pg_free_big" :: cntNames, ∀ N,
    (RcMain.fueled N (tableR dr ss Cs Bs)).find? (fun q => q.1 == sym s) = none := fun s hs N =>
  tabR_none (tableR_fst dr ss Cs Bs) (by
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hbig
    · exact fun hs' => ((rcFragR_sound h).names _ hs').2 ((by decide : ∀ s ∈ cntNames, s ∈ rtNames) s hs)) N

/-- **What the simulation needs of the run-time functions `rt`**, for memories below `lim`: `pg_free`, no live object in a frame of a caller, and the
specification of each primitive of the program at the price `PrimCost`. -/
structure RtX (T : MTy → TypeAttr) (lim : Nat) (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) (rt : Nat → CallOracle) : Prop where
  mono : MonoC rt
  free : FreeOK (limP rt T (tableR dr ss Cs Bs))
  keep : KeepF (limP rt T (tableR dr ss Cs Bs))
  prims : ∀ l b, ∀ f ∈ Bs, ∀ ps ty, PrimSig (progR dr ss) f ps ty →
    @PrimSpecA _ ⟨l⟩ ⟨lim, b⟩ (PrimCost.b f) (rtRN dr ss) (progR dr ss) (limP rt T (tableR dr ss Cs Bs)) f ps ty

omit [PrimCost] in
/-- The emitted function of a primitive runs in the limit. -/
theorem prim_passes {T : MTy → TypeAttr} {rt : Nat → CallOracle} (hr : MonoC rt) (hfr : PureVeir.Proof.RcMain.Live.Reu.FragR dr ss F Yv Cs Bs) {f : Name} (hf : f ∈ Bs)
    {ps : List RTy} {ty : RTy} (fn : MFunc) (hfn : primLit f = some fn) :
    Passes T (ps.map RTy.mty) ty.mty (runFuncCFG T (limP rt T (tableR dr ss Cs Bs)) 0 fn) (limP rt T (tableR dr ss Cs Bs) (sym (mangle (nameStr f)))) := by
  rintro a m Q - - ⟨r, hr1, hr2⟩
  exact ⟨r, limP_run hr hfr (by simp only [namesR, List.mem_append, List.mem_cons, List.mem_map]; exact .inr (.inr (.inr (.inl ⟨f, hf, rfl⟩))))
    (by simp only [tableR, List.mem_append, List.mem_cons, List.mem_map]; exact .inr (.inr (.inr (.inl ⟨f, hf, by rw [hfn]; rfl⟩)))) hr1, hr2⟩

omit [PrimCost] in
/-- **The run-time functions over the ideal kernels for numbers**, at the price `RcRet.primB`. -/
theorem rtX_num {T : MTy → TypeAttr} {B lim : Nat} (hT : RcLink.TOK T) (hB : lim ≤ B) (h : rcFragR dr ss F Yv Cs Bs = true)
    (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs) : @RtX numCost T lim dr ss Cs Bs (Loop.Conv.idealB T B) := by
  have hrt := tableR_none h hbig
  have hfr := rcFragR_sound h
  refine @RtX.mk numCost _ _ _ _ _ _ _ (idealB_mono B) (let _ : LiveB := ⟨0⟩; limI_freeOK hT B (hrt _ List.mem_cons_self)) (limI_keepF B _) fun l b f hf ps ty hs => ?_
  let _ : LiveB := ⟨l⟩
  let _ : LimB := ⟨lim, b⟩
  have h1 := hfr.prim f hf
  exact primSpecC_of (Pg := progR dr ss) rfl hT (limI_cnt hT hB hrt) h1 (by simp [progR, h1]) (fun fn hfn => prim_passes (idealB_mono B) hfr hf fn hfn) hs

omit [PrimCost] in
/-- **The run-time functions over the ideal kernels with those on arrays**, at the price `arrPrimCost`. -/
theorem rtX_arr {T : MTy → TypeAttr} {B lim : Nat} (hT : RcLink.TOK T) (hB : lim ≤ B) (h : rcFragR dr ss F Yv Cs Bs = true)
    (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs) : @RtX arrPrimCost T lim dr ss Cs Bs (Hydropus.IO.idealBA T B) := by
  have hrt := tableR_none h hbig
  have hfr := rcFragR_sound h
  refine @RtX.mk arrPrimCost _ _ _ _ _ _ _ (idealBA_mono B) (let _ : LiveB := ⟨0⟩; limIA_freeOK hT B (hrt _ List.mem_cons_self)) (limIA_keepF B _) fun l b f hf ps ty hs => ?_
  let _ : LiveB := ⟨l⟩
  let _ : LimB := ⟨lim, b⟩
  have h1 := hfr.prim f hf
  have hsy : ∀ A ∈ arrCalls, A.sym ∈ cntNames := by decide
  exact primSpec_arr (Pg := progR dr ss) rfl hT hB hrt (fun A hA => hrt _ (List.mem_cons_of_mem _ (hsy A hA))) h1 (by simp [progR, h1])
    (fun fn hfn => prim_passes (idealBA_mono B) hfr hf fn hfn) hs

/-- **Every declaration of a checked program returns within its cost**, over run-time functions with `RtX`, and so does an application of its closures,
whichever function is in them. `hpart` is the application that leaves a closure, for the closures that `Cl` permits. -/
theorem specX_rt [LiveB] [Cl] {T : MTy → TypeAttr} {lim : Nat} {rt : Nat → CallOracle}
    (hT : RcLink.TOK T) (hX : RtX T lim dr ss Cs Bs rt) (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) (htag : tagsRB dr = true)
    (hA : Cl.OK dr ss)
    (hpart : ∀ b, ∀ g ∈ Cs, ApplySpecT ⟨lim, b⟩ (rtRN dr ss) (progR dr ss) (limP rt T (tableR dr ss Cs Bs)) partBud
      (fun vc vx => ∃ us, vc = .pap g us ∧ Cl.clo g us.length ∧ us.length + 1 < arR dr ss g ∧ (∀ u ∈ us, CValP Cs (arR dr ss) u) ∧
        CValP Cs (arR dr ss) vx) (Cs.map (rtRN dr ss).cloSym)) (N : Nat) :
    ∀ b, @SpecX _ _ _ ⟨lim, b⟩ _ (xR ss).x (rtRN dr ss) (progR dr ss) F (limP rt T (tableR dr ss Cs Bs)) Cs Bs (spR ss) (arR dr ss) N
      (Cs.map (rtRN dr ss).cloSym) := by
  have hfr := rcFragR_sound h
  have hfst := tableR_fst dr ss Cs Bs
  have hr : MonoC rt := hX.mono
  obtain ⟨⟨_, hT8⟩, ⟨_, hT16⟩, ⟨_, hT32⟩, ⟨_, hTp⟩⟩ := And.intro (hT.int 8) (And.intro (hT.int 16) (And.intro (hT.int 32) hT.ptr))
  have hfree := hX.free
  induction N using Nat.strongRecOn with
  | _ N ih =>
    -- the declarations from the closures, with less fuel
    have hc : ∀ b, ∀ g ∈ dr.map (·.name), @CallSpecS _ _ ⟨lim, b⟩ (Cs.map (rtRN dr ss).cloSym) (rtRN dr ss) (progR dr ss)
        (limP rt T (tableR dr ss Cs Bs)) g (F g) (bX (xR ss).x (progR dr ss) g) (PreX (progR dr ss) Cs (arR dr ss) N g) := fun b g hg => by
      let _ : LimB := ⟨lim, b⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
      obtain ⟨d', hm', hd', hn, body, tys, D⟩ := hfr.decl d hd
      rw [← hn] at hd' ⊢
      obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcomp d' hm')
      obtain ⟨ms', hc⟩ : ∃ ms', Compiler.compileDecl (progR dr ss) {} d' false = .ok (fn, ms') := by
        unfold compCR at hfn
        split at hfn <;> cases hfn
        rename_i ms' hc
        exact ⟨ms', hc⟩
      refine callSpecS_of_code (Y := Yv d'.name) hd' D.val D.htys D.obj D.res D.self D.nodup hc (fun a m r h1 => limP_run hr hfr
        (List.mem_append_left _ (List.mem_map.2 ⟨d', hm', rfl⟩)) (List.mem_append_left _ (List.mem_map.2 ⟨d', hm', by rw [hfn]; rfl⟩)) h1) D.fl D.bor
        fun K G Tx M vs Bk hM hE hlen ⟨⟨n, w, hnN, hcall⟩, hvs⟩ => ?_
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := by cases n with | zero => simp [callDecl] at hcall | succ k => exact ⟨k, rfl⟩
      have he := hcall
      simp only [callDecl, hd', D.val, hlen, beq_self_eq_true, ite_true] at he
      refine ⟨w, n, he, fun k => ?_⟩
      let _ : BorB := ⟨Yv d'.name, G, Tx, K⟩
      have hb : bC (xR ss).x (progR dr ss) n (bindParams .nil (declParams d') vs) body ≤ bX (xR ss).x (progR dr ss) d'.name vs := by
        rw [bX_eq hcall]; simp only [costCall, bytesCall, hd', D.val, hlen, beq_self_eq_true, ite_true, bC]; exact ⟨Nat.le_refl _, by dsimp only; omega⟩
      exact CTriple.conseq (sim_own (R := rtRN dr ss) (Z := .nil) hT8 hT32 hT16 hTp rfl (limP_runsInc hr) (limP_runsDec hr) hfree (limP_alloc hr) rfl rfl rfl rfl hE (fun _ h => h)
        (ih n (by omega) b) hM (fun n => (Hydropus.IO.no_clo hA n).2.1) D.own
        (tagsRB_sound htag hm' D.val) (by simpa [D.val] using List.all_eq_true.1 hA.body d' hm') n w .nil _ _ (bX (xR ss).x (progR dr ss) d'.name vs) .nil (Nat.le_refl _) (fun _ h => h)
        (fun _ h => by cases h) (fun y _ t ht => by rw [RcMain.tParams_find] at ht; split at ht <;> simp_all [TEnv.find])
        (invP_decl (by simpa using mapM_rtyOf_length _ _ D.htys) D.obj D.nodup hlen fun v hv => (hvs v hv).1)
        (JpsX.params (Γ := .nil) (env := {}) (ρ := .nil) d'.params.toList _ _ vs (fun _ _ _ _ h => by cases h) (invP_nil _) (by simp) (by simpa using mapM_rtyOf_length _ _ D.htys)
          (by simpa using hlen) D.nodup (fun _ _ => by simp [TEnv.find]) D.obj fun v hv => (hvs v hv).1)
        (RcMain.Live.Bor.Dom.params (fun x h => by simp [TEnv.find] at h) (by simpa [declParams] using hlen.symm))
        (NoClo.bind (fun _ h => by cases h) _ fun v hv => (hvs v hv).2) he
        ⟨Nat.add_le_add_right hb.1 _, Nat.add_le_add_right hb.2 _⟩ Bk) (fun bs _ _ _ h => ⟨jpsOK_nil bs, h⟩) (fun _ _ h => h)
    intro b
    let _ : LimB := ⟨lim, b⟩
    -- the functions of reset and reuse
    have hsk : ∀ s ∈ ss, ∀ a m r, runFuncCFG T (limP rt T (tableR dr ss Cs Bs)) 0 (skFn s) a m = .ok r →
        limP rt T (tableR dr ss Cs Bs) (sym (mangle (nameStr (skName s)))) a m = .ok r := fun s hs a m r h1 => limP_run hr hfr
      (by simp only [namesR, List.mem_append, List.mem_cons, List.mem_map]; exact .inr (.inr (.inr (.inr ⟨s, hs, rfl⟩))))
      (by simp only [tableR, List.mem_append, List.mem_cons, List.mem_map]; exact .inr (.inr (.inr (.inr ⟨s, hs, rfl⟩)))) h1
    refine ⟨fun f fd ps hs hsp => ?_, fun f n M hsp => ?_, fun f t n hsp => ?_, fun f t n hsp vs => xR_reuse hsp vs, fun g hg => ?_, hpart b,
      fun f hf ps ty hs => ?_, fun g hg => ⟨rfl, rfl, by have := (hfr.clo g hg).2.2.1; omega⟩, fun g hg => List.mem_map_of_mem hg, typR_of_check hfr⟩
    · rcases progR_decl hs.1 with ⟨hm, rfl⟩ | ⟨s, hsm, rfl, rfl⟩
      · exact hc b _ (List.mem_map.2 ⟨fd, hm, rfl⟩)
      · obtain ⟨hsem, hok⟩ := hfr.sem s hsm
        obtain ⟨t, n, rfl⟩ := spR_none hsem hsp
        simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨ht, hn⟩, h0⟩, hF⟩ := hok
        have H := reuseLitD_callSpecCB (R := rtRN dr ss) (Pg := progR dr ss) (ci := RCB.reuseCI t n) (n := n)
          (Bf := fun vs => ⟨(bX (xR ss).x (progR dr ss) (RCB.reuseName t n) vs).r,
            max (cell (ctorBytes n 0 0)) (bX (xR ss).x (progR dr ss) (RCB.reuseName t n) vs).b⟩) rfl hT8 hT32 hT16 hTp (limP_runsDec hr) hfree (limP_alloc hr)
          (fun _ a m r h => hsk _ hsm a m r (runFuncCFG_of 0 h)) (fun v vs h1 h2 => ⟨0 + 4, by
            rw [show RCB.reuseName (RCB.reuseCI t n).cidx n = skName (.reuseD t n) from rfl, callDecl_sem hsem (by simp [skArity, h2])]
            simp [semF, h1.skArg, PureVeir.Res.ofOption]⟩)
          (fun _ => Nat.le_max_left _ _) h0 hn ht rfl rfl rfl
        show CallSpecS _ _ _ _ (RCB.reuseName t n) (F (RCB.reuseName t n)) _ _
        rw [hF]
        refine ⟨fun K U G as Tx vs k m m₀ D hv hinv hgl hsy hvl hln hrel has hbor hch hcl hbud ⟨⟨kn, w, _, hcd⟩, hvs⟩ => ?_⟩
        have hx : cell (ctorBytes n 0 0) ≤ (bX (xR ss).x (progR dr ss) (RCB.reuseName t n) vs).b := by rw [← xR_reuseD hsem vs]; exact bX_ge hcd
        refine H.toS.spec K U G as Tx vs k m m₀ D hv hinv hgl hsy hvl hln hrel has hbor hch hcl (hbud.budget ⟨Nat.le_refl _, ?_⟩) ?_
        · show max _ _ + _ ≤ _ + _
          rw [Nat.max_eq_right hx]; exact Nat.le_refl _
        · obtain ⟨-, hw⟩ := callDecl_sem_inv hsem hcd
          obtain ⟨v, us, rfl, hv0, -⟩ := RcMain.Live.Reu.semF_reuseD hw
          exact ⟨v, us, rfl, RcMain.Live.Reu.CValP.rarg (hvs v List.mem_cons_self).1 hv0,
            (SVals_iff us).mpr fun u hu => (hvs u (List.mem_cons_of_mem _ hu)).1.sval⟩
    · obtain ⟨hm, rfl⟩ := spR_reset hsp
      have hok := (hfr.sem _ hm).2
      simp only [skOK, decide_eq_true_eq] at hok
      exact resetSpecC rfl hT8 hT32 hT16 hTp (limP_runsInc hr) (limP_runsDec hr) hfree hok fun _ a m r h => hsk _ hm a m r (runFuncCFG_of 0 h)
    · obtain ⟨hm, rfl⟩ := spR_reuse hsp
      have hok := (hfr.sem _ hm).2
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact reuseSpecC (limP_alloc hr) hok.1.1 hok.1.2 hok.2 fun _ a m r h => hsk _ hm a m r (runFuncCFG_of 0 h)
    · obtain ⟨hgd, hpos, hlt, hF⟩ := hfr.clo g hg
      obtain ⟨n, hn⟩ : ∃ n, arR dr ss g = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      simp only [hn, Nat.add_right_cancel_iff]
      refine applySpecT_full rfl hT8 hT32 hT16 hTp (limP_runsInc hr) (limP_runsDec hr) (fun ps m r q _ h1 _ => limP_run hr hfr (s := "pg_apply_1")
        (by simp [namesR]) (by simp [tableR]) h1) hfree hX.keep (by omega) hn (by rw [← hn]; exact ((typR_of_check hfr).clos g hg).2.2.1)
        fun b' => cloSpecT_of_callSpec ⟨lim, b'⟩ hTp (Nat.succ_pos n) (fun p q m r h1 _ => ?_) (by have := hc b' g hgd; rwa [hF, hn] at this)
      exact limP_run hr hfr (s := mangle (nameStr g) ++ "._clo") (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, by rw [hn]⟩))) h1
    · exact hX.prims _ b f hf ps ty hs

/-- **As `specX_rt`, for a program whose closures each lack exactly one argument** (`oneB`): no application leaves a closure of the same function. -/
theorem specX_rtOne [LiveB] {T : MTy → TypeAttr} {lim : Nat} {rt : Nat → CallOracle}
    (hT : RcLink.TOK T) (hX : RtX T lim dr ss Cs Bs rt) (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) (htag : tagsRB dr = true)
    (hone : oneB dr ss = true) (N b : Nat) :
    @SpecX _ _ _ ⟨lim, b⟩ (oneCl (progR dr ss)) (xR ss).x (rtRN dr ss) (progR dr ss) F (limP rt T (tableR dr ss Cs Bs)) Cs Bs (spR ss)
      (arR dr ss) N (Cs.map (rtRN dr ss).cloSym) :=
  letI := oneCl (progR dr ss)
  specX_rt hT hX h hcomp htag (Hydropus.IO.one_ok hone)
    (fun b g _ => ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨us, _, h1, h2, _⟩ => by simp [arR, eq_of_beq h1] at h2⟩) N b

omit [PrimCost] in
/-- **Every declaration of a checked program returns within its cost**, over the ideal runtime (`specX_rt` over the kernels for numbers). -/
theorem specX_total [LiveB] [Cl] {T : MTy → TypeAttr} {B lim : Nat}
    (hT : RcLink.TOK T) (hB : lim ≤ B) (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) (htag : tagsRB dr = true)
    (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs) (hA : Cl.OK dr ss)
    (hpart : ∀ b, ∀ g ∈ Cs, ApplySpecT ⟨lim, b⟩ (rtRN dr ss) (progR dr ss) (limI T B (tableR dr ss Cs Bs)) partBud
      (fun vc vx => ∃ us, vc = .pap g us ∧ Cl.clo g us.length ∧ us.length + 1 < arR dr ss g ∧ (∀ u ∈ us, CValP Cs (arR dr ss) u) ∧
        CValP Cs (arR dr ss) vx) (Cs.map (rtRN dr ss).cloSym)) (N : Nat) :
    ∀ b, @SpecX numCost _ _ ⟨lim, b⟩ _ (xR ss).x (rtRN dr ss) (progR dr ss) F (limI T B (tableR dr ss Cs Bs)) Cs Bs (spR ss) (arR dr ss) N
      (Cs.map (rtRN dr ss).cloSym) :=
  letI := numCost
  specX_rt hT (rtX_num hT hB h hbig) h hcomp htag hA hpart N

omit [PrimCost] in
/-- **As `specX_total`, for a program whose closures each lack exactly one argument** (`oneB`): no application leaves a closure of the same function. -/
theorem specX_one [LiveB] {T : MTy → TypeAttr} {B lim : Nat}
    (hT : RcLink.TOK T) (hB : lim ≤ B) (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) (htag : tagsRB dr = true)
    (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs) (hone : oneB dr ss = true) (N b : Nat) :
    @SpecX numCost _ _ ⟨lim, b⟩ (oneCl (progR dr ss)) (xR ss).x (rtRN dr ss) (progR dr ss) F (limI T B (tableR dr ss Cs Bs)) Cs Bs (spR ss)
      (arR dr ss) N (Cs.map (rtRN dr ss).cloSym) :=
  letI := oneCl (progR dr ss)
  specX_total hT hB h hcomp htag hbig (Hydropus.IO.one_ok hone)
    (fun b g _ => ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨us, _, h1, h2, _⟩ => by simp [arR, eq_of_beq h1] at h2⟩) N b
end

end PureVeir.Proof.RcRet.Tok
