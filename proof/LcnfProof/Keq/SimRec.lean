import LcnfProof.Keq.SimJoin
import LcnfProof.Total.Rebuild
import LcnfProof.Total.RTy

/-!
# Structural recursion

A declaration `g` that the kernel evaluates through its compiled pre-definition (the δ rule for
pre-definitions, `EvalEnv.recPre?`) and whose code calls itself on a field of its decreasing argument. The
simulation of such a call is by strong induction on the size (`Total.vsz`, which gives constants
size `0`, `LcnfProof/Total/Rebuild.lean`) of the value of the
decreasing argument: the recursion context `RCtx` names the function (`RSelf`), the variables
whose values are at most that size (`le`) and those whose values are smaller (`lt`, the fields
obtained by `cases` on them); `RecHyp` is the induction hypothesis for the calls.

Kernel side: `srcEval_app_deltaRec_inv` (a saturated application of `g` is evaluated by
`deltaRec` only; a partial one has no value, `srcEval_partial_none`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- A declaration with parameters, applied to as many values as it has parameters, runs its
code with the parameters bound. -/
theorem constApp_of_body {P : Prog} {g : Name} {dg : Decl .pure} {body : Code .pure}
    {ws : List Val} {n : Nat} {w : Val} (hpc : P.ctor? g = none) (hd : P.decl? g = some dg)
    (hb : dg.value = .code body) (hpos : 0 < dg.params.size) (hwl : ws.length = dg.params.size)
    (hrun : evalCode P n (bindParams [] (declParams dg) ws) body = .ok w) :
    constApp P (n + 2) g ws = .ok w := by
  have hne : dg.params.isEmpty = false := by
    have h0 : dg.params.size ≠ 0 := by omega
    simpa [Array.isEmpty] using h0
  have hrun' := evalCode_mono hrun (Nat.le_succ n)
  obtain ⟨w0, ws0, rfl⟩ : ∃ w0 ws0, ws = w0 :: ws0 := by
    cases ws with
    | nil => simp at hwl; omega
    | cons w0 ws0 => exact ⟨w0, ws0, rfl⟩
  have htake : (w0 :: ws0).take dg.params.size = w0 :: ws0 := by
    rw [List.take_of_length_le]; rw [hwl]
  have hdrop : (w0 :: ws0).drop dg.params.size = [] := by
    rw [List.drop_eq_nil_of_le]; rw [hwl]
  have hnlt : ¬ (w0 :: ws0).length < dg.params.size := by rw [hwl]; omega
  simp only [constApp, hpc, hd, hb, hne, Bool.false_eq_true, ite_false, applyVal, List.nil_append,
    hnlt, htake, hdrop]
  show (evalCode P (n + 1) (bindParams [] (declParams dg) (w0 :: ws0)) body >>=
    fun r => applyVal P (n + 1) r []) = .ok w
  rw [hrun']; rfl

theorem mkAppN_eq_app {f F a : Expr} {bs : List Expr}
    (h : mkAppN f bs.toArray = .app F a) (hf : ∀ F' a', f ≠ .app F' a') :
    ∃ bs', bs = bs' ++ [a] ∧ F = mkAppN f bs'.toArray := by
  induction bs using List.reverseRecOn with
  | nil => exact absurd h (hf F a)
  | append_singleton bs b _ =>
    rw [mkAppN_snoc] at h
    cases h
    exact ⟨bs, rfl, rfl⟩

section deltaRec

variable {g : Name} {ci : ConstantInfo} {pre : Expr} {us : List Level}

/-- Source evaluation of a spine of a declaration evaluated through its pre-definition: `deltaRec` at the
spine, or an application whose head (a shorter spine) has a value. -/
theorem srcEval_recSpine_cases (hf : findDecl σ.decls g = some ci) (hdef : ci.isDefinition = true)
    (hcs : σ.casesOn? g = none) (hat : σ.isAtom g = false) (hpre : σ.recPre? ci = some pre)
    {bs : List Expr} {v : Expr} (h : SrcEval σ C (mkAppN (.const g us) bs.toArray) v) :
    (bs.length = lamArity pre ∧ 0 < lamArity pre ∧ ∃ vs : List Expr, bs.length = vs.length ∧
      (∀ (i : Nat) a v, bs[i]? = some a → vs[i]? = some v → SrcEval σ C a v) ∧
      SrcEval σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v) ∨
    (∃ bs' a w, bs = bs' ++ [a] ∧ SrcEval σ C (mkAppN (.const g us) bs'.toArray) w) := by
  obtain ⟨dv, rfl⟩ : ∃ dv, ci = .defnInfo dv := by
    cases ci <;> simp [ConstantInfo.isDefinition] at hdef; exact ⟨_, rfl⟩
  have hhd : ∀ F' a', (Expr.const g us) ≠ .app F' a' := fun _ _ h => by cases h
  generalize hE : mkAppN (.const g us) bs.toArray = E at h
  cases h with
  | beta _ hG =>
    obtain ⟨bs', rfl, rfl⟩ := mkAppN_eq_app hE hhd
    exact .inr ⟨bs', _, _, rfl, hG⟩
  | appCong _ hG =>
    obtain ⟨bs', rfl, rfl⟩ := mkAppN_eq_app hE hhd
    exact .inr ⟨bs', _, _, rfl, hG⟩
  | zeta => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | mdata => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | proj => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | projProp => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | lit => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | atom ha => rw [← hE] at ha; exact absurd ha srcAtom_mkAppN_const
  | delta hu =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj (as' := []) hE
    simp [EvalEnv.unfold?, hf, hpre] at hu
  | constAtom hat' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj (as' := []) hE
    rw [hat] at hat'; cases hat'
  | deltaRec hf' _ _ _ _ hpre' hpos hlen hlen' hargs _ hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
    rw [hpre] at hpre'; cases hpre'
    exact .inl ⟨hlen, hpos, _, hlen', hargs, hv⟩
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    simp [EvalEnv.etaSpine?, hf, specialArity, hcs] at he
  | ctor hf' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
  | casesIota hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | casesLitZero hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | casesLitSucc hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | casesProof hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | quotMk hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
  | quotLift hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
  | recIota hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
  | recIotaMut hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'
  | recIotaNested hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hf] at hf'; cases hf'

/-- A spine shorter than the pre-definition's λs has no value. -/
theorem srcEval_partial_none (hf : findDecl σ.decls g = some ci) (hdef : ci.isDefinition = true)
    (hcs : σ.casesOn? g = none) (hat : σ.isAtom g = false) (hpre : σ.recPre? ci = some pre) :
    ∀ (k : Nat) (bs : List Expr), bs.length = k → k < lamArity pre →
      ∀ v, ¬ SrcEval σ C (mkAppN (.const g us) bs.toArray) v := by
  intro k
  induction k with
  | zero =>
    intro bs hk hlt v h
    rcases srcEval_recSpine_cases hf hdef hcs hat hpre h with ⟨hl, -⟩ | ⟨bs', a, w, rfl, -⟩
    · omega
    · simp at hk
  | succ k ih =>
    intro bs hk hlt v h
    rcases srcEval_recSpine_cases hf hdef hcs hat hpre h with ⟨hl, -⟩ | ⟨bs', a, w, rfl, hw⟩
    · omega
    · exact ih bs' (by simp at hk; omega) (by omega) w hw

/-- **`deltaRec` inversion.** A saturated application of a declaration evaluated through its
pre-definition: the arguments evaluate to `vs`, and the value is that of the pre-definition
applied to `vs`. -/
theorem srcEval_app_deltaRec_inv (hf : findDecl σ.decls g = some ci)
    (hdef : ci.isDefinition = true) (hcs : σ.casesOn? g = none) (hat : σ.isAtom g = false)
    (hpre : σ.recPre? ci = some pre) {bs : List Expr} {v : Expr} (hlen : bs.length = lamArity pre)
    (h : SrcEval σ C (mkAppN (.const g us) bs.toArray) v) :
    ∃ vs : List Expr, bs.length = vs.length ∧
      (∀ (i : Nat) a v, bs[i]? = some a → vs[i]? = some v → SrcEval σ C a v) ∧
      SrcEval σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v := by
  rcases srcEval_recSpine_cases hf hdef hcs hat hpre h with
    ⟨-, -, hvs⟩ | ⟨bs', a, w, rfl, hw⟩
  · exact hvs
  · exact absurd hw (srcEval_partial_none hf hdef hcs hat hpre _ bs' rfl
      (by simp at hlen; omega) w)

end deltaRec

theorem VRelL.length_eq : ∀ {as : List Expr} {ws : List Val}, VRelL σ as ws → as.length = ws.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [VRelL.length_eq h]

/-! ## The recursion context -/

/-- The declaration whose calls to itself the code makes: its name and levels, its pre-definition
at these levels, its parameters, those of them that hold numbers, the index of the decreasing
parameter, and the positions of the arguments that are fixed closed terms in every call (the type
arguments of a polymorphic declaration at a monomorphic call site). -/
structure RSelf where
  g : Name
  us : List Level
  E : Expr
  ps : List FVarId
  Ng : List FVarId
  i : Nat
  fx : List (Nat × Expr)
  /-- The parameters with a run-time type (`Total.RTy`), which every call to itself gives values
  of these types. -/
  Tg : List (FVarId × Total.RTy)

/-- The recursion context: the declaration (if any), the variables whose values are at most the
size of the decreasing argument (`le`), those whose values are smaller (`lt`), and the variables
of `lt` refined by a `cases` (`rb`: the variable, the number of parameters of the constructor, the
fields), so that the constructor rebuilt from the fields is smaller as well. -/
structure RCtx where
  self : Option RSelf
  le : List FVarId
  lt : List FVarId
  rb : List (FVarId × Nat × List FVarId)
  /-- The variables holding run-time values of the given types (`Total.TyEnv`). -/
  ty : List (FVarId × Total.RTy)

/-- No recursion. -/
def RCtx.none : RCtx := ⟨.none, [], [], [], []⟩

/-- The context of the alternatives of a `cases` on the major premise `m` binding the fields `ps`:
if the major is a variable of `le` or `lt`, the fields are smaller. -/
def RCtx.ext (R : RCtx) (m : Expr) (ps : List FVarId) : RCtx :=
  match m with
  | .fvar q => if q ∈ R.le ∨ q ∈ R.lt then ⟨R.self, R.le, ps ++ R.lt, R.rb, R.ty⟩ else R
  | _ => R

/-- The context with the variables of `Γ` added to the typing context. -/
def RCtx.withTy (R : RCtx) (Γ : List (FVarId × Total.RTy)) : RCtx :=
  ⟨R.self, R.le, R.lt, R.rb, Γ ++ R.ty⟩

/-- `ext` for the alternative of a constructor with `np` parameters, recording the refinement of a
major premise of `lt` into the constructor of the fields `ps`. -/
def RCtx.extR (R : RCtx) (m : Expr) (np : Nat) (ps : List FVarId) : RCtx :=
  match m with
  | .fvar q =>
    if q ∈ R.lt then ⟨R.self, R.le, ps ++ R.lt, (q, np, ps) :: R.rb, R.ty⟩
    else if q ∈ R.le then ⟨R.self, R.le, ps ++ R.lt, R.rb, R.ty⟩ else R
  | _ => R

/-- The induction hypothesis for the calls of the declaration to itself, at a bound `B` on the
size of the decreasing argument that the variables of `le`/`lt` respect. -/
def RecHyp (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (R : RCtx)
    (θ : List (FVarId × Expr)) : Prop :=
  match R.self with
  | .none => True
  | some s => ∃ B : Nat, (∀ y ∈ R.le, ∃ a, sfind θ y = some a ∧ Total.vsz a ≤ B) ∧
      (∀ y ∈ R.lt, ∃ a, sfind θ y = some a ∧ Total.vsz a < B) ∧
      (∀ e ∈ R.rb, e.1 ∈ R.lt ∧ (∀ p ∈ e.2.2, p ∈ R.lt) ∧
        ∃ (k : Name) (us' : List Level) (pars fs : List Expr),
        sfind θ e.1 = some (mkAppN (.const k us') (pars ++ fs).toArray) ∧ pars.length = e.2.1 ∧
        e.2.2.map (sfind θ) = fs.map some) ∧
      ∀ (ws : List Val) (vs : List Expr) (v : Expr), VRelL σ vs ws →
        (∀ a ∈ vs, SimIota.Res σ C a) → vs.length = s.ps.length →
        (∃ a, vs[s.i]? = some a ∧ Total.vsz a < B) →
        (∀ q ∈ s.Ng, ∃ (j : Nat), s.ps[j]? = some q ∧ ∃ n, ws[j]? = some (.nat n)) →
        (∀ qt ∈ s.Tg, ∃ (j : Nat), s.ps[j]? = some qt.1 ∧ ∃ w, ws[j]? = some w ∧
          Total.HasTy qt.2 w) →
        (∀ jt ∈ s.fx, vs[jt.1]? = some jt.2) →
        SrcEval σ C (mkAppN s.E vs.toArray) v → ∃ n w, constApp P n s.g ws = .ok w ∧ VRel σ v w

theorem RecHyp.withTy {P : Prog} {R : RCtx} {θ : List (FVarId × Expr)} (h : RecHyp σ C P R θ)
    (Γ : List (FVarId × Total.RTy)) : RecHyp σ C P (R.withTy Γ) θ := h

theorem recHyp_none {P : Prog} (θ : List (FVarId × Expr)) : RecHyp σ C P RCtx.none θ := trivial

/-- The hypothesis is kept by a substitution that agrees on the variables of `le` and `lt`. -/
theorem RecHyp.ext {P : Prog} {R : RCtx} {θ θ' : List (FVarId × Expr)}
    (hθ : ∀ s, R.self = some s → ∀ y, (y ∈ R.le ∨ y ∈ R.lt) → sfind θ' y = sfind θ y)
    (h : RecHyp σ C P R θ) : RecHyp σ C P R θ' := by
  unfold RecHyp at h ⊢
  cases hs : R.self with
  | none => trivial
  | some s =>
    rw [hs] at h
    obtain ⟨B, hle, hlt, hrb, hcall⟩ := h
    refine ⟨B, fun y hy => ?_, fun y hy => ?_, fun e he => ?_, hcall⟩
    · rw [hθ s hs y (.inl hy)]; exact hle y hy
    · rw [hθ s hs y (.inr hy)]; exact hlt y hy
    · obtain ⟨hy, hps, k, us', pars, fs, hv, hl, hf⟩ := hrb e he
      refine ⟨hy, hps, k, us', pars, fs, by rw [hθ s hs _ (.inr hy)]; exact hv, hl, ?_⟩
      rw [← hf]
      exact List.map_congr_left fun p hp => hθ s hs p (.inr (hps p hp))

/-- The variables of `le` and `lt` have values under a substitution with the hypothesis. -/
theorem RecHyp.bound {P : Prog} {R : RCtx} {θ : List (FVarId × Expr)} (h : RecHyp σ C P R θ)
    {s : RSelf} (hs : R.self = some s) :
    ∀ y, (y ∈ R.le ∨ y ∈ R.lt) → ∃ a, sfind θ y = some a := by
  unfold RecHyp at h
  rw [hs] at h
  obtain ⟨B, hle, hlt, -, -⟩ := h
  rintro y (hy | hy)
  · obtain ⟨a, ha, -⟩ := hle y hy; exact ⟨a, ha⟩
  · obtain ⟨a, ha, -⟩ := hlt y hy; exact ⟨a, ha⟩

theorem RCtx.ext_self (R : RCtx) (m : Expr) (ps : List FVarId) : (R.ext m ps).self = R.self := by
  unfold RCtx.ext; split
  · split <;> rfl
  · rfl

theorem RCtx.ext_le (R : RCtx) (m : Expr) (ps : List FVarId) : (R.ext m ps).le = R.le := by
  unfold RCtx.ext; split
  · split <;> rfl
  · rfl

theorem RCtx.ext_rb (R : RCtx) (m : Expr) (ps : List FVarId) : (R.ext m ps).rb = R.rb := by
  unfold RCtx.ext; split
  · split <;> rfl
  · rfl

theorem RCtx.ext_ty (R : RCtx) (m : Expr) (ps : List FVarId) : (R.ext m ps).ty = R.ty := by
  unfold RCtx.ext; split
  · split <;> rfl
  · rfl

theorem RCtx.lt_ext {R : RCtx} {m : Expr} {ps : List FVarId} {y : FVarId} (h : y ∈ R.lt) :
    y ∈ (R.ext m ps).lt := by
  unfold RCtx.ext; split
  · split
    · exact List.mem_append_right _ h
    · exact h
  · exact h

/-- The alternatives of a `cases`: the substitution extended by the fields `ps`, which are smaller
than the value of the major premise when it is a variable. -/
theorem RecHyp.ext_fields {P : Prog} {R : RCtx} {θ θ' : List (FVarId × Expr)}
    (h : RecHyp σ C P R θ) (m : Expr) (ps : List FVarId)
    (hθ : ∀ y, y ∉ ps → sfind θ' y = sfind θ y)
    (hdisj : ∀ s, R.self = some s → ∀ y, (y ∈ R.le ∨ y ∈ R.lt) → y ∉ ps)
    (hps : ∀ y ∈ ps, ∃ a, sfind θ' y = some a ∧
      ∀ q b, m = .fvar q → sfind θ q = some b → Total.vsz a < Total.vsz b) :
    RecHyp σ C P (R.ext m ps) θ' := by
  unfold RecHyp at h ⊢
  rw [RCtx.ext_self, RCtx.ext_le]
  cases hs : R.self with
  | none => trivial
  | some s =>
    rw [hs] at h
    obtain ⟨B, hle, hlt, hrb, hcall⟩ := h
    have hle' : ∀ y ∈ R.le, ∃ a, sfind θ' y = some a ∧ Total.vsz a ≤ B := fun y hy => by
      rw [hθ y (hdisj s hs y (.inl hy))]; exact hle y hy
    have hlt' : ∀ y ∈ R.lt, ∃ a, sfind θ' y = some a ∧ Total.vsz a < B := fun y hy => by
      rw [hθ y (hdisj s hs y (.inr hy))]; exact hlt y hy
    refine ⟨B, hle', fun y hy => ?_, fun e he => ?_, hcall⟩
    · unfold RCtx.ext at hy
      split at hy
      · rename_i q
        split at hy
        · rename_i hq
          rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨a, ha, hsz⟩ := hps y hy
            refine ⟨a, ha, ?_⟩
            rcases hq with hq | hq
            · obtain ⟨b, hb, hb'⟩ := hle q hq
              have := hsz q b rfl hb; omega
            · obtain ⟨b, hb, hb'⟩ := hlt q hq
              have := hsz q b rfl hb; omega
          · exact hlt' y hy
        · exact hlt' y hy
      · exact hlt' y hy
    · rw [RCtx.ext_rb] at he
      obtain ⟨hy, hpe, k, us', pars, fs, hv, hl, hf⟩ := hrb e he
      refine ⟨RCtx.lt_ext hy, fun p hp => RCtx.lt_ext (hpe p hp), k, us', pars, fs, ?_, hl, ?_⟩
      · rw [hθ _ (hdisj s hs _ (.inr hy))]; exact hv
      · rw [← hf]
        exact List.map_congr_left fun p hp => hθ p (hdisj s hs p (.inr (hpe p hp)))

theorem RCtx.extR_self (R : RCtx) (m : Expr) (np : Nat) (ps : List FVarId) :
    (R.extR m np ps).self = R.self := by
  unfold RCtx.extR; split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem RCtx.extR_le (R : RCtx) (m : Expr) (np : Nat) (ps : List FVarId) :
    (R.extR m np ps).le = R.le := by
  unfold RCtx.extR; split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem RCtx.extR_ty (R : RCtx) (m : Expr) (np : Nat) (ps : List FVarId) :
    (R.extR m np ps).ty = R.ty := by
  unfold RCtx.extR; split
  · split
    · rfl
    · split <;> rfl
  · rfl

/-- `ext_fields` for `extR`: when the major premise is a variable of `lt` whose value is the
constructor with `np` parameters of the values of the fields `ps`, the refinement is recorded. -/
theorem RecHyp.ext_fieldsR {P : Prog} {R : RCtx} {θ θ' : List (FVarId × Expr)}
    (h : RecHyp σ C P R θ) (m : Expr) (np : Nat) (ps : List FVarId)
    (hθ : ∀ y, y ∉ ps → sfind θ' y = sfind θ y)
    (hdisj : ∀ s, R.self = some s → ∀ y, (y ∈ R.le ∨ y ∈ R.lt) → y ∉ ps)
    (hps : ∀ y ∈ ps, ∃ a, sfind θ' y = some a ∧
      ∀ q b, m = .fvar q → sfind θ q = some b → Total.vsz a < Total.vsz b)
    (hshape : ∀ q b, m = .fvar q → q ∈ R.lt → sfind θ q = some b →
      ∃ (k : Name) (us' : List Level) (pars fs : List Expr),
      b = mkAppN (.const k us') (pars ++ fs).toArray ∧ pars.length = np ∧
      ps.map (sfind θ') = fs.map some) :
    RecHyp σ C P (R.extR m np ps) θ' := by
  have he := RecHyp.ext_fields h m ps hθ hdisj hps
  unfold RCtx.extR
  split
  · rename_i q
    split
    · rename_i hq
      unfold RecHyp at h ⊢
      cases hs : R.self with
      | none => trivial
      | some s =>
        rw [hs] at h
        obtain ⟨B, hle, hlt, hrb, hcall⟩ := h
        refine ⟨B, fun y hy => ?_, fun y hy => ?_, fun e he => ?_, hcall⟩
        · rw [hθ y (hdisj s hs y (.inl hy))]; exact hle y hy
        · rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨a, ha, hsz⟩ := hps y hy
            obtain ⟨b, hb, hb'⟩ := hlt q hq
            exact ⟨a, ha, by have := hsz q b rfl hb; omega⟩
          · rw [hθ y (hdisj s hs y (.inr hy))]; exact hlt y hy
        · rcases List.mem_cons.mp he with rfl | he
          · obtain ⟨b, hb, -⟩ := hlt q hq
            obtain ⟨k, us', pars, fs, rfl, hl, hf⟩ := hshape q b rfl hq hb
            refine ⟨List.mem_append_right _ hq, fun p hp => List.mem_append_left _ hp,
              k, us', pars, fs, ?_, hl, hf⟩
            rw [hθ q (hdisj s hs q (.inr hq))]; exact hb
          · obtain ⟨hy, hpe, k, us', pars, fs, hv, hl, hf⟩ := hrb e he
            refine ⟨List.mem_append_right _ hy, fun p hp => List.mem_append_right _ (hpe p hp),
              k, us', pars, fs, ?_, hl, ?_⟩
            · rw [hθ _ (hdisj s hs _ (.inr hy))]; exact hv
            · rw [← hf]
              exact List.map_congr_left fun p hp => hθ p (hdisj s hs p (.inr (hpe p hp)))
    · split
      · rename_i hq' hq
        have hext : R.ext (.fvar q) ps = ⟨R.self, R.le, ps ++ R.lt, R.rb, R.ty⟩ := by
          simp [RCtx.ext, hq]
        rw [hext] at he; exact he
      · rename_i hq' hq
        have hext : R.ext (.fvar q) ps = R := by
          simp [RCtx.ext, hq, hq']
        rw [hext] at he; exact he
  · rename_i hm
    have hext : R.ext m ps = R := by
      cases m <;> simp_all [RCtx.ext]
    rw [hext] at he; exact he

end LcnfProof.Keq
