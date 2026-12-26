import LcnfProof.Init.FunH
import LcnfProof.Init.FunSpineC
import LcnfProof.Init.FunCallH
import LcnfProof.Init.FunCasesTH

/-!
# A check of code under `FRelH`, for local functions with function-typed parameters

`fchkH` synthesises the run-time type `t` at which code returns under `FRelH` (`FSemTH`,
`Init/FunH.lean`): the body of a local function whose parameters (data and functions) are
variables of `Φ` at their types.

* data code without variables of `Φ` in its kernel term, by the oracle `rec` (`VCode`,
  `fsemTH_leaf`);
* `return x` of a variable of `Φ` (`fsemTH_ret`);
* `let r := f y` with `f` of `Φ` at `a ⇒ b` and `y` of `Φ` at `a` (`LRel`'s arrow case at one
  argument: `vsemFH_app1`), `r` a variable of `Φ` at `b`, or a data variable at `b = data none`;
* `let r := g y₁ … yₖ` a call of a constant on data variables (`vsem_of_callSrc` with no
  function-typed variable, `vsemH_of_vsem`), `r` a data variable or a variable of `Φ` at
  `data none` (so that it can be the argument of a parameter);
* a conversion step of the kernel term;
* a variable of `Φ` at `data none` moved into the data substitution (`fsemTH_demote`);
* a local function, its parameters in `Φ` at the run-time types of their Lean types, its body
  checked by `fchkH` (`fsemTH_funH`; under `FRelH` the closure needs no arity).

`funH` is the `fun` case of `fchkR` for a local function with parameters at the run-time types of
their Lean types (`ftyOfType`), its body checked by `fchkH` with every parameter in `Φ`, sound by
`fsem_funH`.

The further cases `fchkHX`:

* `let r := f y₁ … yₖ` with `f` of `Φ` at `a₁ ⇒ … ⇒ aₖ ⇒ b` and the `yᵢ` of `Φ` at `aᵢ`
  (`vsemFH_appN`): `LRel.appN` reads the spine prefix by prefix (`SpineEval`), which
  `spineEval_of_eval_res` (`Init/FunSpineC.lean`) gives for every result bound to `f`, a constant
  head included;
* `let r := g y₁ … yₖ` a call whose arguments may be variables of `Φ` (`vsemH_call`): the callee
  unfolded by δ, its body checked at the call site by `fchkH` with its function-typed parameters
  in `Φ` (`calleeHB`), so that it has `CallSemH` (`Init/FunCallH.lean`, `callSemH_delta`); the
  callee table gives `CallSem`, whose function arguments have `KVal`.

The check `fchkHS`, the last alternative of `fchkH`:

* the cases of `fchkH`, under the hypothesis `HS ctx sH` (`FCtx.H` for the calls to itself on
  data, `SelfH sH` for the calls to itself whose arguments are variables of `Φ`: `CallSemH`,
  `Init/FunCallH.lean`), with a table `tblH` of `CallSemH` entries;
* `cases` (`casesRT`, `Init/FunChkRT.lean`), its alternatives using variables of `Φ`
  (`casesRT_soundH`, `Init/FunCasesTH.lean`), and `casesRH` with the alternative of a constructor
  without fields returning the discriminant (`casesRH_soundH`);
* `appHD`: `let r := f y₁ … yₖ` with `f` of `Φ` and arguments of `Φ` or data variables of the
  substitution (a field bound by a `cases`) at `data none` (`vsemFH_appND`);
* `callHS`: `let r := g y₁ … yₖ` with arguments of `Φ` to the declaration itself on a smaller
  decreasing argument or to a declaration of `tblH` (`callSrcH`), or to a recursive callee
  evaluated through its pre-definition whose body `fchkHS` checks at the call site with the
  callee's own calls to itself by `CallSemH` (`calleeHRB`, sound by `callSemH_rec`).

`fchkH` reaches `fchkHS` with no declaration calling itself under `CallSemH` and an empty table;
`fchkH_sound` keeps its statement (`HS ctx none` follows from `FCtx.H`). `CallSem` does not give
`CallSemH`, so the self entry of
`FCtx` is not reused for the calls on variables of `Φ`.

Counterpart: CertiRocq's `cc_approx_val` at `Vfun` (`LambdaANF/logical_relations_cc.v:64`); the
rule `anf_App` of `anf_cvt_rel` (`LambdaBox_to_LambdaANF/anf.v:447`) applies one argument per
call, as `fchkH`'s application case; a recursive callee by the fixpoint case of
`logical_relations_cc.v` (`Fix_cases`), by induction on the decreasing argument
(`callSemH_rec`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest

namespace LcnfProof.Init.FunChkH

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunRec LcnfProof.Init.FunCall LcnfProof.Init.FunSplit Front.Lcnf.Check
  LcnfProof.Init.FunChk LcnfProof.Init.CloData LcnfProof.Init.CloCap LcnfProof.Init.CloRet
  LcnfProof.Init.FunChkX LcnfProof.Init.FunPap LcnfProof.Init.FunH LcnfProof.Init.CloSim

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-! ## Values under `FRelH` -/

/-- `VSem` under `FRelH`. -/
def VSemH (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (H : Nat → Prop)
    (Φ : List (FVarId × FTy × Expr)) (N : List FVarId) (R : RCtx) (val : LetValue .pure)
    (a : Expr) : Prop :=
  ∀ (θ : List (FVarId × Expr)) (ρ : Env) (B : Nat) (va : Expr), NatEnv N ρ →
    Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → SzOK R θ B → H B → FRelH σ C P Φ ρ →
    SrcEval σ C (substF (phiSubst Φ ++ θ) 0 a) va → ∃ n w, evalLet P n ρ val = .ok w ∧ VRel σ va w

/-- `VSemF` under `FRelH`, the value a result related at `t`. -/
def VSemFH (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (H : Nat → Prop)
    (Φ : List (FVarId × FTy × Expr)) (N : List FVarId) (R : RCtx) (t : FTy) (val : LetValue .pure)
    (a : Expr) : Prop :=
  ∀ (θ : List (FVarId × Expr)) (ρ : Env) (B : Nat) (va : Expr), NatEnv N ρ →
    Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → SzOK R θ B → H B → FRelH σ C P Φ ρ →
    SrcEval σ C (substF (phiSubst Φ ++ θ) 0 a) va →
      ∃ n w, evalLet P n ρ val = .ok w ∧ SimIota.Res σ C va ∧ LRel σ C P t va w

theorem FRelH.bound {P : Prog} {Φ : List (FVarId × FTy × Expr)} {ρ : Env}
    (h : FRelH σ C P Φ ρ) {x : FVarId} (hx : ρ.find? x = none) : x ∉ dom Φ := by
  intro hm
  simp only [dom, List.mem_map] at hm
  obtain ⟨⟨f, t, lam⟩, hf, rfl⟩ := hm
  obtain ⟨-, fv, hfv, -⟩ := h f t lam hf
  rw [hx] at hfv; cases hfv

/-- **`let` of data** under `FRelH` (`fsemT_let`). -/
theorem fsemTH_let {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {t : FTy} {e e' a : Expr} {d : LetDecl .pure} {k : Code .pure}
    (hv : VSemH σ C P H Φ N R d.value a) (hs : Split σ C d.fvarId a e e')
    (hk : FSemTH σ C P H Φ N R t e' k) : FSemTH σ C P H Φ N R t e (.let d k) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨va, ha, he'⟩ := hs _ v hev
  obtain ⟨n1, w1, hl, hvr⟩ := hv θ ρ B va hne hty hsr hsz hH hΦ ha
  have hfr' := hfr.letFresh (by intro _ _ _ h; cases h)
  cases hfr' with
  | let_ hx hfk =>
    have hxΦ := FRelH.bound hΦ hx
    rw [substF_phi_cons hxΦ] at he'
    obtain ⟨n2, w, hrun, hvw⟩ := hk ((d.fvarId, va) :: θ) ((d.fvarId, w1) :: ρ) B v
      (hne.cons hx w1) (hty.cons hx w1) (SubstRel.cons2 hsr hx (SimIota.res_of_eval ha) hvr)
      (hsz.cons hsr hx va) hH (hΦ.cons hx w1) (Or.inl (hfk w1)) he'
    refine ⟨max n1 n2 + 1, w, ?_, hvw⟩
    simp only [evalCode]
    rw [evalLet_mono hl (Nat.le_max_left n1 n2)]
    exact evalCode_mono hrun (Nat.le_max_right n1 n2)

/-- **`let` at a run-time type** under `FRelH` (`fsemT_letF`). -/
theorem fsemTH_letF {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {t t' : FTy} {e e' a : Expr} {d : LetDecl .pure} {k : Code .pure}
    (hv : VSemFH σ C P H Φ N R t' d.value a) (hs : Split σ C d.fvarId a e e')
    (hk : ∀ va, FSemTH σ C P H ((d.fvarId, t', va) :: Φ) N R t e' k) :
    FSemTH σ C P H Φ N R t e (.let d k) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨va, ha, he'⟩ := hs _ v hev
  obtain ⟨n1, w1, hl, hres, hlr⟩ := hv θ ρ B va hne hty hsr hsz hH hΦ ha
  have hfr' := hfr.letFresh (by intro _ _ _ h; cases h)
  cases hfr' with
  | let_ hx hfk =>
    have hev' : SrcEval σ C (substF (phiSubst ((d.fvarId, t', va) :: Φ) ++ θ) 0 e') v := he'
    obtain ⟨n2, w, hrun, hvw⟩ := hk va θ ((d.fvarId, w1) :: ρ) B v (hne.cons hx w1)
      (hty.cons hx w1) (hsr.cons hx w1) hsz hH (hΦ.cons2 hx hres hlr) (Or.inl (hfk w1)) hev'
    refine ⟨max n1 n2 + 1, w, ?_, hvw⟩
    simp only [evalCode]
    rw [evalLet_mono hl (Nat.le_max_left n1 n2)]
    exact evalCode_mono hrun (Nat.le_max_right n1 n2)

/-- **`return x`** of a variable of `Φ` under `FRelH`. -/
theorem fsemTH_ret {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {x : FVarId} {t : FTy} {ex : Expr} (hnd : (dom Φ).Nodup) (hm : (x, t, ex) ∈ Φ) :
    FSemTH σ C P H Φ N R t (.fvar x) (.return x) := by
  intro θ ρ B v _ _ _ _ _ hΦ _ hev
  obtain ⟨hres, fv, hfv, hlr⟩ := hΦ x t ex hm
  rw [substF_fvar_some (sfind_phi_fun hnd hm)] at hev
  have hve := fixed_of_res hres v hev
  subst hve
  exact ⟨1, fv, by simp [evalCode, hfv, Res.ofOption], hres, hlr⟩

/-- **Data code without variables of `Φ`** in its kernel term, by `VCode` (`fsem_of_vcode`). -/
theorem fsemTH_leaf {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {H : Nat → Prop}
    {Φ : List (FVarId × FTy × Expr)} {N : List FVarId} {R : RCtx} {e : Expr} {c : Code .pure}
    (hself : R.self = none) (hc : VCode σ C P N R [] [] e c)
    (hocc : ∀ x ∈ Φ, fvOcc x.1 e = false) (hnf : ∀ d k h, c ≠ .fun d k h) :
    FSemTH σ C P H Φ N R (.data none) e c := by
  intro θ ρ B v hne hty hsr hsz hH _ hfr hev
  rw [substF_phi hocc] at hev
  obtain ⟨n, w, hrun, hvr⟩ := fsem_of_vcode (Φ := []) (H := H) hwf hN hself hc (by simp) hnf θ ρ B v
    hne hty hsr hsz hH (fun _ _ _ h => by cases h) hfr (by simpa [phiSubst] using hev)
  exact ⟨n, w, hrun, SimIota.res_of_eval hev, hvr⟩

/-- A value without variables of `Φ` in its kernel term, from `VSem` with no function-typed
variable. -/
theorem vsemH_of_vsem {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {a : Expr}
    (hocc : ∀ x ∈ Φ, fvOcc x.1 a = false) (h : VSem σ C P H [] N R val a) :
    VSemH σ C P H Φ N R val a := by
  intro θ ρ B va hne hty hsr hsz hH _ hev
  rw [substF_phi hocc] at hev
  exact h θ ρ B va hne hty hsr hsz hH (fun _ _ _ h => by cases h) (by simpa [phiSubst] using hev)

/-- **The application of a variable of `Φ` at `a ⇒ b` to a variable of `Φ` at `a`**: `LRel`'s
arrow case. -/
theorem vsemFH_app1 {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {f y : FVarId} {a b : FTy}
    {lf ly : Expr} (hval : val = .fvar f #[.fvar y]) (hnd : (dom Φ).Nodup)
    (hf : (f, .arr a b, lf) ∈ Φ) (hy : (y, a, ly) ∈ Φ) :
    VSemFH σ C P H Φ N R b val (.app (.fvar f) (.fvar y)) := by
  intro θ ρ B va _ _ _ _ _ hΦ hev
  obtain ⟨-, fv, hfv, hlf⟩ := hΦ f _ lf hf
  obtain ⟨hry, wy, hwy, hly⟩ := hΦ y _ ly hy
  rw [substF_app, substF_fvar_some (sfind_phi_fun hnd hf),
    substF_fvar_some (sfind_phi_fun hnd hy)] at hev
  have hres := SimIota.res_of_eval hev
  obtain ⟨n, r, hap, hr⟩ := hlf ly wy hry hly va hev hres
  refine ⟨n + 1, r, ?_, hres, hr⟩
  subst hval
  simp only [evalLet, argVals, List.mapM_cons, List.mapM_nil, argVal, hwy, hfv, Res.ofOption]
  exact hap

theorem vsemH_of_vsemFH {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {a : Expr}
    (h : VSemFH σ C P H Φ N R (.data none) val a) : VSemH σ C P H Φ N R val a := by
  intro θ ρ B va hne hty hsr hsz hH hΦ hev
  obtain ⟨n, w, hl, -, hr⟩ := h θ ρ B va hne hty hsr hsz hH hΦ hev
  exact ⟨n, w, hl, hr⟩

theorem vsemFH_of_vsemH {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {a : Expr}
    (h : VSemH σ C P H Φ N R val a) : VSemFH σ C P H Φ N R (.data none) val a := by
  intro θ ρ B va hne hty hsr hsz hH hΦ hev
  obtain ⟨n, w, hl, hr⟩ := h θ ρ B va hne hty hsr hsz hH hΦ hev
  exact ⟨n, w, hl, SimIota.res_of_eval hev, hr⟩

theorem resSubst_phiH {P : Prog} {Φ : List (FVarId × FTy × Expr)} {θ : List (FVarId × Expr)}
    {ρ : Env} (hsr : SubstRel σ C θ ρ) (hΦ : FRelH σ C P Φ ρ) :
    ResSubst σ C (phiSubst Φ ++ θ) := by
  intro p a hp
  unfold sfind at hp
  rw [List.find?_append] at hp
  cases hf : (phiSubst Φ).find? (·.1 == p) with
  | none =>
    rw [hf] at hp
    exact (hsr p a hp).1
  | some y =>
    rw [hf] at hp
    have hya : y.2 = a := by simpa using hp
    have hym := List.mem_of_find?_eq_some hf
    simp only [phiSubst, List.mem_map] at hym
    obtain ⟨⟨f, t, lam⟩, hm, rfl⟩ := hym
    subst hya
    exact (hΦ f t lam hm).1

/-- A conversion step of the kernel term under `FRelH`. -/
theorem fsemTH_conv {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {t : FTy} {e e' : Expr} {c : Code .pure}
    (hcv : ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v →
      SrcEval σ C (substF θ 0 e') v)
    (h : FSemTH σ C P H Φ N R t e' c) : FSemTH σ C P H Φ N R t e c := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  exact h θ ρ B v hne hty hsr hsz hH hΦ hfr (hcv _ (resSubst_phiH hsr hΦ) v hev)

/-! ## Moving a data variable of `Φ` into the substitution -/

theorem sfind_phi_mid (Φ1 Φ2 : List (FVarId × FTy × Expr)) (θ : List (FVarId × Expr))
    {y : FVarId} {x : Expr} {t : FTy} (hy : y ∉ dom (Φ1 ++ Φ2)) (q : FVarId) :
    sfind (phiSubst (Φ1 ++ (y, t, x) :: Φ2) ++ θ) q =
      sfind (phiSubst (Φ1 ++ Φ2) ++ (y, x) :: θ) q := by
  have hy1 : y ∉ dom Φ1 := fun h => hy (by simp only [dom, List.map_append, List.mem_append] at h ⊢; exact .inl h)
  have hy2 : y ∉ dom Φ2 := fun h => hy (by simp only [dom, List.map_append, List.mem_append] at h ⊢; exact .inr h)
  have e1 : phiSubst (Φ1 ++ (y, t, x) :: Φ2) ++ θ =
      phiSubst Φ1 ++ ((y, x) :: (phiSubst Φ2 ++ θ)) := by simp [phiSubst]
  have e2 : phiSubst (Φ1 ++ Φ2) ++ (y, x) :: θ = phiSubst Φ1 ++ (phiSubst Φ2 ++ (y, x) :: θ) := by
    simp [phiSubst]
  rw [e1, e2]
  simp only [sfind_append', sfind_cons']
  by_cases hq : y = q
  · subst hq
    rw [sfind_phi_none hy1, sfind_phi_none hy2]
    simp
  · simp only [if_neg hq]

theorem shapeOf_split {Φ : List (FVarId × FTy × Expr)} {Ft1 Ft2 : List (FVarId × FTy)}
    {y : FVarId} {t : FTy} (h : shapeOf Φ = Ft1 ++ (y, t) :: Ft2) :
    ∃ Φ1 x Φ2, Φ = Φ1 ++ (y, t, x) :: Φ2 ∧ shapeOf Φ1 = Ft1 ∧ shapeOf Φ2 = Ft2 := by
  unfold shapeOf at h
  obtain ⟨Φ1, Φ', rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
  obtain ⟨⟨y', t', x⟩, Φ2, rfl, he, h3⟩ := List.map_eq_cons_iff.mp h2
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨Φ1, x, Φ2, rfl, h1, h3⟩

/-- **A variable of `Φ` at `data none` moved into the data substitution**: its entry gives what
`SubstRel` asks (a result related by `VRel`). Not a variable of the size bounds `R.le`, `R.lt`. -/
theorem fsemTH_demote {P : Prog} {H : Nat → Prop} {Φ1 Φ2 : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {t : FTy} {e : Expr} {c : Code .pure} {y : FVarId} {x : Expr}
    (hy : y ∉ dom (Φ1 ++ Φ2)) (hle : y ∉ R.le) (hlt : y ∉ R.lt)
    (h : FSemTH σ C P H (Φ1 ++ Φ2) N R t e c) :
    FSemTH σ C P H (Φ1 ++ (y, .data none, x) :: Φ2) N R t e c := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨hrx, w, hw, hvx⟩ := hΦ y (.data none) x (by simp)
  have hvx' : VRel σ x w := by simpa [LRel] using hvx
  have hθ : ∀ q, q ≠ y → sfind ((y, x) :: θ) q = sfind θ q := fun q hq => by
    rw [sfind_cons', if_neg (Ne.symm hq)]
  have hsr' : SubstRel σ C ((y, x) :: θ) ρ := by
    intro p b hp
    by_cases hpy : p = y
    · subst hpy
      rw [show sfind ((p, x) :: θ) p = some x by simp [sfind]] at hp
      cases hp
      exact ⟨hrx, w, hw, hvx'⟩
    · rw [hθ p hpy] at hp; exact hsr p b hp
  have hsz' : SzOK R ((y, x) :: θ) B := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have hzy : z ≠ y := by rintro rfl; exact hle hz
      rw [hθ z hzy]; exact hsz.1 z hz
    · have hzy : z ≠ y := by rintro rfl; exact hlt hz
      rw [hθ z hzy]; exact hsz.2 z hz
  have hΦ' : FRelH σ C P (Φ1 ++ Φ2) ρ := fun f t' l hm => hΦ f t' l (by
    simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)
  have hev' : SrcEval σ C (substF (phiSubst (Φ1 ++ Φ2) ++ (y, x) :: θ) 0 e) v := by
    rw [← substF_ext e 0 fun q _ => sfind_phi_mid Φ1 Φ2 θ hy q]; exact hev
  exact h ((y, x) :: θ) ρ B v hne hty hsr' hsz' hH hΦ' hfr hev'


/-! ## A local function under `FRelH` -/

/-- **A local function under `FRelH`**: the closure (a λ, a result) enters `Φ` at
`a₁ ⇒ … ⇒ aₖ ⇒ t`, related by `lrel_clo_H`; under `FRelH` no arity is asked of it. -/
theorem fsemTH_funH {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {t t' : FTy} {as : List FTy} {e e' lam : Expr}
    {d : FunDecl .pure} {k : Code .pure} {hp : Purity.pure = .pure}
    (hps : funParams d ≠ []) (hnd : (funParams d).Nodup) (hlen : as.length = (funParams d).length)
    (har : (funParams d).length ≤ lamArity lam) (hlam : IsLam lam)
    (hocc : ∀ y ∈ funParams d, fvOcc y lam = false)
    (hbody : ∀ xs : List Expr, xs.length = (funParams d).length →
      FSemTH σ C P H ((parPhi (funParams d) as xs).reverse ++ Φ) N R t
        (betaN lam ((funParams d).map .fvar)) d.value)
    (hsub : ∀ θ0 : List (FVarId × Expr),
      substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0 e' = substF θ0 0 e)
    (hk : ∀ lamθ : Expr, FSemTH σ C P H ((d.fvarId, FTy.arrs as t, lamθ) :: Φ) N R t' e' k) :
    FSemTH σ C P H Φ N R t' e (.fun d k hp) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨hf0, hpf, hbf, hkf⟩ : FunFresh ρ (.fun d k hp) := by
    rcases hfr with h | h
    · cases h with
      | fun_ a b c d => exact ⟨a, b, c, d⟩
    · exact h
  have hlr := lrel_clo_H (funParams d) as (θ := θ) (B := B) (lam := lam) hps hnd hlen har hocc
    hpf hbody hne hty hsr hsz hH hΦ (fun ws => Or.inl (hbf ws))
  let Λ : Expr := substF (phiSubst Φ ++ θ) 0 lam
  have hisl : IsLam Λ := by
    obtain ⟨n, T, b, bi, rfl⟩ := hlam
    exact ⟨n, _, _, bi, rfl⟩
  let w : Val := .clo ρ (funParams d) d.value
  have hΦ' : FRelH σ C P ((d.fvarId, FTy.arrs as t, Λ) :: Φ) ((d.fvarId, w) :: ρ) :=
    hΦ.cons2 hf0 (isLam_res hisl) hlr
  have hev' : SrcEval σ C (substF (phiSubst ((d.fvarId, FTy.arrs as t, Λ) :: Φ) ++ θ) 0 e') v := by
    show SrcEval σ C (substF ((d.fvarId, substF (phiSubst Φ ++ θ) 0 lam) ::
      (phiSubst Φ ++ θ)) 0 e') v
    rw [hsub]; exact hev
  obtain ⟨m, w', hrun, hres, hvr⟩ := hk Λ θ ((d.fvarId, w) :: ρ) B v (hne.cons hf0 w)
    (hty.cons hf0 w) (hsr.cons hf0 w) hsz hH hΦ' (Or.inl (hkf w)) hev'
  exact ⟨m + 1, w', by simp only [evalCode]; exact hrun, hres, hvr⟩

/-! ## Several arguments, and calls with function arguments -/

/-- The arguments of `let r := f y₁ … yₖ` under `FRelH`: variables of `Φ` at the types `as`,
related by `LRelL` through their entries. -/
theorem argRelH {P : Prog} {Φ : List (FVarId × FTy × Expr)} {θ : List (FVarId × Expr)} {ρ : Env}
    (hnd : (dom Φ).Nodup) (hΦ : FRelH σ C P Φ ρ) :
    ∀ (ys : List FVarId) (as : List FTy), ys.length = as.length →
      (∀ (i : Nat) y a, ys[i]? = some y → as[i]? = some a → ∃ ly, (y, a, ly) ∈ Φ) →
      ∃ ws, (ys.map Arg.fvar).mapM (argVal ρ) = .ok ws ∧
        LRelL σ C P as (ys.map fun y => substF (phiSubst Φ ++ θ) 0 (.fvar y)) ws
  | [], [], _, _ => ⟨[], rfl, .nil⟩
  | y :: ys, a :: as, hl, hm => by
    obtain ⟨ly, hy⟩ := hm 0 y a rfl rfl
    obtain ⟨hr, w, hw, hlr⟩ := hΦ y a ly hy
    obtain ⟨ws, hmw, hl'⟩ := argRelH hnd hΦ ys as (by simpa using hl)
      (fun i y' a' h1 h2 => hm (i + 1) y' a' h1 h2)
    have hs : substF (phiSubst Φ ++ θ) 0 (.fvar y) = ly := substF_fvar_some (sfind_phi_fun hnd hy)
    refine ⟨w :: ws, ?_, ?_⟩
    · simp only [List.map_cons, List.mapM_cons, argVal, hw, Res.ofOption, hmw]
      rfl
    · simp only [List.map_cons]
      rw [hs]
      exact .cons hr hlr hl'
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- **`let r := f y₁ … yₖ` under `FRelH`** (`vsem_appVar` with `FRelH`): `f` of `Φ` at
`a₁ ⇒ … ⇒ aₖ ⇒ b`, each `yᵢ` of `Φ` at `aᵢ`. The kernel spine evaluates through its prefixes
for every result bound to `f` (`spineEval_of_eval_res`); `LRel.appN` relates the run. -/
theorem vsemFH_appN {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {f : FVarId} {ys : List FVarId}
    {as : List FTy} {b : FTy} {lf : Expr} (hval : val = .fvar f (ys.map Arg.fvar).toArray)
    (hnd : (dom Φ).Nodup) (hf : (f, FTy.arrs as b, lf) ∈ Φ) (hlen : ys.length = as.length)
    (hys : ∀ (i : Nat) y a, ys[i]? = some y → as[i]? = some a → ∃ ly, (y, a, ly) ∈ Φ) :
    VSemFH σ C P H Φ N R b val (mkAppN (.fvar f) (ys.map Expr.fvar).toArray) := by
  intro θ ρ B va _ _ _ _ _ hΦ hev
  obtain ⟨hrf, fv, hfv, hlf⟩ := hΦ f _ lf hf
  have hfs : substF (phiSubst Φ ++ θ) 0 (.fvar f) = lf := substF_fvar_some (sfind_phi_fun hnd hf)
  rw [substF_mkAppN, hfs, mkAppN_eq_foldl, List.map_map] at hev
  obtain ⟨hsp, -⟩ := FunSpineC.spineEval_of_eval_res hrf _ va hev
  obtain ⟨ws, hmw, hl⟩ := argRelH (θ := θ) hnd hΦ ys as hlen hys
  obtain ⟨n, r, hap, hvr⟩ := LRel.appN hlf hl hsp
  refine ⟨n + 1, r, ?_, SimIota.res_of_eval hev, hvr⟩
  subst hval
  simp only [evalLet, argVals, hmw, hfv]
  exact hap

/-- **A call under `FRelH`** of a callee with `CallSemH` (`vsem_call` under `FRelH`). -/
theorem vsemH_call {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {g : Name} {us0 us : List Level}
    {args : Array (Arg .pure)} {ys : List FVarId} {Ts : List (Option FTy)}
    {Q : Nat → List Expr → Prop} (hval : val = .const g us0 args rfl)
    (hargs : args.toList = ys.map Arg.fvar) (hnd : (dom Φ).Nodup) (hlen : ys.length = Ts.length)
    (hkind : ∀ (i : Nat) y t, ys[i]? = some y → Ts[i]? = some t → KindOK Φ y t)
    (hstrict : ∀ (as : List Expr) va, as.length = ys.length →
      SrcEval σ C (mkAppN (.const g us) as.toArray) va → ∀ a ∈ as, ∃ v, SrcEval σ C a v)
    (hcs : ∀ B, H B → FunCallH.CallSemH σ C P g us Ts (Q B))
    (hq : ∀ θ B, SzOK R θ B → Q B (ys.map fun y => substF (phiSubst Φ ++ θ) 0 (.fvar y))) :
    VSemH σ C P H Φ N R val (mkAppN (.const g us) (ys.map Expr.fvar).toArray) := by
  intro θ ρ B va _ _ hsr hsz hH hΦ hev
  rw [substF_mkAppN, substF_const, List.map_map] at hev
  let as := ys.map fun y => substF (phiSubst Φ ++ θ) 0 (.fvar y)
  have has : (ys.map (substF (phiSubst Φ ++ θ) 0 ∘ Expr.fvar)) = as := rfl
  rw [has] at hev
  have hkey : ∀ (i : Nat) y t, ys[i]? = some y → Ts[i]? = some t →
      ∃ w, ρ.find? y = some w ∧
        FunCallH.ArgOKH σ C P t (substF (phiSubst Φ ++ θ) 0 (.fvar y)) w := by
    intro i y t hy ht
    have hk := hkind i y t hy ht
    cases t with
    | none =>
      have hk : y ∉ dom Φ := hk
      cases hb : sfind θ y with
      | none =>
        have hmem : substF (phiSubst Φ ++ θ) 0 (.fvar y) ∈ as :=
          List.mem_map.mpr ⟨y, List.mem_of_getElem? hy, rfl⟩
        obtain ⟨v, hv⟩ := hstrict as va (by simp [as]) hev _ hmem
        rw [substF_fvar_none (by rw [sfind_phi_data hk]; exact hb)] at hv
        exact (srcEval_fvar_inv hv).elim
      | some b =>
        rw [substF_fvar_some (by rw [sfind_phi_data hk]; exact hb)]
        obtain ⟨hr, w, hw, hv⟩ := hsr y b hb
        exact ⟨w, hw, hr, hv⟩
    | some t =>
      obtain ⟨lam, hm⟩ := hk
      rw [substF_fvar_some (sfind_phi_fun hnd hm)]
      obtain ⟨hl, fv, hfv, hlr⟩ := hΦ y t lam hm
      exact ⟨fv, hfv, hl, hlr⟩
  have hbound : ∀ y ∈ ys, ∃ w, ρ.find? y = some w := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hti : i < Ts.length := by rw [← hlen]; exact hi
    obtain ⟨w, hw, -⟩ := hkey i ys[i] Ts[i] (by simp [hi]) (by simp [hti])
    exact ⟨w, hw⟩
  obtain ⟨ws, hwl, hwi, hmapM⟩ := argVals_fvars ys hbound
  have hrel : ∀ (i : Nat) t a w, Ts[i]? = some t → as[i]? = some a → ws[i]? = some w →
      FunCallH.ArgOKH σ C P t a w := by
    intro i t a w ht ha hw
    simp only [as, List.getElem?_map] at ha
    cases hyi : ys[i]? with
    | none => rw [hyi] at ha; cases ha
    | some y =>
      rw [hyi] at ha; cases ha
      obtain ⟨w', hw', hok⟩ := hkey i y t hyi ht
      rw [hwi i y w hyi hw] at hw'; cases hw'
      exact hok
  obtain ⟨n, w, hrun, hvw⟩ := hcs B hH as ws va (by simp [as, hlen]) (by rw [hwl, hlen]) hrel
    (hq θ B hsz) hev
  refine ⟨n + 1, w, ?_, hvw⟩
  subst hval
  rw [evalLet_const]
  simp only [argVals, hargs, hmapM]
  exact hrun

/-- `FSemTH` at `data none` gives `FSemH`. -/
theorem fsemH_of_fsemTH {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {e : Expr} {c : Code .pure}
    (h : FSemTH σ C P H Φ N R (.data none) e c) : FSemH σ C P H Φ N R e c := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨n, w, hrun, -, hvr⟩ := h θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  exact ⟨n, w, hrun, hvr⟩

/-- The hypothesis on the calls to itself holds at the bound `0` (no argument is smaller). -/
theorem FCtx.H_zero {P : Prog} (ctx : FCtx) : ctx.H σ C P 0 := by
  obtain ⟨self, tbl⟩ := ctx
  cases self with
  | none => unfold FCtx.H; trivial
  | some q =>
    obtain ⟨g, us, Ts, i⟩ := q
    unfold FCtx.H
    intro as ws va _ _ _ hq _
    obtain ⟨a, -, hlt⟩ := hq
    exact absurd hlt (Nat.not_lt_zero _)

/-- No free variable in a term, decided structurally. -/
def noFVarB : Expr → Bool
  | .fvar _ => false
  | .app f a => noFVarB f && noFVarB a
  | .lam _ t b _ | .forallE _ t b _ => noFVarB t && noFVarB b
  | .letE _ t v b _ => noFVarB t && noFVarB v && noFVarB b
  | .mdata _ e | .proj _ _ e => noFVarB e
  | _ => true

theorem fvOcc_of_noFVarB : ∀ (e : Expr), noFVarB e = true → ∀ q, fvOcc q e = false
  | .fvar _, h, _ => by simp [noFVarB] at h
  | .app f a, h, q => by
    simp only [noFVarB, Bool.and_eq_true] at h
    simp [fvOcc, fvOcc_of_noFVarB f h.1 q, fvOcc_of_noFVarB a h.2 q]
  | .lam _ t b _, h, q => by
    simp only [noFVarB, Bool.and_eq_true] at h
    simp [fvOcc, fvOcc_of_noFVarB t h.1 q, fvOcc_of_noFVarB b h.2 q]
  | .forallE _ t b _, h, q => by
    simp only [noFVarB, Bool.and_eq_true] at h
    simp [fvOcc, fvOcc_of_noFVarB t h.1 q, fvOcc_of_noFVarB b h.2 q]
  | .letE _ t v b _, h, q => by
    simp only [noFVarB, Bool.and_eq_true] at h
    simp [fvOcc, fvOcc_of_noFVarB t h.1.1 q, fvOcc_of_noFVarB v h.1.2 q,
      fvOcc_of_noFVarB b h.2 q]
  | .mdata _ e, h, q => by
    simp only [noFVarB] at h
    simp [fvOcc, fvOcc_of_noFVarB e h q]
  | .proj _ _ e, h, q => by
    simp only [noFVarB] at h
    simp [fvOcc, fvOcc_of_noFVarB e h q]
  | .bvar _, _, _ => rfl
  | .mvar _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .lit _, _, _ => rfl

/-- The shape of the function-typed parameters (`funPhi`). -/
def funFt : List FVarId → List (Option FTy) → List (FVarId × FTy)
  | _ :: ps, none :: Ts => funFt ps Ts
  | p :: ps, some t :: Ts => (p, t) :: funFt ps Ts
  | _, _ => []

theorem shapeOf_funPhi : ∀ (ps : List FVarId) (Ts : List (Option FTy)) (as : List Expr),
    as.length = Ts.length → shapeOf (FunRec.funPhi ps Ts as) = funFt ps Ts
  | [], _, _, _ => by simp [FunRec.funPhi, funFt, shapeOf]
  | _ :: _, [], _, _ => by simp [FunRec.funPhi, funFt, shapeOf]
  | _ :: _, _ :: _, [], h => by simp at h
  | p :: ps, none :: Ts, a :: as, h => by
    simp only [FunRec.funPhi, funFt]
    exact shapeOf_funPhi ps Ts as (by simpa using h)
  | p :: ps, some t :: Ts, a :: as, h => by
    simp only [FunRec.funPhi, funFt, shapeOf_cons]
    rw [shapeOf_funPhi ps Ts as (by simpa using h)]

theorem funFt_sub : ∀ (ps : List FVarId) (Ts : List (Option FTy)),
    ((funFt ps Ts).map (·.1)).Sublist ps
  | [], _ => by simp [funFt]
  | _ :: _, [] => by simp [funFt]
  | p :: ps, none :: Ts => by
    simp only [funFt]
    exact (funFt_sub ps Ts).cons p
  | p :: ps, some t :: Ts => by
    simp only [funFt, List.map_cons]
    exact (funFt_sub ps Ts).cons_cons p

/-- `t = a₁ ⇒ … ⇒ aₖ ⇒ b` for `as = [a₁, …, aₖ]`: the type `b`. -/
def peelArrs : FTy → List FTy → Option FTy
  | t, [] => some t
  | .arr a b, a' :: as => if ftyEq a a' then peelArrs b as else none
  | _, _ :: _ => none

theorem peelArrs_spec : ∀ {t b : FTy} {as : List FTy}, peelArrs t as = some b →
    t = FTy.arrs as b
  | t, b, [], h => by simp only [peelArrs, Option.some.injEq] at h; subst h; rfl
  | .arr a b0, b, a' :: as, h => by
    simp only [peelArrs] at h
    split at h
    · rename_i he
      rw [ftyEq_eq _ _ he, peelArrs_spec h]
      rfl
    · cases h
  | .data _, _, _ :: _, h => by simp [peelArrs] at h
  | .ctor _ _, _, _ :: _, h => by simp [peelArrs] at h

/-- The types of the variables `ys` in `Ft`, if all are there. -/
def ftLooks (Ft : List (FVarId × FTy)) : List FVarId → Option (List FTy)
  | [] => some []
  | y :: ys =>
    match ftLook Ft y, ftLooks Ft ys with
    | some a, some as => some (a :: as)
    | _, _ => none

theorem ftLooks_spec {Ft : List (FVarId × FTy)} : ∀ {ys : List FVarId} {as : List FTy},
    ftLooks Ft ys = some as → ys.length = as.length ∧
      ∀ (i : Nat) y a, ys[i]? = some y → as[i]? = some a → ftLook Ft y = some a
  | [], as, h => by
    simp only [ftLooks, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i y a hy => by simp at hy⟩
  | y :: ys, as, h => by
    simp only [ftLooks] at h
    split at h
    · rename_i a as' ha has
      cases h
      obtain ⟨hl, hi⟩ := ftLooks_spec has
      refine ⟨by simp [hl], fun i y' a' h1 h2 => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1 h2
        exact ha
      | succ i => exact hi i y' a' h1 h2
    · cases h

/-- **A callee unfolded by δ whose body `go` accepts at `data none` under `FRelH`**, with the
parameters of kind `some t` in `Ft` (the premises of `callSemH_delta`, decided). -/
def calleeHB (σ : EvalEnv) (P : Prog)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (g : Name) (us : List Level) (Ts : List (Option FTy)) : Bool :=
  match P.ctor? g, P.decl? g, σ.unfold? g with
  | none, some dg, some (ci, eg) =>
    match dg.value with
    | .code body =>
      Ts.length == dg.params.size && decide (0 < dg.params.size) &&
        decide (Ts.length ≤ lamArity (Pure.instLevels ci.levelParams us eg)) &&
        decide (declParams dg).Nodup && noFVarB (Pure.instLevels ci.levelParams us eg) &&
        Front.Lcnf.Ex9.freshB Front.Lcnf.Check.freshFuel (declParams dg) body &&
        (match go (funFt (declParams dg) Ts) [] ⟨none, [], [], [], []⟩
            (betaN (Pure.instLevels ci.levelParams us eg) ((declParams dg).map .fvar)) body with
          | some t => isDataNone t
          | none => false)
    | _ => false
  | _, _, _ => false

/-- **The further cases of `fchkH`**, with `go` the check at the next fuel:
`let r := f y₁ … yₖ` with `f` and the `yᵢ` of `Ft` (`vsemFH_appN`), and a call of a callee that
`calleeHB` checks, its arguments of the kinds they have in `Ft` (`vsemH_call`,
`callSemH_delta`). -/
def fchkHX (σ : EvalEnv) (P : Prog)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr) (c : Code .pure) :
    Option FTy :=
  match c with
  | .let d k =>
    match d.value with
    | .fvar f args =>
      match Init.argVars? args with
      | some ys =>
        if ys.isEmpty then none else
        match ftLook Ft f, ftLooks Ft ys with
        | some tf, some as =>
          match peelArrs tf as with
          | some b =>
            match splitFind σ d.fvarId (appTgtN f ys) e with
            | some (_, e') =>
              (if isDataNone b then go Ft N R e' k else none) <|>
              (if !inFt Ft d.fvarId then go ((d.fvarId, b) :: Ft) N R e' k else none)
            | none => none
          | none => none
        | _, _ => none
      | none => none
    | .const g _ args _ =>
      match Init.argVars? args with
      | some ys =>
        match splitFind σ d.fvarId (callTgt g ys) e with
        | some (a, e') =>
          match headOf a with
          | some (_, us) =>
            if spineOK σ g us ys.length && kindsB Ft ys (ys.map (ftLook Ft)) &&
                calleeHB σ P go g us (ys.map (ftLook Ft)) then
              go Ft N R e' k <|>
              (if !inFt Ft d.fvarId then go ((d.fvarId, .data none) :: Ft) N R e' k else none)
            else none
          | none => none
        | none => none
      | none => none
    | _ => none
  | _ => none

theorem orElse_some' {a b : Option FTy} {t : FTy} (h : (a <|> b) = some t) :
    a = some t ∨ b = some t := by
  cases a with
  | none => exact .inr h
  | some a => exact .inl h

/-- **Soundness of `fchkHX`** under a hypothesis `H` on the calls to itself that holds at `0`,
given the soundness of `go`. -/
theorem fchkHX_soundG {P : Prog} {H : Nat → Prop} (hH0 : H 0)
    {go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {c : Code .pure}
    {Φ : List (FVarId × FTy × Expr)} {t : FTy} (hsh : shapeOf Φ = Ft)
    (hnd : (Ft.map (·.1)).Nodup) (h : fchkHX σ P go Ft N R e c = some t)
    (ih : ∀ (Ft' : List (FVarId × FTy)) (N' : List FVarId) (R' : RCtx) (e' : Expr)
      (k : Code .pure) (Φ' : List (FVarId × FTy × Expr)) (t' : FTy), shapeOf Φ' = Ft' →
      (Ft'.map (·.1)).Nodup → go Ft' N' R' e' k = some t' →
      FSemTH σ C P H Φ' N' R' t' e' k) :
    FSemTH σ C P H Φ N R t e c := by
  have hdnd : (dom Φ).Nodup := by rw [dom_shape, hsh]; exact hnd
  unfold fchkHX at h
  split at h
  swap; · cases h
  rename_i d k
  split at h
  · -- several arguments
    rename_i f args hv
    split at h
    swap; · cases h
    rename_i ys hys
    split at h
    · cases h
    rename_i hne
    split at h
    swap; · cases h
    rename_i tf as hfa has
    split at h
    swap; · cases h
    rename_i b hb
    split at h
    swap; · cases h
    rename_i a0 e' hsp
    obtain ⟨ha0, hsplit⟩ := splitFind_sound (C := C) hsp
    have ha0' := appTgtN_eq ha0
    subst ha0'
    have htf := peelArrs_spec hb
    subst htf
    obtain ⟨lf, hmf⟩ := ftLook_mem hsh hfa
    obtain ⟨hlen, hlk⟩ := ftLooks_spec has
    have hval : d.value = .fvar f (ys.map Arg.fvar).toArray :=
      LcnfProof.Init.FunChkRT.val_of_argVars hv hys
    have hvf := vsemFH_appN (σ := σ) (C := C) (P := P) (H := H) (N := N) (R := R)
      hval hdnd hmf hlen (fun i y a h1 h2 => ftLook_mem hsh (hlk i y a h1 h2))
    rcases orElse_some' h with h | h
    · split at h
      · rename_i hbd
        rw [isDataNone_eq hbd] at hvf
        exact fsemTH_let (vsemH_of_vsemFH hvf) hsplit (ih Ft N R e' k Φ t hsh hnd h)
      · cases h
    · split at h
      · rename_i hdF
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hdF
        exact fsemTH_letF hvf hsplit (fun va => ih _ N R e' k _ t
          (by rw [shapeOf_cons, hsh]) (LcnfProof.Init.FunChkRT.nodup_cons_of hnd hdF _) h)
      · cases h
  · -- a call of a callee checked under `FRelH`
    rename_i g us0 args hp0 hv
    split at h
    swap; · cases h
    rename_i ys hys
    split at h
    swap; · cases h
    rename_i a e' hsp
    split at h
    swap; · cases h
    rename_i g' us hh
    split at h
    swap; · cases h
    rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hsp1, hkd⟩, hcal⟩ := hc
    obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
    obtain ⟨us', hh', rfl⟩ := callTgt_eq ha
    rw [hh'] at hh
    cases hh
    have hval : d.value = .const g us0 args rfl := hv
    obtain ⟨hlen, hkind⟩ := kindsB_spec hsh hkd
    -- the callee's semantics, from its body checked by `go`
    have hcs : FunCallH.CallSemH σ C P g us (ys.map (ftLook Ft)) (fun _ => True) := by
      unfold calleeHB at hcal
      split at hcal
      swap; · cases hcal
      rename_i dg ci eg hpc hd hu
      split at hcal
      swap; · cases hcal
      rename_i body hb
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcal
      obtain ⟨⟨⟨⟨⟨⟨hl1, hpos⟩, hlam⟩, hnd'⟩, hnf⟩, hfrB⟩, hgo⟩ := hcal
      split at hgo
      swap; · cases hgo
      rename_i tb htb
      have htb' := isDataNone_eq hgo
      subst htb'
      refine FunCallH.callSemH_delta hpc hd hb hu hl1 hpos hlam hnd'
        (fvOcc_of_noFVarB _ hnf) (fun ws => ?_) hH0 (fun as hal => ?_)
      · refine Or.inl (Front.Lcnf.Ex9.freshB_sound _ _ body hfrB _ ?_)
        intro p hp
        have := Front.Lcnf.Ex9.keys_bind (ρ := []) (ks := []) (by simp) _ ws p hp
        simpa using this
      · have hsh' := shapeOf_funPhi (declParams dg) (ys.map (ftLook Ft)) as hal
        have hnd2 : ((funFt (declParams dg) (ys.map (ftLook Ft))).map (·.1)).Nodup :=
          (funFt_sub _ _).nodup hnd'
        exact fsemH_of_fsemTH (ih _ _ _ _ _ _ _ hsh' hnd2 htb)
    have hvs := vsemH_call (Φ := Φ) (H := H) (N := N) (R := R)
      (Q := fun _ _ => True) hval (argVars?_spec hys) hdnd hlen hkind
      (fun as va hl h => argsEval_of_spineOK hsp1 as va hl h) (fun _ _ => hcs)
      (fun _ _ _ => trivial)
    rcases orElse_some' h with h | h
    · exact fsemTH_let hvs hsplit (ih Ft N R e' k Φ t hsh hnd h)
    · split at h
      · rename_i hdF
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hdF
        exact fsemTH_letF (vsemFH_of_vsemH hvs) hsplit
          (fun va => ih _ N R e' k _ t (by rw [shapeOf_cons, hsh])
            (LcnfProof.Init.FunChkRT.nodup_cons_of hnd hdF _) h)
      · cases h
  · cases h

/-- **Soundness of `fchkHX`**, given the soundness of `go`. -/
theorem fchkHX_sound {P : Prog} {ctx : FCtx}
    {go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {c : Code .pure}
    {Φ : List (FVarId × FTy × Expr)} {t : FTy} (hsh : shapeOf Φ = Ft)
    (hnd : (Ft.map (·.1)).Nodup) (h : fchkHX σ P go Ft N R e c = some t)
    (ih : ∀ (Ft' : List (FVarId × FTy)) (N' : List FVarId) (R' : RCtx) (e' : Expr)
      (k : Code .pure) (Φ' : List (FVarId × FTy × Expr)) (t' : FTy), shapeOf Φ' = Ft' →
      (Ft'.map (·.1)).Nodup → go Ft' N' R' e' k = some t' →
      FSemTH σ C P (ctx.H σ C P) Φ' N' R' t' e' k) :
    FSemTH σ C P (ctx.H σ C P) Φ N R t e c :=
  fchkHX_soundG (FCtx.H_zero ctx) hsh hnd h ih

/-! ## The checker -/

/-- The run-time type of a Lean type: an arrow for a `∀`, data otherwise. -/
def ftyOfType : Expr → FTy
  | .forallE _ a b _ => .arr (ftyOfType a) (ftyOfType b)
  | _ => .data none

/-- The run-time types of the parameters of a local function (from their Lean types). -/
def parTys (d : FunDecl .pure) : List FTy := d.params.toList.map fun p => ftyOfType p.type

theorem parTys_length (d : FunDecl .pure) : (parTys d).length = (funParams d).length := by
  simp [parTys, funParams]

/-- The first variable of `Ft` at `data none`, removed. -/
def demoteFt : List (FVarId × FTy) → Option (List (FVarId × FTy) × FVarId)
  | [] => none
  | (y, t) :: Ft =>
    if isDataNone t then some (Ft, y) else (demoteFt Ft).map fun q => ((y, t) :: q.1, q.2)

theorem demoteFt_spec : ∀ {Ft F : List (FVarId × FTy)} {y : FVarId}, demoteFt Ft = some (F, y) →
    ∃ Ft1 Ft2, Ft = Ft1 ++ (y, .data none) :: Ft2 ∧ F = Ft1 ++ Ft2
  | [], _, _, h => by simp [demoteFt] at h
  | (z, t) :: Ft, F, y, h => by
    unfold demoteFt at h
    split at h
    · rename_i ht
      cases h
      rw [isDataNone_eq ht]
      exact ⟨[], Ft, rfl, rfl⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨F', y'⟩, hq, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨Ft1, Ft2, rfl, rfl⟩ := demoteFt_spec hq
      exact ⟨(z, t) :: Ft1, Ft2, rfl, rfl⟩

/-- A local function (not checked by the leaf case). -/
def isFunB : Code .pure → Bool
  | .fun .. => true
  | _ => false

/-! ## The check with calls to itself by `CallSemH` -/

/-- The entry of a declaration calling itself: the callee, its levels, the kinds of its
parameters and the position of its decreasing parameter. -/
abbrev SelfE := Name × List Level × List (Option FTy) × Nat

/-- **The hypothesis on the calls to itself by `CallSemH`**: the declaration's semantics on
arguments related under `FRelH`, its decreasing argument smaller than the bound. -/
def SelfH (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : Option SelfE → Nat → Prop
  | some (g, us, Ts, i) => fun B =>
    FunCallH.CallSemH σ C P g us Ts (fun as => ∃ a, as[i]? = some a ∧ Total.vsz a < B)
  | none => fun _ => True

/-- **The hypothesis of `fchkHS`**: `FCtx.H` (the calls to itself on data, by `CallSem`) and
`SelfH` (the calls to itself on arguments related under `FRelH`). -/
def HS (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (ctx : FCtx) (sH : Option SelfE) :
    Nat → Prop :=
  fun B => ctx.H σ C P B ∧ SelfH σ C P sH B

/-- The argument types of `let r := f y₁ … yₖ` with data arguments: the type in
`Ft` of a variable of `Ft`, `data none` for the others. -/
def argTysD (Ft : List (FVarId × FTy)) (ys : List FVarId) : List FTy :=
  ys.map fun y => (ftLook Ft y).getD (.data none)

/-- **`let r := f y₁ … yₖ` with `f` of `Ft` and arguments of `Ft` or data**, with
`go` the check at the next fuel: a data argument (a variable of the substitution, such as a field
bound by a `cases`) is related at `data none` by `VRel`. -/
def appHD (σ : EvalEnv)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr) (c : Code .pure) :
    Option FTy :=
  match c with
  | .let d k =>
    match d.value with
    | .fvar f args =>
      match Init.argVars? args with
      | some ys =>
        if ys.isEmpty then none else
        match ftLook Ft f with
        | some tf =>
          match peelArrs tf (argTysD Ft ys) with
          | some b =>
            match splitFind σ d.fvarId (appTgtN f ys) e with
            | some (_, e') =>
              (if isDataNone b then go Ft N R e' k else none) <|>
              (if !inFt Ft d.fvarId then go ((d.fvarId, b) :: Ft) N R e' k else none)
            | none => none
          | none => none
        | none => none
      | none => none
    | _ => none
  | _ => none

/-- The source of `CallSemH` of a call whose arguments may be variables of `Φ`: the declaration
itself on a smaller decreasing argument (`sH`), or a declaration of the table `tblH`. -/
def callSrcH (sH : Option SelfE) (tblH : List (Name × List Level × List (Option FTy)))
    (Ft : List (FVarId × FTy)) (R : RCtx) (g : Name) (us : List Level) (ys : List FVarId) : Bool :=
  (match sH with
    | some (g0, us0, Ts0, i0) =>
      g0 == g && levelsEqB us0 us && kindsB Ft ys Ts0 &&
        (match ys[i0]? with
          | some y => R.lt.contains y && !inFt Ft y
          | none => false)
    | none => false) ||
  tblH.any (fun t => t.1 == g && levelsEqB t.2.1 us && kindsB Ft ys t.2.2)

/-- The check of a recursive callee's body with its decreasing parameter at position `i`: the
premises of `callSemH_rec`, decided, with `goS` the check under `CallSemH` of the callee's calls to
itself. -/
def calleeHRBi (σ : EvalEnv) (P : Prog)
    (goS : SelfE → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (g : Name) (us : List Level) (Ts : List (Option FTy)) (i : Nat) : Bool :=
  match P.ctor? g, P.decl? g, findDecl σ.decls g with
  | none, some dg, some ci =>
    match dg.value, σ.recPre? ci with
    | .code body, some pre =>
      ci.isDefinition && (σ.casesOn? g).isNone && !σ.isAtom g &&
        Ts.length == dg.params.size && decide (0 < dg.params.size) &&
        Ts.length == lamArity pre &&
        decide (Ts.length ≤ lamArity (Pure.instLevels ci.levelParams us pre)) &&
        decide (declParams dg).Nodup && noFVarB (Pure.instLevels ci.levelParams us pre) &&
        Front.Lcnf.Ex9.freshB Front.Lcnf.Check.freshFuel (declParams dg) body &&
        (match (declParams dg)[i]?, Ts[i]? with
          | some p, some none =>
            match goS (g, us, Ts, i) (funFt (declParams dg) Ts) [] ⟨none, [p], [], [], []⟩
                (betaN (Pure.instLevels ci.levelParams us pre) ((declParams dg).map .fvar))
                body with
            | some t => isDataNone t
            | none => false
          | _, _ => false)
    | _, _ => false
  | _, _, _ => false

/-- **A recursive callee checked at the call site** (structural or well-founded recursion,
evaluated through its pre-definition): some data parameter decreases (`calleeHRBi`). -/
def calleeHRB (σ : EvalEnv) (P : Prog)
    (goS : SelfE → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (g : Name) (us : List Level) (Ts : List (Option FTy)) : Bool :=
  (List.range Ts.length).any (calleeHRBi σ P goS g us Ts)

/-- **The call case of `fchkHS`**, with `go` the check at the next fuel and `goS`
the check of a recursive callee's body: `let r := g y₁ … yₖ` whose arguments may be variables of
`Φ`, the callee the declaration itself on a smaller decreasing argument or a declaration of
`tblH` (`callSrcH`), or a recursive callee whose body `calleeHRB` checks (`callSemH_rec`). -/
def callHS (σ : EvalEnv) (P : Prog)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (goS : SelfE → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (sH : Option SelfE) (tblH : List (Name × List Level × List (Option FTy)))
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr) (c : Code .pure) :
    Option FTy :=
  match c with
  | .let d k =>
    match d.value with
    | .const g _ args _ =>
      match Init.argVars? args with
      | some ys =>
        match splitFind σ d.fvarId (callTgt g ys) e with
        | some (a, e') =>
          match headOf a with
          | some (_, us) =>
            if spineOK σ g us ys.length && (callSrcH sH tblH Ft R g us ys ||
                (kindsB Ft ys (ys.map (ftLook Ft)) &&
                  calleeHRB σ P goS g us (ys.map (ftLook Ft)))) then
              go Ft N R e' k <|>
              (if !inFt Ft d.fvarId then go ((d.fvarId, .data none) :: Ft) N R e' k else none)
            else none
          | none => none
        | none => none
      | none => none
    | _ => none
  | _ => none

/-- **The check of code under `FRelH` with calls to itself by `CallSemH`**: the
cases of `fchkH`, the `cases` case (`casesRT`, sound under `FRelH` by `casesRT_soundH`), and
the call case `callHS` (calls to itself and to the declarations of `tblH` on variables of `Φ`,
recursive callees checked at the call site). `sH` is the declaration whose body is checked,
`tblH` the table of `CallSemH` entries. -/
def fchkHS (σ : EvalEnv) (P : Prog) (rec : Q → Bool) (ctx : FCtx) (sH : Option SelfE)
    (tblH : List (Name × List Level × List (Option FTy))) :
    Nat → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy
  | 0, _, _, _, _, _ => none
  | n + 1, Ft, N, R, e, c =>
    (if R.self.isNone && noFt Ft e && !isFunB c && rec (.code N R [] e c) then some (.data none)
      else none) <|>
    (match c with
      | .return x =>
        match e with
        | .fvar x' => if x' == x then ftLook Ft x else none
        | _ => none
      | .let d k =>
        match d.value with
        | .fvar f args =>
          match Init.argVars? args with
          | some [y] =>
            match ftLook Ft f, ftLook Ft y with
            | some (.arr a b), some a' =>
              if ftyEq a' a then
                match splitFind σ d.fvarId (appTgtN f [y]) e with
                | some (_, e') =>
                  (if isDataNone b then fchkHS σ P rec ctx sH tblH n Ft N R e' k else none) <|>
                  (if !inFt Ft d.fvarId then
                    fchkHS σ P rec ctx sH tblH n ((d.fvarId, b) :: Ft) N R e' k else none)
                | none => none
              else none
            | _, _ => none
          | _ => none
        | .const g _ args _ =>
          match Init.argVars? args with
          | some ys =>
            match splitFind σ d.fvarId (callTgt g ys) e with
            | some (a, e') =>
              match headOf a with
              | some (_, us) =>
                if noFt Ft a && spineOK σ g us ys.length && callSrc rec ctx [] R g us ys then
                  fchkHS σ P rec ctx sH tblH n Ft N R e' k <|>
                  (if !inFt Ft d.fvarId then
                    fchkHS σ P rec ctx sH tblH n ((d.fvarId, .data none) :: Ft) N R e' k
                    else none)
                else none
              | none => none
            | none => none
          | none => none
        | _ => none
      | .fun d k _ =>
        if !inFt Ft d.fvarId && !(funParams d).isEmpty && decide (funParams d).Nodup &&
            (funParams d).all (fun y => !inFt Ft y) then
          match headOf e with
          | some (g, us) =>
            match firstIdx isLamB (argsOf e) with
            | some i =>
              match (argsOf e)[i]? with
              | some lam =>
                if (funParams d).all (fun y => !fvOcc y lam) &&
                    (argsOf e).all (fun b => !fvOcc d.fvarId b) &&
                    decide ((funParams d).length ≤ lamArity lam) then
                  match fchkHS σ P rec ctx sH tblH n (((funParams d).zip (parTys d)).reverse ++ Ft)
                      N R (betaN lam ((funParams d).map .fvar)) d.value with
                  | some tb =>
                    fchkHS σ P rec ctx sH tblH n ((d.fvarId, FTy.arrs (parTys d) tb) :: Ft) N R
                      (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) k
                  | none => none
                else none
              | none => none
            | none => none
          | none => none
        else none
      | .cases cs =>
        FunChkRT.casesRT σ P (fchkHS σ P rec ctx sH tblH n) Ft N R e cs <|>
        FunCasesTH.casesRH σ P (fchkHS σ P rec ctx sH tblH n) Ft N R e cs
      | _ => none) <|>
    fchkHX σ P (fchkHS σ P rec ctx sH tblH n) Ft N R e c <|>
    appHD σ (fchkHS σ P rec ctx sH tblH n) Ft N R e c <|>
    callHS σ P (fchkHS σ P rec ctx sH tblH n)
      (fun s => fchkHS σ P rec ⟨some s, ctx.tbl⟩ (some s) tblH n) sH tblH Ft N R e c <|>
    (match convStep σ e with
      | some e' => fchkHS σ P rec ctx sH tblH n Ft N R e' c
      | none => none) <|>
    (match demoteFt Ft with
      | some (F, y) =>
        if !R.le.contains y && !R.lt.contains y then fchkHS σ P rec ctx sH tblH n F N R e c
        else none
      | none => none)

/-- **The check of code under `FRelH`**, synthesising the run-time type of the result. The last
alternative is `fchkHS` without a declaration calling itself under `CallSemH` and with no table of
`CallSemH` entries: its `cases` case and its recursive callees checked at the call
site. -/
def fchkH (σ : EvalEnv) (P : Prog) (rec : Q → Bool) (ctx : FCtx) :
    Nat → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy
  | 0, _, _, _, _, _ => none
  | n + 1, Ft, N, R, e, c =>
    (if R.self.isNone && noFt Ft e && !isFunB c && rec (.code N R [] e c) then some (.data none)
      else none) <|>
    (match c with
      | .return x =>
        match e with
        | .fvar x' => if x' == x then ftLook Ft x else none
        | _ => none
      | .let d k =>
        match d.value with
        | .fvar f args =>
          match Init.argVars? args with
          | some [y] =>
            match ftLook Ft f, ftLook Ft y with
            | some (.arr a b), some a' =>
              if ftyEq a' a then
                match splitFind σ d.fvarId (appTgtN f [y]) e with
                | some (_, e') =>
                  (if isDataNone b then fchkH σ P rec ctx n Ft N R e' k else none) <|>
                  (if !inFt Ft d.fvarId then fchkH σ P rec ctx n ((d.fvarId, b) :: Ft) N R e' k
                    else none)
                | none => none
              else none
            | _, _ => none
          | _ => none
        | .const g _ args _ =>
          match Init.argVars? args with
          | some ys =>
            match splitFind σ d.fvarId (callTgt g ys) e with
            | some (a, e') =>
              match headOf a with
              | some (_, us) =>
                if noFt Ft a && spineOK σ g us ys.length && callSrc rec ctx [] R g us ys then
                  fchkH σ P rec ctx n Ft N R e' k <|>
                  (if !inFt Ft d.fvarId then
                    fchkH σ P rec ctx n ((d.fvarId, .data none) :: Ft) N R e' k else none)
                else none
              | none => none
            | none => none
          | none => none
        | _ => none
      | .fun d k _ =>
        if !inFt Ft d.fvarId && !(funParams d).isEmpty && decide (funParams d).Nodup &&
            (funParams d).all (fun y => !inFt Ft y) then
          match headOf e with
          | some (g, us) =>
            match firstIdx isLamB (argsOf e) with
            | some i =>
              match (argsOf e)[i]? with
              | some lam =>
                if (funParams d).all (fun y => !fvOcc y lam) &&
                    (argsOf e).all (fun b => !fvOcc d.fvarId b) &&
                    decide ((funParams d).length ≤ lamArity lam) then
                  match fchkH σ P rec ctx n (((funParams d).zip (parTys d)).reverse ++ Ft) N R
                      (betaN lam ((funParams d).map .fvar)) d.value with
                  | some tb =>
                    fchkH σ P rec ctx n ((d.fvarId, FTy.arrs (parTys d) tb) :: Ft) N R
                      (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) k
                  | none => none
                else none
              | none => none
            | none => none
          | none => none
        else none
      | _ => none) <|>
    fchkHX σ P (fchkH σ P rec ctx n) Ft N R e c <|>
    (match convStep σ e with
      | some e' => fchkH σ P rec ctx n Ft N R e' c
      | none => none) <|>
    (match demoteFt Ft with
      | some (F, y) =>
        if !R.le.contains y && !R.lt.contains y then fchkH σ P rec ctx n F N R e c else none
      | none => none) <|>
    fchkHS σ P rec ctx none [] n Ft N R e c

theorem orElse_some {a b : Option FTy} {t : FTy} (h : (a <|> b) = some t) :
    a = some t ∨ b = some t := by
  cases a with
  | none => exact .inr h
  | some a => exact .inl h

theorem nodup_mid {Ft1 Ft2 : List (FVarId × FTy)} {y : FVarId} {t : FTy}
    (h : ((Ft1 ++ (y, t) :: Ft2).map (·.1)).Nodup) : ((Ft1 ++ Ft2).map (·.1)).Nodup ∧
      y ∉ (Ft1 ++ Ft2).map (·.1) := by
  simp only [List.map_append, List.map_cons] at h ⊢
  have h' := List.nodup_middle.mp h
  exact ⟨(List.nodup_cons.mp h').2, (List.nodup_cons.mp h').1⟩

theorem shapeOf_parPhi : ∀ (ps : List FVarId) (as : List FTy) (xs : List Expr),
    as.length = ps.length → xs.length = ps.length → shapeOf (parPhi ps as xs) = ps.zip as
  | [], _, _, _, _ => by simp [parPhi, shapeOf]
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | y :: ps, a :: as, x :: xs, h1, h2 => by
    rw [parPhi_cons, shapeOf_cons, shapeOf_parPhi ps as xs (by simpa using h1) (by simpa using h2)]
    rfl

/-- The context of a body with the parameters in `Φ` has the shape of the parameters at their
types before `Ft`, without repetition. -/
theorem params_shape {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)}
    (hsh : shapeOf Φ = Ft) (hnd : (Ft.map (·.1)).Nodup) {d : FunDecl .pure}
    (hnd' : (funParams d).Nodup) (hpF' : ∀ y ∈ funParams d, inFt Ft y = false) {xs : List Expr}
    (hxs : xs.length = (funParams d).length) :
    shapeOf ((parPhi (funParams d) (parTys d) xs).reverse ++ Φ) =
      ((funParams d).zip (parTys d)).reverse ++ Ft ∧
    ((((funParams d).zip (parTys d)).reverse ++ Ft).map (·.1)).Nodup := by
  have hlen := parTys_length d
  refine ⟨?_, ?_⟩
  · simp only [shapeOf, List.map_append, List.map_reverse] at hsh ⊢
    rw [hsh]
    have := shapeOf_parPhi (funParams d) (parTys d) xs hlen hxs
    simp only [shapeOf] at this
    rw [this]
  · simp only [List.map_append, List.map_reverse, List.nodup_append, List.nodup_reverse]
    refine ⟨?_, hnd, ?_⟩
    · rw [List.map_fst_zip (by omega)]; exact hnd'
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_reverse] at ha
      rw [List.map_fst_zip (by omega)] at ha
      have h1 := hpF' a ha
      have h2 : inFt Ft a = true := by
        simp only [List.mem_map] at hb
        obtain ⟨q, hq, hqe⟩ := hb
        exact List.any_eq_true.mpr ⟨q, hq, by simp [hqe]⟩
      rw [h1] at h2; cases h2

/-! ## Applications with data arguments -/

theorem not_dom_of_ftLook {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)}
    (hsh : shapeOf Φ = Ft) {y : FVarId} (h : ftLook Ft y = none) : y ∉ dom Φ := by
  intro hm
  rw [dom_shape, hsh] at hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  unfold ftLook at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h p hp (by simp)

/-- The arguments of `let r := f y₁ … yₖ` under `FRelH`, each a variable of `Φ` at its type or a
data variable of the substitution at `data none`, related by `LRelL`. -/
theorem argRelHD {P : Prog} {Φ : List (FVarId × FTy × Expr)} {θ : List (FVarId × Expr)}
    {ρ : Env} (hnd : (dom Φ).Nodup) (hΦ : FRelH σ C P Φ ρ) (hsr : SubstRel σ C θ ρ) :
    ∀ (ys : List FVarId) (as : List FTy), ys.length = as.length →
      (∀ (i : Nat) y a, ys[i]? = some y → as[i]? = some a →
        (∃ ly, (y, a, ly) ∈ Φ) ∨ (y ∉ dom Φ ∧ a = .data none)) →
      (∀ y ∈ ys, ∃ a', SrcEval σ C (substF (phiSubst Φ ++ θ) 0 (.fvar y)) a') →
      ∃ ws, (ys.map Arg.fvar).mapM (argVal ρ) = .ok ws ∧
        LRelL σ C P as (ys.map fun y => substF (phiSubst Φ ++ θ) 0 (.fvar y)) ws
  | [], [], _, _, _ => ⟨[], rfl, .nil⟩
  | y :: ys, a :: as, hl, hm, hev => by
    obtain ⟨ws, hmw, hl'⟩ := argRelHD hnd hΦ hsr ys as (by simpa using hl)
      (fun i y' a' h1 h2 => hm (i + 1) y' a' h1 h2)
      (fun y' hy' => hev y' (List.mem_cons_of_mem _ hy'))
    have hfirst : ∃ w, ρ.find? y = some w ∧
        SimIota.Res σ C (substF (phiSubst Φ ++ θ) 0 (.fvar y)) ∧
        LRel σ C P a (substF (phiSubst Φ ++ θ) 0 (.fvar y)) w := by
      rcases hm 0 y a rfl rfl with ⟨ly, hy⟩ | ⟨hyΦ, rfl⟩
      · obtain ⟨hr, w, hw, hlr⟩ := hΦ y a ly hy
        have hs : substF (phiSubst Φ ++ θ) 0 (.fvar y) = ly :=
          substF_fvar_some (sfind_phi_fun hnd hy)
        rw [hs]
        exact ⟨w, hw, hr, hlr⟩
      · obtain ⟨a', ha'⟩ := hev y (List.mem_cons_self ..)
        cases hb : sfind θ y with
        | none =>
          rw [substF_fvar_none (by rw [sfind_phi_data hyΦ]; exact hb)] at ha'
          exact (srcEval_fvar_inv ha').elim
        | some b =>
          have hs : substF (phiSubst Φ ++ θ) 0 (.fvar y) = b :=
            substF_fvar_some (by rw [sfind_phi_data hyΦ]; exact hb)
          obtain ⟨hr, w, hw, hv⟩ := hsr y b hb
          rw [hs]
          exact ⟨w, hw, hr, hv⟩
    obtain ⟨w, hw, hr, hlr⟩ := hfirst
    refine ⟨w :: ws, ?_, ?_⟩
    · simp only [List.map_cons, List.mapM_cons, argVal, hw, Res.ofOption, hmw]
      rfl
    · simp only [List.map_cons]
      exact .cons hr hlr hl'
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-- **`let r := f y₁ … yₖ` under `FRelH` with data arguments** (`vsemFH_appN` with a data
argument from the substitution at `data none`). -/
theorem vsemFH_appND {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {val : LetValue .pure} {f : FVarId} {ys : List FVarId}
    {as : List FTy} {b : FTy} {lf : Expr} (hval : val = .fvar f (ys.map Arg.fvar).toArray)
    (hnd : (dom Φ).Nodup) (hf : (f, FTy.arrs as b, lf) ∈ Φ) (hlen : ys.length = as.length)
    (hys : ∀ (i : Nat) y a, ys[i]? = some y → as[i]? = some a →
      (∃ ly, (y, a, ly) ∈ Φ) ∨ (y ∉ dom Φ ∧ a = .data none)) :
    VSemFH σ C P H Φ N R b val (mkAppN (.fvar f) (ys.map Expr.fvar).toArray) := by
  intro θ ρ B va _ _ hsr _ _ hΦ hev
  obtain ⟨hrf, fv, hfv, hlf⟩ := hΦ f _ lf hf
  have hfs : substF (phiSubst Φ ++ θ) 0 (.fvar f) = lf := substF_fvar_some (sfind_phi_fun hnd hf)
  rw [substF_mkAppN, hfs, mkAppN_eq_foldl, List.map_map] at hev
  obtain ⟨hsp, hargs⟩ := FunSpineC.spineEval_of_eval_res hrf _ va hev
  obtain ⟨ws, hmw, hl⟩ := argRelHD (θ := θ) hnd hΦ hsr ys as hlen hys
    (fun y hy => hargs _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
  obtain ⟨n, r, hap, hvr⟩ := LRel.appN hlf hl hsp
  refine ⟨n + 1, r, ?_, SimIota.res_of_eval hev, hvr⟩
  subst hval
  simp only [evalLet, argVals, hmw, hfv]
  exact hap

/-- **Soundness of `appHD`**, given the soundness of `go`. -/
theorem appHD_sound {P : Prog} {H : Nat → Prop}
    {go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {c : Code .pure}
    {Φ : List (FVarId × FTy × Expr)} {t : FTy} (hsh : shapeOf Φ = Ft)
    (hnd : (Ft.map (·.1)).Nodup) (h : appHD σ go Ft N R e c = some t)
    (ih : ∀ (Ft' : List (FVarId × FTy)) (N' : List FVarId) (R' : RCtx) (e' : Expr)
      (k : Code .pure) (Φ' : List (FVarId × FTy × Expr)) (t' : FTy), shapeOf Φ' = Ft' →
      (Ft'.map (·.1)).Nodup → go Ft' N' R' e' k = some t' → FSemTH σ C P H Φ' N' R' t' e' k) :
    FSemTH σ C P H Φ N R t e c := by
  have hdnd : (dom Φ).Nodup := by rw [dom_shape, hsh]; exact hnd
  unfold appHD at h
  split at h
  swap; · cases h
  rename_i d k
  split at h
  swap; · cases h
  rename_i f args hv
  split at h
  swap; · cases h
  rename_i ys hys
  split at h
  · cases h
  rename_i hne
  split at h
  swap; · cases h
  rename_i tf hfa
  split at h
  swap; · cases h
  rename_i b hb
  split at h
  swap; · cases h
  rename_i a0 e' hsp
  obtain ⟨ha0, hsplit⟩ := splitFind_sound (C := C) hsp
  have ha0' := appTgtN_eq ha0
  subst ha0'
  have htf := peelArrs_spec hb
  subst htf
  obtain ⟨lf, hmf⟩ := ftLook_mem hsh hfa
  have hval : d.value = .fvar f (ys.map Arg.fvar).toArray :=
    LcnfProof.Init.FunChkRT.val_of_argVars hv hys
  have hlen : ys.length = (argTysD Ft ys).length := by simp [argTysD]
  have hys' : ∀ (i : Nat) y a, ys[i]? = some y → (argTysD Ft ys)[i]? = some a →
      (∃ ly, (y, a, ly) ∈ Φ) ∨ (y ∉ dom Φ ∧ a = .data none) := by
    intro i y a h1 h2
    simp only [argTysD, List.getElem?_map, h1, Option.map_some, Option.some.injEq] at h2
    cases hy : ftLook Ft y with
    | some ty =>
      rw [hy] at h2; simp only [Option.getD_some] at h2; subst h2
      exact .inl (ftLook_mem hsh hy)
    | none =>
      rw [hy] at h2; simp only [Option.getD_none] at h2; subst h2
      exact .inr ⟨not_dom_of_ftLook hsh hy, rfl⟩
  have hvf := vsemFH_appND (σ := σ) (C := C) (P := P) (H := H) (N := N) (R := R)
    hval hdnd hmf hlen hys'
  rcases orElse_some' h with h | h
  · split at h
    · rename_i hbd
      rw [isDataNone_eq hbd] at hvf
      exact fsemTH_let (vsemH_of_vsemFH hvf) hsplit (ih Ft N R e' k Φ t hsh hnd h)
    · cases h
  · split at h
    · rename_i hdF
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hdF
      exact fsemTH_letF hvf hsplit (fun va => ih _ N R e' k _ t
        (by rw [shapeOf_cons, hsh]) (LcnfProof.Init.FunChkRT.nodup_cons_of hnd hdF _) h)
    · cases h

/-! ## Soundness of `fchkHS` -/

theorem SelfH_zero {P : Prog} : ∀ sH : Option SelfE, SelfH σ C P sH 0
  | none => trivial
  | some (g, us, Ts, i) => by
    intro as ws va _ _ _ hq _
    obtain ⟨a, -, hlt⟩ := hq
    exact absurd hlt (Nat.not_lt_zero _)

theorem HS_zero {P : Prog} (ctx : FCtx) (sH : Option SelfE) : HS σ C P ctx sH 0 :=
  ⟨FCtx.H_zero ctx, SelfH_zero sH⟩

/-- The hypothesis of the check of a recursive callee's body, from `CallSemH` of its calls to
itself (`callSem_of_callSemH` for the calls on data). -/
theorem HS_of_selfH {P : Prog} (s : SelfE) (tbl : List (Name × List Level × List (Option FTy)))
    {B : Nat} (h : SelfH σ C P (some s) B) : HS σ C P ⟨some s, tbl⟩ (some s) B := by
  obtain ⟨g, us, Ts, i⟩ := s
  exact ⟨FunCallH.callSem_of_callSemH h, h⟩

/-- `VSemH` is antitone in the hypothesis on the calls to itself. -/
theorem vsemH_mono {P : Prog} {H H' : Nat → Prop} (hHH : ∀ B, H' B → H B)
    {Φ : List (FVarId × FTy × Expr)} {N : List FVarId} {R : RCtx} {val : LetValue .pure}
    {a : Expr} (h : VSemH σ C P H Φ N R val a) : VSemH σ C P H' Φ N R val a := by
  intro θ ρ B va hne hty hsr hsz hH hΦ hev
  exact h θ ρ B va hne hty hsr hsz (hHH B hH) hΦ hev

/-- `FSemTH` is antitone in the hypothesis on the calls to itself. -/
theorem fsemTH_mono {P : Prog} {H H' : Nat → Prop} (hHH : ∀ B, H' B → H B)
    {Φ : List (FVarId × FTy × Expr)} {N : List FVarId} {R : RCtx} {t : FTy} {e : Expr}
    {c : Code .pure} (h : FSemTH σ C P H Φ N R t e c) : FSemTH σ C P H' Φ N R t e c := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  exact h θ ρ B v hne hty hsr hsz (hHH B hH) hΦ hfr hev

/-- **A call by `callSrcH`**: the declaration itself on a smaller decreasing argument (`SelfH`),
or a declaration of the table `tblH`, its arguments of the kinds of the callee's parameters
(variables of `Φ` for the function-typed ones). -/
theorem vsemH_of_callSrcH {P : Prog} {ctx : FCtx} {sH : Option SelfE}
    {tblH : List (Name × List Level × List (Option FTy))}
    (htblH : ∀ t ∈ tblH, FunCallH.CallSemH σ C P t.1 t.2.1 t.2.2 (fun _ => True))
    {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx}
    (hsh : shapeOf Φ = Ft) (hdnd : (dom Φ).Nodup) {val : LetValue .pure} {g : Name}
    {us0 us : List Level} {args : Array (Arg .pure)} {ys : List FVarId}
    (hval : val = .const g us0 args rfl) (hys : Init.argVars? args = some ys)
    (hsp : spineOK σ g us ys.length = true) (hsrc : callSrcH sH tblH Ft R g us ys = true) :
    VSemH σ C P (HS σ C P ctx sH) Φ N R val (mkAppN (.const g us) (ys.map Expr.fvar).toArray) := by
  have hargs := argVars?_spec hys
  have hstrict := argsEval_of_spineOK (C := C) hsp
  unfold callSrcH at hsrc
  simp only [Bool.or_eq_true] at hsrc
  rcases hsrc with hs | ht
  · split at hs
    · rename_i g0 us0' Ts0 i0
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨⟨rfl, hl⟩, hk⟩, hy⟩ := hs
      have hl' := levelsEqB_eq hl; subst hl'
      obtain ⟨hlen, hkind⟩ := kindsB_spec hsh hk
      split at hy
      · rename_i y hyi
        simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hy
        obtain ⟨hylt, hyF⟩ := hy
        refine vsemH_call (Q := fun B as => ∃ a, as[i0]? = some a ∧ Total.vsz a < B) hval hargs
          hdnd hlen hkind (fun as va hl h => hstrict as va hl h) (fun B hB => hB.2) ?_
        intro θ B hsz
        obtain ⟨a, ha, hlt⟩ := hsz.2 y (by simpa using hylt)
        refine ⟨a, ?_, hlt⟩
        rw [List.getElem?_map, hyi]
        simp only [Option.map_some]
        rw [substF_fvar_some (by rw [sfind_phi_data (not_dom_of hsh hyF)]; exact ha)]
      · cases hy
    · cases hs
  · obtain ⟨t, htm, hc⟩ := List.any_eq_true.mp ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hg, hl⟩, hk⟩ := hc
    have hl' := levelsEqB_eq hl
    obtain ⟨hlen, hkind⟩ := kindsB_spec hsh hk
    refine vsemH_call (Q := fun _ _ => True) hval hargs hdnd hlen hkind
      (fun as va hl h => hstrict as va hl h) (fun B _ => ?_) (fun _ _ _ => trivial)
    have := htblH t htm
    rw [hg, hl'] at this
    exact this

/-- **A recursive callee checked at the call site has `CallSemH`** (`callSemH_rec`), given the
soundness of `goS` under `SelfH`. -/
theorem callSemH_of_calleeHRBi {P : Prog}
    {goS : SelfE → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    (ihS : ∀ (s : SelfE) (Ft' : List (FVarId × FTy)) (N' : List FVarId) (R' : RCtx) (e' : Expr)
      (k : Code .pure) (Φ' : List (FVarId × FTy × Expr)) (t' : FTy), shapeOf Φ' = Ft' →
      (Ft'.map (·.1)).Nodup → goS s Ft' N' R' e' k = some t' →
      FSemTH σ C P (SelfH σ C P (some s)) Φ' N' R' t' e' k)
    {g : Name} {us : List Level} {Ts : List (Option FTy)} {i : Nat}
    (h : calleeHRBi σ P goS g us Ts i = true) :
    FunCallH.CallSemH σ C P g us Ts (fun _ => True) := by
  unfold calleeHRBi at h
  split at h
  swap; · cases h
  rename_i dg ci hpc hd hf
  split at h
  swap; · cases h
  rename_i body pre hb hpre
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, hl1⟩, hpos⟩, hlamp⟩, hlam⟩, hnd⟩, hnf⟩, hfrB⟩, hgo⟩ := h
  split at hgo
  · rename_i p hpi hTi
    split at hgo
    swap; · cases hgo
    rename_i tb htb
    have htb' := isDataNone_eq hgo
    subst htb'
    refine FunCallH.callSemH_rec hpc hd hb hf hdef hcs hat hpre hl1 hpos hlamp hlam hnd
      (fvOcc_of_noFVarB _ hnf) (fun ws => ?_) hpi hTi (fun as hal => ?_)
    · refine Front.Lcnf.Ex9.freshB_sound _ _ body hfrB _ ?_
      intro q hq
      have := Front.Lcnf.Ex9.keys_bind (ρ := []) (ks := []) (by simp) _ ws q hq
      simpa using this
    · have hsh' := shapeOf_funPhi (declParams dg) Ts as hal
      have hnd2 : ((funFt (declParams dg) Ts).map (·.1)).Nodup := (funFt_sub _ _).nodup hnd
      exact fsemH_of_fsemTH (ihS _ _ _ _ _ _ _ _ hsh' hnd2 htb)
  · cases hgo

theorem callSemH_of_calleeHRB {P : Prog}
    {goS : SelfE → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    (ihS : ∀ (s : SelfE) (Ft' : List (FVarId × FTy)) (N' : List FVarId) (R' : RCtx) (e' : Expr)
      (k : Code .pure) (Φ' : List (FVarId × FTy × Expr)) (t' : FTy), shapeOf Φ' = Ft' →
      (Ft'.map (·.1)).Nodup → goS s Ft' N' R' e' k = some t' →
      FSemTH σ C P (SelfH σ C P (some s)) Φ' N' R' t' e' k)
    {g : Name} {us : List Level} {Ts : List (Option FTy)}
    (h : calleeHRB σ P goS g us Ts = true) :
    FunCallH.CallSemH σ C P g us Ts (fun _ => True) := by
  obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
  exact callSemH_of_calleeHRBi ihS hi

/-- **Soundness of `callHS`**, given the soundness of `go` and of `goS`. -/
theorem callHS_sound {P : Prog} {ctx : FCtx} {sH : Option SelfE}
    {tblH : List (Name × List Level × List (Option FTy))}
    (htblH : ∀ t ∈ tblH, FunCallH.CallSemH σ C P t.1 t.2.1 t.2.2 (fun _ => True))
    {go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    {goS : SelfE → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {c : Code .pure}
    {Φ : List (FVarId × FTy × Expr)} {t : FTy} (hsh : shapeOf Φ = Ft)
    (hnd : (Ft.map (·.1)).Nodup) (h : callHS σ P go goS sH tblH Ft N R e c = some t)
    (ih : ∀ (Ft' : List (FVarId × FTy)) (N' : List FVarId) (R' : RCtx) (e' : Expr)
      (k : Code .pure) (Φ' : List (FVarId × FTy × Expr)) (t' : FTy), shapeOf Φ' = Ft' →
      (Ft'.map (·.1)).Nodup → go Ft' N' R' e' k = some t' →
      FSemTH σ C P (HS σ C P ctx sH) Φ' N' R' t' e' k)
    (ihS : ∀ (s : SelfE) (Ft' : List (FVarId × FTy)) (N' : List FVarId) (R' : RCtx) (e' : Expr)
      (k : Code .pure) (Φ' : List (FVarId × FTy × Expr)) (t' : FTy), shapeOf Φ' = Ft' →
      (Ft'.map (·.1)).Nodup → goS s Ft' N' R' e' k = some t' →
      FSemTH σ C P (SelfH σ C P (some s)) Φ' N' R' t' e' k) :
    FSemTH σ C P (HS σ C P ctx sH) Φ N R t e c := by
  have hdnd : (dom Φ).Nodup := by rw [dom_shape, hsh]; exact hnd
  unfold callHS at h
  split at h
  swap; · cases h
  rename_i d k
  split at h
  swap; · cases h
  rename_i g us0 args hp0 hv
  split at h
  swap; · cases h
  rename_i ys hys
  split at h
  swap; · cases h
  rename_i a e' hsp
  split at h
  swap; · cases h
  rename_i g' us hh
  split at h
  swap; · cases h
  rename_i hc
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hsp1, hsrc⟩ := hc
  obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
  obtain ⟨us', hh', rfl⟩ := callTgt_eq ha
  rw [hh'] at hh
  cases hh
  have hval : d.value = .const g us0 args rfl := hv
  have hvs : VSemH σ C P (HS σ C P ctx sH) Φ N R d.value
      (mkAppN (.const g us) (ys.map Expr.fvar).toArray) := by
    rcases hsrc with hsrc | ⟨hkd, hcal⟩
    · exact vsemH_of_callSrcH htblH hsh hdnd hval hys hsp1 hsrc
    · obtain ⟨hlen, hkind⟩ := kindsB_spec hsh hkd
      have hcs := callSemH_of_calleeHRB ihS hcal
      exact vsemH_call (Q := fun _ _ => True) hval (argVars?_spec hys) hdnd hlen hkind
        (fun as va hl h => argsEval_of_spineOK hsp1 as va hl h) (fun _ _ => hcs)
        (fun _ _ _ => trivial)
  rcases orElse_some' h with h | h
  · exact fsemTH_let hvs hsplit (ih Ft N R e' k Φ t hsh hnd h)
  · split at h
    · rename_i hdF
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hdF
      exact fsemTH_letF (vsemFH_of_vsemH hvs) hsplit
        (fun va => ih _ N R e' k _ t (by rw [shapeOf_cons, hsh])
          (LcnfProof.Init.FunChkRT.nodup_cons_of hnd hdF _) h)
    · cases h

/-- **Soundness of `fchkHS`**: `FSemTH` at the synthesised type under `HS` (the calls to itself
on data by `CallSem`, on variables of `Φ` by `CallSemH`), the table `tblH` by `CallSemH`. -/
theorem fchkHS_sound {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {rec : Q → Bool}
    (hrec : ∀ q, rec q = true → q.holds σ C P) {tblH : List (Name × List Level × List (Option FTy))}
    (htblH : ∀ t ∈ tblH, FunCallH.CallSemH σ C P t.1 t.2.1 t.2.2 (fun _ => True)) :
    ∀ (n : Nat) (ctx : FCtx) (sH : Option SelfE),
      (∀ t ∈ ctx.tbl, CallSem σ C P t.1 t.2.1 t.2.2 (fun _ => True)) →
      ∀ (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr)
      (c : Code .pure) (Φ : List (FVarId × FTy × Expr)) (t : FTy), shapeOf Φ = Ft →
      (Ft.map (·.1)).Nodup → fchkHS σ P rec ctx sH tblH n Ft N R e c = some t →
      FSemTH σ C P (HS σ C P ctx sH) Φ N R t e c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [fchkHS] at h
  | n + 1, ctx, sH, htbl, Ft, N, R, e, c, Φ, t, hsh, hnd, h => by
    have hdnd : (dom Φ).Nodup := by rw [dom_shape, hsh]; exact hnd
    unfold fchkHS at h
    rcases orElse_some h with h | h
    · -- the leaf
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hc
        obtain ⟨⟨⟨hself, hnF⟩, hnf⟩, hr⟩ := hc
        exact fsemTH_leaf hwf hN hself (hrec _ hr) (noFt_spec hsh hnF)
          (by intro d k hp he; subst he; simp [isFunB] at hnf)
      · cases h
    rcases orElse_some h with h | h
    · cases c with
      | «return» x =>
        dsimp only at h
        split at h
        · split at h
          · rename_i hx
            have hx' := beq_iff_eq.mp hx
            subst hx'
            obtain ⟨ex, hm⟩ := ftLook_mem hsh h
            exact fsemTH_ret hdnd hm
          · cases h
        · cases h
      | «let» d k =>
        dsimp only at h
        split at h
        · rename_i f args hv
          split at h
          swap; · cases h
          rename_i y hys
          split at h
          swap; · cases h
          rename_i a b a' hfa hya
          split at h
          swap; · cases h
          rename_i haa
          have haa' := ftyEq_eq _ _ haa
          subst haa'
          split at h
          swap; · cases h
          rename_i a0 e' hsp
          obtain ⟨ha0, hsplit⟩ := splitFind_sound (C := C) hsp
          have ha0' := appTgtN_eq ha0
          subst ha0'
          obtain ⟨lf, hmf⟩ := ftLook_mem hsh hfa
          obtain ⟨ly, hmy⟩ := ftLook_mem hsh hya
          have hval : d.value = .fvar f #[.fvar y] := by
            have := LcnfProof.Init.FunChkRT.val_of_argVars hv hys
            simpa using this
          have hvf := vsemFH_app1 (σ := σ) (C := C) (P := P) (H := HS σ C P ctx sH) (N := N) (R := R) hval hdnd hmf hmy
          rcases orElse_some h with h | h
          · split at h
            · rename_i hb
              rw [isDataNone_eq hb] at hvf
              exact fsemTH_let (vsemH_of_vsemFH hvf) hsplit
                (fchkHS_sound hwf hN hrec htblH n ctx sH htbl Ft N R e' k Φ t hsh hnd h)
            · cases h
          · split at h
            · rename_i hdF
              simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hdF
              exact fsemTH_letF hvf hsplit (fun va => fchkHS_sound hwf hN hrec htblH n ctx sH htbl _ N R e' k _ t
                (by rw [shapeOf_cons, hsh]) (LcnfProof.Init.FunChkRT.nodup_cons_of hnd hdF _) h)
            · cases h
        · rename_i g us0 args hp0 hv
          split at h
          swap; · cases h
          rename_i ys hys
          split at h
          swap; · cases h
          rename_i a e' hsp
          split at h
          swap; · cases h
          rename_i g' us hh
          split at h
          swap; · cases h
          rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨hnF, hsp1⟩, hsrc⟩ := hc
          obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
          obtain ⟨us', hh', rfl⟩ := callTgt_eq ha
          rw [hh'] at hh
          cases hh
          have hval : d.value = .const g us0 args rfl := hv
          have hvs := vsem_of_callSrc (Φ := []) (Ft := []) (N := N) hwf hN hrec htbl rfl
            (by simp [dom]) hval hys hsp1 hsrc
          have hvH := vsemH_mono (H := ctx.H σ C P) (H' := HS σ C P ctx sH) (fun B hB => hB.1)
            (vsemH_of_vsem (noFt_spec hsh hnF) hvs)
          rcases orElse_some h with h | h
          · exact fsemTH_let hvH hsplit (fchkHS_sound hwf hN hrec htblH n ctx sH htbl Ft N R e' k Φ t hsh hnd h)
          · split at h
            · rename_i hdF
              simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hdF
              exact fsemTH_letF (vsemFH_of_vsemH hvH) hsplit
                (fun va => fchkHS_sound hwf hN hrec htblH n ctx sH htbl _ N R e' k _ t
                  (by rw [shapeOf_cons, hsh]) (LcnfProof.Init.FunChkRT.nodup_cons_of hnd hdF _) h)
            · cases h
        · cases h
      | «fun» d k hp =>
        dsimp only at h
        split at h
        swap; · cases h
        rename_i hc0
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_true_eq] at hc0
        obtain ⟨⟨⟨hfF, hne⟩, hnd'⟩, hpF⟩ := hc0
        have hpF' : ∀ y ∈ funParams d, inFt Ft y = false := fun y hm => by
          simpa using List.all_eq_true.mp hpF y hm
        have hps : funParams d ≠ [] := by simpa using hne
        split at h
        swap; · cases h
        rename_i g us hh
        split at h
        swap; · cases h
        rename_i i hi
        split at h
        swap; · cases h
        rename_i lam hlam
        split at h
        swap; · cases h
        rename_i hc1
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_true_eq] at hc1
        obtain ⟨⟨hocc, hfe⟩, har⟩ := hc1
        split at h
        swap; · cases h
        rename_i tb htb
        obtain ⟨b, hb', hl⟩ := firstIdx_spec hi
        rw [hlam] at hb'; cases hb'
        have he := headOf_spec hh
        refine fsemTH_funH hps hnd' (parTys_length d) har (isLam_of hl) hocc (fun xs hxs => ?_)
          (fun θ0 => by rw [substF_set_lam hlam hfe g us θ0, ← he])
          (fun lamθ => fchkHS_sound hwf hN hrec htblH n ctx sH htbl _ N R _ k _ t (by rw [shapeOf_cons, hsh])
            (LcnfProof.Init.FunChkRT.nodup_cons_of hnd hfF _) h)
        obtain ⟨hs1, hs2⟩ := params_shape hsh hnd hnd' hpF' hxs
        exact fchkHS_sound hwf hN hrec htblH n ctx sH htbl _ N R _ _ _ tb hs1 hs2 htb
      | «cases» cs =>
        dsimp only at h
        rcases orElse_some h with h | h
        · exact FunCasesTH.casesRT_soundH hwf hN hsh h (fun R' e' k t' hk =>
            fchkHS_sound hwf hN hrec htblH n ctx sH htbl Ft N R' e' k Φ t' hsh hnd hk)
        · exact FunCasesTH.casesRH_soundH hwf hN hsh h (fun R' e' k t' hk =>
            fchkHS_sound hwf hN hrec htblH n ctx sH htbl Ft N R' e' k Φ t' hsh hnd hk)
      | _ => simp at h
    rcases orElse_some h with h | h
    · exact fchkHX_soundG (HS_zero ctx sH) hsh hnd h (fun Ft' N' R' e' k Φ' t' h1 h2 h3 =>
        fchkHS_sound hwf hN hrec htblH n ctx sH htbl Ft' N' R' e' k Φ' t' h1 h2 h3)
    rcases orElse_some h with h | h
    · exact appHD_sound hsh hnd h (fun Ft' N' R' e' k Φ' t' h1 h2 h3 =>
        fchkHS_sound hwf hN hrec htblH n ctx sH htbl Ft' N' R' e' k Φ' t' h1 h2 h3)
    rcases orElse_some h with h | h
    · exact callHS_sound htblH hsh hnd h (fun Ft' N' R' e' k Φ' t' h1 h2 h3 =>
        fchkHS_sound hwf hN hrec htblH n ctx sH htbl Ft' N' R' e' k Φ' t' h1 h2 h3)
        (fun s Ft' N' R' e' k Φ' t' h1 h2 h3 => fsemTH_mono (fun B hB => HS_of_selfH s ctx.tbl hB)
          (fchkHS_sound hwf hN hrec htblH n ⟨some s, ctx.tbl⟩ (some s) htbl Ft' N' R' e' k Φ' t'
            h1 h2 h3))
    rcases orElse_some h with h | h
    · split at h
      · rename_i e' hc
        exact fsemTH_conv (convStep_sound hc)
          (fchkHS_sound hwf hN hrec htblH n ctx sH htbl Ft N R e' c Φ t hsh hnd h)
      · cases h
    · split at h
      · rename_i F y hdm
        split at h
        swap; · cases h
        rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_iff_mem,
          ← Bool.not_eq_true] at hc
        obtain ⟨Ft1, Ft2, rfl, rfl⟩ := demoteFt_spec hdm
        obtain ⟨Φ1, x, Φ2, rfl, h1, h2⟩ := shapeOf_split hsh
        obtain ⟨hnd', hyn⟩ := nodup_mid hnd
        have hsh' : shapeOf (Φ1 ++ Φ2) = Ft1 ++ Ft2 := by simp [shapeOf] at h1 h2 ⊢; rw [h1, h2]
        have hy : y ∉ dom (Φ1 ++ Φ2) := by rw [dom_shape, hsh']; exact hyn
        exact fsemTH_demote hy (by simpa using hc.1) (by simpa using hc.2)
          (fchkHS_sound hwf hN hrec htblH n ctx sH htbl _ N R e c _ t hsh' hnd' h)
      · cases h


/-- **Soundness of `fchkH`**: `FSemTH` at the synthesised type. -/
theorem fchkH_sound {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {rec : Q → Bool}
    (hrec : ∀ q, rec q = true → q.holds σ C P) {ctx : FCtx}
    (htbl : ∀ t ∈ ctx.tbl, CallSem σ C P t.1 t.2.1 t.2.2 (fun _ => True)) :
    ∀ (n : Nat) (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr)
      (c : Code .pure) (Φ : List (FVarId × FTy × Expr)) (t : FTy), shapeOf Φ = Ft →
      (Ft.map (·.1)).Nodup → fchkH σ P rec ctx n Ft N R e c = some t →
      FSemTH σ C P (ctx.H σ C P) Φ N R t e c
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [fchkH] at h
  | n + 1, Ft, N, R, e, c, Φ, t, hsh, hnd, h => by
    have hdnd : (dom Φ).Nodup := by rw [dom_shape, hsh]; exact hnd
    unfold fchkH at h
    rcases orElse_some h with h | h
    · -- the leaf
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hc
        obtain ⟨⟨⟨hself, hnF⟩, hnf⟩, hr⟩ := hc
        exact fsemTH_leaf hwf hN hself (hrec _ hr) (noFt_spec hsh hnF)
          (by intro d k hp he; subst he; simp [isFunB] at hnf)
      · cases h
    rcases orElse_some h with h | h
    · cases c with
      | «return» x =>
        dsimp only at h
        split at h
        · split at h
          · rename_i hx
            have hx' := beq_iff_eq.mp hx
            subst hx'
            obtain ⟨ex, hm⟩ := ftLook_mem hsh h
            exact fsemTH_ret hdnd hm
          · cases h
        · cases h
      | «let» d k =>
        dsimp only at h
        split at h
        · rename_i f args hv
          split at h
          swap; · cases h
          rename_i y hys
          split at h
          swap; · cases h
          rename_i a b a' hfa hya
          split at h
          swap; · cases h
          rename_i haa
          have haa' := ftyEq_eq _ _ haa
          subst haa'
          split at h
          swap; · cases h
          rename_i a0 e' hsp
          obtain ⟨ha0, hsplit⟩ := splitFind_sound (C := C) hsp
          have ha0' := appTgtN_eq ha0
          subst ha0'
          obtain ⟨lf, hmf⟩ := ftLook_mem hsh hfa
          obtain ⟨ly, hmy⟩ := ftLook_mem hsh hya
          have hval : d.value = .fvar f #[.fvar y] := by
            have := LcnfProof.Init.FunChkRT.val_of_argVars hv hys
            simpa using this
          have hvf := vsemFH_app1 (σ := σ) (C := C) (P := P) (H := ctx.H σ C P) (N := N) (R := R) hval hdnd hmf hmy
          rcases orElse_some h with h | h
          · split at h
            · rename_i hb
              rw [isDataNone_eq hb] at hvf
              exact fsemTH_let (vsemH_of_vsemFH hvf) hsplit
                (fchkH_sound hwf hN hrec htbl n Ft N R e' k Φ t hsh hnd h)
            · cases h
          · split at h
            · rename_i hdF
              simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hdF
              exact fsemTH_letF hvf hsplit (fun va => fchkH_sound hwf hN hrec htbl n _ N R e' k _ t
                (by rw [shapeOf_cons, hsh]) (LcnfProof.Init.FunChkRT.nodup_cons_of hnd hdF _) h)
            · cases h
        · rename_i g us0 args hp0 hv
          split at h
          swap; · cases h
          rename_i ys hys
          split at h
          swap; · cases h
          rename_i a e' hsp
          split at h
          swap; · cases h
          rename_i g' us hh
          split at h
          swap; · cases h
          rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨hnF, hsp1⟩, hsrc⟩ := hc
          obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
          obtain ⟨us', hh', rfl⟩ := callTgt_eq ha
          rw [hh'] at hh
          cases hh
          have hval : d.value = .const g us0 args rfl := hv
          have hvs := vsem_of_callSrc (Φ := []) (Ft := []) (N := N) hwf hN hrec htbl rfl
            (by simp [dom]) hval hys hsp1 hsrc
          have hvH := vsemH_of_vsem (noFt_spec hsh hnF) hvs
          rcases orElse_some h with h | h
          · exact fsemTH_let hvH hsplit (fchkH_sound hwf hN hrec htbl n Ft N R e' k Φ t hsh hnd h)
          · split at h
            · rename_i hdF
              simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hdF
              exact fsemTH_letF (vsemFH_of_vsemH hvH) hsplit
                (fun va => fchkH_sound hwf hN hrec htbl n _ N R e' k _ t
                  (by rw [shapeOf_cons, hsh]) (LcnfProof.Init.FunChkRT.nodup_cons_of hnd hdF _) h)
            · cases h
        · cases h
      | «fun» d k hp =>
        dsimp only at h
        split at h
        swap; · cases h
        rename_i hc0
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_true_eq] at hc0
        obtain ⟨⟨⟨hfF, hne⟩, hnd'⟩, hpF⟩ := hc0
        have hpF' : ∀ y ∈ funParams d, inFt Ft y = false := fun y hm => by
          simpa using List.all_eq_true.mp hpF y hm
        have hps : funParams d ≠ [] := by simpa using hne
        split at h
        swap; · cases h
        rename_i g us hh
        split at h
        swap; · cases h
        rename_i i hi
        split at h
        swap; · cases h
        rename_i lam hlam
        split at h
        swap; · cases h
        rename_i hc1
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_true_eq] at hc1
        obtain ⟨⟨hocc, hfe⟩, har⟩ := hc1
        split at h
        swap; · cases h
        rename_i tb htb
        obtain ⟨b, hb', hl⟩ := firstIdx_spec hi
        rw [hlam] at hb'; cases hb'
        have he := headOf_spec hh
        refine fsemTH_funH hps hnd' (parTys_length d) har (isLam_of hl) hocc (fun xs hxs => ?_)
          (fun θ0 => by rw [substF_set_lam hlam hfe g us θ0, ← he])
          (fun lamθ => fchkH_sound hwf hN hrec htbl n _ N R _ k _ t (by rw [shapeOf_cons, hsh])
            (LcnfProof.Init.FunChkRT.nodup_cons_of hnd hfF _) h)
        obtain ⟨hs1, hs2⟩ := params_shape hsh hnd hnd' hpF' hxs
        exact fchkH_sound hwf hN hrec htbl n _ N R _ _ _ tb hs1 hs2 htb
      | _ => simp at h
    rcases orElse_some h with h | h
    · exact fchkHX_sound hsh hnd h (fun Ft' N' R' e' k Φ' t' h1 h2 h3 =>
        fchkH_sound hwf hN hrec htbl n Ft' N' R' e' k Φ' t' h1 h2 h3)
    rcases orElse_some h with h | h
    · split at h
      · rename_i e' hc
        exact fsemTH_conv (convStep_sound hc)
          (fchkH_sound hwf hN hrec htbl n Ft N R e' c Φ t hsh hnd h)
      · cases h
    · rcases orElse_some h with h | h
      · split at h
        · rename_i F y hdm
          split at h
          swap; · cases h
          rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_iff_mem,
            ← Bool.not_eq_true] at hc
          obtain ⟨Ft1, Ft2, rfl, rfl⟩ := demoteFt_spec hdm
          obtain ⟨Φ1, x, Φ2, rfl, h1, h2⟩ := shapeOf_split hsh
          obtain ⟨hnd', hyn⟩ := nodup_mid hnd
          have hsh' : shapeOf (Φ1 ++ Φ2) = Ft1 ++ Ft2 := by simp [shapeOf] at h1 h2 ⊢; rw [h1, h2]
          have hy : y ∉ dom (Φ1 ++ Φ2) := by rw [dom_shape, hsh']; exact hyn
          exact fsemTH_demote hy (by simpa using hc.1) (by simpa using hc.2)
            (fchkH_sound hwf hN hrec htbl n _ N R e c _ t hsh' hnd' h)
        · cases h
      · exact fsemTH_mono (fun B hB => ⟨hB, trivial⟩)
          (fchkHS_sound hwf hN hrec (tblH := []) (fun _ h => absurd h List.not_mem_nil) n ctx none
            htbl Ft N R e c Φ t hsh hnd h)

/-! ## The `fun` case of `fchkR` -/

/-- **The `fun` case of `fchkR` with function-typed parameters**, with `goH` the check of the body
(`fchkH` at the next fuel) and `go` the checker of the continuation: every parameter in `Φ` at the
run-time type of its Lean type (`parTys`), the closure entering `Ft` at `a₁ ⇒ … ⇒ aₖ ⇒ t`. -/
def funH (goH : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Bool)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr) (c : Code .pure) : Bool :=
  match c with
  | .fun d k _ =>
    !inFt Ft d.fvarId && !(funParams d).isEmpty && decide (funParams d).Nodup &&
      (funParams d).all (fun y => !inFt Ft y) &&
      match headOf e with
      | some (g, us) =>
        match firstIdx isLamB (argsOf e) with
        | some i =>
          match (argsOf e)[i]? with
          | some lam =>
            (funParams d).all (fun y => !fvOcc y lam) &&
              (argsOf e).all (fun b => !fvOcc d.fvarId b) &&
              match goH (((funParams d).zip (parTys d)).reverse ++ Ft) N R
                  (betaN lam ((funParams d).map .fvar)) d.value with
              | some t =>
                decide ((funParams d).length + arrArity t ≤ lamArity lam) &&
                  go ((d.fvarId, FTy.arrs (parTys d) t) :: Ft) N R
                    (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) k
              | none => false
          | none => false
        | none => false
      | none => false
  | _ => false

/-- **Soundness of the case `funH`**, given the soundness of `goH` and of `go`. -/
theorem funH_sound {P : Prog} {H : Nat → Prop}
    {goH : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    {go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Bool}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {c : Code .pure}
    {Φ : List (FVarId × FTy × Expr)} (hsh : shapeOf Φ = Ft) (hnd : (Ft.map (·.1)).Nodup)
    (ihH : ∀ (Ft' : List (FVarId × FTy)) (e' : Expr) (k : Code .pure)
      (Φ' : List (FVarId × FTy × Expr)) (t : FTy), shapeOf Φ' = Ft' → (Ft'.map (·.1)).Nodup →
      goH Ft' N R e' k = some t → FSemTH σ C P H Φ' N R t e' k)
    (ih : ∀ (Ft' : List (FVarId × FTy)) (e' : Expr) (k : Code .pure)
      (Φ' : List (FVarId × FTy × Expr)), shapeOf Φ' = Ft' → (Ft'.map (·.1)).Nodup →
      go Ft' N R e' k = true → FSem σ C P H Φ' N R e' k)
    (h : funH goH go Ft N R e c = true) : FSem σ C P H Φ N R e c := by
  unfold funH at h
  split at h
  swap; · cases h
  rename_i d k hp
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hfF, hne⟩, hnd'⟩, hpF⟩, h⟩ := h
  have hpF' : ∀ y ∈ funParams d, inFt Ft y = false := fun y hm => by
    simpa using List.all_eq_true.mp hpF y hm
  have hyΦ : ∀ y ∈ funParams d, y ∉ dom Φ := fun y hm => not_dom_of hsh (hpF' y hm)
  have hps : funParams d ≠ [] := by simpa using hne
  split at h
  swap; · cases h
  rename_i g us hh
  split at h
  swap; · cases h
  rename_i i hi
  split at h
  swap; · cases h
  rename_i lam hlam
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨hocc, hfe⟩, h⟩ := h
  split at h
  swap; · cases h
  rename_i t htb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨har, hk⟩ := h
  obtain ⟨b, hb', hl⟩ := firstIdx_spec hi
  rw [hlam] at hb'; cases hb'
  have he := headOf_spec hh
  have hlen := parTys_length d
  refine fsem_funH hps hnd' hlen har (isLam_of hl) hocc hyΦ (fun xs hxs => ?_)
    (fun θ0 => by rw [substF_set_lam hlam hfe g us θ0, ← he])
    (fun lamθ => ih _ _ k _ (by rw [shapeOf_cons, hsh])
      (LcnfProof.Init.FunChkRT.nodup_cons_of hnd hfF _) hk)
  obtain ⟨hs1, hs2⟩ := params_shape hsh hnd hnd' hpF' hxs
  exact ihH _ _ _ _ t hs1 hs2 htb

end LcnfProof.Init.FunChkH
