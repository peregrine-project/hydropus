import LcnfProof.Keq.SimLet
import LcnfProof.Clock

/-!
# The kernel side on data

Inversion of `SrcEval` on saturated constructor spines, raw literals and metadata, and the
simulation for the denotations of data (`DataConv`): constructors (saturated), `Nat` literals,
`Nat.zero`/`Nat.succ`, erased arguments, metadata. For such a denotation `d` matching a kernel term
`e`, every source value of `e` is related by `VRel` to a value that `d` denotes (`DenVal`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem mkAppN_const_ne {c : Name} {us : List Level} {as : List Expr} {e : Expr}
    (he : ∀ c' us', e.getAppFn ≠ .const c' us') : e ≠ mkAppN (.const c us) as.toArray := by
  intro h
  exact he c us (by rw [h, SrcDefeq.getAppFn_mkAppN_const])

theorem srcAtom_mkAppN_const {c : Name} {us : List Level} {as : List Expr} :
    ¬ SrcAtom (mkAppN (.const c us) as.toArray) := by
  intro ha
  generalize hm : mkAppN (.const c us) as.toArray = m at ha
  cases m <;> simp only [SrcAtom] at ha <;>
    exact absurd hm.symm (mkAppN_const_ne (fun _ _ h => by cases h))

theorem shortSpine_ctor {c : Name} {cv : ConstructorVal} {us : List Level} {as : List Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (hlen : as.length = cv.numParams + cv.numFields) :
    ShortSpine σ (mkAppN (.const c us) as.toArray) :=
  ⟨c, us, cv.numParams + cv.numFields, SrcDefeq.getAppFn_mkAppN_const c us as,
    by simp [specialArity, hc],
    by rw [SrcDefeq.getAppNumArgs_mkAppN_const, hlen]⟩

/-- `SrcEval` on a saturated constructor spine: the `ctor` rule (or `constAtom` on a constant). -/
theorem srcEval_ctor_inv {c : Name} {cv : ConstructorVal} {us : List Level} {as : List Expr}
    {v : Expr} (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hcs : σ.casesOn? c = none)
    (hlen : as.length = cv.numParams + cv.numFields)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) :
    ∃ vs : List Expr, as.length = vs.length ∧
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) ∧
      v = mkAppN (.const c us) vs.toArray := by
  have hsh := shortSpine_ctor (us := us) hc hlen
  generalize hE : mkAppN (.const c us) as.toArray = E at h hsh
  cases h with
  | beta hs => exact absurd hsh hs
  | appCong hs => exact absurd hsh hs
  | zeta => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | mdata => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | proj => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | projProp => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | lit => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | atom ha => rw [← hE] at ha; exact absurd ha (srcAtom_mkAppN_const)
  | delta hu =>
    rename_i c' _ _ us'
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (as' := []) hE
    simp [EvalEnv.unfold?, hc] at hu
  | constAtom =>
    rename_i c' us'
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (as' := []) hE
    exact ⟨[], rfl, fun _ _ _ h => by simp at h, rfl⟩
  | deltaRec hf hd =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hc] at hf; cases hf; simp [ConstantInfo.isDefinition] at hd
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    simp [EvalEnv.etaSpine?, hc, specialArity, hlen] at he
  | ctor hf hl hl' hargs =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    exact ⟨_, hl', hargs, rfl⟩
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
  | quotMk hf =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hc] at hf; cases hf
  | quotLift hf =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hc] at hf; cases hf
  | recIota hf =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hc] at hf; cases hf
  | recIotaMut hf =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hc] at hf; cases hf
  | recIotaNested hf =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hc] at hf; cases hf

/-- `SrcEval` on a raw literal. -/
theorem srcEval_lit_inv {k : Nat} {v : Expr} (h : SrcEval σ C (.lit (.natVal k)) v) :
    v = .lit (.natVal k) := by
  generalize hE : Expr.lit (.natVal k) = E at h
  cases h with
  | lit => cases hE; try rfl
  | atom ha => subst hE; exact ha.elim
  | _ =>
    first
    | (cases hE; done)
    | exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h))

/-- `SrcEval` on metadata. -/
theorem srcEval_mdata_inv {m : MData} {e v : Expr} (h : SrcEval σ C (.mdata m e) v) :
    SrcEval σ C e v := by
  generalize hE : Expr.mdata m e = E at h
  cases h with
  | mdata h => cases hE; exact h
  | atom ha => subst hE; exact ha.elim
  | _ =>
    first
    | (cases hE; done)
    | exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h))

/-- The successor of the program computes the successor on every number (as a constructor, or as
an unbounded builtin). The program of `#erase_lcnf` (`progOfComps`) runs `Nat.succ` as the builtin
of `natPrims63`, which is stuck at `2 ^ 63`, so it does not satisfy this; the rules of the
simulation for `Nat.succ` take it as a premise. -/
def SuccOK (P : Prog) : Prop := ∀ n, ∃ k, constApp P k ``Nat.succ [.nat n] = .ok (.nat (n + 1))

/-- `Nat.zero`/`Nat.succ` are the constructors of `Nat` in `σ`; `Nat.zero` is a constructor of
the program, whose successor returns, when it returns, the successor of a number. -/
structure NatOK (σ : EvalEnv) (P : Prog) : Prop where
  zero : ∃ cv, findDecl σ.decls ``Nat.zero = some (.ctorInfo cv) ∧ cv.numParams = 0 ∧
    cv.numFields = 0
  succ : ∃ cv, findDecl σ.decls ``Nat.succ = some (.ctorInfo cv) ∧ cv.numParams = 0 ∧
    cv.numFields = 1
  zeroCases : σ.casesOn? ``Nat.zero = none
  succCases : σ.casesOn? ``Nat.succ = none
  pzero : P.ctor? ``Nat.zero = some (0, 0)
  psucc : ∀ w0 k w, constApp P k ``Nat.succ [w0] = .ok w → ∃ n, w0 = .nat n ∧ w = .nat (n + 1)
  /-- The constructor indices of `Nat`'s constructors (for `cases` on numbers). -/
  zeroIdx : ∀ cv, findDecl σ.decls ``Nat.zero = some (.ctorInfo cv) → cv.cidx = 0
  succIdx : ∀ cv, findDecl σ.decls ``Nat.succ = some (.ctorInfo cv) → cv.cidx = 1

/-- Denotations of natural numbers: a raw literal, `Nat.zero`, `Nat.succ`, under metadata. -/
inductive NatConv (P : Prog) : Den → Expr → Prop
  | lit (n : Nat) : NatConv P (.lit (.nat n)) (.lit (.natVal n))
  | zero {us : List Level} : NatConv P (.const ``Nat.zero []) (.const ``Nat.zero us)
  | succ {d : Den} {a : Expr} {us : List Level} : SuccOK P →
      NatConv P d a → NatConv P (.const ``Nat.succ [d]) (.app (.const ``Nat.succ us) a)
  | mdata {d : Den} {e : Expr} {m : MData} : NatConv P d e → NatConv P d (.mdata m e)

/-- **Simulation on numbers.** Every source value of a kernel term that a number denotation
matches is related to the number the denotation evaluates to. -/
theorem natConv_sim {P : Prog} (hN : NatOK σ P) (ρ : Env) :
    ∀ {d : Den} {e : Expr}, NatConv P d e → ∀ {v : Expr}, SrcEval σ C e v →
      ∃ n, DenVal P ρ d (.nat n) ∧ VRel σ v (.nat n)
  | _, _, .lit n, v, h => by
    rw [srcEval_lit_inv h]; exact ⟨n, .nat n, .lit n⟩
  | _, _, .zero (us := us), v, h => by
    obtain ⟨cv, hc, hp, hf⟩ := hN.zero
    obtain ⟨vs, hl, -, rfl⟩ := srcEval_ctor_inv (as := []) hc hN.zeroCases (by simp [hp, hf]) h
    cases vs with
    | cons => cases hl
    | nil =>
      refine ⟨0, .const (n := 0) .nil ?_, .zero⟩
      simp [constApp, hN.pzero, mkCtor]
  | _, _, .succ (d := d) (a := a) (us := us) hS hd, v, h => by
    obtain ⟨cv, hc, hp, hf⟩ := hN.succ
    obtain ⟨vs, hl, hargs, rfl⟩ :=
      srcEval_ctor_inv (as := [a]) hc hN.succCases (by simp [hp, hf]) h
    match vs, hl with
    | [a'], _ =>
      obtain ⟨n, hdv, hv⟩ := natConv_sim hN ρ hd (hargs 0 a a' rfl rfl)
      obtain ⟨k, hk⟩ := hS n
      exact ⟨n + 1, .const (.cons hdv .nil) hk, .succ hv⟩
  | _, _, .mdata hd, v, h => natConv_sim hN ρ hd (srcEval_mdata_inv h)

theorem mkApps_ne_box : ∀ (t : LBTerm) (l : List LBTerm), t ≠ .box → mkApps t l ≠ .box
  | _, [], h => h
  | _, _ :: l, _ => mkApps_ne_box _ l (by intro h; cases h)

/-- A value related to a constructor spine (not `Nat`'s, of an inductive not in `Prop`) is that
constructor applied to related values. -/
theorem vrel_ctor_inv (hwf : CtorsWF σ) {c : Name} {cv : ConstructorVal} {us : List Level}
    {as : List Expr} {w : Val} (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (h0 : c ≠ ``Nat.zero) (h1 : c ≠ ``Nat.succ) (hp : σ.propInd cv.induct = false)
    (h : VRel σ (mkAppN (.const c us) as.toArray) w) :
    ∃ ws, w = .ctor c ws ∧ VRelL σ as ws := by
  generalize hE : mkAppN (.const c us) as.toArray = E at h
  cases h with
  | lit => exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h)).symm
  | zero =>
    rename_i us'
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj (as' := []) hE
    exact absurd rfl h0
  | succ =>
    rename_i us' a _ _
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj (as' := [a]) hE
    exact absurd rfl h1
  | ctor _ _ _ _ hl =>
    rw [mkAppN_eq_foldl] at hE
    obtain ⟨rfl, rfl, rfl⟩ := foldl_app_const_inj hE
    exact ⟨_, rfl, hl⟩
  | erased hb =>
    subst hE
    obtain ⟨ind, cidx, np, nf, -, hf⟩ := foErase_ctor_eq hwf hc hp us
      (as.map (srcErase σ · []))
    rw [mkAppN_eq_foldl, srcErase_foldl, List.append_nil, srcErase, if_neg h0, if_neg h1, hf]
      at hb
    exact absurd hb (mkApps_ne_box _ _ (by intro h; cases h))

/-- `vrel_ctor_inv` with the run-time parameters erased unless the inductive has a value parameter. -/
theorem vrel_ctor_inv' (hwf : CtorsWF σ) {c : Name} {cv : ConstructorVal} {us : List Level}
    {as : List Expr} {w : Val} (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (h0 : c ≠ ``Nat.zero) (h1 : c ≠ ``Nat.succ) (hp : σ.propInd cv.induct = false)
    (h : VRel σ (mkAppN (.const c us) as.toArray) w) :
    ∃ ws, w = .ctor c ws ∧ VRelL σ as ws ∧
      (valParams σ cv.induct = true ∨ ∀ w' ∈ ws.take cv.numParams, w' = .erased) := by
  generalize hE : mkAppN (.const c us) as.toArray = E at h
  cases h with
  | lit => exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h)).symm
  | zero =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj (as' := []) hE
    exact absurd rfl h0
  | succ =>
    rename_i us' a _ _
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj (as' := [a]) hE
    exact absurd rfl h1
  | ctor hc' _ _ _ hl hpe =>
    rw [mkAppN_eq_foldl] at hE
    obtain ⟨rfl, rfl, rfl⟩ := foldl_app_const_inj hE
    rw [hc] at hc'; cases hc'
    exact ⟨_, rfl, hl, hpe⟩
  | erased hb =>
    subst hE
    obtain ⟨ind, cidx, np, nf, -, hf⟩ := foErase_ctor_eq hwf hc hp us
      (as.map (srcErase σ · []))
    rw [mkAppN_eq_foldl, srcErase_foldl, List.append_nil, srcErase, if_neg h0, if_neg h1, hf]
      at hb
    exact absurd hb (mkApps_ne_box _ _ (by intro h; cases h))


theorem VRelL.getElem? : ∀ {as : List Expr} {ws : List Val}, VRelL σ as ws →
    ∀ {k : Nat} {a : Expr}, as[k]? = some a → ∃ w, ws[k]? = some w ∧ VRel σ a w
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hw _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, hw⟩
  | _, _, .cons _ hl, k + 1, _, h => by simpa using VRelL.getElem? hl (by simpa using h)

/-- `SrcEval` on a projection of a structure not in `Prop`. -/
theorem srcEval_proj_inv {S : Name} {i : Nat} {e v : Expr} (hS : σ.propInd S = false)
    (h : SrcEval σ C (.proj S i e) v) :
    ∃ m fs, SrcEval σ C e m ∧ CtorValue σ S m 0 fs ∧ fs[i]? = some v := by
  generalize hE : Expr.proj S i e = E at h
  cases h with
  | proj h1 h2 h3 => cases hE; exact ⟨_, _, h1, h2, h3⟩
  | projProp hp => cases hE; rw [hS] at hp; cases hp
  | atom ha => subst hE; exact ha.elim
  | _ =>
    first
    | (cases hE; done)
    | exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h))

/-! ## δ-unfolding of a constant -/

theorem unfold?_spec {c : Name} {ci : ConstantInfo} {e : Expr} (h : σ.unfold? c = some (ci, e)) :
    ∃ dv, findDecl σ.decls c = some (.defnInfo dv) ∧ ci = .defnInfo dv ∧ e = dv.value ∧
      σ.casesOn? c = none ∧ σ.recPre? ci = none := by
  unfold EvalEnv.unfold? at h
  split at h
  · rename_i dv hf
    split at h
    · cases h
    · rename_i hn
      cases h
      simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none, ne_eq,
        Decidable.not_not] at hn
      exact ⟨dv, hf, rfl, rfl, hn.1.2, hn.2⟩
  · cases h

/-- `SrcEval` on a constant with δ: its unfolding (`delta` is the only rule). -/
theorem srcEval_delta_inv {c : Name} {us : List Level} {ci : ConstantInfo} {body v : Expr}
    (hu : σ.unfold? c = some (ci, body)) (h : SrcEval σ C (.const c us) v) :
    SrcEval σ C (Pure.instLevels ci.levelParams us body) v := by
  obtain ⟨dv, hf, rfl, rfl, hcs, hrp⟩ := unfold?_spec hu
  have hE0 : Expr.const c us = mkAppN (.const c us) ([] : List Expr).toArray := rfl
  generalize hE : Expr.const c us = E at h
  cases h with
  | delta hu' h' =>
    cases hE; rw [hu] at hu'; cases hu'; exact h'
  | constAtom ha =>
    cases hE; simp [EvalEnv.isAtom, hf, hu] at ha
  | atom ha => subst hE; exact ha.elim
  | deltaRec hf' _ _ _ _ hpre =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    rw [hf] at hf'; cases hf'; rw [hrp] at hpre; cases hpre
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    simp [EvalEnv.etaSpine?, hf, specialArity, hcs] at he
  | ctor hf' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    rw [hf] at hf'; cases hf'
  | casesIota hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    rw [hcs] at hcs'; cases hcs'
  | casesLitZero hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    rw [hcs] at hcs'; cases hcs'
  | casesLitSucc hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    rw [hcs] at hcs'; cases hcs'
  | casesProof hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    rw [hcs] at hcs'; cases hcs'
  | quotMk hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    rw [hf] at hf'; cases hf'
  | quotLift hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    rw [hf] at hf'; cases hf'
  | recIota hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    rw [hf] at hf'; cases hf'
  | recIotaMut hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    rw [hf] at hf'; cases hf'
  | recIotaNested hf' =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj (hE0.symm.trans hE)
    rw [hf] at hf'; cases hf'
  | _ => cases hE

/-! ## Determinism of data denotations -/

theorem constApp_ctor_fuel {P : Prog} {c : Name} {p : Nat × Nat} (hc : P.ctor? c = some p)
    (n m : Nat) (ws : List Val) : constApp P n c ws = constApp P m c ws := by
  simp [constApp, hc]

theorem natConv_det {P : Prog} (hN : NatOK σ P) :
    ∀ {d : Den} {e : Expr}, NatConv P d e → ∀ {ρ ρ' : Env} {w w' : Val},
      DenVal P ρ d w → DenVal P ρ' d w' → w = w'
  | _, _, .lit _, _, _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | _, _, .zero, _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        cases hl1; cases hl2
        rw [constApp_ctor_fuel hN.pzero _ 0] at hc1 hc2
        rw [hc1] at hc2; cases hc2; rfl
  | _, _, .succ _ hd, _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        cases hl1 with
        | cons ha1 hn1 =>
          cases hl2 with
          | cons ha2 hn2 =>
            cases hn1; cases hn2
            rw [natConv_det hN hd ha1 ha2] at hc1
            obtain ⟨n1, rfl, rfl⟩ := hN.psucc _ _ _ hc1
            obtain ⟨n2, h12, rfl⟩ := hN.psucc _ _ _ hc2
            cases h12; rfl
  | _, _, .mdata hd, _, _, _, _, h1, h2 => natConv_det hN hd h1 h2

/-- The `let`-binders of the code are fresh for the run-time environment. -/
inductive LetFresh : Env → Code .pure → Prop
  | ret {ρ : Env} {x : FVarId} : LetFresh ρ (.return x)
  | let_ {ρ : Env} {d : LetDecl .pure} {k : Code .pure} : Env.find? ρ d.fvarId = none →
      (∀ v, LetFresh ((d.fvarId, v) :: ρ) k) → LetFresh ρ (.let d k)
  | cases {ρ : Env} {cs : Cases .pure} :
      (∀ k ps code, altFor cs.alts.toList k = some (ps, code) → ∀ y ∈ ps, Env.find? ρ y = none) →
      (∀ k ps code, altFor cs.alts.toList k = some (ps, code) →
        ∀ ws, LetFresh (bindParams ρ ps ws) code) →
      LetFresh ρ (.cases cs)
  /-- A join point: its name and parameters are fresh, its body and the continuation are. -/
  | jp {ρ : Env} {d : FunDecl .pure} {k : Code .pure} : Env.find? ρ d.fvarId = none →
      (∀ y ∈ funParams d, Env.find? ρ y = none) →
      (∀ ws, LetFresh (bindParams ρ (funParams d) ws) d.value) →
      (∀ v, LetFresh ((d.fvarId, v) :: ρ) k) → LetFresh ρ (.jp d k)
  | jmp {ρ : Env} {j : FVarId} {args : Array (Arg .pure)} : LetFresh ρ (.jmp j args)
  /-- A local function: its name and parameters are fresh, its body and the continuation are
  (as for `jp`). -/
  | fun_ {ρ : Env} {d : FunDecl .pure} {k : Code .pure} {h : Purity.pure = .pure} :
      Env.find? ρ d.fvarId = none → (∀ y ∈ funParams d, Env.find? ρ y = none) →
      (∀ ws, LetFresh (bindParams ρ (funParams d) ws) d.value) →
      (∀ v, LetFresh ((d.fvarId, v) :: ρ) k) → LetFresh ρ (.fun d k h)
  /-- `⊥` binds nothing. -/
  | unreach {ρ : Env} {ty : Expr} : LetFresh ρ (.unreach ty)

/-- `SrcEval` on a saturated `casesOn` of an inductive other than `Nat` whose sort is not evidently
zero: the `casesIota` rule. -/
theorem srcEval_cases_inv {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
    {as : List Expr} {v : Expr} (hdef : findDecl σ.decls c = some (.defnInfo dv))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv) (hnat : iv.name ≠ ``Nat)
    (hsort : ∀ l, casesSortLevel iv us = some l → EvidentZero l = false)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) :
    ∃ m mv i fs alt, as[casesMajor iv]? = some m ∧ SrcEval σ C m mv ∧
      CtorValue σ iv.name mv i fs ∧ as[casesMajor iv + 1 + i]? = some alt ∧
      SrcEval σ C (mkAppN alt fs.toArray) v := by
  have hpos : 0 < as.length := by rw [hlen, casesArity]; omega
  have hsh : ShortSpine σ (mkAppN (.const c us) as.toArray) :=
    ⟨c, us, casesArity iv, SrcDefeq.getAppFn_mkAppN_const c us as,
      by simp [specialArity, hdef, hcs], by rw [SrcDefeq.getAppNumArgs_mkAppN_const, hlen]⟩
  generalize hE : mkAppN (.const c us) as.toArray = E at h hsh
  cases h with
  | beta hs => exact absurd hsh hs
  | appCong hs => exact absurd hsh hs
  | zeta => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | mdata => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | proj => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | projProp => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | lit => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | atom ha => rw [← hE] at ha; exact absurd ha srcAtom_mkAppN_const
  | delta =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (as' := []) hE
    simp at hpos
  | constAtom =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (as' := []) hE
    simp at hpos
  | deltaRec _ _ hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    simp [EvalEnv.etaSpine?, hdef, specialArity, hcs, hlen] at he
  | ctor hf =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | casesIota hcs' _ hm hmv hcv halt hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    exact ⟨_, _, _, _, _, hm, hmv, hcv, halt, hv⟩
  | casesLitZero hcs' hn =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'; exact absurd hn hnat
  | casesLitSucc hcs' hn =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'; exact absurd hn hnat
  | casesProof hcs' _ _ _ _ hl hz =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'; rw [hsort _ hl] at hz; cases hz
  | quotMk hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | quotLift hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIota hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaMut hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaNested hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf

theorem constApp_mono {P : Prog} {n m : Nat} {c : Name} {ws : List Val} {w : Val}
    (h : constApp P n c ws = .ok w) (hnm : n ≤ m) : constApp P m c ws = .ok w := by
  revert h; unfold constApp
  split
  · exact id
  · split
    · split
      · split
        · exact Res.bind_mono (fun w hw => evalCode_mono hw hnm) (fun a w hw => applyVal_mono hw hnm)
        · exact fun h => applyVal_mono h hnm
      · exact id
    · exact fun h => applyVal_mono h hnm

theorem constApp_det {P : Prog} {n m : Nat} {c : Name} {ws : List Val} {w w' : Val}
    (h : constApp P n c ws = .ok w) (h' : constApp P m c ws = .ok w') : w = w' := by
  have h1 := constApp_mono h (Nat.le_max_left n m)
  rw [constApp_mono h' (Nat.le_max_right n m)] at h1
  cases h1; rfl

mutual
/-- Denotations of data: numbers, erased arguments whose source values are read as `□`, saturated
constructors (not `Nat`'s, of an inductive not declared in `Prop`), metadata, projections of
structures, and parameterless constants of `P` whose code is data code for their δ-unfolding. -/
inductive DataConv (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : Den → Expr → Prop
  | nat {d : Den} {e : Expr} : NatConv P d e → DataConv σ C P d e
  | erased {e : Expr} : (∀ v, SrcEval σ C e v → srcErase σ v [] = .box) →
      DataConv σ C P .erased e
  | ctor {c : Name} {cv : ConstructorVal} {us : List Level} {ds : List Den} {es : List Expr} :
      findDecl σ.decls c = some (.ctorInfo cv) → c ≠ ``Nat.zero → c ≠ ``Nat.succ →
      σ.propInd cv.induct = false → σ.casesOn? c = none →
      P.ctor? c = some (cv.numParams, cv.numFields) → es.length = cv.numParams + cv.numFields →
      DataConvL σ C P ds es → (∀ d ∈ ds.take cv.numParams, d = .erased) →
      DataConv σ C P (.const c ds) (mkAppN (.const c us) es.toArray)
  | mdata {d : Den} {e : Expr} {m : MData} : DataConv σ C P d e → DataConv σ C P d (.mdata m e)
  | proj {S : Name} {i : Nat} {d : Den} {e : Expr} : DataConv σ C P d e → σ.propInd S = false →
      (∀ c cv, findDecl σ.decls c = some (.ctorInfo cv) → cv.induct = S →
        c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ ∧ P.ctor? c = some (cv.numParams, cv.numFields)) →
      DataConv σ C P (.proj S i d) (.proj S i e)
  | call {g : Name} {us : List Level} {dg : Decl .pure} {body : Code .pure} {ci : ConstantInfo}
      {eg : Expr} : P.ctor? g = none → P.decl? g = some dg → dg.params.isEmpty = true →
      dg.value = .code body → σ.unfold? g = some (ci, eg) → LetFresh [] body →
      DataCodeT σ C P [] (Pure.instLevels ci.levelParams us eg) body →
      DataConv σ C P (.const g []) (.const g us)
/-- Argument by argument. -/
inductive DataConvL (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : List Den → List Expr → Prop
  | nil : DataConvL σ C P [] []
  | cons {d : Den} {e : Expr} {ds : List Den} {es : List Expr} :
      DataConv σ C P d e → DataConvL σ C P ds es → DataConvL σ C P (d :: ds) (e :: es)
/-- Straight-line code (`let`s, `return`) computing data: the returned variable's denotation
matches the kernel term, and every `let` value is a data denotation of a term the kernel evaluates
(the code computes its `let`s even where the kernel term does not use them). -/
inductive DataCodeT (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) :
    DEnv → Expr → Code .pure → Prop
  | ret {δ : DEnv} {e : Expr} {x : FVarId} : DataConv σ C P (look δ x) e →
      DataCodeT σ C P δ e (.return x)
  | let_ {δ : DEnv} {e e' : Expr} {d : LetDecl .pure} {k : Code .pure} :
      (∀ f args, d.value ≠ .fvar f args) → DataConv σ C P (letDen δ d.value) e' →
      (∃ v', SrcEval σ C e' v') →
      DataCodeT σ C P ((d.fvarId, letDen δ d.value) :: δ) e k → DataCodeT σ C P δ e (.let d k)
  /-- `casesOn` as `cases`, for an inductive (not `Nat`, not in `Prop`, sort not evidently zero)
  whose constructors have no fields: the discriminant's denotation matches the major premise, and
  the alternative of each constructor computes its minor premise. -/
  | cases {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
      {as : List Expr} {m : Expr} {cs : Cases .pure} :
      findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name ≠ ``Nat → σ.propInd iv.name = false →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → DataConv σ C P (look δ cs.discr) m →
      (∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
        cv.numFields = 0 ∧ ∃ minor code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
          altFor cs.alts.toList k = some ([], code)) →
      (∀ k cv minor code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some ([], code) →
        DataCodeT σ C P δ minor code) →
      DataCodeT σ C P δ (mkAppN (.const c us) as.toArray) (.cases cs)
end

theorem DenValL.append {P : Prog} {ρ : Env} :
    ∀ {ds ws ds' ws'}, DenValL P ρ ds ws → DenValL P ρ ds' ws' → DenValL P ρ (ds ++ ds') (ws ++ ws')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hd hl, h => .cons hd (DenValL.append hl h)

theorem DenValL.replicate_erased {P : Prog} {ρ : Env} :
    ∀ n, DenValL P ρ (List.replicate n .erased) (List.replicate n .erased)
  | 0 => .nil
  | n + 1 => .cons .erased (DenValL.replicate_erased n)

/-- Erased denotations at the first `k` positions have erased values. -/
theorem DenValL.take_erased {P : Prog} {ρ : Env} :
    ∀ {ds : List Den} {ws : List Val} (k : Nat), DenValL P ρ ds ws →
      (∀ d ∈ ds.take k, d = .erased) → ∀ w ∈ ws.take k, w = .erased
  | _, _, 0, _, _ => by simp
  | _, _, _ + 1, .nil, _ => by simp
  | _, _, k + 1, .cons hd hl, h => by
    intro w hw
    simp only [List.take_succ_cons, List.mem_cons] at hw h
    rcases hw with rfl | hw
    · have := h _ (.inl rfl); subst this; cases hd; rfl
    · exact DenValL.take_erased k hl (fun d hd' => h d (.inr hd')) w hw

theorem DenValL.length_eq {P : Prog} {ρ : Env} :
    ∀ {ds : List Den} {ws : List Val}, DenValL P ρ ds ws → ds.length = ws.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [DenValL.length_eq h]

theorem DataConvL.length_eq {P : Prog} :
    ∀ {ds : List Den} {es : List Expr}, DataConvL σ C P ds es → ds.length = es.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [DataConvL.length_eq h]

mutual
theorem dataConv_det {P : Prog} (hN : NatOK σ P) :
    ∀ {d : Den} {e : Expr}, DataConv σ C P d e → ∀ {ρ ρ' : Env} {w w' : Val},
      DenVal P ρ d w → DenVal P ρ' d w' → w = w'
  | _, _, .nat hd, _, _, _, _, h1, h2 => natConv_det hN hd h1 h2
  | _, _, .erased _, _, _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | _, _, .ctor _ _ _ _ _ _ _ hl _, _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        rw [dataConvL_det hN hl hl1 hl2] at hc1
        exact constApp_det hc1 hc2
  | _, _, .mdata hd, _, _, _, _, h1, h2 => dataConv_det hN hd h1 h2
  | _, _, .proj hd _ _, _, _, _, _, h1, h2 => by
    cases h1 with
    | proj hd1 hc1 ha1 =>
      cases h2 with
      | proj hd2 hc2 ha2 =>
        have := dataConv_det hN hd hd1 hd2
        cases this
        rw [hc1] at hc2; cases hc2
        rw [ha1] at ha2; cases ha2; rfl
  | _, _, .call .., _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        cases hl1; cases hl2
        exact constApp_det hc1 hc2
theorem dataConvL_det {P : Prog} (hN : NatOK σ P) :
    ∀ {ds : List Den} {es : List Expr}, DataConvL σ C P ds es → ∀ {ρ ρ' : Env} {ws ws' : List Val},
      DenValL P ρ ds ws → DenValL P ρ' ds ws' → ws = ws'
  | _, _, .nil, _, _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | _, _, .cons hd hl, _, _, _, _, h1, h2 => by
    cases h1 with
    | cons ha1 hn1 =>
      cases h2 with
      | cons ha2 hn2 => rw [dataConv_det hN hd ha1 ha2, dataConvL_det hN hl hn1 hn2]
end

/-- The shapes of data denotations. -/
inductive DataShape : Den → Prop
  | nat (n : Nat) : DataShape (.lit (.nat n))
  | erased : DataShape .erased
  | const (c : Name) (ds : List Den) : DataShape (.const c ds)
  | proj (S : Name) (i : Nat) (d : Den) : DataShape (.proj S i d)

theorem natConv_shape {P : Prog} : ∀ {d : Den} {e : Expr}, NatConv P d e → DataShape d
  | _, _, .lit n => .nat n
  | _, _, .zero => .const _ _
  | _, _, .succ _ _ => .const _ _
  | _, _, .mdata h => natConv_shape h

theorem dataConv_shape {P : Prog} : ∀ {d : Den} {e : Expr}, DataConv σ C P d e → DataShape d
  | _, _, .nat h => natConv_shape h
  | _, _, .erased _ => .erased
  | _, _, .ctor .. => .const _ _
  | _, _, .mdata h => dataConv_shape h
  | _, _, .proj .. => .proj _ _ _
  | _, _, .call .. => .const _ _

theorem DataShape.ne_var {d : Den} (h : DataShape d) (x : FVarId) : d ≠ .var x := by
  cases h <;> intro h <;> cases h

theorem natConv_ne_proj {P : Prog} :
    ∀ {d : Den} {e : Expr}, NatConv P d e → ∀ {S i d'}, d ≠ .proj S i d'
  | _, _, .lit _, _, _, _ => by intro h; cases h
  | _, _, .zero, _, _, _ => by intro h; cases h
  | _, _, .succ _ _, _, _, _ => by intro h; cases h
  | _, _, .mdata h, _, _, _ => natConv_ne_proj h

/-- Inside a projection denotation. -/
theorem dataConv_proj_inv {P : Prog} : ∀ {S : Name} {i : Nat} {d : Den} {e : Expr},
    DataConv σ C P (.proj S i d) e → ∃ e', DataConv σ C P d e'
  | _, _, _, _, .nat h => absurd rfl (natConv_ne_proj h)
  | _, _, _, _, .mdata h => dataConv_proj_inv h
  | _, _, _, _, .proj h _ _ => ⟨_, h⟩

theorem natConv_const_inv {P : Prog} : ∀ {c : Name} {ds : List Den} {e : Expr},
    NatConv P (.const c ds) e →
      (c = ``Nat.zero ∧ ds = []) ∨ (c = ``Nat.succ ∧ ∃ d a, ds = [d] ∧ NatConv P d a)
  | _, _, _, .zero => .inl ⟨rfl, rfl⟩
  | _, _, _, .succ _ h => .inr ⟨rfl, _, _, rfl, h⟩
  | _, _, _, .mdata h => natConv_const_inv h

/-- Inside a constant denotation: data arguments. -/
theorem dataConv_const_inv {P : Prog} : ∀ {c : Name} {ds : List Den} {e : Expr},
    DataConv σ C P (.const c ds) e → ∃ es, DataConvL σ C P ds es
  | _, _, _, .nat h => by
    rcases natConv_const_inv h with ⟨rfl, rfl⟩ | ⟨rfl, d, a, rfl, hh⟩
    · exact ⟨[], .nil⟩
    · exact ⟨[a], .cons (.nat hh) .nil⟩
  | _, _, _, .ctor _ _ _ _ _ _ _ hl _ => ⟨_, hl⟩
  | _, _, _, .mdata h => dataConv_const_inv h
  | _, _, _, .call .. => ⟨[], .nil⟩

/-- `δ` and `ρ` bind the same variables, in the same order. -/
inductive Lockstep : DEnv → Env → Prop
  | nil : Lockstep [] []
  | cons {δ : DEnv} {ρ : Env} {x : FVarId} {d : Den} {w : Val} :
      Lockstep δ ρ → Lockstep ((x, d) :: δ) ((x, w) :: ρ)

theorem Lockstep.find : ∀ {δ : DEnv} {ρ : Env}, Lockstep δ ρ → ∀ {x : FVarId},
    look δ x ≠ .var x → ∃ w, ρ.find? x = some w
  | _, _, .nil, x, hx => absurd rfl hx
  | _, _, .cons (x := x') (w := w) h, x, hx => by
    by_cases hxx : x = x'
    · subst hxx; exact ⟨w, Env.find?_cons_eq⟩
    · rw [look_cons_ne hxx] at hx
      rw [Env.find?_cons_ne hxx]
      exact h.find hx

/-- A data variable is bound in `ρ` to the value its denotation evaluates to. -/
theorem find_of_data {P : Prog} (hN : NatOK σ P) {δ : DEnv} {ρ : Env} (henv : EnvVal P δ ρ)
    (hls : Lockstep δ ρ) {x : FVarId} {e : Expr} {w : Val} (hd : DataConv σ C P (look δ x) e)
    (hw : DenVal P ρ (look δ x) w) : ρ.find? x = some w := by
  obtain ⟨w0, h0⟩ := hls.find ((dataConv_shape hd).ne_var x)
  rw [h0, dataConv_det hN hd (henv.look h0) hw]

theorem argVals_of_data {P : Prog} (hN : NatOK σ P) {δ : DEnv} {ρ : Env} (henv : EnvVal P δ ρ)
    (hls : Lockstep δ ρ) : ∀ (as : List (Arg .pure)) {es : List Expr} {ws : List Val},
      DataConvL σ C P (as.map (argDen δ)) es → DenValL P ρ (as.map (argDen δ)) ws →
      as.mapM (argVal ρ) = .ok ws
  | [], _, _, _, hw => by cases hw; rfl
  | a :: as, _, _, hd, hw => by
    cases hd with
    | cons hd1 hdl =>
      cases hw with
      | cons hw1 hwl =>
        rw [List.mapM_cons, argVals_of_data hN henv hls as hdl hwl]
        cases a with
        | fvar y =>
          simp only [argDen] at hd1 hw1
          simp only [argVal, find_of_data hN henv hls hd1 hw1]
          rfl
        | erased => cases hw1; rfl
        | type _ _ => cases hw1; rfl

/-- A data `let` value computes the value its denotation evaluates to. -/
theorem evalLet_of_data {P : Prog} (hN : NatOK σ P) {δ : DEnv} {ρ : Env} (henv : EnvVal P δ ρ)
    (hls : Lockstep δ ρ) {v : LetValue .pure} (hnf : ∀ f args, v ≠ .fvar f args) {e : Expr}
    {w : Val} (hd : DataConv σ C P (letDen δ v) e) (hw : DenVal P ρ (letDen δ v) w) :
    ∃ n, evalLet P n ρ v = .ok w := by
  cases v with
  | lit l =>
    simp only [letDen] at hd hw
    cases l with
    | nat m => cases hw; exact ⟨1, rfl⟩
    | _ => cases dataConv_shape hd
  | erased => cases hw; exact ⟨1, rfl⟩
  | proj S i x h =>
    simp only [letDen] at hd hw
    cases hw with
    | proj hdx hc ha =>
      obtain ⟨e', hd'⟩ := dataConv_proj_inv hd
      refine ⟨1, ?_⟩
      simp only [evalLet, find_of_data hN henv hls hd' hdx, hc, ha]
      rfl
  | const c us args h =>
    simp only [letDen] at hd hw
    cases hw with
    | const hl hc =>
      rename_i m
      obtain ⟨es, hdl⟩ := dataConv_const_inv hd
      refine ⟨m + 1, ?_⟩
      rw [evalLet_const, argVals, argVals_of_data hN henv hls _ hdl hl]
      exact hc
  | fvar f args => exact absurd rfl (hnf f args)
  | _ => contradiction

mutual
/-- **Simulation on data.** Every source value of a kernel term that a data denotation matches is
related by `VRel` to a value the denotation evaluates to. -/
theorem dataConv_sim {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) :
    ∀ {d : Den} {e : Expr}, DataConv σ C P d e → ∀ (ρ : Env) {v : Expr}, SrcEval σ C e v →
      ∃ w, DenVal P ρ d w ∧ VRel σ v w
  | _, _, .nat hd, ρ, v, h => by
    obtain ⟨n, h1, h2⟩ := natConv_sim hN ρ hd h
    exact ⟨_, h1, h2⟩
  | _, _, .erased hb, ρ, v, h => ⟨_, .erased, .erased (hb v h)⟩
  | _, _, .ctor (c := c) (cv := cv) (us := us) hc h0 h1 hp hcs hpc hlen hl hpe, ρ, v, h => by
    obtain ⟨vs, hvl, hargs, rfl⟩ := srcEval_ctor_inv hc hcs hlen h
    obtain ⟨ws, hdw, hvw⟩ := dataConvL_sim hwf hN hl ρ vs hvl hargs
    refine ⟨.ctor c ws, .const (n := 0) hdw ?_, ?_⟩
    · have hwl : ws.length = cv.numParams + cv.numFields := by
        rw [← DenValL.length_eq hdw, DataConvL.length_eq hl, hlen]
      simp [constApp, hpc, hwl, mkCtor, h0, h1]
    · rw [mkAppN_eq_foldl]
      exact .ctor hc h0 h1 hp hvw (.inr (DenValL.take_erased _ hdw hpe))
  | _, _, .mdata hd, ρ, v, h => dataConv_sim hwf hN hd ρ (srcEval_mdata_inv h)
  | _, _, .proj (i := i) hd hS hctors, ρ, v, h => by
    obtain ⟨m, fs, hm, ⟨c, us, cv, ps, hc, hind, -, hpl, hfl, rfl⟩, hfi⟩ := srcEval_proj_inv hS h
    obtain ⟨w, hdw, hvw⟩ := dataConv_sim hwf hN hd ρ hm
    obtain ⟨h0, h1, hpc⟩ := hctors c cv hc hind
    obtain ⟨ws, rfl, hl⟩ := vrel_ctor_inv hwf hc h0 h1 (hind ▸ hS) hvw
    obtain ⟨wi, hwi, hvi⟩ := VRelL.getElem? hl (k := ps.length + i)
      (by rw [List.getElem?_append_right (by omega)]; simpa using hfi)
    exact ⟨wi, .proj hdw hpc (by rw [← hpl]; exact hwi), hvi⟩
  | _, _, .call hpc hd hp hb hu hfr hc, ρ, v, h => by
    have henv : EnvVal P [] [] := .mk fun x w h => by simp [Env.find?] at h
    obtain ⟨n, w, hrun, hv⟩ := dataCodeT_sim hwf hN hc henv .nil hfr (srcEval_delta_inv hu h)
    refine ⟨w, .const (n := n + 1) .nil ?_, hv⟩
    have hrun' := evalCode_mono hrun (Nat.le_succ n)
    simp only [constApp, hpc, hd, hb, hp, ite_true, hrun']
    rfl
theorem dataConvL_sim {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) :
    ∀ {ds : List Den} {es : List Expr}, DataConvL σ C P ds es → ∀ (ρ : Env) (vs : List Expr),
      es.length = vs.length →
      (∀ (i : Nat) a v, es[i]? = some a → vs[i]? = some v → SrcEval σ C a v) →
      ∃ ws, DenValL P ρ ds ws ∧ VRelL σ vs ws
  | _, _, .nil, _, [], _, _ => ⟨[], .nil, .nil⟩
  | _, _, .nil, _, _ :: _, hl, _ => by cases hl
  | _, _, .cons _ _, _, [], hl, _ => by cases hl
  | _, _, .cons (e := e) hd hl, ρ, v :: vs, hlen, hargs => by
    obtain ⟨w, h1, h2⟩ := dataConv_sim hwf hN hd ρ (hargs 0 e v rfl rfl)
    obtain ⟨ws, h3, h4⟩ := dataConvL_sim hwf hN hl ρ vs (by simpa using hlen)
      (fun i a v ha hv => hargs (i + 1) a v ha hv)
    exact ⟨w :: ws, .cons h1 h3, .cons h2 h4⟩
/-- **Simulation of data code**: if the kernel evaluates the term to `v`, the code runs to a value
related to `v`. -/
theorem dataCodeT_sim {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) :
    ∀ {δ : DEnv} {e : Expr} {c : Code .pure}, DataCodeT σ C P δ e c →
      ∀ {ρ : Env} {v : Expr}, EnvVal P δ ρ → Lockstep δ ρ → LetFresh ρ c → SrcEval σ C e v →
        ∃ n w, evalCode P n ρ c = .ok w ∧ VRel σ v w
  | _, _, _, .ret hd, ρ, v, henv, hls, _, hev => by
    obtain ⟨w, hw, hv⟩ := dataConv_sim hwf hN hd ρ hev
    refine ⟨1, w, ?_, hv⟩
    simp only [evalCode, find_of_data hN henv hls hd hw]
    rfl
  | _, _, _, .let_ (d := d) hnf hd' ⟨v', hev'⟩ hk, ρ, v, henv, hls, hfr, hev => by
    obtain ⟨w1, hw1, -⟩ := dataConv_sim hwf hN hd' ρ hev'
    cases hfr with
    | let_ hx hfr' =>
      obtain ⟨n, w, hrun, hv⟩ :=
        dataCodeT_sim hwf hN hk (henv.cons hx hw1) (hls.cons) (hfr' w1) hev
      obtain ⟨m, hlet⟩ := evalLet_of_data hN henv hls hnf hd' hw1
      refine ⟨max n m + 1, w, ?_, hv⟩
      simp only [evalCode]
      rw [evalLet_mono hlet (Nat.le_max_right n m)]
      exact evalCode_mono hrun (Nat.le_max_left n m)
  | _, _, _, .cases hdef hcs hlen hnat hprop hsort hm hd halts hcode, ρ, v, henv, hls, hfr, hev => by
    obtain ⟨m', mv, i, fs, alt, hm', hmv, ⟨k, us', cv, ps, hk, hind, hidx, hpl, hfl, hmvE⟩, halt, hv⟩ :=
      srcEval_cases_inv hdef hcs hlen hnat hsort hev
    rw [hm] at hm'; cases hm'
    obtain ⟨w, hw, hvw⟩ := dataConv_sim hwf hN hd ρ hmv
    obtain ⟨h0, h1, hpc, hnf0, minor, code, hminor, haltf⟩ := halts k cv hk hind
    have hfs : fs = [] := List.eq_nil_of_length_eq_zero (by rw [hfl, hnf0])
    subst hfs hidx hmvE
    rw [hminor] at halt; cases halt
    rw [List.append_nil] at hvw
    obtain ⟨ws, rfl, -⟩ := vrel_ctor_inv hwf hk h0 h1 (hind ▸ hprop) hvw
    have hfind := find_of_data hN henv hls hd hw
    cases hfr with
    | cases _ hfa =>
      obtain ⟨n, w', hrun, hv'⟩ := dataCodeT_sim hwf hN (hcode k cv _ code hk hind hminor haltf)
        henv hls (by simpa [bindParams] using hfa k [] code haltf []) hv
      refine ⟨n + 1, w', ?_, hv'⟩
      simp only [evalCode, hfind, haltf, hpc, List.isEmpty_nil, ite_true]
      exact hrun
end

/-- **The declaration level on data, in the shape of `Simulation`.** A parameterless declaration
of `P` whose code is data code for the δ-unfolding of the constant: if the kernel evaluates the
constant to `v`, the LCNF semantics runs the declaration to a value `w` with `VRel σ v w`. -/
theorem dataDecl_simT {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {f : Name} {d : Decl .pure}
    {body : Code .pure} {ci : ConstantInfo} {e : Expr} (hd : P.decl? f = some d)
    (hp : d.params.isEmpty = true) (hb : d.value = .code body) (hu : σ.unfold? f = some (ci, e))
    (hc : DataCodeT σ C P [] (Pure.instLevels ci.levelParams [] e) body) (hfr : LetFresh [] body)
    {v : Expr} (hev : SrcEval σ C (.const f []) v) :
    ∃ fuel w, evalDecl P fuel f = .ok w ∧ VRel σ v w := by
  have henv : EnvVal P [] [] := .mk fun x w h => by simp [Env.find?] at h
  obtain ⟨n, w, hrun, hv⟩ := dataCodeT_sim hwf hN hc henv .nil hfr (srcEval_delta_inv hu hev)
  refine ⟨n, w, ?_, hv⟩
  simp only [evalDecl, hd, hb, hp, ite_true]; exact hrun

end LcnfProof.Keq
