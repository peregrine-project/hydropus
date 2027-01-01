import LcnfProof.PassB5.ModelDouble

/-!
# A Metalean model of `add` and the source evaluation of `add 2 1`

`add (m n : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun n => n)
(fun _ ih n => Nat.succ (ih n)) m n` (`PassB5/InstanceSrc.lean`), on NV-L's model as `double`
(`PassB5/ModelDouble.lean`): the program `PAN := .defnInfo add_def :: NVL.P`, the model
`EA := EN.snoc (.def aTyM aValM)`, the term `add 2 1` with the numerals as constructor terms.

The source evaluation (`hevA`): δ on `add`, two β-steps, then the recursor ι on `2` and `1`
(`SrcEval.recIota`), whose values are the closures `V k` (`V 0 = fun n => n`,
`V (k + 1) = fun n => Nat.succ (V k n)`), and the application of `V 2` to `1`.
-/

open Lean Erasure Metalean EraseProof

namespace LcnfProof.PassB5.ModelAdd

open EraseProof.Test.NV1 (typed_of_eq var_of_get app_typed notSpecial_bvar notSpecial_const
  trLevels_nil const_typed)
open EraseProof.Test.NVL (mN mZ mS ζN ηNN EN BN hnN wfN henvN BN_N BN_z BN_s BN_rec tr_N
  ordersN recAllowedN largeElimN motN Nat_rec Zero_ctor Succ_ctor Nat_ind recShape_N
  minors_shape nBlock)
open LcnfProof.PassB5.InstanceSrc (add_def natE)
open LcnfProof.PassB5.ModelDouble (tNat cSucc ev_ctor0 ev_succ ev_lit)

/-! ## The Lean value of `add` -/

def xA : Name := match add_def.value with
  | .lam _ _ (.lam _ _ (.app (.app (.app (.app (.app _ (.lam x _ _ _)) _) _) _) _) _) _ => x
  | _ => .anonymous
def aA : Name := match add_def.value with
  | .lam _ _ (.lam _ _ (.app (.app (.app (.app (.app _ (.lam _ _ (.forallE a _ _ _) _)) _) _) _) _) _) _ => a
  | _ => .anonymous
def yA : Name := match add_def.value with
  | .lam _ _ (.lam _ _ (.app (.app (.app (.app (.app _ _) _) (.lam y _ _ _)) _) _) _) _ => y
  | _ => .anonymous

def tNN : Lean.Expr := .forallE aA tNat tNat .default

/-- `fun _ => Nat → Nat`, `fun n => n`, `fun _ ih n => Nat.succ (ih n)`. -/
def motL : Lean.Expr := .lam xA tNat tNN .default
def zL : Lean.Expr := .lam `n tNat (.bvar 0) .default
def sL : Lean.Expr :=
  .lam yA tNat (.lam `ih tNN (.lam `n tNat (.app cSucc (.app (.bvar 1) (.bvar 0))) .default)
    .default) .default

theorem aval_eq : add_def.value =
    .lam `m tNat (.lam `n tNat (mkAppN (.const `Nat.rec (List.cons (.succ .zero) List.nil))
      (List.toArray (List.cons motL (List.cons zL (List.cons sL (List.cons (.bvar 1)
        (List.cons (.bvar 0) List.nil))))))) .default) .default :=
  rfl

theorem aty_eq : add_def.type = .forallE `m tNat (.forallE `n tNat tNat .default) .default := rfl

/-! ## The source evaluation of `add 2 1` -/

def PAN : List ConstantInfo := List.cons (.defnInfo add_def) EraseProof.Test.NVL.P

abbrev σA : EvalEnv := evalEnvOf (InstanceSrc.viewOf PAN) InstanceSrc.cfg PAN

/-- `add 2 1`, the numerals as constructor terms (`InstanceSrc.eA`). -/
abbrev eAN : Lean.Expr := InstanceSrc.eA

section Eval
variable {C : Lean.Expr → Lean.Expr → Prop}

theorem natE_lift : ∀ (m s d : Nat), (natE m).liftLooseBVars' s d = natE m
  | 0, _, _ => rfl
  | m + 1, s, d => by
    show Lean.Expr.app (cSucc.liftLooseBVars' s d) ((natE m).liftLooseBVars' s d) = _
    rw [natE_lift m]; rfl

theorem natE_inst : ∀ (m : Nat) (a : Lean.Expr) (d : Nat), (natE m).instantiate1' a d = natE m
  | 0, _, _ => rfl
  | m + 1, a, d => by
    show Lean.Expr.app (cSucc.instantiate1' a d) ((natE m).instantiate1' a d) = _
    rw [natE_inst m]; rfl

/-- The values of the recursor: `V 0 = fun n => n`, `V (k + 1) = fun n => Nat.succ (V k n)`. -/
def V : Nat → Lean.Expr
  | 0 => zL
  | k + 1 => .lam `n tNat (.app cSucc (.app (V k) (.bvar 0))) .default

theorem V_lift : ∀ (k s d : Nat), (V k).liftLooseBVars' s d = V k
  | 0, s, d => by
    show Lean.Expr.lam `n (tNat.liftLooseBVars' s d) ((Lean.Expr.bvar 0).liftLooseBVars' (s + 1) d)
      .default = _
    simp [Lean.Expr.liftLooseBVars', tNat]; rfl
  | k + 1, s, d => by
    show Lean.Expr.lam `n (tNat.liftLooseBVars' s d)
      (Lean.Expr.app (cSucc.liftLooseBVars' (s + 1) d)
        (Lean.Expr.app ((V k).liftLooseBVars' (s + 1) d) ((Lean.Expr.bvar 0).liftLooseBVars' (s + 1) d)))
      .default = _
    rw [V_lift k]
    simp [Lean.Expr.liftLooseBVars', tNat, cSucc, V]

theorem V_inst : ∀ (k : Nat) (a : Lean.Expr) (d : Nat), (V k).instantiate1' a d = V k
  | 0, a, d => by
    show Lean.Expr.lam `n (tNat.instantiate1' a d) ((Lean.Expr.bvar 0).instantiate1' a (d + 1))
      .default = _
    simp [Lean.Expr.instantiate1', tNat]; rfl
  | k + 1, a, d => by
    show Lean.Expr.lam `n (tNat.instantiate1' a d)
      (Lean.Expr.app (cSucc.instantiate1' a (d + 1))
        (Lean.Expr.app ((V k).instantiate1' a (d + 1)) ((Lean.Expr.bvar 0).instantiate1' a (d + 1))))
      .default = _
    rw [V_inst k]
    simp [Lean.Expr.instantiate1', tNat, cSucc, V]

theorem V_atom : ∀ k, SrcAtom (V k)
  | 0 => trivial
  | _ + 1 => trivial

theorem ev_natE : ∀ k, SrcEval σA C (natE k) (natE k)
  | 0 => SrcEval.ctor (as := List.nil) (vs := List.nil) rfl rfl rfl (fun _ _ _ h => nomatch h)
  | k + 1 => SrcEval.ctor (c := `Nat.succ) (us := List.nil) (cv := Succ_ctor)
      (as := List.cons (natE k) List.nil) (vs := List.cons (natE k) List.nil) rfl rfl rfl
      (fun i a' v' h1 h2 => by
        rcases i with _ | i <;> simp at h1 h2
        subst h1 h2
        exact ev_natE k)

theorem ev_succA {a v : Lean.Expr} (h : SrcEval σA C a v) :
    SrcEval σA C (.app cSucc a) (.app cSucc v) :=
  SrcEval.ctor (c := `Nat.succ) (us := List.nil) (cv := Succ_ctor) (as := List.cons a List.nil)
    (vs := List.cons v List.nil) rfl rfl rfl (fun i a' v' h1 h2 => by
      rcases i with _ | i <;> simp at h1 h2
      subst h1 h2
      exact h)

/-- `V k` applied to `j`. -/
theorem ev_V : ∀ (k j : Nat), SrcEval σA C (.app (V k) (natE j)) (natE (j + k))
  | 0, j => SrcEval.beta (by rintro ⟨c, us, ar, h, -⟩; cases h) (SrcEval.atom trivial)
      (ev_natE j) (by
        show SrcEval σA C ((natE j).liftLooseBVars' 0 0) _
        rw [natE_lift]; exact ev_natE j)
  | k + 1, j => SrcEval.beta (by rintro ⟨c, us, ar, h, -⟩; cases h) (SrcEval.atom trivial)
      (ev_natE j) (by
        show SrcEval σA C (.app (cSucc.instantiate1' (natE j) 0)
          (.app ((V k).instantiate1' (natE j) 0) ((natE j).liftLooseBVars' 0 0))) _
        rw [V_inst, natE_lift]
        exact ev_succA (ev_V k j))

theorem ev_minsA : ∀ (i : Nat) m mv, (List.cons zL (List.cons sL List.nil))[i]? = some m →
    (List.cons zL (List.cons sL List.nil))[i]? = some mv → SrcEval σA C m mv := by
  intro i m mv h1 h2
  rcases i with _ | _ | i <;> simp at h1 h2 <;> subst h1 h2
  · exact SrcEval.atom trivial
  · exact SrcEval.atom trivial

/-- The recursor of `add`'s value on `k`. -/
def recA (k : Nat) : Lean.Expr :=
  mkAppN (.const `Nat.rec (List.cons (.succ .zero) List.nil))
    (List.nil ++ List.cons motL List.nil ++ List.cons zL (List.cons sL List.nil) ++
      List.cons (natE k) List.nil).toArray

theorem ev_recA : ∀ k, SrcEval σA C (recA k) (V k)
  | 0 => SrcEval.recIota (ps := List.nil) (ms := List.cons motL List.nil)
      (mins := List.cons zL (List.cons sL List.nil)) (mvs := List.cons zL (List.cons sL List.nil))
      (fs := List.nil) (rfs := List.nil) (ihvs := List.nil) (T := `Nat) (iv := Nat_ind)
      (cvs := List.cons Zero_ctor (List.cons Succ_ctor List.nil)) rfl rfl rfl
      rfl rfl recShape_N (SrcEval.binders_of_trailing minors_shape) rfl rfl rfl rfl ev_minsA
      (SrcEval.atom_of_trailing minors_shape) (ev_natE 0)
      ⟨`Nat.zero, List.nil, Zero_ctor, List.nil, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
      (fun _ _ _ h => nomatch h) (SrcEval.atom trivial)
  | k + 1 => SrcEval.recIota (ps := List.nil) (ms := List.cons motL List.nil)
      (mins := List.cons zL (List.cons sL List.nil)) (mvs := List.cons zL (List.cons sL List.nil))
      (fs := List.cons (natE k) List.nil) (rfs := List.cons (natE k) List.nil)
      (ihvs := List.cons (V k) List.nil) (T := `Nat) (iv := Nat_ind)
      (cvs := List.cons Zero_ctor (List.cons Succ_ctor List.nil)) rfl rfl rfl rfl rfl recShape_N
        (SrcEval.binders_of_trailing minors_shape) rfl rfl rfl rfl ev_minsA
      (SrcEval.atom_of_trailing minors_shape) (ev_natE (k + 1))
      ⟨`Nat.succ, List.nil, Succ_ctor, List.nil, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
      (fun i f w h1 h2 => by
        rcases i with _ | i <;> simp at h1 h2
        subst h1 h2
        exact ev_recA k)
      (by
        have h1 : SrcEval σA C (.app sL (natE k))
            (.lam `ih tNN (.lam `n tNat (.app cSucc (.app (.bvar 1) (.bvar 0))) .default) .default) :=
          SrcEval.beta (by rintro ⟨c, us, ar, h, -⟩; cases h) (SrcEval.atom trivial) (ev_natE k)
            (SrcEval.atom trivial)
        show SrcEval σA C (.app (.app sL (natE k)) (V k)) (V (k + 1))
        refine SrcEval.beta (by rintro ⟨c, us, ar, h, -⟩; cases h) h1 (SrcEval.atom (V_atom k)) ?_
        show SrcEval σA C (.lam `n (tNat.instantiate1' (V k) 0)
          (.app (cSucc.instantiate1' (V k) 1) (.app ((V k).liftLooseBVars' 0 1)
            ((Lean.Expr.bvar 0).instantiate1' (V k) 1))) .default) _
        rw [V_lift]
        exact SrcEval.atom trivial)

theorem specialArity_rec : specialArity σA `Nat.rec = some 4 := by krfl
theorem specialArity_add : specialArity σA ``InstanceSrc.add = none := by krfl

/-- **`add 2 1` evaluates to `succ^3 zero`.** -/
theorem hevA : SrcEval σA C eAN (natE 3) := by
  have hf : SrcEval σA C (.app (.const ``InstanceSrc.add List.nil) (natE 2))
      (.lam `n tNat (mkAppN (.const `Nat.rec (List.cons (.succ .zero) List.nil))
        (List.toArray (List.cons motL (List.cons zL (List.cons sL (List.cons (natE 2)
          (List.cons (.bvar 0) List.nil))))))) .default) := by
    refine SrcEval.beta ?_ (SrcEval.delta rfl (SrcEval.atom trivial)) (ev_natE 2) ?_
    · rintro ⟨c, us, ar, h, h', -⟩
      cases h
      rw [specialArity_add] at h'
      cases h'
    · show SrcEval σA C (.lam `n (tNat.instantiate1' (natE 2) 0)
        ((mkAppN (.const `Nat.rec (List.cons (.succ .zero) List.nil))
          (List.toArray (List.cons motL (List.cons zL (List.cons sL (List.cons (.bvar 1)
            (List.cons (.bvar 0) List.nil))))))).instantiate1' (natE 2) 1) .default) _
      have : (mkAppN (.const `Nat.rec (List.cons (.succ .zero) List.nil))
          (List.toArray (List.cons motL (List.cons zL (List.cons sL (List.cons (.bvar 1)
            (List.cons (.bvar 0) List.nil))))))).instantiate1' (natE 2) 1 =
          mkAppN (.const `Nat.rec (List.cons (.succ .zero) List.nil))
            (List.toArray (List.cons motL (List.cons zL (List.cons sL (List.cons (natE 2)
              (List.cons (.bvar 0) List.nil)))))) := by
        show Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app (Lean.Expr.app
          (Lean.Expr.const `Nat.rec (List.cons (.succ .zero) List.nil))
          (motL.instantiate1' (natE 2) 1)) (zL.instantiate1' (natE 2) 1))
          (sL.instantiate1' (natE 2) 1)) ((natE 2).liftLooseBVars' 0 1)) (.bvar 0) = _
        rw [natE_lift]; rfl
      rw [this]
      exact SrcEval.atom trivial
  refine SrcEval.beta ?_ hf (ev_natE 1) ?_
  · rintro ⟨c, us, ar, h, h', -⟩
    cases h
    rw [specialArity_add] at h'
    cases h'
  · show SrcEval σA C (mkAppN (.const `Nat.rec (List.cons (.succ .zero) List.nil))
        (List.toArray (List.cons (motL.instantiate1' (natE 1) 0) (List.cons
          (zL.instantiate1' (natE 1) 0) (List.cons (sL.instantiate1' (natE 1) 0)
            (List.cons ((natE 2).instantiate1' (natE 1) 0)
              (List.cons ((natE 1).liftLooseBVars' 0 0) List.nil))))))) _
    rw [natE_inst, natE_lift]
    refine SrcEval.beta ?_ (ev_recA 2) (ev_natE 1) ?_
    · rintro ⟨c, us, ar, h, h', hle⟩
      cases h
      rw [specialArity_rec] at h'
      cases h'
      exact absurd hle (by decide)
    · show SrcEval σA C (.app (cSucc.instantiate1' (natE 1) 0)
        (.app ((V 1).instantiate1' (natE 1) 0) ((natE 1).liftLooseBVars' 0 0))) _
      rw [V_inst, natE_lift]
      exact ev_succA (ev_V 1 1)

end Eval

/-! ## The Metalean model -/

open EraseProof.Test.NVL (mN_typed mZ_typed mS_typed)

/-- `Nat → Nat`, the motive, the minors (under the binders `m n` of `add`'s value: levels `#0`,
`#1`). -/
def nnM {n : Nat} : Metalean.Expr ζN 0 n := .forallE (mN ηNN) (mN ηNN)
def motA {n : Nat} : Metalean.Expr ζN 0 n := .lam (mN ηNN) nnM
def zA : Metalean.Expr ζN 0 2 := .lam (mN ηNN) #2
def sA : Metalean.Expr ζN 0 2 := .lam (mN ηNN) (.lam nnM (.lam (mN ηNN) (mS ηNN (.app #3 #4))))
def minsA : (t : Fin 1) → Fin (EraseProof.Test.NVL.nSig.nctors t) → Metalean.Expr ζN 0 2 :=
  fun _ c => if c.val = 0 then zA else sA

def aTyM : Metalean.Expr ζN 0 0 := .forallE (mN ηNN) (.forallE (mN ηNN) (mN ηNN))
def recAM : Metalean.Expr ζN 0 2 :=
  .recr ηNN 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => motA) minsA Fin.elim0 #0
def aValM : Metalean.Expr ζN 0 0 := .lam (mN ηNN) (.lam (mN ηNN) (.app recAM #1))

theorem tr_aTy : TrM EN BN List.nil .nil List.nil add_def.type aTyM := by
  rw [aty_eq]; exact TrM.forallE (tr_N BN_N) (TrM.forallE (tr_N BN_N) (tr_N BN_N))

theorem tr_aVal : TrM EN BN List.nil .nil List.nil add_def.value aValM := by
  rw [aval_eq]
  refine TrM.lam (tr_N BN_N) (TrM.lam (tr_N BN_N) ?_)
  have h := TrM.special (E := EN) (B := BN) (lps := List.nil) (c := `Nat.rec)
      (Γ := Metalean.Ctx.snoc (Metalean.Ctx.snoc .nil (mN ηNN)) (mN ηNN))
      (Δ := MLCtx.pushLam (MLCtx.pushLam (List.nil : MLCtx ζN 0 0) none) none)
      (us := List.cons (.succ .zero) List.nil)
      (as := List.cons motL (List.cons zL (List.cons sL (List.cons (.bvar 1)
        (List.cons (.bvar 0) List.nil)))))
      (as' := (List.cons motA (List.cons zA (List.cons sA (List.cons #0 (List.cons #1 List.nil))))
        : List (Metalean.Expr ζN 0 2))) BN_rec rfl rfl
      (by
        intro i a a' h1 h2
        rcases i with _ | _ | _ | _ | _ | i <;> simp at h1 h2 <;> subst h1 h2
        · exact TrM.lam (tr_N BN_N) (TrM.forallE (tr_N BN_N) (tr_N BN_N))
        · exact TrM.lam (tr_N BN_N) (TrM.bvar rfl)
        · exact TrM.lam (tr_N BN_N) (TrM.lam (TrM.forallE (tr_N BN_N) (tr_N BN_N))
            (TrM.lam (tr_N BN_N) (EraseProof.Test.NVL.tr_S BN_s
              (TrM.app notSpecial_bvar (TrM.bvar rfl) (TrM.bvar rfl)))))
        · exact TrM.bvar rfl
        · exact TrM.bvar rfl)
      (SatTr.recrSat (E := EN) (lps := List.nil) (η := ηNN) (s := 0)
        (orders := List.cons List.nil (List.cons (List.cons 0 List.nil) List.nil) :: List.nil)
        (us := List.cons (.succ .zero) List.nil) (us' := List.nil) (ls := Fin.elim0)
        (l := .succ .zero) ordersN ![motA, zA, sA, #0] (List.cons #1 List.nil) minsA
        (Or.inl ⟨by rw [hnN]; exact largeElimN, _, rfl, rfl⟩) trLevels_nil
        (by intro t c; fin_cases t; fin_cases c <;> rfl)
        (by intro t c; fin_cases t; fin_cases c <;> rfl))
  convert h using 1
  simp only [recAM]
  exprEq

/-! ### Typing of `add`'s value -/

theorem imax11 {ℓ : Nat} : (Level.imax (.succ .zero) (.succ .zero) : Level ℓ) = .succ .zero :=
  Level.ext fun ν => by simp [Nat.imax]

section Beta
variable {n : Nat} {Γ : Metalean.Ctx ζN 0 0 n}

theorem mN_inst (a : Metalean.Expr ζN 0 n) :
    Metalean.Expr.inst (mN ηNN : Metalean.Expr ζN 0 (n + 1)) a = mN ηNN := by
  rsimp [Metalean.Expr.inst]

theorem nnM_inst (a : Metalean.Expr ζN 0 n) :
    Metalean.Expr.inst (nnM : Metalean.Expr ζN 0 (n + 1)) a = nnM := by
  rsimp [Metalean.Expr.inst, nnM]

theorem nnM_typed : EN[Γ] ⊢ nnM : .sort (.succ .zero) := by
  have h := Defeq.forallEDF (Γ := Γ) (mN_typed hnN) (mN_typed hnN) (mN_typed hnN)
  rwa [imax11] at h

theorem motA_typed : EN[Γ] ⊢ motA : motN ηNN (.succ .zero) :=
  .lamDF (mN_typed hnN) .sortDF .sortDF nnM_typed nnM_typed

theorem motA_beta {a : Metalean.Expr ζN 0 n} (ha : EN[Γ] ⊢ a : mN ηNN) :
    EN[Γ] ⊢ .app motA a ≡ nnM : .sort (.succ .zero) := by
  have h := Defeq.beta (t := mN ηNN) (e' := nnM) (t' := .sort (.succ .zero)) (mN_typed hnN)
    .sortDF nnM_typed ha .sortDF (by rw [nnM_inst]; exact nnM_typed)
  convert h using 1 <;> first | rfl | rw [nnM_inst]

end Beta

abbrev Γ2 : Metalean.Ctx ζN 0 0 2 := #t[mN ηNN, mN ηNN]

theorem h2ok : EN[Γ2] ⊢ ok := .snoc (.snoc .nil ⟨_, mN_typed hnN⟩) ⟨_, mN_typed hnN⟩

theorem zA_typed : EN[Γ2] ⊢ zA : nnM := by
  have h3 : EN[(#t[mN ηNN, mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 3)] ⊢ ok :=
    .snoc h2ok ⟨_, mN_typed hnN⟩
  have hv : EN[(#t[mN ηNN, mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 3)] ⊢ #2 : mN ηNN :=
    var_of_get h3 ⟨2, by decide⟩ (by rsimp)
  exact .lamDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN) hv hv

theorem minTyA_defeq :
    EN[Γ2] ⊢ .forallE (mN ηNN) (.forallE (.app motA #2) (.app motA (mS ηNN #2))) ≡
      .forallE (mN ηNN) (.forallE nnM nnM) :
      .sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))) := by
  have h3 : EN[(#t[mN ηNN, mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 3)] ⊢ ok :=
    .snoc h2ok ⟨_, mN_typed hnN⟩
  have hv : EN[(#t[mN ηNN, mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 3)] ⊢ #2 : mN ηNN :=
    var_of_get h3 ⟨2, by decide⟩ (by rsimp)
  have hβ0 := motA_beta hv
  have h4 : EN[(#t[mN ηNN, mN ηNN, mN ηNN, .app motA #2] : Metalean.Ctx ζN 0 0 4)] ⊢ ok :=
    .snoc h3 ⟨_, hβ0.left⟩
  have h4' : EN[(#t[mN ηNN, mN ηNN, mN ηNN, nnM] : Metalean.Ctx ζN 0 0 4)] ⊢ ok :=
    .snoc h3 ⟨_, nnM_typed⟩
  have hβ1 : EN[(#t[mN ηNN, mN ηNN, mN ηNN, .app motA #2] : Metalean.Ctx ζN 0 0 4)] ⊢
      .app motA (mS ηNN #2) ≡ nnM : .sort (.succ .zero) :=
    motA_beta (mS_typed hnN (var_of_get h4 ⟨2, by decide⟩ (by rsimp)))
  have hβ2 : EN[(#t[mN ηNN, mN ηNN, mN ηNN, nnM] : Metalean.Ctx ζN 0 0 4)] ⊢
      .app motA (mS ηNN #2) ≡ nnM : .sort (.succ .zero) :=
    motA_beta (mS_typed hnN (var_of_get h4' ⟨2, by decide⟩ (by rsimp)))
  have hin : EN[(#t[mN ηNN, mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 3)] ⊢
      .forallE (.app motA #2) (.app motA (mS ηNN #2)) ≡ .forallE nnM nnM :
      .sort (.imax (.succ .zero) (.succ .zero)) :=
    .forallEDF hβ0 hβ1 hβ2
  exact .forallEDF (mN_typed hnN) hin hin

theorem sA_typed : EN[Γ2] ⊢ sA : .forallE (mN ηNN) (.forallE nnM nnM) := by
  have h3 : EN[(#t[mN ηNN, mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 3)] ⊢ ok :=
    .snoc h2ok ⟨_, mN_typed hnN⟩
  have h4 : EN[(#t[mN ηNN, mN ηNN, mN ηNN, nnM] : Metalean.Ctx ζN 0 0 4)] ⊢ ok :=
    .snoc h3 ⟨_, nnM_typed⟩
  have h5 : EN[(#t[mN ηNN, mN ηNN, mN ηNN, nnM, mN ηNN] : Metalean.Ctx ζN 0 0 5)] ⊢ ok :=
    .snoc h4 ⟨_, mN_typed hnN⟩
  have hf : EN[(#t[mN ηNN, mN ηNN, mN ηNN, nnM, mN ηNN] : Metalean.Ctx ζN 0 0 5)] ⊢ #3 :
      .forallE (mN ηNN) (mN ηNN) :=
    var_of_get h5 ⟨3, by decide⟩ (by rsimp [nnM])
  have ha : EN[(#t[mN ηNN, mN ηNN, mN ηNN, nnM, mN ηNN] : Metalean.Ctx ζN 0 0 5)] ⊢ #4 :
      mN ηNN :=
    var_of_get h5 ⟨4, by decide⟩ (by rsimp)
  have happ := typed_of_eq (app_typed hf ha) (mN_inst _)
  have hb := mS_typed hnN happ
  have hl3 : EN[(#t[mN ηNN, mN ηNN, mN ηNN, nnM] : Metalean.Ctx ζN 0 0 4)] ⊢
      .lam (mN ηNN) (mS ηNN (.app #3 #4)) : nnM :=
    .lamDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN) hb hb
  have hl2 : EN[(#t[mN ηNN, mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 3)] ⊢
      .lam nnM (.lam (mN ηNN) (mS ηNN (.app #3 #4))) : .forallE nnM nnM :=
    .lamDF nnM_typed nnM_typed nnM_typed hl3 hl3
  exact .lamDF (mN_typed hnN) (.forallEDF nnM_typed nnM_typed nnM_typed)
    (.forallEDF nnM_typed nnM_typed nnM_typed) hl2 hl2

theorem hmajA : EN[Γ2] ⊢ #0 : mN ηNN := var_of_get h2ok ⟨0, by decide⟩ (by rsimp)
theorem hnA2 : EN[Γ2] ⊢ #1 : mN ηNN := var_of_get h2ok ⟨1, by decide⟩ (by rsimp)

theorem recAM_typed : EN[Γ2] ⊢ recAM : .app motA #0 := by
  have h := Defeq.recrDF (E := EN) (Γ := Γ2) (η := ηNN) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms₁ := fun _ => motA)
    (ms₂ := fun _ => motA) (mins₁ := minsA) (mins₂ := minsA) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (maj₁ := #0) (maj₂ := #0) (recAllowedN hnN) (fun p => Fin.elim0 p) ?_ ?_
    (fun i => Fin.elim0 i) hmajA ?_
  · exact h
  · intro s; fin_cases s; rw [hnN]; exact typed_of_eq motA_typed (by rsimp [motN])
  · intro s c; fin_cases s; fin_cases c <;> rw [hnN]
    · exact typed_of_eq (.defeqDF (motA_beta (mZ_typed hnN)).symm zA_typed) (by rsimp [motA, nnM])
    · exact typed_of_eq (.defeqDF minTyA_defeq.symm sA_typed) (by rsimp [motA, nnM])
  · exact .appDF (mN_typed hnN) .sortDF motA_typed hmajA .sortDF

theorem aValM_typed : EN[.nil] ⊢ aValM : aTyM := by
  have h := Defeq.defeqDF (motA_beta hmajA) recAM_typed
  have happ := typed_of_eq (app_typed (typed_of_eq h rfl) hnA2) (mN_inst _)
  have hin : EN[(#t[mN ηNN] : Metalean.Ctx ζN 0 0 1)] ⊢ .lam (mN ηNN) (.app recAM #1) :
      .forallE (mN ηNN) (mN ηNN) :=
    .lamDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN) happ happ
  exact .lamDF (mN_typed hnN) (.forallEDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN))
    (.forallEDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN)) hin hin

/-! ### The environment with `add` -/

abbrev ζA : Sigs := ζN.snoc (.const .def 0)
abbrev ηNA : Head ζA (.inductive EraseProof.Test.NVL.nSig) := .there ηNN
abbrev ηAA : Head ζA (.const .def 0) := .here

def EA : Metalean.Env ζA := EN.snoc (.def aTyM aValM)
def BA : Binds ζA := (Binds.wk BN).set ``InstanceSrc.add (.const .here)

theorem wfA : EnvWF EA := .snoc wfN (.def aValM_typed.regular aValM_typed)

theorem henvA : ProgEnv PAN ζA EA BA :=
  ProgEnv.defn1 (v := add_def) henvN (by decide) (by decide) rfl rfl tr_aTy tr_aVal

theorem hnA : (EA.get ηNA).block = nBlock := by
  simp! [EA, EN, Env.get, Entry.block]

theorem BA_z : BA `Nat.zero = some (.ctor ηNA 0 0 List.nil) := rfl
theorem BA_s : BA `Nat.succ = some (.ctor ηNA 0 1 (List.cons 0 List.nil)) := rfl
theorem BA_add : BA ``InstanceSrc.add = some (.const ηAA) := rfl

/-! ### The term `add 2 1` -/

/-- `succ^k zero` in Metalean. -/
def natMA : Nat → Metalean.Expr ζA 0 0
  | 0 => mZ ηNA
  | k + 1 => mS ηNA (natMA k)

theorem tr_natE : ∀ k, TrM EA BA List.nil .nil List.nil (natE k) (natMA k)
  | 0 => EraseProof.Test.NVL.tr_Z BA_z
  | k + 1 => EraseProof.Test.NVL.tr_S BA_s (tr_natE k)

theorem natMA_typed : ∀ k, EA[.nil] ⊢ natMA k : mN ηNA
  | 0 => mZ_typed hnA
  | k + 1 => mS_typed hnA (natMA_typed k)

def tEA : Metalean.Expr ζA 0 0 := .app (.app (.const ηAA Fin.elim0) (natMA 2)) (natMA 1)

theorem tr_eA : TrM EA BA List.nil .nil List.nil eAN tEA :=
  TrM.app (notSpecial_const BA_add ⟨_, rfl⟩)
    (TrM.app (notSpecial_const BA_add ⟨_, rfl⟩) (TrM.const BA_add trLevels_nil) (tr_natE 2))
    (tr_natE 1)

theorem hdA : (EA.get ηAA).constType =
    (Metalean.Expr.forallE (mN ηNA) (.forallE (mN ηNA) (mN ηNA)) : Metalean.Expr ζA 0 0) := by
  simp! [EA, Env.get, Entry.constType, aTyM, mN]

theorem tEA_typed : EA[.nil] ⊢ tEA : mN ηNA := by
  have h0 : EA[(.nil : Metalean.Ctx ζA 0 0 0)] ⊢ .const ηAA Fin.elim0 :
      .forallE (mN ηNA) (.forallE (mN ηNA) (mN ηNA)) :=
    const_typed wfA ηAA Fin.elim0 (by rw [hdA]; rsimp [Metalean.Expr.wkClosed])
  have h1 := typed_of_eq (app_typed h0 (natMA_typed 2)) (T' := .forallE (mN ηNA) (mN ηNA))
    (by rsimp [Metalean.Expr.inst])
  exact typed_of_eq (app_typed h1 (natMA_typed 1)) (by rsimp [Metalean.Expr.inst])

/-- **The open hypotheses of `add 2 1`, discharged.** -/
theorem srcModelA : InstanceSrc.SrcModel PAN eAN (natE 3) :=
  ⟨ζA, EA, BA, tEA, henvA, wfA, tr_eA, ⟨_, tEA_typed⟩, hevA⟩

/-! ## `lean_pure_correct_fo` on `add 2 1`, every hypothesis discharged -/

section Final
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.Impure LcnfProof.PassB.Instance3
  LcnfProof.PassB.Example
open InstanceSrc (viewOf cfg lenvOf tbOf resOf hpre_of natE_fo natEV natEV_fo)

@[irreducible] def DAN : List ConstantInfo := (match collectDeps (viewOf PAN) cfg eAN with
  | .ok d => d
  | .error _ => List.nil)

theorem fragAN : collectDeps (viewOf PAN) cfg eAN = .ok DAN := by krfl

@[irreducible] def rAN : Program × List Kername := resOf (erasePure (viewOf PAN) cfg DAN eAN)

theorem pureAN : erasePure (viewOf PAN) cfg DAN eAN = .ok rAN := by krfl

theorem hrunAN : eraseEntry (viewOf PAN) cfg eAN = pure (rAN.1, rAN.2) := by
  simp only [eraseEntry, route, fragAN, pureAN]

theorem hpAN : rAN.1 = .untyped (lenvOf rAN.1) (some (tbOf rAN.1)) := by krfl

theorem hviewAN : ViewAgrees (viewOf PAN) PAN := by
  intro ci h
  simp only [PAN, EraseProof.Test.NVL.P, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem nopreAN : PAN.all (fun ci => (preDef? (viewOf PAN) cfg ci).isNone) = true := by krfl

theorem foAN : FirstOrderValue (evalEnvOf (viewOf PAN) cfg PAN) (natE 3) :=
  natE_fo (by krfl) (by krfl) (by krfl) 3

@[irreducible] def outAN : PassBOut := outOf (passBOut (lenvOf rAN.1) (tbOf rAN.1))

theorem outAN_eq : passBOut (lenvOf rAN.1) (tbOf rAN.1) = .ok outAN := by
  unfold outAN
  exact eq_ok_outOf (by decide +kernel)

/-- **`lean_pure_correct_fo` on `add 2 1`, written in Lean: every hypothesis discharged.** -/
theorem add_correct_full :
    ∃ n w, Impure.evalDecl (progOfDecls outAN.decls) n mainName = .ok w ∧
      FOPure (lenvOf rAN.1) (foErase (evalEnvOf (viewOf PAN) cfg PAN) (natE 3) List.nil) w :=
  lean_pure_correct_fo henvA wfA hviewAN ((hpre_of nopreAN (by decide)).toB henvA) tr_eA ⟨_, tEA_typed⟩ fragAN hrunAN
    hevA foAN hpAN outAN_eq

theorem foErase_AN :
    foErase (evalEnvOf (viewOf PAN) cfg PAN) (natE 3) List.nil = rbE (natEV 3) := by krfl

/-- The λpure run (kernel): the result is the representation of `3`, the `w` of
`add_correct_full`. -/
theorem add_run_full : ∃ w, Impure.evalDecl (progOfDecls outAN.decls) 1000 mainName = .ok w ∧
    FOPure (lenvOf rAN.1) (foErase (evalEnvOf (viewOf PAN) cfg PAN) (natE 3) List.nil) w ∧
    ∀ n w', Impure.evalDecl (progOfDecls outAN.decls) n mainName = .ok w' →
      FOPure (lenvOf rAN.1) (foErase (evalEnvOf (viewOf PAN) cfg PAN) (natE 3) List.nil) w' →
        w' = w := by
  obtain ⟨out, w, hout, hw, hW⟩ := checkB_sound (lenv := lenvOf rAN.1) (t := tbOf rAN.1)
    (v := natEV 3) (fuel := 1000) (by decide +kernel)
  have h3 : outAN = out := Except.ok.inj (outAN_eq.symm.trans hout)
  subst h3
  have hF : FOPure (lenvOf rAN.1) (foErase (evalEnvOf (viewOf PAN) cfg PAN) (natE 3) List.nil) w :=
    ⟨natEV 3, _, natEV_fo 3, foErase_AN.symm, hW⟩
  exact ⟨w, hw, hF, fun _ w' _ h' => h'.unique hF⟩

end Final

end LcnfProof.PassB5.ModelAdd
