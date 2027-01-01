import LcnfProof.PassB5.InstanceSrc
import EraseProof.Test.NVLFinal

/-!
# A Metalean model of `double` and the source evaluation of `double 3`

The model `EN`/`BN` of the program `NVL.P` (`Init`'s `Nat`, `EraseProof/Test/NVLModel.lean`)
extended by the definition `double` (`PassB5/InstanceSrc.lean`):
`ED := EN.snoc (.def dTyM dValM)`, `BD := (Binds.wk BN).set double (.const .here)`. The program is
`PDN := .defnInfo double_def :: NVL.P`, and the view `viewOf PDN`; the fragment test's closure is that of
`InstanceSrc.PD` (`B` is not read).

* `henvD`, `wfD`: `PDN` is the Lean form of the well-formed `ED` (`ProgEnv.defn`, `dValM_typed`).
* `tr_eD`, `tED_typed`: `double 3` is the Lean form of the typed `tED`.
* `hevD`: `double 3` evaluates to `succ^6 zero`: δ on `double`, β, then the recursor ι
  (the source rule `recIota`) on the literals `3`, `2`, `1`, `0` (`natLitCtor`), each minor of `Nat.succ`
  applied to the field and to the induction hypothesis's value by two β-steps, and the constructor
  applications `Nat.succ (Nat.succ v)` (`SrcEval.ctor`).
-/

open Lean Erasure Metalean EraseProof

namespace LcnfProof.PassB5.ModelDouble

open EraseProof.Test.NV1 (tB cT mB mT bSig bBlock indB_typed ctorB_typed typed_of_eq var_of_get
  app_typed notSpecial_bvar notSpecial_const trLevels_nil const_typed)
open EraseProof.Test.NVL (mN mZ mS ζN ηNN ηBN EN BN hnN hbN wfN henvN BN_N BN_z BN_s BN_rec BN_B tr_N
  ordersN recAllowedN largeElimN motN Nat_rec Zero_ctor Succ_ctor Nat_ind recShape_N
  minors_shape)
open LcnfProof.PassB5.InstanceSrc (double_def natE)

/-! ## The Lean value of `double` -/

/-- The binder names of the motive and of the minor of `Nat.succ` in the elaborated value. -/
def xN : Name := match double_def.value with
  | .lam _ _ (.app (.app (.app (.app _ (.lam x _ _ _)) _) _) _) _ => x
  | _ => .anonymous
def yN : Name := match double_def.value with
  | .lam _ _ (.app (.app (.app (.app _ _) _) (.lam y _ _ _)) _) _ => y
  | _ => .anonymous

def tNat : Lean.Expr := .const `Nat List.nil
def cZero : Lean.Expr := .const `Nat.zero List.nil
def cSucc : Lean.Expr := .const `Nat.succ List.nil

/-- `fun _ => Nat`. -/
def motL : Lean.Expr := .lam xN tNat tNat .default
/-- `fun _ ih => Nat.succ (Nat.succ ih)`. -/
def minL : Lean.Expr :=
  .lam yN tNat (.lam `ih tNat (.app cSucc (.app cSucc (.bvar 0))) .default) .default

theorem dval_eq : double_def.value =
    .lam `n tNat (mkAppN (.const `Nat.rec (List.cons (.succ .zero) List.nil))
      (List.toArray (List.cons motL (List.cons cZero (List.cons minL (List.cons (.bvar 0) List.nil)))))) .default :=
  rfl

theorem dty_eq : double_def.type = .forallE `n tNat tNat .default := rfl

/-! ## The program and the source evaluation of `double 3` -/

/-- The program: `double` on top of NV-L's program. -/
def PDN : List ConstantInfo := List.cons (.defnInfo double_def) EraseProof.Test.NVL.P

abbrev σD : EvalEnv := evalEnvOf (InstanceSrc.viewOf PDN) InstanceSrc.cfg PDN

/-- `double 3`. -/
def eDN : Lean.Expr := .app (.const ``InstanceSrc.double List.nil) (.lit (.natVal 3))

section Eval
variable {C : Lean.Expr → Lean.Expr → Prop}

/-- `2 * k` by recursion. -/
def dbl : Nat → Nat
  | 0 => 0
  | k + 1 => dbl k + 2

theorem ev_ctor0 {c : Name} {cv : ConstructorVal}
    (hc : findDecl PDN c = some (.ctorInfo cv)) (hn : cv.numParams + cv.numFields = 0) :
    SrcEval σD C (.const c List.nil) (.const c List.nil) :=
  SrcEval.ctor (as := List.nil) (vs := List.nil) hc hn.symm rfl (fun _ _ _ h => nomatch h)

/-- `Nat.succ a ⇓ Nat.succ v` when `a ⇓ v`. -/
theorem ev_succ {a v : Lean.Expr} (h : SrcEval σD C a v) :
    SrcEval σD C (.app cSucc a) (.app cSucc v) :=
  SrcEval.ctor (c := `Nat.succ) (us := List.nil) (cv := Succ_ctor) (as := List.cons a List.nil)
    (vs := List.cons v List.nil) rfl rfl rfl (fun i a' v' h1 h2 => by
      rcases i with _ | i <;> simp at h1 h2
      subst h1 h2
      exact h)

theorem ev_natE : ∀ k, SrcEval σD C (natE k) (natE k)
  | 0 => ev_ctor0 rfl rfl
  | k + 1 => ev_succ (ev_natE k)

theorem ev_minsD : ∀ (i : Nat) m mv, (List.cons cZero (List.cons minL List.nil))[i]? = some m →
    (List.cons cZero (List.cons minL List.nil))[i]? = some mv → SrcEval σD C m mv := by
  intro i m mv h1 h2
  rcases i with _ | _ | i <;> simp at h1 h2 <;> subst h1 h2
  · exact ev_ctor0 rfl rfl
  · exact SrcEval.atom trivial

theorem ev_lit (k : Nat) : SrcEval σD C (.lit (.natVal k)) (.lit (.natVal k)) := SrcEval.lit

/-- The recursor of `double`'s value on the literal `k`. -/
def recApp (k : Nat) : Lean.Expr :=
  mkAppN (.const `Nat.rec (List.cons (.succ .zero) List.nil))
    (List.nil ++ List.cons motL List.nil ++ List.cons cZero (List.cons minL List.nil) ++
      List.cons (Lean.Expr.lit (.natVal k)) List.nil).toArray

theorem ev_rec0 : SrcEval σD C (recApp 0) (natE (dbl 0)) :=
  SrcEval.recIota (ps := List.nil) (ms := List.cons motL List.nil)
    (mins := List.cons cZero (List.cons minL List.nil))
    (mvs := List.cons cZero (List.cons minL List.nil)) (fs := List.nil)
    (rfs := List.nil) (ihvs := List.nil) (T := `Nat) (iv := Nat_ind)
    (cvs := List.cons Zero_ctor (List.cons Succ_ctor List.nil)) rfl rfl rfl
    rfl rfl recShape_N (SrcEval.binders_of_trailing minors_shape) rfl rfl rfl rfl ev_minsD
    (SrcEval.atom_of_trailing minors_shape) (ev_lit 0)
    ⟨`Nat.zero, List.nil, Zero_ctor, List.nil, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (fun _ _ _ h => nomatch h) (ev_ctor0 rfl rfl)

theorem natE_lift : ∀ m, (natE m).liftLooseBVars' 0 0 = natE m
  | 0 => rfl
  | m + 1 => by
    show Lean.Expr.app (cSucc.liftLooseBVars' 0 0) ((natE m).liftLooseBVars' 0 0) = _
    rw [natE_lift m]; rfl

theorem inst_succ2 (m : Nat) :
    (Lean.Expr.app cSucc (.app cSucc (.bvar 0))).instantiate1' (natE m) =
      .app cSucc (.app cSucc (natE m)) := by
  show Lean.Expr.app cSucc (.app cSucc ((natE m).liftLooseBVars' 0 0)) = _
  rw [natE_lift]

/-- The minor of `Nat.succ` applied to `k` and to `v`. -/
theorem ev_minL (k : Nat) (m : Nat) :
    SrcEval σD C (mkAppN minL (List.cons (Lean.Expr.lit (.natVal k)) List.nil ++
      List.cons (natE m) List.nil).toArray) (natE (m + 2)) := by
  have h1 : SrcEval σD C (.app minL (.lit (.natVal k)))
      (.lam `ih tNat (.app cSucc (.app cSucc (.bvar 0))) .default) :=
    SrcEval.beta (by rintro ⟨c, us, ar, h, -⟩; cases h) (SrcEval.atom trivial) (ev_lit k)
      (SrcEval.atom trivial)
  exact SrcEval.beta (by rintro ⟨c, us, ar, h, -⟩; cases h) h1 (ev_natE m)
    (by rw [inst_succ2]; exact ev_succ (ev_succ (ev_natE m)))

theorem ev_recS {k : Nat} (ih : SrcEval σD C (recApp k) (natE (dbl k))) :
    SrcEval σD C (recApp (k + 1)) (natE (dbl (k + 1))) :=
  SrcEval.recIota (ps := List.nil) (ms := List.cons motL List.nil)
    (mins := List.cons cZero (List.cons minL List.nil))
    (mvs := List.cons cZero (List.cons minL List.nil))
    (fs := List.cons (Lean.Expr.lit (.natVal k)) List.nil)
    (rfs := List.cons (Lean.Expr.lit (.natVal k)) List.nil)
    (ihvs := List.cons (natE (dbl k)) List.nil) (T := `Nat) (iv := Nat_ind)
    (cvs := List.cons Zero_ctor (List.cons Succ_ctor List.nil)) rfl rfl rfl rfl rfl recShape_N
      (SrcEval.binders_of_trailing minors_shape) rfl rfl rfl rfl ev_minsD
    (SrcEval.atom_of_trailing minors_shape) (ev_lit (k + 1))
    ⟨`Nat.succ, List.nil, Succ_ctor, List.nil, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    (fun i f w h1 h2 => by
      rcases i with _ | i <;> simp at h1 h2
      subst h1 h2
      exact ih)
    (ev_minL k (dbl k))

theorem ev_rec : ∀ k, SrcEval σD C (recApp k) (natE (dbl k))
  | 0 => ev_rec0
  | k + 1 => ev_recS (ev_rec k)

/-- **`double 3` evaluates to `succ^6 zero`** (δ, β, the recursor's ι). -/
theorem hevD : SrcEval σD C eDN (natE 6) := by
  refine SrcEval.beta ?_ (SrcEval.delta rfl (SrcEval.atom trivial)) (ev_lit 3) (ev_rec 3)
  rintro ⟨c, us, ar, h, h', -⟩
  cases h
  cases h'

end Eval

/-! ## The Metalean model -/

open EraseProof.Test.NVL (nBlock)

/-- `fun _ : Nat => Nat`, `fun n' (ih : Nat) => Nat.succ (Nat.succ ih)` and the minors, under the
binder `n` of `double`'s value (levels: `n` is `#0`). -/
def motD {n : Nat} : Metalean.Expr ζN 0 n := .lam (mN ηNN) (mN ηNN)
def minSD : Metalean.Expr ζN 0 1 := .lam (mN ηNN) (.lam (mN ηNN) (mS ηNN (mS ηNN #2)))
def minsD : (t : Fin 1) → Fin (EraseProof.Test.NVL.nSig.nctors t) → Metalean.Expr ζN 0 1 :=
  fun _ c => if c.val = 0 then mZ ηNN else minSD

/-- `double`'s type and value in Metalean. -/
def dTyM : Metalean.Expr ζN 0 0 := .forallE (mN ηNN) (mN ηNN)
def dRecM : Metalean.Expr ζN 0 1 :=
  .recr ηNN 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => motD) minsD Fin.elim0 #0
def dValM : Metalean.Expr ζN 0 0 := .lam (mN ηNN) dRecM

theorem tr_dTy : TrM EN BN List.nil .nil List.nil double_def.type dTyM := by
  rw [dty_eq]; exact TrM.forallE (tr_N BN_N) (tr_N BN_N)

theorem tr_dVal : TrM EN BN List.nil .nil List.nil double_def.value dValM := by
  rw [dval_eq]
  refine TrM.lam (tr_N BN_N) ?_
  have h := TrM.special (E := EN) (B := BN) (lps := List.nil) (c := `Nat.rec)
      (Γ := Metalean.Ctx.snoc .nil (mN ηNN))
      (Δ := MLCtx.pushLam (List.nil : MLCtx ζN 0 0) none)
      (us := List.cons (.succ .zero) List.nil)
      (as := List.cons motL (List.cons cZero (List.cons minL (List.cons (.bvar 0) List.nil))))
      (as' := (List.cons motD (List.cons (mZ ηNN) (List.cons minSD (List.cons #0 List.nil))) :
        List (Metalean.Expr ζN 0 1))) BN_rec rfl rfl
      (by
        intro i a a' h1 h2
        rcases i with _ | _ | _ | _ | i <;> simp at h1 h2 <;> subst h1 h2
        · exact TrM.lam (tr_N BN_N) (tr_N BN_N)
        · exact EraseProof.Test.NVL.tr_Z BN_z
        · exact TrM.lam (tr_N BN_N) (TrM.lam (tr_N BN_N)
            (EraseProof.Test.NVL.tr_S BN_s (EraseProof.Test.NVL.tr_S BN_s (TrM.bvar rfl))))
        · exact TrM.bvar rfl)
      (SatTr.recrSat (E := EN) (lps := List.nil) (η := ηNN) (s := 0)
        (orders := List.cons List.nil (List.cons (List.cons 0 List.nil) List.nil) :: List.nil)
        (us := List.cons (.succ .zero) List.nil) (us' := List.nil) (ls := Fin.elim0)
        (l := .succ .zero) ordersN ![motD, mZ ηNN, minSD, #0] List.nil minsD
        (Or.inl ⟨by rw [hnN]; exact largeElimN, _, rfl, rfl⟩) trLevels_nil
        (by intro t c; fin_cases t; fin_cases c <;> rfl)
        (by intro t c; fin_cases t; fin_cases c <;> rfl))
  convert h using 1
  simp only [dRecM]
  exprEq

/-! ### Typing of `double`'s value -/

open EraseProof.Test.NVL (mN_typed mZ_typed mS_typed motN_typed)

section Beta
variable {n : Nat} {Γ : Metalean.Ctx ζN 0 0 n}

theorem mN_inst (a : Metalean.Expr ζN 0 n) :
    Metalean.Expr.inst (mN ηNN : Metalean.Expr ζN 0 (n + 1)) a = mN ηNN := by
  rsimp [Metalean.Expr.inst]

theorem motD_beta {a : Metalean.Expr ζN 0 n} (ha : EN[Γ] ⊢ a : mN ηNN) :
    EN[Γ] ⊢ .app motD a ≡ mN ηNN : .sort (.succ .zero) := by
  have h := Defeq.beta (t := mN ηNN) (e' := mN ηNN) (t' := .sort (.succ .zero)) (mN_typed hnN)
    .sortDF (mN_typed hnN) ha .sortDF (by rw [mN_inst]; exact mN_typed hnN)
  convert h using 1 <;> first | rfl | rw [mN_inst]

theorem motD_typed : EN[Γ] ⊢ motD : motN ηNN (.succ .zero) :=
  .lamDF (mN_typed hnN) .sortDF .sortDF (mN_typed hnN) (mN_typed hnN)

end Beta

abbrev Γ1 : Metalean.Ctx ζN 0 0 1 := #t[mN ηNN]

theorem minTyD_defeq :
    EN[Γ1] ⊢ .forallE (mN ηNN) (.forallE (.app motD #1) (.app motD (mS ηNN #1))) ≡
      .forallE (mN ηNN) (.forallE (mN ηNN) (mN ηNN)) :
      .sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))) := by
  have h0 : EN[Γ1] ⊢ ok := .snoc .nil ⟨_, mN_typed hnN⟩
  have h1 : EN[(#t[mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 2)] ⊢ ok := .snoc h0 ⟨_, mN_typed hnN⟩
  have hv : EN[(#t[mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 2)] ⊢ #1 : mN ηNN :=
    var_of_get h1 ⟨1, by decide⟩ (by rsimp)
  have hβ0 := motD_beta hv
  have h2 : EN[(#t[mN ηNN, mN ηNN, .app motD #1] : Metalean.Ctx ζN 0 0 3)] ⊢ ok :=
    .snoc h1 ⟨_, hβ0.left⟩
  have h2' : EN[(#t[mN ηNN, mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 3)] ⊢ ok :=
    .snoc h1 ⟨_, mN_typed hnN⟩
  have hβ1 : EN[(#t[mN ηNN, mN ηNN, .app motD #1] : Metalean.Ctx ζN 0 0 3)] ⊢
      .app motD (mS ηNN #1) ≡ mN ηNN : .sort (.succ .zero) :=
    motD_beta (mS_typed hnN (var_of_get h2 ⟨1, by decide⟩ (by rsimp)))
  have hβ2 : EN[(#t[mN ηNN, mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 3)] ⊢
      .app motD (mS ηNN #1) ≡ mN ηNN : .sort (.succ .zero) :=
    motD_beta (mS_typed hnN (var_of_get h2' ⟨1, by decide⟩ (by rsimp)))
  have hin : EN[(#t[mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 2)] ⊢
      .forallE (.app motD #1) (.app motD (mS ηNN #1)) ≡ .forallE (mN ηNN) (mN ηNN) :
      .sort (.imax (.succ .zero) (.succ .zero)) :=
    .forallEDF hβ0 hβ1 hβ2
  exact .forallEDF (mN_typed hnN) hin hin

theorem minSD_typed : EN[Γ1] ⊢ minSD : .forallE (mN ηNN) (.forallE (mN ηNN) (mN ηNN)) := by
  have h0 : EN[Γ1] ⊢ ok := .snoc .nil ⟨_, mN_typed hnN⟩
  have h1 : EN[(#t[mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 2)] ⊢ ok := .snoc h0 ⟨_, mN_typed hnN⟩
  have h2 : EN[(#t[mN ηNN, mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 3)] ⊢ ok :=
    .snoc h1 ⟨_, mN_typed hnN⟩
  have hv : EN[(#t[mN ηNN, mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 3)] ⊢ #2 : mN ηNN :=
    var_of_get h2 ⟨2, by decide⟩ (by rsimp)
  have hS := mS_typed hnN (mS_typed hnN hv)
  have hin : EN[(#t[mN ηNN, mN ηNN] : Metalean.Ctx ζN 0 0 2)] ⊢
      .lam (mN ηNN) (mS ηNN (mS ηNN #2)) : .forallE (mN ηNN) (mN ηNN) :=
    .lamDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN) hS hS
  exact .lamDF (mN_typed hnN) (.forallEDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN))
    (.forallEDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN)) hin hin

theorem hmaj : EN[Γ1] ⊢ #0 : mN ηNN :=
  var_of_get (.snoc .nil ⟨_, mN_typed hnN⟩) ⟨0, by decide⟩ (by rsimp)

theorem dRecM_typed : EN[Γ1] ⊢ dRecM : .app motD #0 := by
  have h := Defeq.recrDF (E := EN) (Γ := Γ1) (η := ηNN) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms₁ := fun _ => motD)
    (ms₂ := fun _ => motD) (mins₁ := minsD) (mins₂ := minsD) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (maj₁ := #0) (maj₂ := #0) (recAllowedN hnN) (fun p => Fin.elim0 p) ?_ ?_
    (fun i => Fin.elim0 i) hmaj ?_
  · exact h
  · intro s; fin_cases s; rw [hnN]; exact typed_of_eq motD_typed (by rsimp [motN])
  · intro s c; fin_cases s; fin_cases c <;> rw [hnN]
    · exact typed_of_eq (.defeqDF (motD_beta (mZ_typed hnN)).symm (mZ_typed hnN))
        (by rsimp [motD])
    · exact typed_of_eq (.defeqDF minTyD_defeq.symm minSD_typed) (by rsimp [motD])
  · exact .appDF (mN_typed hnN) .sortDF motD_typed hmaj .sortDF

theorem dValM_typed : EN[.nil] ⊢ dValM : dTyM := by
  have h := Defeq.defeqDF (motD_beta hmaj) dRecM_typed
  exact .lamDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN) h h

/-! ### The environment with `double` -/

abbrev ζD : Sigs := ζN.snoc (.const .def 0)
abbrev ηND : Head ζD (.inductive EraseProof.Test.NVL.nSig) := .there ηNN
abbrev ηDD : Head ζD (.const .def 0) := .here

def ED : Metalean.Env ζD := EN.snoc (.def dTyM dValM)
def BD : Binds ζD := (Binds.wk BN).set ``InstanceSrc.double (.const .here)

theorem wfD : EnvWF ED := .snoc wfN (.def dValM_typed.regular dValM_typed)

theorem henvD : ProgEnv PDN ζD ED BD :=
  ProgEnv.defn1 (v := double_def) henvN (by decide) (by decide) rfl rfl tr_dTy tr_dVal

theorem hnD : (ED.get ηND).block = nBlock := by
  simp! [ED, EN, Env.get, Entry.block]

theorem BD_N : BD `Nat = some (.ind ηND 0) := rfl
theorem BD_z : BD `Nat.zero = some (.ctor ηND 0 0 List.nil) := rfl
theorem BD_s : BD `Nat.succ = some (.ctor ηND 0 1 (List.cons 0 List.nil)) := rfl
theorem BD_double : BD ``InstanceSrc.double = some (.const ηDD) := rfl

/-! ### The term `double 3` -/

def tED : Metalean.Expr ζD 0 0 := .app (.const ηDD Fin.elim0) (natLitM ηND 3)

theorem tr_eD : TrM ED BD List.nil .nil List.nil eDN tED :=
  TrM.app (notSpecial_const BD_double ⟨_, rfl⟩) (TrM.const BD_double trLevels_nil)
    (TrM.lit BD_N BD_z BD_s)

theorem hdD : (ED.get ηDD).constType =
    (Metalean.Expr.forallE (mN ηND) (mN ηND) : Metalean.Expr ζD 0 0) := by
  simp! [ED, Env.get, Entry.constType, dTyM, mN]

theorem tED_typed : ED[.nil] ⊢ tED : mN ηND := by
  have h0 : ED[(.nil : Metalean.Ctx ζD 0 0 0)] ⊢ .const ηDD Fin.elim0 :
      .forallE (mN ηND) (mN ηND) :=
    const_typed wfD ηDD Fin.elim0 (by rw [hdD]; rsimp [Metalean.Expr.wkClosed])
  exact typed_of_eq (app_typed h0
    (mS_typed hnD (mS_typed hnD (mS_typed hnD (mZ_typed hnD))))) (by rsimp [Metalean.Expr.inst])

/-- **The open hypotheses of `double 3`, discharged.** -/
theorem srcModelD : InstanceSrc.SrcModel PDN eDN (natE 6) :=
  ⟨ζD, ED, BD, tED, henvD, wfD, tr_eD, ⟨_, tED_typed⟩, hevD⟩

/-! ## `lean_pure_correct_fo` on `double 3`, every hypothesis discharged -/

section Final
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.Impure LcnfProof.PassB.Instance3
  LcnfProof.PassB.Example
open InstanceSrc (viewOf cfg lenvOf tbOf resOf hpre_of natE_fo natEV natEV_fo)

@[irreducible] def DDN : List ConstantInfo := (match collectDeps (viewOf PDN) cfg eDN with
  | .ok d => d
  | .error _ => List.nil)

theorem fragDN : collectDeps (viewOf PDN) cfg eDN = .ok DDN := by krfl

@[irreducible] def rDN : Program × List Kername := resOf (erasePure (viewOf PDN) cfg DDN eDN)

theorem pureDN : erasePure (viewOf PDN) cfg DDN eDN = .ok rDN := by krfl

theorem hrunDN : eraseEntry (viewOf PDN) cfg eDN = pure (rDN.1, rDN.2) := by
  simp only [eraseEntry, route, fragDN, pureDN]

theorem hpDN : rDN.1 = .untyped (lenvOf rDN.1) (some (tbOf rDN.1)) := by krfl

theorem hviewDN : ViewAgrees (viewOf PDN) PDN := by
  intro ci h
  simp only [PDN, EraseProof.Test.NVL.P, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem nopreDN : PDN.all (fun ci => (preDef? (viewOf PDN) cfg ci).isNone) = true := by krfl

theorem foDN : FirstOrderValue (evalEnvOf (viewOf PDN) cfg PDN) (natE 6) :=
  natE_fo (by krfl) (by krfl) (by krfl) 6

@[irreducible] def outDN : PassBOut := outOf (passBOut (lenvOf rDN.1) (tbOf rDN.1))

theorem outDN_eq : passBOut (lenvOf rDN.1) (tbOf rDN.1) = .ok outDN := by
  unfold outDN
  exact eq_ok_outOf (by decide +kernel)

/-- **`lean_pure_correct_fo` on `double 3`, written in Lean: every hypothesis discharged.** -/
theorem double_correct_full :
    ∃ n w, Impure.evalDecl (progOfDecls outDN.decls) n mainName = .ok w ∧
      FOPure (lenvOf rDN.1) (foErase (evalEnvOf (viewOf PDN) cfg PDN) (natE 6) List.nil) w :=
  lean_pure_correct_fo henvD wfD hviewDN ((hpre_of nopreDN (by decide)).toB henvD) tr_eD ⟨_, tED_typed⟩ fragDN hrunDN
    hevD foDN hpDN outDN_eq

theorem foErase_DN :
    foErase (evalEnvOf (viewOf PDN) cfg PDN) (natE 6) List.nil = rbE (natEV 6) := by krfl

/-- The λpure run (kernel): the result is the representation of `6`, the `w` of
`double_correct_full`. -/
theorem double_run_full : ∃ w, Impure.evalDecl (progOfDecls outDN.decls) 1000 mainName = .ok w ∧
    FOPure (lenvOf rDN.1) (foErase (evalEnvOf (viewOf PDN) cfg PDN) (natE 6) List.nil) w ∧
    ∀ n w', Impure.evalDecl (progOfDecls outDN.decls) n mainName = .ok w' →
      FOPure (lenvOf rDN.1) (foErase (evalEnvOf (viewOf PDN) cfg PDN) (natE 6) List.nil) w' →
        w' = w := by
  obtain ⟨out, w, hout, hw, hW⟩ := checkB_sound (lenv := lenvOf rDN.1) (t := tbOf rDN.1)
    (v := natEV 6) (fuel := 1000) (by decide +kernel)
  have h3 : outDN = out := Except.ok.inj (outDN_eq.symm.trans hout)
  subst h3
  have hF : FOPure (lenvOf rDN.1) (foErase (evalEnvOf (viewOf PDN) cfg PDN) (natE 6) List.nil) w :=
    ⟨natEV 6, _, natEV_fo 6, foErase_DN.symm, hW⟩
  exact ⟨w, hw, hF, fun _ w' _ h' => h'.unique hF⟩

end Final

end LcnfProof.PassB5.ModelDouble
