import Middle.LcnfInit.RootNatSub

/-!
# `Nat.mul` on numerals in the kernel semantics (`OpSem`)

`Nat.mul`'s compiled pre-definition `Nat.mul._unsafe_rec` has the shape of `Nat.sub`'s
(`RootNatSub.lean`, after `NatAdd.lean`): `fun x y => Nat.mul.match_1 (fun _ _ => Nat)
x y (fun _ => 0) (fun a b => Nat.add (Nat.mul a b) a)`, a `Nat.casesOn` on `y`. The zero
alternative is the numeral `0` (`srcEval_ofNat`); the successor alternative adds
`a` to a value of `Nat.mul a b` through `Nat.add`'s pre-definition (`NatAdd.natAdd_inv`,
`natAdd_cases`, under the decided `NatAddEnv`). On numerals every value of `Nat.mul a b` is the
numeral of `numVal a * numVal b` (`natMul_numeral`); on any arguments whose values are numerals
this is `OpSem σ C Nat.mul (· * ·)` (`opSem_mul_of_env`). The facts about the environment are
`NatMulEnv`, decided by `natMulEnvB`; the witness `natMulEnvB_wit` evaluates the decision on
the census's source environment of a function that multiplies (`mulRoot`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace Middle.LcnfInit.RootNatMul

open LcnfProof LcnfProof.Keq LcnfProof.Keq.NatAdd
open Middle.LcnfInit.RootNatSub (matchNM stripAll)

/-- The pre-definition of `Nat.mul` (`Nat.mul._unsafe_rec`, renamed; Lean v4.36, printed from the
environment). -/
def preNMu : Expr :=
Lean.Expr.lam
  (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 13)
  (Lean.Expr.const `Nat [])
  (Lean.Expr.lam
    (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 14)
    (Lean.Expr.const `Nat [])
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.const `Nat.mul.match_1 [Lean.Level.succ (Lean.Level.zero)])
              (Lean.Expr.lam
                (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") 13) "Init") "Prelude") 2075127268) "_hygCtx") "_hyg") 32)
                (Lean.Expr.const `Nat [])
                (Lean.Expr.lam
                  (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") 14) "Init") "Prelude") 2075127268) "_hygCtx") "_hyg") 35)
                  (Lean.Expr.const `Nat [])
                  (Lean.Expr.const `Nat [])
                  (Lean.BinderInfo.default))
                (Lean.BinderInfo.default)))
            (Lean.Expr.bvar 1))
          (Lean.Expr.bvar 0))
        (Lean.Expr.lam
          (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 41)
          (Lean.Expr.const `Nat [])
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero])
                (Lean.Expr.const `Nat []))
              (Lean.Expr.lit (Lean.Literal.natVal 0)))
            (Lean.Expr.app
              (Lean.Expr.const `instOfNatNat [])
              (Lean.Expr.lit (Lean.Literal.natVal 0))))
          (Lean.BinderInfo.default)))
      (Lean.Expr.lam
        `a
        (Lean.Expr.const `Nat [])
        (Lean.Expr.lam
          `b
          (Lean.Expr.const `Nat [])
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.const `Nat.add [])
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.const `Nat.mul []) (Lean.Expr.bvar 1))
                (Lean.Expr.bvar 0)))
            (Lean.Expr.bvar 1))
          (Lean.BinderInfo.default))
        (Lean.BinderInfo.default)))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)

/-! ## The terms at variables -/

def E0 : Expr := betaN preNMu [.fvar pA, .fvar pB]
def argsM : List Expr :=
  match E0 with | .app (.app (.app (.app (.app _ a) b) c) d) e => [a, b, c, d, e] | _ => []
theorem E0_eq : E0 = mkAppN (.const `Nat.mul.match_1 [l1]) argsM.toArray := rfl

def E1 : Expr := betaN matchNM argsM
def asN : List Expr :=
  match E1 with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E1_eq : E1 = mkAppN (.const ``Nat.casesOn [l1]) asN.toArray := rfl

def h1 : Expr := match argsM with | [_, _, _, h, _] => h | _ => default
def h2 : Expr := match argsM with | [_, _, _, _, h] => h | _ => default
def minor0 : Expr := .app h1 (.fvar pA)
def minor1 : Expr := match asN with | [_, _, _, m] => m | _ => default
theorem asN_major : asN[1]? = some (.fvar pB) := rfl
theorem asN_zero : asN[1 + 1]? = some minor0 := rfl
theorem asN_succ : asN[1 + 2]? = some minor1 := rfl
theorem minor0_beta : betaN h1 [.fvar pA] = ofNatTerm 0 := rfl
theorem minor1_beta : betaN minor1 [.fvar pX] = mkAppN h2 [.fvar pA, .fvar pX].toArray := rfl

/-- The recursive call on the field. -/
def callR : Expr := mkAppN (.const ``Nat.mul []) [.fvar pA, .fvar pX].toArray
theorem E2_eq : betaN h2 [.fvar pA, .fvar pX] =
    mkAppN (.const ``Nat.add []) [callR, .fvar pA].toArray := rfl

theorem inst_preNMu : Pure.instLevels [] [] preNMu = preNMu := rfl

theorem term_facts : (lamArity preNMu == 2 && lamArity matchNM == 5 && argsM.length == 5 &&
    asN.length == 4 && lamArity minor1 == 1 && lamArity h1 == 1 && lamArity h2 == 2 &&
    argsM.all fixedShapeB) = true := by
  decide +kernel

theorem minor1_noX : fvOcc pX minor1 = false := by decide +kernel

/-! ## The environment -/

/-- The facts about the environment. -/
structure NatMulEnv (σ : EvalEnv) : Prop where
  mul : ∃ ci, findDecl σ.decls ``Nat.mul = some ci ∧ ci.isDefinition = true ∧
    ci.levelParams = [] ∧ σ.recPre? ci = some preNMu
  mulCases : σ.casesOn? ``Nat.mul = none
  mulAtom : σ.isAtom ``Nat.mul = false
  mt : ∃ cM bM, σ.unfold? `Nat.mul.match_1 = some (cM, bM) ∧
    Pure.instLevels cM.levelParams [l1] bM = matchNM
  add : NatAddEnv σ
  ofNat : OfNatEnv σ

/-- The decision of `NatMulEnv`. -/
def natMulEnvB (σ : EvalEnv) : Bool :=
  (match findDecl σ.decls ``Nat.mul with
    | some ci => ci.isDefinition && ci.levelParams.isEmpty &&
        (match σ.recPre? ci with | some pre => exprEqB pre preNMu | none => false)
    | none => false) &&
  (σ.casesOn? ``Nat.mul).isNone && !σ.isAtom ``Nat.mul &&
  (match σ.unfold? `Nat.mul.match_1 with
    | some (cM, bM) => exprEqB (Pure.instLevels cM.levelParams [l1] bM) matchNM
    | none => false) &&
  natAddEnvB σ && ofNatEnvB σ

theorem natMulEnv_of_B {σ : EvalEnv} (h : natMulEnvB σ = true) : NatMulEnv σ := by
  unfold natMulEnvB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨?_, h2, h3, ?_, natAddEnv_of_B h5, ofNatEnv_of_B h6⟩
  · split at h1
    · rename_i ci hf
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h1
      obtain ⟨⟨hd, hl⟩, hp⟩ := h1
      split at hp
      · rename_i pre hpre
        exact ⟨ci, hf, hd, hl, by rw [hpre, exprEqB_eq hp]⟩
      · cases hp
    · cases h1
  · split at h4
    · rename_i cM bM hu
      exact ⟨cM, bM, hu, exprEqB_eq h4⟩
    · cases h4

/-! ## `Nat.mul` on numerals -/

section
variable {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}

theorem fixed3 (hN : NatOK σ P) {x a b : Expr} (hx : NatShape x) (ha : NatShape a)
    (hb : NatShape b) : ∀ e ∈ argsM, SimIota.Fixed σ C (substF (θ3 x a b) 0 e) := by
  have hf := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  intro e he
  exact fixedArg_of_shapeB (List.all_eq_true.mp hf.2 e he) _ (res3 hN hx ha hb)

theorem minor1_ext (x y a b : Expr) :
    substF (θ3 y a b) 0 minor1 = substF (θ3 x a b) 0 minor1 := by
  refine substF_ext _ 0 fun q hq => ?_
  have h3 : q ≠ pX := by
    rintro rfl
    rw [minor1_noX] at hq; cases hq
  have : (pX == q) = false := by simpa using Ne.symm h3
  simp [θ3, sfind, List.find?, this]

theorem minor0_subst (x a b : Expr) : substF (θ3 x a b) 0 minor0 = .app h1 a := by
  show Expr.app (substF (θ3 x a b) 0 h1) (substF (θ3 x a b) 0 (.fvar pA)) = _
  rw [subst3_1, substF_closed (M := h1) (fun q => rfl)]

/-- `Nat.sub` on any arguments: their values, and the pre-definition applied to them. -/
theorem natMul_inv (hσ : NatMulEnv σ) {a b v : Expr}
    (h : SrcEval σ C (mkAppN (.const ``Nat.mul []) [a, b].toArray) v) :
    ∃ va vb, SrcEval σ C a va ∧ SrcEval σ C b vb ∧
      SrcEval σ C (mkAppN preNMu [va, vb].toArray) v := by
  obtain ⟨ci, hf, hdef, hlp, hpre⟩ := hσ.mul
  have hfacts := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hfacts
  obtain ⟨⟨⟨⟨⟨⟨⟨hA2, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfacts
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_deltaRec_inv hf hdef hσ.mulCases hσ.mulAtom hpre
    (by rw [hA2]; rfl) h
  rw [hlp, inst_preNMu] at hv
  match vs, hl with
  | [va, vb], _ => exact ⟨va, vb, hargs 0 _ _ rfl rfl, hargs 1 _ _ rfl rfl, hv⟩

/-- The pre-definition of `Nat.sub` at numerals `a`, `b` evaluates as the `Nat.casesOn` of its
matcher. -/
theorem natMul_unfold_pre (hσ : NatMulEnv σ) (hN : NatOK σ P) {a b v : Expr} (ha : NatShape a)
    (hb : NatShape b) (hv : SrcEval σ C (mkAppN preNMu [a, b].toArray) v) :
    SrcEval σ C (mkAppN (.const ``Nat.casesOn [l1]) (asN.map (substF (θ3 a a b) 0)).toArray)
      v := by
  obtain ⟨cM, bM, hu, hbM⟩ := hσ.mt
  have hfacts := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hfacts
  obtain ⟨⟨⟨⟨⟨⟨⟨hA2, hM5⟩, hlM⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfacts
  have h1 := srcEval_betaN (M := preNMu) [a, b] (by rw [hA2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed hN ha
      · exact numeral_fixed hN hb) v hv
  have hab : [a, b] = [Expr.fvar pA, .fvar pB].map (substF (θ3 a a b) 0) := by
    simp [subst3_1, subst3_2]
  rw [hab, ← substF_closed (M := preNMu) (fun q => rfl) (θ3 a a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hA2]; decide)] at h1
  change SrcEval σ C (substF (θ3 a a b) 0 E0) v at h1
  rw [E0_eq, substF_mkAppN, substF_const] at h1
  obtain ⟨vs', hl', hargs', hv'⟩ := srcEval_app_delta hu _ (by rw [hbM, hM5]; simp [hlM]) v h1
  have hvs' : vs' = argsM.map (substF (θ3 a a b) 0) := eq_of_fixed (fun e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact fixed3 hN ha ha hb e0 he0) hl' hargs'
  subst hvs'
  rw [hbM, ← substF_closed (M := matchNM) (fun q => rfl) (θ3 a a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hM5, hlM])] at hv'
  change SrcEval σ C (substF (θ3 a a b) 0 E1) v at hv'
  rw [E1_eq, substF_mkAppN, substF_const] at hv'
  exact hv'

/-- `Nat.sub a b` at numerals evaluates as the `Nat.casesOn` of its matcher at `a`, `b`. -/
theorem natMul_unfold (hσ : NatMulEnv σ) (hN : NatOK σ P) {a b v : Expr} (ha : NatShape a)
    (hb : NatShape b) (h : SrcEval σ C (mkAppN (.const ``Nat.mul []) [a, b].toArray) v) :
    SrcEval σ C (mkAppN (.const ``Nat.casesOn [l1]) (asN.map (substF (θ3 a a b) 0)).toArray)
      v := by
  obtain ⟨va, vb, hva, hvb, hv⟩ := natMul_inv hσ h
  rw [numeral_fixed hN ha _ hva, numeral_fixed hN hb _ hvb] at hv
  exact natMul_unfold_pre hσ hN ha hb hv

/-- The `succ` alternative at a numeral field `x`: `Nat.pred` (its unfolding) at a value of
`Nat.sub a x`. -/
theorem natMul_step (hσ : NatMulEnv σ) (hN : NatOK σ P) {x y a b v : Expr} (hx : NatShape x)
    (ha : NatShape a) (h : SrcEval σ C (.app (substF (θ3 y a b) 0 minor1) x) v) :
    ∃ v' va, SrcEval σ C (mkAppN (.const ``Nat.mul []) [a, x].toArray) v' ∧ SrcEval σ C a va ∧
      SrcEval σ C (mkAppN preNA [v', va].toArray) v := by
  have hfacts := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hfacts
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hl1⟩, -⟩, hlh2⟩, -⟩ := hfacts
  rw [minor1_ext x y a b] at h
  have h' : SrcEval σ C (mkAppN (substF (θ3 x a b) 0 minor1) [x].toArray) v := h
  have h1 := srcEval_betaN (M := substF (θ3 x a b) 0 minor1) [x]
    (le_trans (by rw [hl1]; simp) (lamArity_substF _ minor1 0)) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact numeral_fixed hN hx) v h'
  have hx1 : [x] = [Expr.fvar pX].map (substF (θ3 x a b) 0) := by simp [subst3_3]
  rw [hx1, ← substF_betaN_gen _ _ _ (by rw [hl1]; decide), minor1_beta, substF_mkAppN,
    substF_closed (M := h2) (fun q => rfl)] at h1
  simp only [List.map_cons, List.map_nil, subst3_3, subst3_1] at h1
  have h2' := srcEval_betaN (M := h2) [a, x] (by rw [hlh2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed hN ha
      · exact numeral_fixed hN hx) v h1
  have hax : [a, x] = [Expr.fvar pA, .fvar pX].map (substF (θ3 x a b) 0) := by
    simp [subst3_3, subst3_1]
  rw [hax, ← substF_closed (M := h2) (fun q => rfl) (θ3 x a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hlh2]; decide), E2_eq] at h2'
  change SrcEval σ C (mkAppN (.const ``Nat.add []) [substF (θ3 x a b) 0 callR, substF (θ3 x a b) 0 (.fvar pA)].toArray) v at h2'
  simp only [callR, substF_mkAppN, substF_const, List.map_cons, List.map_nil, subst3_3,
    subst3_1] at h2'
  obtain ⟨v', va, hv', hva, hv⟩ := natAdd_inv hσ.add h2'
  exact ⟨v', va, hv', hva, hv⟩

/-- The `Nat.casesOn` of the matcher at numerals, given the result for smaller second
arguments. -/
theorem natMul_cases (hσ : NatMulEnv σ) (hN : NatOK σ P) (n : Nat)
    (ih : ∀ m < n, ∀ (a b : Expr), numVal b = m → NatShape a → NatShape b →
      ∀ v, SrcEval σ C (mkAppN (.const ``Nat.mul []) [a, b].toArray) v →
        NatShape v ∧ numVal v = numVal a * m)
    (a b : Expr) (hn : numVal b = n) (ha : NatShape a) (hb : NatShape b) (v : Expr)
    (hv : SrcEval σ C (mkAppN (.const ``Nat.casesOn [l1])
      (asN.map (substF (θ3 a a b) 0)).toArray) v) :
    NatShape v ∧ numVal v = numVal a * n := by
  obtain ⟨dv, hfN⟩ := hσ.add.casesD
  obtain ⟨iv, hcsN, hnN, hlN', hmN, hsN⟩ := hσ.add.casesI
  have hfacts := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hfacts
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hlN⟩, -⟩, hlh1⟩, -⟩, -⟩ := hfacts
  obtain ⟨m, mv, hm, hmv, hcase⟩ := srcEval_natCases_inv hfN hcsN
    (by rw [List.length_map, hlN, hlN']) hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) hv
  rw [hmN, List.getElem?_map, asN_major] at hm
  cases hm
  rw [subst3_2] at hmv
  have hmb := numeral_fixed hN hb _ hmv
  subst hmb
  -- the `zero` alternative: `a`
  have hzero : ∀ alt, (asN.map (substF (θ3 a a mv) 0))[1 + 1]? = some alt →
      SrcEval σ C alt v → n = 0 → NatShape v ∧ numVal v = numVal a * n := by
    intro alt halt hev hn0
    rw [List.getElem?_map, asN_zero] at halt
    cases halt
    rw [minor0_subst] at hev
    have hev' : SrcEval σ C (mkAppN h1 [a].toArray) v := hev
    have hb1 := srcEval_betaN (M := h1) [a] (by rw [hlh1]; simp) (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact numeral_fixed hN ha) v hev'
    have ha' : [a] = [Expr.fvar pA].map (substF (θ3 a a mv) 0) := by simp [subst3_1]
    rw [ha', ← substF_closed (M := h1) (fun q => rfl) (θ3 a a mv) 0,
      ← substF_betaN_gen _ _ _ (by rw [hlh1]; decide), minor0_beta,
      substF_closed (M := ofNatTerm 0) (fun q => rfl)] at hb1
    rw [srcEval_ofNat hσ.ofNat hb1, hn0]
    exact ⟨.lit 0, by simp [numVal]⟩
  -- the `succ` alternative at the field `x`
  have hsucc : ∀ x alt, NatShape x → numVal x + 1 = n →
      (asN.map (substF (θ3 a a mv) 0))[1 + 2]? = some alt →
      SrcEval σ C (.app alt x) v → NatShape v ∧ numVal v = numVal a * n := by
    intro x alt hx hxn halt hev
    rw [List.getElem?_map, asN_succ] at halt
    cases halt
    obtain ⟨v', va, hv', hva, hp⟩ := natMul_step hσ hN hx ha hev
    rw [numeral_fixed hN ha _ hva] at hp
    obtain ⟨hs, hval⟩ := ih (numVal x) (by omega) a x rfl ha hx v' hv'
    obtain ⟨hs', hval'⟩ := natAdd_cases hσ.add hN _ (fun k _ => natAdd_numeral hσ.add hN k) v' a rfl
      hs ha v (natAdd_unfold_pre hσ.add hN hs ha hp)
    refine ⟨hs', ?_⟩
    rw [hval', hval, ← hxn, Nat.mul_succ]
  rw [hmN] at hcase
  rcases hcase with ⟨rfl, alt, halt, hev⟩ | ⟨k, rfl, alt, halt, hev⟩ |
    ⟨i, fs, alt, hcv, halt, hev⟩
  · exact hzero alt halt hev (by rw [← hn]; rfl)
  · exact hsucc _ alt (.lit k) (by rw [← hn]; simp [numVal]) halt hev
  · obtain ⟨c, us, cv, ps, hc, -, hi, hps, hfs, hmv'⟩ := hcv
    cases hb with
    | lit k =>
      exact absurd hmv' (mkAppN_const_ne (fun _ _ h => by cases h))
    | zero =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := []) hmv'
      rw [hN.zeroIdx _ hc] at hi; subst hi
      have hf0 : fs = [] := by
        have := congrArg List.length hpf; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hf0
      exact hzero alt halt hev (by rw [← hn]; rfl)
    | @succ _ a' ha' =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := [a']) hmv'
      obtain ⟨cv1, hc1, hp1, -⟩ := hN.succ
      have := hc.symm.trans hc1; cases this
      rw [hN.succIdx _ hc] at hi; subst hi
      have hp0 : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hps, hp1])
      subst hp0
      simp only [List.nil_append] at hpf
      subst hpf
      exact hsucc a' alt ha' (by rw [← hn]; simp [numVal]) halt hev

/-- **`Nat.mul` on numerals evaluates only to the numeral of the product.** -/
theorem natMul_numeral (hσ : NatMulEnv σ) (hN : NatOK σ P) :
    ∀ (n : Nat) (a b : Expr), numVal b = n → NatShape a → NatShape b →
      ∀ v, SrcEval σ C (mkAppN (.const ``Nat.mul []) [a, b].toArray) v →
        NatShape v ∧ numVal v = numVal a * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn ha hb v h
  exact natMul_cases hσ hN n ih a b hn ha hb v (natMul_unfold hσ hN ha hb h)

/-- **`OpSem` of `Nat.mul`**, from the decided facts about `σ`. -/
theorem opSem_mul_of_env (hσ : NatMulEnv σ) (hN : NatOK σ P) :
    RootNatOp.OpSem σ C ``Nat.mul (· * ·) := by
  intro a b v h
  obtain ⟨va, vb, hva, hvb, hv⟩ := natMul_inv hσ h
  refine ⟨va, vb, hva, hvb, fun m n hm hn => ?_⟩
  have hsa := natShape_of_vrel va hm
  have hsb := natShape_of_vrel vb hn
  obtain ⟨hs, hval⟩ := natMul_cases hσ hN _ (fun k _ => natMul_numeral hσ hN k) va vb rfl hsa hsb v
    (natMul_unfold_pre hσ hN hsa hsb hv)
  rw [vrel_numVal' hm m rfl, vrel_numVal' hn n rfl] at hval
  show VRel σ v (.nat (m * n))
  rw [← hval]
  exact vrel_of_shape hs

end

/-! ## Witness -/

/-- A function that multiplies. -/
def mulRoot (a b : Nat) : Nat := a * b

end Middle.LcnfInit.RootNatMul

namespace Middle.LcnfInit.RootNatMul

#sub_kdecls kdeclsM Middle.LcnfInit.RootNatMul.mulRoot

/-- The source environment of `mulRoot` as the census builds it (the closure of its constants with
the compiled pre-definitions, `recPreOf`), metadata removed. -/
noncomputable def σM : EvalEnv := ⟨kdeclsM, fun _ => false, Front.Lcnf.Check.recPreOf kdeclsM⟩

theorem natMulEnvB_wit : natMulEnvB σM = true := by decide +kernel

/-- **`OpSem` of `Nat.mul` on the witness environment**, every premise decided. -/
theorem opSem_mul_wit (C : Expr → Expr → Prop) : RootNatOp.OpSem σM C ``Nat.mul (· * ·) :=
  opSem_mul_of_env (natMulEnv_of_B natMulEnvB_wit)
    (Front.Lcnf.Check.natOK_of_B
      (P0 := ⟨fun _ => none, fun n => if n == ``Nat.zero then some (0, 0) else none, fun _ => none⟩)
      (by decide +kernel))

end Middle.LcnfInit.RootNatMul
