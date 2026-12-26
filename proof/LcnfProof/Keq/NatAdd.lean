import LcnfProof.Keq.SimNat
import LcnfProof.Keq.SimRec
import LcnfProof.Keq.Numeral

/-!
# `Nat.add` on numerals in the kernel semantics

A step towards the `Nat` builtins in the simulation. LCNF calls
`Nat.add` as a builtin; the kernel term is the application of the constant `Nat.add`, which
`SrcEval` evaluates through its compiled pre-definition `Nat.add._unsafe_rec` (`deltaRec`):
`fun x y => Nat.add.match_1 (fun _ _ => Nat) x y (fun a => a) (fun a b => Nat.succ (Nat.add a b))`,
whose matcher is a `Nat.casesOn` on `y`. On numerals (`NatShape`: literals, `Nat.zero`, `Nat.succ`
of a numeral) every value of `Nat.add a b` is a numeral of `numVal a + numVal b`
(`natAdd_numeral`, `srcEval_natAdd`), by induction on `numVal b`; on any arguments whose values
are numerals, this is the premise `AddSem` of the rule `VConv.natAdd` (`addSem_of_env`). The facts about the environment
are those of `NatAddEnv`: the pre-definition and the matcher's unfolding are the terms of core
Lean v4.36 (`preNA`, `matchNA`, printed from the environment), and `Nat.casesOn` is a recognized
`casesOn` of `Nat`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq.NatAdd

/-- The pre-definition of `Nat.add` (`Nat.add._unsafe_rec`, renamed). -/
def preNA : Expr :=
Lean.Expr.lam
  (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2314059840) "_hygCtx") "_hyg") 13)
  (Lean.Expr.const `Nat [])
  (Lean.Expr.lam
    (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2314059840) "_hygCtx") "_hyg") 14)
    (Lean.Expr.const `Nat [])
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.const `Nat.add.match_1 [Lean.Level.succ (Lean.Level.zero)])
              (Lean.Expr.lam
                (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2314059840) "_hygCtx") 13) "Init") "Prelude") 2314059840) "_hygCtx") "_hyg") 32)
                (Lean.Expr.const `Nat [])
                (Lean.Expr.lam
                  (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2314059840) "_hygCtx") 14) "Init") "Prelude") 2314059840) "_hygCtx") "_hyg") 35)
                  (Lean.Expr.const `Nat [])
                  (Lean.Expr.const `Nat [])
                  (Lean.BinderInfo.default))
                (Lean.BinderInfo.default)))
            (Lean.Expr.bvar 1))
          (Lean.Expr.bvar 0))
        (Lean.Expr.lam `a (Lean.Expr.const `Nat []) (Lean.Expr.bvar 0) (Lean.BinderInfo.default)))
      (Lean.Expr.lam
        `a
        (Lean.Expr.const `Nat [])
        (Lean.Expr.lam
          `b
          (Lean.Expr.const `Nat [])
          (Lean.Expr.app
            (Lean.Expr.const `Nat.succ [])
            (Lean.Expr.app (Lean.Expr.app (Lean.Expr.const `Nat.add []) (Lean.Expr.bvar 1)) (Lean.Expr.bvar 0)))
          (Lean.BinderInfo.default))
        (Lean.BinderInfo.default)))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)

/-- The unfolding of `Nat.add.match_1` (level parameter `[u_1]`). -/
def matchRaw : Expr :=
Lean.Expr.lam
  `motive
  (Lean.Expr.forallE
    (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2314059840) "_hygCtx") 13) "Init") "Prelude") 2314059840) "_hygCtx") "_hyg") 32)
    (Lean.Expr.const `Nat [])
    (Lean.Expr.forallE
      (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2314059840) "_hygCtx") 14) "Init") "Prelude") 2314059840) "_hygCtx") "_hyg") 35)
      (Lean.Expr.const `Nat [])
      (Lean.Expr.sort (Lean.Level.param `u_1))
      (Lean.BinderInfo.default))
    (Lean.BinderInfo.default))
  (Lean.Expr.lam
    (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2314059840) "_hygCtx") 13) "Init") "Prelude") 2314059840) "_hygCtx") "_hyg") 32)
    (Lean.Expr.const `Nat [])
    (Lean.Expr.lam
      (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2314059840) "_hygCtx") 14) "Init") "Prelude") 2314059840) "_hygCtx") "_hyg") 35)
      (Lean.Expr.const `Nat [])
      (Lean.Expr.lam
        `h_1
        (Lean.Expr.forallE
          `a
          (Lean.Expr.const `Nat [])
          (Lean.Expr.app (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0)) (Lean.Expr.const `Nat.zero []))
          (Lean.BinderInfo.default))
        (Lean.Expr.lam
          `h_2
          (Lean.Expr.forallE
            `a
            (Lean.Expr.const `Nat [])
            (Lean.Expr.forallE
              `b
              (Lean.Expr.const `Nat [])
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.bvar 5) (Lean.Expr.bvar 1))
                (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
              (Lean.BinderInfo.default))
            (Lean.BinderInfo.default))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.const `Nat.casesOn [Lean.Level.param `u_1])
                  (Lean.Expr.lam
                    `x
                    (Lean.Expr.const `Nat [])
                    (Lean.Expr.app (Lean.Expr.app (Lean.Expr.bvar 5) (Lean.Expr.bvar 4)) (Lean.Expr.bvar 0))
                    (Lean.BinderInfo.default)))
                (Lean.Expr.bvar 2))
              (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 3)))
            (Lean.Expr.lam
              (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@».Init.Prelude 2314059840) "_hygCtx") "_hyg") 58)
              (Lean.Expr.const `Nat [])
              (Lean.Expr.app (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 4)) (Lean.Expr.bvar 0))
              (Lean.BinderInfo.default)))
          (Lean.BinderInfo.default))
        (Lean.BinderInfo.default))
      (Lean.BinderInfo.default))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)

/-- The level `1` of the matcher's motive. -/
def l1 : Level := .succ .zero

/-- The matcher's unfolding at level `1`. -/
def matchNA : Expr := Pure.instLevels [`u_1] [l1] matchRaw

/-- Variables for the parameters `a`, `b` and the field `x` of the `succ` alternative. -/
def pX : FVarId := ⟨`natAdd.x⟩
def pA : FVarId := ⟨`natAdd.a⟩
def pB : FVarId := ⟨`natAdd.b⟩

def E0 : Expr := betaN preNA [.fvar pA, .fvar pB]
def argsM : List Expr :=
  match E0 with | .app (.app (.app (.app (.app _ a) b) c) d) e => [a, b, c, d, e] | _ => []
theorem E0_eq : E0 = mkAppN (.const `Nat.add.match_1 [l1]) argsM.toArray := rfl

def E1 : Expr := betaN matchNA argsM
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
theorem minor0_beta : betaN h1 [.fvar pA] = .fvar pA := rfl
theorem minor1_beta : betaN minor1 [.fvar pX] = mkAppN h2 [.fvar pA, .fvar pX].toArray := rfl

/-- The recursive call on the field. -/
def callR : Expr := mkAppN (.const ``Nat.add []) [.fvar pA, .fvar pX].toArray
theorem E2_eq : betaN h2 [.fvar pA, .fvar pX] = .app (.const ``Nat.succ []) callR := rfl

theorem inst_preNA : Pure.instLevels [] [] preNA = preNA := rfl

/-- Variables and λs evaluate only to themselves under every substitution of results. -/
def fixedShapeB : Expr → Bool
  | .fvar _ | .lam .. => true
  | _ => false

theorem fixedArg_of_shapeB {σ : EvalEnv} {C : Expr → Expr → Prop} {a : Expr}
    (h : fixedShapeB a = true) : FixedArg σ C a := by
  cases a with
  | fvar p => exact fixedArg_fvar p
  | lam n A b bi => exact fixedArg_lam n A b bi
  | _ => simp [fixedShapeB] at h

theorem term_facts : (lamArity preNA == 2 && lamArity matchNA == 5 && argsM.length == 5 &&
    asN.length == 4 && lamArity minor1 == 1 && lamArity h1 == 1 && lamArity h2 == 2 &&
    argsM.all fixedShapeB) = true := by
  decide +kernel

theorem minor1_noX : fvOcc pX minor1 = false := by decide +kernel

/-- The facts about the environment. -/
structure NatAddEnv (σ : EvalEnv) : Prop where
  add : ∃ ci, findDecl σ.decls ``Nat.add = some ci ∧ ci.isDefinition = true ∧
    ci.levelParams = [] ∧ σ.recPre? ci = some preNA
  addCases : σ.casesOn? ``Nat.add = none
  addAtom : σ.isAtom ``Nat.add = false
  mt : ∃ cM bM, σ.unfold? `Nat.add.match_1 = some (cM, bM) ∧
    Pure.instLevels cM.levelParams [l1] bM = matchNA
  casesD : ∃ dv, findDecl σ.decls ``Nat.casesOn = some (.defnInfo dv)
  casesI : ∃ iv, σ.casesOn? ``Nat.casesOn = some iv ∧ iv.name = ``Nat ∧ casesArity iv = 4 ∧
    casesMajor iv = 1 ∧ (casesSortLevel iv [l1]).all (fun l => !EvidentZero l) = true

/-- The decision of `NatAddEnv`. -/
def natAddEnvB (σ : EvalEnv) : Bool :=
  (match findDecl σ.decls ``Nat.add with
    | some ci => ci.isDefinition && ci.levelParams.isEmpty &&
        (match σ.recPre? ci with | some pre => exprEqB pre preNA | none => false)
    | none => false) &&
  (σ.casesOn? ``Nat.add).isNone && !σ.isAtom ``Nat.add &&
  (match σ.unfold? `Nat.add.match_1 with
    | some (cM, bM) => exprEqB (Pure.instLevels cM.levelParams [l1] bM) matchNA
    | none => false) &&
  (match findDecl σ.decls ``Nat.casesOn with | some (.defnInfo _) => true | _ => false) &&
  (match σ.casesOn? ``Nat.casesOn with
    | some iv => iv.name == ``Nat && casesArity iv == 4 && casesMajor iv == 1 &&
        (casesSortLevel iv [l1]).all (fun l => !EvidentZero l)
    | none => false)

theorem natAddEnv_of_B {σ : EvalEnv} (h : natAddEnvB σ = true) : NatAddEnv σ := by
  unfold natAddEnvB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨?_, h2, h3, ?_, ?_, ?_⟩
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
  · split at h5
    · rename_i dv hf; exact ⟨dv, hf⟩
    · cases h5
  · split at h6
    · rename_i iv hc
      simp only [Bool.and_eq_true, beq_iff_eq] at h6
      exact ⟨iv, hc, h6.1.1.1, h6.1.1.2, h6.1.2, h6.2⟩
    · cases h6

section
variable {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}

/-- The numerals `x`, `a`, `b` for the field and the two parameters. -/
def θ3 (x a b : Expr) : List (FVarId × Expr) := [(pX, x), (pA, a), (pB, b)]

theorem res3 (hN : NatOK σ P) {x a b : Expr} (hx : NatShape x) (ha : NatShape a)
    (hb : NatShape b) : ResSubst σ C (θ3 x a b) := by
  intro p e h
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hpr
  simp only [θ3, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact numeral_res hN hx
  · exact numeral_res hN ha
  · exact numeral_res hN hb

theorem subst3_3 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar pX) = x := substF_fvar_some rfl
theorem subst3_1 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar pA) = a := substF_fvar_some rfl
theorem subst3_2 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar pB) = b := substF_fvar_some rfl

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

/-- `Nat.add` on any arguments: their values, and the pre-definition applied to them. -/
theorem natAdd_inv (hσ : NatAddEnv σ) {a b v : Expr}
    (h : SrcEval σ C (mkAppN (.const ``Nat.add []) [a, b].toArray) v) :
    ∃ va vb, SrcEval σ C a va ∧ SrcEval σ C b vb ∧
      SrcEval σ C (mkAppN preNA [va, vb].toArray) v := by
  obtain ⟨ci, hf, hdef, hlp, hpre⟩ := hσ.add
  have hfacts := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hfacts
  obtain ⟨⟨⟨⟨⟨⟨⟨hA2, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfacts
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_deltaRec_inv hf hdef hσ.addCases hσ.addAtom hpre
    (by rw [hA2]; rfl) h
  rw [hlp, inst_preNA] at hv
  match vs, hl with
  | [va, vb], _ => exact ⟨va, vb, hargs 0 _ _ rfl rfl, hargs 1 _ _ rfl rfl, hv⟩

/-- The pre-definition of `Nat.add` at numerals `a`, `b` evaluates as the `Nat.casesOn` of its
matcher. -/
theorem natAdd_unfold_pre (hσ : NatAddEnv σ) (hN : NatOK σ P) {a b v : Expr} (ha : NatShape a)
    (hb : NatShape b) (hv : SrcEval σ C (mkAppN preNA [a, b].toArray) v) :
    SrcEval σ C (mkAppN (.const ``Nat.casesOn [l1]) (asN.map (substF (θ3 a a b) 0)).toArray)
      v := by
  obtain ⟨cM, bM, hu, hbM⟩ := hσ.mt
  have hfacts := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hfacts
  obtain ⟨⟨⟨⟨⟨⟨⟨hA2, hM5⟩, hlM⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfacts
  have h1 := srcEval_betaN (M := preNA) [a, b] (by rw [hA2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed hN ha
      · exact numeral_fixed hN hb) v hv
  have hab : [a, b] = [Expr.fvar pA, .fvar pB].map (substF (θ3 a a b) 0) := by
    simp [subst3_1, subst3_2]
  rw [hab, ← substF_closed (M := preNA) (fun q => rfl) (θ3 a a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hA2]; decide)] at h1
  change SrcEval σ C (substF (θ3 a a b) 0 E0) v at h1
  rw [E0_eq, substF_mkAppN, substF_const] at h1
  obtain ⟨vs', hl', hargs', hv'⟩ := srcEval_app_delta hu _ (by rw [hbM, hM5]; simp [hlM]) v h1
  have hvs' : vs' = argsM.map (substF (θ3 a a b) 0) := eq_of_fixed (fun e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact fixed3 hN ha ha hb e0 he0) hl' hargs'
  subst hvs'
  rw [hbM, ← substF_closed (M := matchNA) (fun q => rfl) (θ3 a a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hM5, hlM])] at hv'
  change SrcEval σ C (substF (θ3 a a b) 0 E1) v at hv'
  rw [E1_eq, substF_mkAppN, substF_const] at hv'
  exact hv'

/-- `Nat.add a b` at numerals evaluates as the `Nat.casesOn` of its matcher at `a`, `b`. -/
theorem natAdd_unfold (hσ : NatAddEnv σ) (hN : NatOK σ P) {a b v : Expr} (ha : NatShape a)
    (hb : NatShape b) (h : SrcEval σ C (mkAppN (.const ``Nat.add []) [a, b].toArray) v) :
    SrcEval σ C (mkAppN (.const ``Nat.casesOn [l1]) (asN.map (substF (θ3 a a b) 0)).toArray)
      v := by
  obtain ⟨va, vb, hva, hvb, hv⟩ := natAdd_inv hσ h
  rw [numeral_fixed hN ha _ hva, numeral_fixed hN hb _ hvb] at hv
  exact natAdd_unfold_pre hσ hN ha hb hv

/-- The `succ` alternative at a numeral field `x`: `Nat.succ` of `Nat.add a x`. -/
theorem natAdd_step (hN : NatOK σ P) {x y a b v : Expr} (hx : NatShape x) (ha : NatShape a)
    (h : SrcEval σ C (.app (substF (θ3 y a b) 0 minor1) x) v) :
    ∃ v', v = .app (.const ``Nat.succ []) v' ∧
      SrcEval σ C (mkAppN (.const ``Nat.add []) [a, x].toArray) v' := by
  have hfacts := term_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at hfacts
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hl1⟩, -⟩, hlh2⟩, -⟩ := hfacts
  obtain ⟨cv, hc, hp, hf⟩ := hN.succ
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
  change SrcEval σ C (.app (.const ``Nat.succ []) (substF (θ3 x a b) 0 callR)) v at h2'
  simp only [callR, substF_mkAppN, substF_const, List.map_cons, List.map_nil, subst3_3,
    subst3_1] at h2'
  have h3 : SrcEval σ C (mkAppN (.const ``Nat.succ []) [mkAppN (.const ``Nat.add [])
      [a, x].toArray].toArray) v := h2'
  obtain ⟨vs, hl, hargs, rfl⟩ := srcEval_ctor_inv (as := [_]) hc hN.succCases
    (by simp [hp, hf]) h3
  match vs, hl with
  | [v'], _ => exact ⟨v', rfl, hargs 0 _ _ rfl rfl⟩

/-- The `Nat.casesOn` of the matcher at numerals, given the result for smaller second
arguments. -/
theorem natAdd_cases (hσ : NatAddEnv σ) (hN : NatOK σ P) (n : Nat)
    (ih : ∀ m < n, ∀ (a b : Expr), numVal b = m → NatShape a → NatShape b →
      ∀ v, SrcEval σ C (mkAppN (.const ``Nat.add []) [a, b].toArray) v →
        NatShape v ∧ numVal v = numVal a + m)
    (a b : Expr) (hn : numVal b = n) (ha : NatShape a) (hb : NatShape b) (v : Expr)
    (hv : SrcEval σ C (mkAppN (.const ``Nat.casesOn [l1])
      (asN.map (substF (θ3 a a b) 0)).toArray) v) :
    NatShape v ∧ numVal v = numVal a + n := by
  obtain ⟨dv, hfN⟩ := hσ.casesD
  obtain ⟨iv, hcsN, hnN, hlN', hmN, hsN⟩ := hσ.casesI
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
      SrcEval σ C alt v → n = 0 → NatShape v ∧ numVal v = numVal a + n := by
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
      ← substF_betaN_gen _ _ _ (by rw [hlh1]; decide), minor0_beta, subst3_1] at hb1
    rw [numeral_fixed hN ha _ hb1, hn0]
    exact ⟨ha, rfl⟩
  -- the `succ` alternative at the field `x`
  have hsucc : ∀ x alt, NatShape x → numVal x + 1 = n →
      (asN.map (substF (θ3 a a mv) 0))[1 + 2]? = some alt →
      SrcEval σ C (.app alt x) v → NatShape v ∧ numVal v = numVal a + n := by
    intro x alt hx hxn halt hev
    rw [List.getElem?_map, asN_succ] at halt
    cases halt
    obtain ⟨v', rfl, hv'⟩ := natAdd_step hN hx ha hev
    obtain ⟨hs, hval⟩ := ih (numVal x) (by omega) a x rfl ha hx v' hv'
    refine ⟨.succ hs, ?_⟩
    simp only [numVal, hval]
    omega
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

/-- **`Nat.add` on numerals evaluates only to the numeral of the sum.** -/
theorem natAdd_numeral (hσ : NatAddEnv σ) (hN : NatOK σ P) :
    ∀ (n : Nat) (a b : Expr), numVal b = n → NatShape a → NatShape b →
      ∀ v, SrcEval σ C (mkAppN (.const ``Nat.add []) [a, b].toArray) v →
        NatShape v ∧ numVal v = numVal a + n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn ha hb v h
  exact natAdd_cases hσ hN n ih a b hn ha hb v (natAdd_unfold hσ hN ha hb h)

/-- A numeral is related to its number. -/
theorem vrel_of_shape : ∀ {v : Expr}, NatShape v → VRel σ v (.nat (numVal v))
  | _, .lit n => .lit n
  | _, .zero => .zero
  | _, .succ h => .succ (vrel_of_shape h)

/-- **`Nat.add` on numerals in the kernel semantics**: every value is related to the sum. -/
theorem srcEval_natAdd (hσ : NatAddEnv σ) (hN : NatOK σ P) {a b v : Expr} (ha : NatShape a)
    (hb : NatShape b) (h : SrcEval σ C (mkAppN (.const ``Nat.add []) [a, b].toArray) v) :
    VRel σ v (.nat (numVal a + numVal b)) := by
  obtain ⟨hs, hval⟩ := natAdd_numeral hσ hN _ a b rfl ha hb v h
  rw [← hval]
  exact vrel_of_shape hs

/-- The number of a numeral related to a number. -/
theorem vrel_numVal' : ∀ {s : Expr} {w : Val}, VRel σ s w → ∀ n, w = .nat n → numVal s = n
  | _, _, .lit _, _, hw => by cases hw; rfl
  | _, _, .zero, _, hw => by cases hw; rfl
  | _, _, .succ h, _, hw => by cases hw; simp [numVal, vrel_numVal' h _ rfl]
  | _, _, .ctor .., _, hw => by cases hw
  | _, _, .erased _, _, hw => by cases hw

/-- **The premise `AddSem` of `VConv.natAdd`**, from the decided facts about `σ`. -/
theorem addSem_of_env (hσ : NatAddEnv σ) (hN : NatOK σ P) : AddSem σ C := by
  intro a b v h
  obtain ⟨va, vb, hva, hvb, hv⟩ := natAdd_inv hσ h
  refine ⟨va, vb, hva, hvb, fun m n hm hn => ?_⟩
  have hsa := natShape_of_vrel va hm
  have hsb := natShape_of_vrel vb hn
  obtain ⟨hs, hval⟩ := natAdd_cases hσ hN _ (fun k _ => natAdd_numeral hσ hN k) va vb rfl hsa hsb v
    (natAdd_unfold_pre hσ hN hsa hsb hv)
  rw [vrel_numVal' hm m rfl, vrel_numVal' hn n rfl] at hval
  rw [← hval]
  exact vrel_of_shape hs

end

end LcnfProof.Keq.NatAdd
