import LcnfProof.Init.NatBrecB
import Middle.LcnfInit.RootNatSubB
import Middle.LcnfInit.RootNatMul
import LcnfProof.Init.RecPreSat

/-!
# `Nat.mul` through its kernel definition (`Nat.brecOn`)

`RootNatSubB.lean` for `Nat.mul`: without a pre-definition `Nat.mul` unfolds to
`fun x y => Nat.brecOn y Nat.mul._f x`; the matcher of `Nat.mul._f` is `Nat.mul.match_1`, its zero
alternative the numeral `0` (`fun _ _ => OfNat.ofNat Nat 0 _`, `srcEval_ofNat`) and
its successor alternative `Nat.add (f.1 a) a`, whose semantics is `addSem_of_brec`
(`Nat.add` through its own `Nat.brecOn`). On numerals every value of `Nat.mul a b` is the numeral
of `numVal a * numVal b` (`natMulK_numeral`); on any arguments whose values are numerals this is
`OpSem σ C Nat.mul (· * ·)` (`opSem_mul_of_brec`), and with it `Nat.mul` as a value
(`lrel_natMul_of_brec`) and the kernel term of `a * b` (`hmul_of_brec`), every premise decided
(witness `hmul_wit`).
-/

open Lean EraseProof Erasure

namespace Middle.LcnfInit.RootNatMulB

open LcnfProof LcnfProof.Keq LcnfProof.Keq.NatAdd LcnfProof.Init.DeltaInv LcnfProof.Init
open Middle.LcnfInit.RootNatSub (matchNM)

/-- The value of `Nat.mul` (Lean v4.36, printed from the environment). -/
def mulRaw : Expr :=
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
            (Lean.Expr.const `Nat.brecOn [Lean.Level.succ (Lean.Level.zero)])
            (Lean.Expr.lam
              (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 14)
              (Lean.Expr.const `Nat [])
              (Lean.Expr.forallE
                (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 13)
                (Lean.Expr.const `Nat [])
                (Lean.Expr.const `Nat [])
                (Lean.BinderInfo.default))
              (Lean.BinderInfo.default)))
          (Lean.Expr.bvar 0))
        (Lean.Expr.const `Nat.mul._f []))
      (Lean.Expr.bvar 1))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)

/-- The value of `Nat.mul._f` (Lean v4.36, printed from the environment). -/
def fMRaw : Expr :=
Lean.Expr.lam
  (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 14)
  (Lean.Expr.const `Nat [])
  (Lean.Expr.lam
    `f
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.const `Nat.below [Lean.Level.succ (Lean.Level.zero)])
        (Lean.Expr.lam
          (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 14)
          (Lean.Expr.const `Nat [])
          (Lean.Expr.forallE
            (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 13)
            (Lean.Expr.const `Nat [])
            (Lean.Expr.const `Nat [])
            (Lean.BinderInfo.default))
          (Lean.BinderInfo.default)))
      (Lean.Expr.bvar 0))
    (Lean.Expr.lam
      (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 13)
      (Lean.Expr.const `Nat [])
      (Lean.Expr.app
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
                      (Lean.Expr.forallE
                        (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 63)
                        (Lean.Expr.app
                          (Lean.Expr.app
                            (Lean.Expr.const `Nat.below [Lean.Level.succ (Lean.Level.zero)])
                            (Lean.Expr.lam
                              (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 14)
                              (Lean.Expr.const `Nat [])
                              (Lean.Expr.forallE
                                (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 13)
                                (Lean.Expr.const `Nat [])
                                (Lean.Expr.const `Nat [])
                                (Lean.BinderInfo.default))
                              (Lean.BinderInfo.default)))
                          (Lean.Expr.bvar 0))
                        (Lean.Expr.const `Nat [])
                        (Lean.BinderInfo.default))
                      (Lean.BinderInfo.default))
                    (Lean.BinderInfo.default)))
                (Lean.Expr.bvar 0))
              (Lean.Expr.bvar 2))
            (Lean.Expr.lam
              (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 41)
              (Lean.Expr.const `Nat [])
              (Lean.Expr.lam
                (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 63)
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.const `Nat.below [Lean.Level.succ (Lean.Level.zero)])
                    (Lean.Expr.lam
                      (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 14)
                      (Lean.Expr.const `Nat [])
                      (Lean.Expr.forallE
                        (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 13)
                        (Lean.Expr.const `Nat [])
                        (Lean.Expr.const `Nat [])
                        (Lean.BinderInfo.default))
                      (Lean.BinderInfo.default)))
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero])
                        (Lean.Expr.const `Nat []))
                      (Lean.Expr.lit (Lean.Literal.natVal 0)))
                    (Lean.Expr.app
                      (Lean.Expr.const `instOfNatNat [])
                      (Lean.Expr.lit (Lean.Literal.natVal 0)))))
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero])
                      (Lean.Expr.const `Nat []))
                    (Lean.Expr.lit (Lean.Literal.natVal 0)))
                  (Lean.Expr.app
                    (Lean.Expr.const `instOfNatNat [])
                    (Lean.Expr.lit (Lean.Literal.natVal 0))))
                (Lean.BinderInfo.default))
              (Lean.BinderInfo.default)))
          (Lean.Expr.lam
            `a
            (Lean.Expr.const `Nat [])
            (Lean.Expr.lam
              `b
              (Lean.Expr.const `Nat [])
              (Lean.Expr.lam
                (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 63)
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.const `Nat.below [Lean.Level.succ (Lean.Level.zero)])
                    (Lean.Expr.lam
                      (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 14)
                      (Lean.Expr.const `Nat [])
                      (Lean.Expr.forallE
                        (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Init.Prelude 2075127268) "_hygCtx") "_hyg") 13)
                        (Lean.Expr.const `Nat [])
                        (Lean.Expr.const `Nat [])
                        (Lean.BinderInfo.default))
                      (Lean.BinderInfo.default)))
                  (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.const `Nat.add [])
                    (Lean.Expr.app (Lean.Expr.proj `PProd 0 (Lean.Expr.bvar 0)) (Lean.Expr.bvar 2)))
                  (Lean.Expr.bvar 2))
                (Lean.BinderInfo.default))
              (Lean.BinderInfo.default))
            (Lean.BinderInfo.default)))
        (Lean.Expr.bvar 1))
      (Lean.BinderInfo.default))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)

def brecI : Expr := LcnfProof.Init.NatBrec.brecI
def goI : Expr := LcnfProof.Init.NatBrec.goI

def pA : FVarId := ⟨`natMulB.a⟩
def pB : FVarId := ⟨`natMulB.b⟩
def pF : FVarId := ⟨`natMulB.f⟩
def pM : FVarId := ⟨`natMulB.m⟩

def pX : FVarId := ⟨`natMulB.x⟩
def pT : FVarId := ⟨`natMulB.t⟩
/-- `Nat.mul._f x t a` at variables. -/
def FA : Expr := betaN fMRaw [.fvar pX, .fvar pT, .fvar pA]
def M2 : Expr := FA.getAppArgs[0]!
def H1 : Expr := FA.getAppArgs[3]!
def H2 : Expr := FA.getAppArgs[4]!
theorem FA_eq : FA = mkAppN (.const `Nat.mul.match_1 [l1]) [M2, .fvar pA, .fvar pX, H1, H2, .fvar pT].toArray := by
  rfl
/-- The matcher at variables. -/
def CA : Expr := betaN matchNM [M2, .fvar pA, .fvar pX, H1, H2]
def MC : Expr := CA.getAppArgs[0]!
def LS : Expr := CA.getAppArgs[3]!
theorem CA_eq : CA = mkAppN (.const ``Nat.casesOn [l1]) [MC, .fvar pX, .app H1 (.fvar pA), LS].toArray := by
  rfl

theorem H1_eq : ∃ n A n' A' bi bi', H1 = .lam n A (.lam n' A' (ofNatTerm 0) bi') bi := ⟨_, _, _, _, _, _, rfl⟩
theorem LS_eq : ∃ n A bi, LS = .lam n A (.app (.app H2 (.fvar pA)) (.bvar 0)) bi := ⟨_, _, _, rfl⟩
theorem H2_eq : ∃ n A n' A' n'' A'' bi bi' bi'', H2 = .lam n A (.lam n' A' (.lam n'' A''
    (.app (.app (.const ``Nat.add []) (.app (.proj ``PProd 0 (.bvar 0)) (.bvar 2))) (.bvar 2)) bi'') bi') bi :=
  ⟨_, _, _, _, _, _, _, _, _, rfl⟩

section
variable {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}

/-- A function of the table: its value at a numeral `a` is the numeral `a * n`. -/
def PG (σ : EvalEnv) (C : Expr → Expr → Prop) (g : Expr) (n : Nat) : Prop :=
  ∃ nm A body bi, g = .lam nm A body bi ∧ ∀ a w, NatShape a →
    SrcEval σ C (body.instantiate1' a) w → NatShape w ∧ numVal w = numVal a * n

/-- A table of `Nat.brecOn` at `n`: a pair whose first component is a function of `PG`. -/
def Tab (σ : EvalEnv) (C : Expr → Expr → Prop) (m : Expr) (n : Nat) : Prop :=
  ∃ us A B g t, m = mkAppN (.const ``PProd.mk us) [A, B, g, t].toArray ∧ PG σ C g n

/-- The facts about the environment. -/
structure BrecEnv (σ : EvalEnv) : Prop where
  mt : ∃ cM bM, σ.unfold? `Nat.mul.match_1 = some (cM, bM) ∧
    Pure.instLevels cM.levelParams [l1] bM = matchNM
  casesD : ∃ dv, findDecl σ.decls ``Nat.casesOn = some (.defnInfo dv)
  casesI : ∃ iv, σ.casesOn? ``Nat.casesOn = some iv ∧ iv.name = ``Nat ∧ casesArity iv = 4 ∧
    casesMajor iv = 1 ∧ (casesSortLevel iv [l1]).all (fun l => !EvidentZero l) = true
  pmk : ∃ cv, findDecl σ.decls ``PProd.mk = some (.ctorInfo cv) ∧ cv.numParams = 2 ∧
    cv.numFields = 2
  pmkC : σ.casesOn? ``PProd.mk = none
  propP : σ.propInd ``PProd = false
  natRec : ∃ rv, findDecl σ.decls ``Nat.rec = some (.recInfo rv) ∧ rv.all = [``Nat] ∧
    rv.numParams = 0 ∧ rv.numMotives = 1 ∧ rv.numMinors = 2 ∧ rv.numIndices = 0 ∧
    ∀ ivs cvs motives minors, σ.recBlock? rv = some (ivs, cvs) →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      minors.map (fun mi => mi.ihs.map (·.field)) = [[], [0]]
  recC : σ.casesOn? ``Nat.rec = none
  natNN : ∀ iv₀, σ.indOf? ``Nat = some iv₀ → iv₀.numNested = 0
  punit : ∃ cv, findDecl σ.decls ``PUnit.unit = some (.ctorInfo cv) ∧ cv.numParams = 0 ∧
    cv.numFields = 0
  punitC : σ.casesOn? ``PUnit.unit = none
  uMul : ∃ ci e, σ.unfold? ``Nat.mul = some (ci, e) ∧ Pure.instLevels ci.levelParams [] e = mulRaw
  uBrec : ∃ ci e, σ.unfold? ``Nat.brecOn = some (ci, e) ∧ Pure.instLevels ci.levelParams [l1] e = brecI
  uGo : ∃ ci e, σ.unfold? `Nat.brecOn.go = some (ci, e) ∧ Pure.instLevels ci.levelParams [l1] e = goI
  uF : ∃ ci e, σ.unfold? `Nat.mul._f = some (ci, e) ∧ Pure.instLevels ci.levelParams [] e = fMRaw
  addB : LcnfProof.Init.NatBrec.BrecEnv σ
  ofNat : OfNatEnv σ

theorem fixed_lam {n : Name} {A b : Expr} {bi : BinderInfo} : SimIota.Fixed σ C (.lam n A b bi) :=
  fun _ h => Keq.srcEval_lam_inv h

/-- The first component of a table. -/
theorem tab_fst (hσ : BrecEnv σ) {t g F' : Expr} {us : List Level} {A B t' : Expr}
    (ht : SimIota.Fixed σ C t) (htm : t = mkAppN (.const ``PProd.mk us) [A, B, g, t'].toArray)
    (h : SrcEval σ C (.proj ``PProd 0 t) F') : F' = g := by
  obtain ⟨m, fs, hm, hcv, hfs⟩ := Keq.srcEval_proj_inv hσ.propP h
  rw [ht m hm] at hcv
  obtain ⟨K, us', cv, ps, hK, -, -, hpl, -, heq⟩ := hcv
  rw [htm] at heq
  obtain ⟨rfl, -, hl⟩ := SimIota.mkAppN_inj heq
  obtain ⟨cv', hcv', hp, -⟩ := hσ.pmk
  rw [hcv'] at hK; cases hK
  rw [hp] at hpl
  match ps, hpl with
  | [p0, p1], _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
    obtain ⟨-, -, rfl, -⟩ := hl
    simp at hfs; exact hfs.symm

/-- The `zero` alternative at `a`: the function `fun _ => 0`. -/
theorem alt0 (hN : NatOK σ P) {a f' : Expr} (ha : NatShape a) (h : SrcEval σ C (.app H1 a) f') :
    ∃ n A bi, f' = .lam n A (ofNatTerm 0) bi := by
  obtain ⟨n, A, n', A', bi, bi', hH⟩ := H1_eq
  rw [hH] at h
  obtain ⟨a', ha', hb⟩ := Keq.srcEval_app_lam_inv h
  rw [numeral_fixed hN ha _ ha'] at hb
  simp only [Expr.instantiate1', ofNatTerm, mkAppN, Array.foldl] at hb
  exact ⟨_, _, _, by rw [Keq.srcEval_lam_inv hb]; rfl⟩

/-- The `succ` alternative at `a` and the field `y`: the function `fun t => Nat.add (t.1 a) a`. -/
theorem alt1 (hN : NatOK σ P) {a y f' : Expr} (ha : NatShape a) (hy : NatShape y)
    (h : SrcEval σ C (.app (.app H2 a) y) f') :
    ∃ n A bi, f' = .lam n A (.app (.app (.const ``Nat.add []) (.app (.proj ``PProd 0 (.bvar 0)) a)) a) bi := by
  obtain ⟨n, A, n', A', n'', A'', bi, bi', bi'', hH⟩ := H2_eq
  rw [hH] at h
  obtain ⟨y', hy', hb⟩ := EraseProof.Nest.srcEval_app_inv (fun _ _ h => by cases h)
    (fun F' hF' => by
      obtain ⟨a', ha', hb'⟩ := Keq.srcEval_app_lam_inv hF'
      rw [numeral_fixed hN ha _ ha'] at hb'
      simp only [Expr.instantiate1'] at hb'
      exact Keq.srcEval_lam_inv hb') h
  rw [numeral_fixed hN hy _ hy'] at hb
  simp only [Expr.instantiate1', ite_false, ite_true, lift_numeral ha,
    inst_numeral ha, show ¬ (2 < 2) from by omega] at hb
  exact ⟨_, _, _, Keq.srcEval_lam_inv hb⟩

/-- The end of the `zero` alternative: the value is `0`. -/
theorem fin0 (hσ : BrecEnv σ) {t' f' w : Expr} {n : Name} {A : Expr} {bi : BinderInfo}
    (hf : f' = .lam n A (ofNatTerm 0) bi)
    (hcase : (∃ n A body bi, f' = .lam n A body bi ∧ SrcEval σ C (body.instantiate1' t') w) ∨
      (¬ BlocksCong σ f' ∧ w = .app f' t')) : w = .lit (.natVal 0) := by
  rcases hcase with ⟨n2, A2, body, bi2, hL, hb⟩ | ⟨hblk, -⟩
  · rw [hf] at hL; cases hL
    have he : (ofNatTerm 0).instantiate1' t' = ofNatTerm 0 := by
      simp [ofNatTerm, Expr.instantiate1', mkAppN, mkApp]
    rw [he] at hb
    exact srcEval_ofNat hσ.ofNat hb
  · rw [hf] at hblk; exact absurd trivial hblk

/-- The end of the `succ` alternative: `Nat.add` of the value of the table at `a` and `a`. -/
theorem fin1 (hσ : BrecEnv σ) (hN : NatOK σ P) {a t t' f' w : Expr} {n : Name} {A : Expr}
    {bi : BinderInfo} {k : Nat} (ha : NatShape a) (htf : SimIota.Fixed σ C t) (htt : SrcEval σ C t t')
    (htab : Tab σ C t k)
    (hf : f' = .lam n A (.app (.app (.const ``Nat.add []) (.app (.proj ``PProd 0 (.bvar 0)) a)) a) bi)
    (hcase : (∃ n A body bi, f' = .lam n A body bi ∧ SrcEval σ C (body.instantiate1' t') w) ∨
      (¬ BlocksCong σ f' ∧ w = .app f' t')) : NatShape w ∧ numVal w = numVal a * (k + 1) := by
  rw [htf t' htt] at hcase
  rcases hcase with ⟨n2, A2, body, bi2, hL, hb⟩ | ⟨hblk, -⟩
  · rw [hf] at hL; cases hL
    simp only [Expr.instantiate1', Nat.lt_irrefl, ite_false, ite_true, Keq.liftLooseBVars'_zero,
      inst_numeral ha] at hb
    have hb2 : SrcEval σ C (mkAppN (.const ``Nat.add []) [.app (.proj ``PProd 0 t) a, a].toArray) w := hb
    obtain ⟨va, vb, hva, hvb, hrel⟩ := LcnfProof.Init.NatBrec.addSem_of_brec hσ.addB hN _ _ _ hb2
    obtain ⟨us, A0, B0, g, t2, htm, nm, Ag, body, big, hg, hP⟩ := htab
    obtain ⟨a', ha', hb'⟩ := EraseProof.Nest.srcEval_app_inv (fun _ _ h => by cases h)
      (fun F' hF' => (tab_fst hσ htf htm hF').trans hg) hva
    rw [numeral_fixed hN ha _ ha'] at hb'
    obtain ⟨hs, hval⟩ := hP a va ha hb'
    rw [numeral_fixed hN ha _ hvb] at hrel
    have hw := hrel (numVal va) (numVal a) (vrel_of_shape hs) (vrel_of_shape ha)
    refine ⟨natShape_of_vrel' hw _ rfl, ?_⟩
    rw [vrel_numVal' hw _ rfl, hval, Nat.mul_succ]
  · rw [hf] at hblk; exact absurd trivial hblk

/-- **`Nat.mul._f x t a`**: the numeral `a * x`, when `t` is the table at `x - 1`. -/
theorem fStep (hσ : BrecEnv σ) (hN : NatOK σ P) {x t a w : Expr} (hx : NatShape x)
    (ha : NatShape a) (htf : SimIota.Fixed σ C t) (htab : ∀ k, numVal x = k + 1 → Tab σ C t k)
    (h : SrcEval σ C (substF [(pX, x), (pT, t), (pA, a)] 0 FA) w) :
    NatShape w ∧ numVal w = numVal a * numVal x := by
  have hM2 : ∀ q, fvOcc q M2 = false := fun q => rfl
  have hH1 : ∀ q, fvOcc q H1 = false := fun q => rfl
  have hH2 : ∀ q, fvOcc q H2 = false := fun q => rfl
  rw [FA_eq, substF_mkAppN, substF_const] at h
  simp only [List.map, substF_closed hM2, substF_closed hH1, substF_closed hH2] at h
  rw [substF_fvar_some (a := a) rfl, substF_fvar_some (a := x) rfl,
    substF_fvar_some (a := t) rfl] at h
  change SrcEval σ C (.app (mkAppN (.const `Nat.mul.match_1 [l1]) [M2, a, x, H1, H2].toArray) t) w at h
  obtain ⟨cM, bM, hu, hbM⟩ := hσ.mt
  obtain ⟨vs, f', t', hl, hargs, hf, ht', hcase⟩ := srcEval_unfold_over_inv hu (by rw [hbM]; rfl) h
  have hvs : vs = [M2, a, x, H1, H2] := eq_of_fixed (fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact fixed_lam
    · exact numeral_fixed hN ha
    · exact numeral_fixed hN hx
    · obtain ⟨_, _, _, _, _, _, hH⟩ := H1_eq; rw [hH]; exact fixed_lam
    · obtain ⟨_, _, _, _, _, _, _, _, _, hH⟩ := H2_eq; rw [hH]; exact fixed_lam) hl hargs
  subst hvs
  rw [hbM] at hf
  have hvs' : [M2, a, x, H1, H2] = [M2, .fvar pA, .fvar pX, H1, H2].map
      (substF [(pX, x), (pT, t), (pA, a)] 0) := by
    simp only [List.map, substF_closed hM2, substF_closed hH1, substF_closed hH2]
    rw [substF_fvar_some (a := a) rfl, substF_fvar_some (a := x) rfl]
  rw [hvs', ← substF_closed (M := matchNM) (fun q => rfl) [(pX, x), (pT, t), (pA, a)] 0,
    ← substF_betaN_gen _ _ _ (by decide)] at hf
  change SrcEval σ C (substF [(pX, x), (pT, t), (pA, a)] 0 CA) f' at hf
  rw [CA_eq, substF_mkAppN, substF_const] at hf
  obtain ⟨nS, AS, biS, hLS⟩ := LS_eq
  have hLS' : substF [(pX, x), (pT, t), (pA, a)] 0 LS =
      .lam nS (substF [(pX, x), (pT, t), (pA, a)] 0 AS) (.app (.app H2 a) (.bvar 0)) biS := by
    rw [hLS]
    simp only [substF, substF_closed hH2]
    rw [show sfind [(pX, x), (pT, t), (pA, a)] pA = some a from rfl]
    simp only [lift_numeral ha]
  have hA1 : substF [(pX, x), (pT, t), (pA, a)] 0 (.app H1 (.fvar pA)) = .app H1 a := by
    show Expr.app (substF _ 0 H1) (substF _ 0 (.fvar pA)) = _
    rw [substF_closed hH1, substF_fvar_some (a := a) rfl]
  simp only [List.map, hLS', hA1] at hf
  rw [substF_fvar_some (a := x) rfl] at hf
  obtain ⟨dv, hfN⟩ := hσ.casesD
  obtain ⟨iv, hcsN, hnN, hlN', hmN, hsN⟩ := hσ.casesI
  obtain ⟨m, mv, hm, hmv, hc3⟩ := srcEval_natCases_inv hfN hcsN (by rw [hlN']; rfl) hnN
    (fun l hl => by rw [hl] at hsN; simpa using hsN) hf
  rw [hmN] at hm hc3
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hm
  subst hm
  have hmx := numeral_fixed hN hx _ hmv
  subst hmx
  -- the `succ` alternative at a numeral field `y`
  have hL2 : AbsFV.LBV 0 H2 := HAddInv.lbv_of_B (by decide)
  have hsucc : ∀ y, NatShape y → numVal y + 1 = numVal mv →
      SrcEval σ C (.app (.lam nS (substF [(pX, mv), (pT, t), (pA, a)] 0 AS)
        (.app (.app H2 a) (.bvar 0)) biS) y) f' →
      NatShape w ∧ numVal w = numVal a * numVal mv := by
    intro y hy hyn hev
    obtain ⟨y', hy', hb⟩ := Keq.srcEval_app_lam_inv hev
    rw [numeral_fixed hN hy _ hy'] at hb
    rw [show ((Expr.app (.app H2 a) (.bvar 0)).instantiate1' y) = .app (.app H2 a) y from by
      simp only [Expr.instantiate1', inst_numeral ha, RelInst.inst_closed y (AbsFV.LBV.mono hL2 (Nat.zero_le 0)),
        Nat.lt_irrefl, ite_false, ite_true, Keq.liftLooseBVars'_zero]] at hb
    obtain ⟨n1, A1, bi1, hf1⟩ := alt1 hN ha hy hb
    have := fin1 hσ hN ha htf ht' (htab (numVal y) hyn.symm) hf1 hcase
    rw [← hyn]; exact this
  have hzero : numVal mv = 0 → SrcEval σ C (.app H1 a) f' →
      NatShape w ∧ numVal w = numVal a * numVal mv := by
    intro h0 hev
    obtain ⟨n0, A0, bi0, hf0⟩ := alt0 hN ha hev
    rw [fin0 hσ hf0 hcase, h0]
    exact ⟨.lit 0, by simp [numVal]⟩
  rcases hc3 with ⟨rfl, alt, halt, hev⟩ | ⟨k, rfl, alt, halt, hev⟩ | ⟨i, fs, alt, hcv, halt, hev⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at halt
    subst halt
    exact hzero rfl hev
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at halt
    subst halt
    exact hsucc _ (.lit k) rfl hev
  · obtain ⟨c, us, cv, ps, hc, -, hi, hps, hfs, hmv'⟩ := hcv
    cases hx with
    | lit k =>
      exact absurd hmv' (mkAppN_const_ne (fun _ _ h => by cases h))
    | zero =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := []) hmv'
      rw [hN.zeroIdx _ hc] at hi; subst hi
      have hf0 : fs = [] := by
        have := congrArg List.length hpf; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hf0
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at halt
      subst halt
      exact hzero rfl hev
    | @succ _ y hy =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := [y]) hmv'
      obtain ⟨cv1, hc1, hp1, -⟩ := hN.succ
      have := hc.symm.trans hc1; cases this
      rw [hN.succIdx _ hc] at hi; subst hi
      have hp0 : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hps, hp1])
      subst hp0
      simp only [List.nil_append] at hpf
      subst hpf
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at halt
      subst halt
      exact hsucc y hy rfl hev

/-! ## The recursor of `Nat.brecOn.go` -/

def pY : FVarId := ⟨`natMulB.y⟩
/-- `Nat.brecOn.go M b F` at variables. -/
def GoB : Expr := betaN goI [.fvar pM, .fvar pB, .fvar pF]
def recLv : List Level := [.max (.succ .zero) (.succ .zero)]
def MR0 : Expr := GoB.getAppArgs[0]!
def Z0 : Expr := GoB.getAppArgs[1]!
def S0 : Expr := GoB.getAppArgs[2]!
theorem GoB_eq : GoB = mkAppN (.const ``Nat.rec recLv) [MR0, Z0, S0, .fvar pB].toArray := by rfl
/-- The `succ` minor at variables. -/
def SB : Expr := betaN S0 [.fvar pY, .fvar pT]
def SA : Expr := SB.getAppArgs[0]!
def SBB : Expr := SB.getAppArgs[1]!
def pmkLv : List Level := [.succ .zero, .max (.succ .zero) (.succ .zero)]
theorem SB_eq : SB = mkAppN (.const ``PProd.mk pmkLv)
    [SA, SBB, .app (.app (.fvar pF) (.app (.const ``Nat.succ []) (.fvar pY))) (.fvar pT), .fvar pT].toArray := by
  rfl
def ZA : Expr := Z0.getAppArgs[0]!
def ZB : Expr := Z0.getAppArgs[1]!
theorem Z0_eq : Z0 = mkAppN (.const ``PProd.mk pmkLv) [ZA, ZB,
    .app (.app (.fvar pF) (.const ``Nat.zero [])) (.const ``PUnit.unit [.max (.succ .zero) (.succ .zero)]),
    .const ``PUnit.unit [.max (.succ .zero) (.succ .zero)]].toArray := by
  rfl
theorem S0_lam : ∃ n A n' A' B bi bi', S0 = .lam n A (.lam n' A' B bi') bi := ⟨_, _, _, _, _, _, _, rfl⟩
/-- `Nat.add a b` at variables. -/
def AB : Expr := betaN mulRaw [.fvar pA, .fvar pB]
def Mot : Expr := AB.getAppArgs[0]!
theorem AB_eq : AB = .app (mkAppN (.const ``Nat.brecOn [l1]) [Mot, .fvar pB, .const `Nat.mul._f []].toArray)
    (.fvar pA) := by rfl
theorem BR_eq : betaN brecI [.fvar pM, .fvar pB, .fvar pF] =
    .proj ``PProd 0 (mkAppN (.const `Nat.brecOn.go [l1]) [.fvar pM, .fvar pB, .fvar pF].toArray) := by rfl
theorem lams : lamArity mulRaw = 2 ∧ lamArity brecI = 3 ∧ lamArity goI = 3 ∧ lamArity fMRaw = 3 := by
  decide

/-- The constructor form of a numeral major. -/
theorem natLitCtor_cases (hN : NatOK σ P) {x : Expr} {k : Nat} {fs : List Expr} (hx : NatShape x)
    (h : CtorValue σ ``Nat (natLitCtor x) k fs) :
    (k = 0 ∧ fs = [] ∧ numVal x = 0) ∨ (∃ y, k = 1 ∧ fs = [y] ∧ NatShape y ∧ numVal y + 1 = numVal x) := by
  obtain ⟨c, us, cv, ps, hc, -, hi, hps, hfs, hmv'⟩ := h
  have hz : ∀ us', Expr.const ``Nat.zero us' = mkAppN (.const c us) (ps ++ fs).toArray →
      k = 0 ∧ fs = [] := by
    intro us' hmv'
    obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := []) hmv'
    rw [hN.zeroIdx _ hc] at hi
    have := congrArg List.length hpf; simp at this
    exact ⟨hi.symm, List.eq_nil_of_length_eq_zero (by omega)⟩
  have hs : ∀ us' y, Expr.app (.const ``Nat.succ us') y = mkAppN (.const c us) (ps ++ fs).toArray →
      k = 1 ∧ fs = [y] := by
    intro us' y hmv'
    obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := [y]) hmv'
    obtain ⟨cv1, hc1, hp1, -⟩ := hN.succ
    have := hc.symm.trans hc1; cases this
    rw [hN.succIdx _ hc] at hi
    have hp0 : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hps, hp1])
    subst hp0
    exact ⟨hi.symm, by simpa using hpf.symm⟩
  cases hx with
  | lit n =>
    cases n with
    | zero =>
      obtain ⟨h1, h2⟩ := hz [] (by simpa [natLitCtor, Expr.rawNatLit?] using hmv')
      exact .inl ⟨h1, h2, rfl⟩
    | succ n =>
      obtain ⟨h1, h2⟩ := hs [] _ (by simpa [natLitCtor, Expr.rawNatLit?] using hmv')
      exact .inr ⟨_, h1, h2, .lit n, rfl⟩
  | zero =>
    obtain ⟨h1, h2⟩ := hz _ (by simpa [natLitCtor, Expr.rawNatLit?] using hmv')
    exact .inl ⟨h1, h2, rfl⟩
  | @succ us' y hy =>
    obtain ⟨h1, h2⟩ := hs _ _ (by simpa [natLitCtor, Expr.rawNatLit?] using hmv')
    exact .inr ⟨_, h1, h2, hy, rfl⟩

/-- The `succ` minor of the recursor of `Nat.brecOn.go Mot b Nat.add._f`. -/
def SSv : Expr := substF [(pM, Mot), (pF, fMRaw)] 0 S0

theorem S0_ext {y t : Expr} : substF [(pY, y), (pT, t), (pM, Mot), (pF, fMRaw)] 0 S0 = SSv := by
  refine substF_ext _ 0 fun q hq => ?_
  have h1 : q ≠ pY := by rintro rfl; rw [show fvOcc pY S0 = false from rfl] at hq; cases hq
  have h2 : q ≠ pT := by rintro rfl; rw [show fvOcc pT S0 = false from rfl] at hq; cases hq
  have e1 : (pY == q) = false := by simpa using Ne.symm h1
  have e2 : (pT == q) = false := by simpa using Ne.symm h2
  simp [sfind, List.find?, e1, e2]

theorem SSv_lam : ∃ n A n' A' B bi bi', SSv = .lam n A (.lam n' A' B bi') bi := by
  obtain ⟨n, A, n', A', B, bi, bi', h⟩ := S0_lam
  exact ⟨n, _, n', _, _, bi, bi', by rw [SSv, h]; rfl⟩

theorem fMRaw_closed : ∀ q, fvOcc q fMRaw = false := fun _ => rfl

/-- The function of the table at `x`: `Nat.mul._f x t`. -/
theorem pg_f (hσ : BrecEnv σ) (hN : NatOK σ P) {x t g : Expr} (hx : NatShape x)
    (htf : SimIota.Fixed σ C t) (htab : ∀ k, numVal x = k + 1 → Tab σ C t k)
    (hg : SrcEval σ C (betaN fMRaw [x, t]) g) : PG σ C g (numVal x) := by
  obtain ⟨nm, A, body, bi, hb⟩ := betaN_lam [x, t] fMRaw (by rw [lams.2.2.2]; simp)
  rw [hb] at hg
  rw [Keq.srcEval_lam_inv hg]
  refine ⟨nm, A, body, bi, rfl, fun a w ha hw => ?_⟩
  have he : body.instantiate1' a = betaN fMRaw [x, t, a] := by
    rw [show [x, t, a] = [x, t] ++ [a] from rfl, betaN_append _ _ _ (by rw [lams.2.2.2]; simp), hb]
    simp [betaN, betaN_nil']
  rw [he] at hw
  have hl : [x, t, a] = [Expr.fvar pX, .fvar pT, .fvar pA].map (substF [(pX, x), (pT, t), (pA, a)] 0) := by
    simp only [List.map]
    rw [substF_fvar_some (a := x) rfl, substF_fvar_some (a := t) rfl, substF_fvar_some (a := a) rfl]
  rw [hl, ← substF_closed (M := fMRaw) fMRaw_closed [(pX, x), (pT, t), (pA, a)] 0,
    ← substF_betaN_gen _ _ _ (by rw [lams.2.2.2]; simp)] at hw
  exact fStep hσ hN hx ha htf htab hw

theorem fixed_of_eval {e v : Expr} (h : SrcEval σ C e v) : SimIota.Fixed σ C v := by
  cases SimIota.res_of_eval h with | mk _ hx _ => exact hx

/-- **The table of `Nat.brecOn.go`**: every value of the recursor at a numeral `x`, with the
`succ` minor of `Nat.add`'s `brecOn` and a `zero` minor whose values are tables at `0`, is a
table at `numVal x`. -/
theorem rec_inv (hσ : BrecEnv σ) (hN : NatOK σ P) : ∀ (n : Nat) (x : Expr), NatShape x →
    numVal x = n → ∀ (MR' Z' m : Expr), (∀ z, SrcEval σ C Z' z → Tab σ C z 0) →
    SrcEval σ C (mkAppN (.const ``Nat.rec recLv) [MR', Z', SSv, x].toArray) m → Tab σ C m n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn MR' Z' m hZ h
  obtain ⟨rv, hrec, hall, hp, hmo, hmi, hix, hsh⟩ := hσ.natRec
  change SrcEval σ C (mkAppN (.const ``Nat.rec recLv) ([] ++ [MR'] ++ [Z', SSv] ++ [x]).toArray) m at h
  obtain ⟨mvs, fs, ihvs, rfs, mj, mk, k, ivs, cvs, motives, minors, mi, hl, hargs, hmaj, hblk, hshape,
    hcv, hmik, hmk, hmap, hrl, hih, hbody⟩ := RecInv.srcEval_recIota_inv hrec hσ.recC hall hσ.natNN
      (by simp [hp]) (by simp [hmo]) (by simp [hmi]) hix h
  have hsh' := hsh ivs cvs motives minors hblk hshape
  match mvs, hl with
  | [zv, sv], _ =>
  have hzv := hargs 0 _ _ rfl rfl
  have hsv : sv = SSv := by
    obtain ⟨_, _, _, _, _, _, _, hS⟩ := SSv_lam
    have := hargs 1 _ _ rfl rfl
    rw [hS] at this ⊢; exact Keq.srcEval_lam_inv this
  subst hsv
  rw [numeral_fixed hN hx _ hmaj] at hcv
  rcases natLitCtor_cases hN hx hcv with ⟨rfl, rfl, h0⟩ | ⟨y, rfl, rfl, hy, hyn⟩
  · -- `zero`: the minor's value
    have hmi0 : mi.ihs = [] := by
      have h0' : (minors.map (fun mi => mi.ihs.map (·.field)))[0]? = some (mi.ihs.map (·.field)) := by
        rw [List.getElem?_map, hmik]; rfl
      rw [hsh'] at h0'
      simp at h0'
      exact h0'
    rw [hmi0] at hmap
    simp at hmap
    subst hmap
    have hih0 : ihvs = [] := List.eq_nil_of_length_eq_zero (by simp at hrl; omega)
    subst hih0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hmk
    subst hmk
    have hm := fixed_of_eval hzv m (by simpa [mkAppN] using hbody)
    subst hm
    rw [← hn, h0]
    exact hZ _ hzv
  · -- `succ` at the field `y`: the minor applied to `y` and the table at `y`
    have hmi1 : mi.ihs.map (·.field) = [0] := by
      have h1' : (minors.map (fun mi => mi.ihs.map (·.field)))[1]? = some (mi.ihs.map (·.field)) := by
        rw [List.getElem?_map, hmik]; rfl
      rw [hsh'] at h1'
      simp at h1'
      exact h1'.symm
    obtain ⟨h0, hh0⟩ : ∃ h0, mi.ihs = [h0] ∧ h0.field = 0 := by
      cases hi : mi.ihs with
      | nil => rw [hi] at hmi1; simp at hmi1
      | cons h0 t =>
        rw [hi] at hmi1
        simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hmi1
        exact ⟨h0, by rw [hmi1.2], hmi1.1⟩
    rw [hh0.1] at hmap hih
    simp [hh0.2] at hmap
    subst hmap
    match ihvs, hrl with
    | [t], _ =>
    have ht := hih 0 h0 y t rfl rfl rfl
    have htf := fixed_of_eval ht
    have htab : Tab σ C t (numVal y) :=
      ih (numVal y) (by omega) y hy rfl MR' zv t (fun z hz => by
        rw [fixed_of_eval hzv z hz]; exact hZ _ hzv) (by simpa using ht)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk
    subst hmk
    obtain ⟨_, _, _, _, _, _, _, hS⟩ := SSv_lam
    have hb := srcEval_betaN (M := SSv) [y, t] (by rw [hS]; simp [lamArity])
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact numeral_fixed hN hy
        · exact htf) m hbody
    have hl2 : [y, t] = [Expr.fvar pY, .fvar pT].map (substF [(pY, y), (pT, t), (pM, Mot), (pF, fMRaw)] 0) := by
      simp only [List.map]
      rw [substF_fvar_some (a := y) rfl, substF_fvar_some (a := t) rfl]
    rw [hl2, ← S0_ext (y := y) (t := t), ← substF_betaN_gen _ _ _ (by
      obtain ⟨_, _, _, _, _, _, _, hS0⟩ := S0_lam; rw [hS0]; simp [lamArity])] at hb
    change SrcEval σ C (substF _ 0 SB) m at hb
    rw [SB_eq, substF_mkAppN, substF_const] at hb
    obtain ⟨cv, hcv', hp2, hf2⟩ := hσ.pmk
    obtain ⟨vs, rfl, hlv, hargs'⟩ := EraseProof.Nest.srcEval_ctor_inv hb hcv' (by simp [hp2, hf2])
      (by simp) hσ.pmkC
    match vs, hlv with
    | [A', B', g, t'], _ =>
    have hg := hargs' 2 _ _ rfl rfl
    have e : substF [(pY, y), (pT, t), (pM, Mot), (pF, fMRaw)] 0
        (.app (.app (.fvar pF) (.app (.const ``Nat.succ []) (.fvar pY))) (.fvar pT)) =
        mkAppN fMRaw [.app (.const ``Nat.succ []) y, t].toArray := by
      simp only [substF]
      rw [show sfind [(pY, y), (pT, t), (pM, Mot), (pF, fMRaw)] pF = some fMRaw from rfl,
        show sfind [(pY, y), (pT, t), (pM, Mot), (pF, fMRaw)] pY = some y from rfl,
        show sfind [(pY, y), (pT, t), (pM, Mot), (pF, fMRaw)] pT = some t from rfl]
      simp [Keq.liftLooseBVars'_zero, mkAppN, mkApp]
    rw [e] at hg
    have hsy : NatShape (.app (.const ``Nat.succ []) y) := .succ hy
    have hb' := srcEval_betaN (M := fMRaw) [.app (.const ``Nat.succ []) y, t]
      (by rw [lams.2.2.2]; simp) (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact numeral_fixed hN hsy
        · exact htf) g hg
    have hpg := pg_f hσ hN hsy htf (fun k hk => by
      have : k = numVal y := by simp [numVal] at hk; omega
      subst this; exact htab) hb'
    refine ⟨pmkLv, A', B', g, t', rfl, ?_⟩
    have : numVal (.app (.const ``Nat.succ []) y) = n := by simp [numVal]; omega
    rw [← this]; exact hpg

theorem unit_fixed (hσ : BrecEnv σ) {us : List Level} :
    SimIota.Fixed σ C (.const ``PUnit.unit us) := fun w h => by
  obtain ⟨cv, hc, hp, hf⟩ := hσ.punit
  obtain ⟨vs, hl, -, rfl⟩ := Keq.srcEval_ctor_inv (as := []) (us := us) hc hσ.punitC
    (by simp [hp, hf]) h
  cases vs with
  | nil => rfl
  | cons => cases hl

/-- The `zero` minor: its values are tables at `0`. -/
theorem zero_tab (hσ : BrecEnv σ) (hN : NatOK σ P) (θ : List (FVarId × Expr))
    (hθF : sfind θ pF = some fMRaw) {z : Expr}
    (h : SrcEval σ C (substF θ 0 Z0) z) : Tab σ C z 0 := by
  rw [Z0_eq, substF_mkAppN, substF_const] at h
  obtain ⟨cv, hcv', hp2, hf2⟩ := hσ.pmk
  obtain ⟨vs, rfl, hlv, hargs'⟩ := EraseProof.Nest.srcEval_ctor_inv h hcv' (by simp [hp2, hf2])
    (by simp) hσ.pmkC
  match vs, hlv with
  | [A', B', g, t'], _ =>
  have hg := hargs' 2 _ _ rfl rfl
  have e : substF θ 0 (.app (.app (.fvar pF) (.const ``Nat.zero []))
      (.const ``PUnit.unit [.max (.succ .zero) (.succ .zero)])) =
      mkAppN fMRaw [.const ``Nat.zero [], .const ``PUnit.unit [.max (.succ .zero) (.succ .zero)]].toArray := by
    simp only [substF]
    rw [hθF]
    simp [Keq.liftLooseBVars'_zero, mkAppN, mkApp]
  rw [e] at hg
  have hb' := srcEval_betaN (M := fMRaw) [.const ``Nat.zero [], .const ``PUnit.unit _]
    (by rw [lams.2.2.2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed hN .zero
      · exact unit_fixed hσ) g hg
  have hpg := pg_f hσ hN .zero (unit_fixed hσ) (fun k hk => by simp [numVal] at hk) hb'
  exact ⟨_, A', B', g, t', rfl, hpg⟩

theorem Mot_lam : ∃ n A b bi, Mot = .lam n A b bi := ⟨_, _, _, _, rfl⟩
theorem fMRaw_lam : fMRaw.isLambda = true := rfl

theorem S0_ext' {b : Expr} : substF [(pM, Mot), (pB, b), (pF, fMRaw)] 0 S0 = SSv := by
  refine substF_ext _ 0 fun q hq => ?_
  have h1 : q ≠ pB := by rintro rfl; rw [show fvOcc pB S0 = false from rfl] at hq; cases hq
  have e1 : (pB == q) = false := by simpa using Ne.symm h1
  simp [sfind, List.find?, e1]

/-- **`Nat.mul` on numerals through its kernel definition**: every value of `Nat.mul a b` is the
numeral of the product. -/
theorem natMulK_numeral (hσ : BrecEnv σ) (hN : NatOK σ P) {a b v : Expr} (ha : NatShape a)
    (hb : NatShape b) (h : SrcEval σ C (mkAppN (.const ``Nat.mul []) [a, b].toArray) v) :
    NatShape v ∧ numVal v = numVal a * numVal b := by
  obtain ⟨cA, eA, huA, heA⟩ := hσ.uMul
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_unfold_spine_inv huA _ v (by rw [heA, lams.1]; simp) h
  rw [heA] at hv
  have hvs : vs = [a, b] := eq_of_fixed (fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact numeral_fixed hN ha
    · exact numeral_fixed hN hb) hl hargs
  subst hvs
  have hl2 : [a, b] = [Expr.fvar pA, .fvar pB].map (substF [(pA, a), (pB, b)] 0) := by
    simp only [List.map]
    rw [substF_fvar_some (p := pA) (a := a) rfl, substF_fvar_some (p := pB) (a := b) rfl]
  rw [hl2, ← substF_closed (M := mulRaw) (fun _ => rfl) [(pA, a), (pB, b)] 0,
    ← substF_betaN_gen _ _ _ (by rw [lams.1]; simp)] at hv
  change SrcEval σ C (substF _ 0 AB) v at hv
  rw [AB_eq] at hv
  change SrcEval σ C (.app (substF _ 0 (mkAppN (.const ``Nat.brecOn [l1])
    [Mot, .fvar pB, .const `Nat.mul._f []].toArray)) (substF _ 0 (.fvar pA))) v at hv
  rw [substF_mkAppN, substF_const, substF_fvar_some (p := pA) (a := a) rfl] at hv
  simp only [List.map, substF_closed (M := Mot) (fun _ => rfl), substF_const] at hv
  rw [substF_fvar_some (p := pB) (a := b) rfl] at hv
  -- `Nat.brecOn Mot b Nat.add._f` applied to `a`
  obtain ⟨cB, eB, huB, heB⟩ := hσ.uBrec
  obtain ⟨vs, f', a', hl, hargs, hf, ha', hcase⟩ := srcEval_unfold_over_inv huB
    (by rw [heB, lams.2.1]; simp) hv
  rw [heB] at hf
  match vs, hl with
  | [v0, v1, v2], _ =>
  obtain ⟨_, _, _, _, hM⟩ := Mot_lam
  have h0 : v0 = Mot := by have := hargs 0 _ _ rfl rfl; rw [hM] at this ⊢; exact Keq.srcEval_lam_inv this
  have h1 : b = v1 := (numeral_fixed hN hb _ (hargs 1 _ _ rfl rfl)).symm
  obtain ⟨cF, eF, huF, heF⟩ := hσ.uF
  have h2 : v2 = fMRaw := by
    have := EraseProof.Nest.srcEval_delta_inv huF (Keq.specialArity_of_unfold huF) (hargs 2 _ _ rfl rfl)
    rw [heF] at this
    exact EraseProof.Nest.srcEval_lam_inv fMRaw_lam this
  subst h0; subst h1; subst h2
  rw [numeral_fixed hN ha _ ha'] at hcase
  have hl3 : [Mot, b, fMRaw] = [Expr.fvar pM, .fvar pB, .fvar pF].map
      (substF [(pM, Mot), (pB, b), (pF, fMRaw)] 0) := by
    simp only [List.map]
    rw [substF_fvar_some (p := pM) (a := Mot) rfl, substF_fvar_some (p := pB) (a := b) rfl,
      substF_fvar_some (p := pF) (a := fMRaw) rfl]
  rw [hl3, ← substF_closed (M := brecI) (fun _ => rfl) [(pM, Mot), (pB, b), (pF, fMRaw)] 0,
    ← substF_betaN_gen _ _ _ (by rw [lams.2.1]; simp), BR_eq] at hf
  change SrcEval σ C (.proj ``PProd 0 (substF _ 0 (mkAppN (.const `Nat.brecOn.go [l1])
    [.fvar pM, .fvar pB, .fvar pF].toArray))) f' at hf
  rw [substF_mkAppN, substF_const, ← hl3] at hf
  obtain ⟨m, fs, hm, hcv, hfs⟩ := Keq.srcEval_proj_inv hσ.propP hf
  -- the table
  obtain ⟨cG, eG, huG, heG⟩ := hσ.uGo
  obtain ⟨vs, hlg, hargsg, hvg⟩ := srcEval_unfold_spine_inv huG _ m (by rw [heG, lams.2.2.1]; simp) hm
  rw [heG] at hvg
  have hvs : vs = [Mot, b, fMRaw] := eq_of_fixed (fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [hM]; exact fixed_lam
    · exact numeral_fixed hN hb
    · exact fun w hw => EraseProof.Nest.srcEval_lam_inv fMRaw_lam hw) hlg hargsg
  subst hvs
  rw [hl3, ← substF_closed (M := goI) (fun _ => rfl) [(pM, Mot), (pB, b), (pF, fMRaw)] 0,
    ← substF_betaN_gen _ _ _ (by rw [lams.2.2.1]; simp)] at hvg
  change SrcEval σ C (substF _ 0 GoB) m at hvg
  rw [GoB_eq, substF_mkAppN, substF_const] at hvg
  simp only [List.map, S0_ext'] at hvg
  rw [substF_fvar_some (p := pB) (a := b) rfl] at hvg
  obtain ⟨us, A, B, g, t, rfl, nm, Ag, gb, gbi, hg, hP⟩ := rec_inv hσ hN (numVal b) b hb rfl _ _ m
    (fun z hz => zero_tab hσ hN _ rfl hz) hvg
  -- the first component of the table
  obtain ⟨K, us', cv, ps, hK, -, -, hpl, -, heq⟩ := hcv
  obtain ⟨rfl, -, hl'⟩ := SimIota.mkAppN_inj heq
  obtain ⟨cv', hcv', hp, -⟩ := hσ.pmk
  rw [hcv'] at hK; cases hK
  rw [hp] at hpl
  match ps, hpl with
  | [p0, p1], _ =>
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl'
  obtain ⟨-, -, rfl, -⟩ := hl'
  simp at hfs
  subst hfs
  rcases hcase with ⟨n2, A2, body, bi2, hL, hbody⟩ | ⟨hblk, -⟩
  · rw [hg] at hL; cases hL
    exact hP a v ha hbody
  · rw [hg] at hblk; exact absurd trivial hblk

end

/-! ## The decisions -/

open LcnfProof.Init.HAddInv (unfB unf_of_B ctorB ctor_of_B) in
/-- The decision of `BrecEnv`. -/
def brecEnvB (σ : EvalEnv) : Bool :=
  unfB σ `Nat.mul.match_1 [l1] matchNM &&
  (match findDecl σ.decls ``Nat.casesOn with | some (.defnInfo _) => true | _ => false) &&
  (match σ.casesOn? ``Nat.casesOn with
    | some iv => iv.name == ``Nat && casesArity iv == 4 && casesMajor iv == 1 &&
        (casesSortLevel iv [l1]).all (fun l => !EvidentZero l)
    | none => false) &&
  ctorB σ ``PProd.mk ``PProd 2 2 && (σ.casesOn? ``PProd.mk).isNone && !σ.propInd ``PProd &&
  LcnfProof.Init.NatBrec.natRecB σ && (σ.casesOn? ``Nat.rec).isNone &&
  (match σ.indOf? ``Nat with | some iv => iv.numNested == 0 | none => true) &&
  ctorB σ ``PUnit.unit ``PUnit 0 0 && (σ.casesOn? ``PUnit.unit).isNone &&
  unfB σ ``Nat.mul [] mulRaw && unfB σ ``Nat.brecOn [l1] brecI && unfB σ `Nat.brecOn.go [l1] goI &&
  unfB σ `Nat.mul._f [] fMRaw && LcnfProof.Init.NatBrec.brecEnvB σ && ofNatEnvB σ

open LcnfProof.Init.HAddInv (unfB unf_of_B ctorB ctor_of_B) in
theorem brecEnv_of_B {σ : EvalEnv} (h : brecEnvB σ = true) : BrecEnv σ := by
  unfold brecEnvB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩, h17⟩ := h
  refine ⟨unf_of_B h1, ?_, ?_, ?_, h5, h6, LcnfProof.Init.NatBrec.natRec_of_B h7, h8, ?_, ?_, h11,
    unf_of_B h12, unf_of_B h13, unf_of_B h14, unf_of_B h15,
    LcnfProof.Init.NatBrec.brecEnv_of_B h16, ofNatEnv_of_B h17⟩
  · split at h2
    · rename_i dv hf; exact ⟨dv, hf⟩
    · cases h2
  · split at h3
    · rename_i iv hc
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      exact ⟨iv, hc, h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩
    · cases h3
  · obtain ⟨cv, hf, hp, hn, -, -⟩ := ctor_of_B h4; exact ⟨cv, hf, hp, hn⟩
  · intro iv h0
    rw [h0] at h9
    simpa using h9
  · obtain ⟨cv, hf, hp, hn, -, -⟩ := ctor_of_B h10; exact ⟨cv, hf, hp, hn⟩

/-! ## `OpSem` of `Nat.mul`, `Nat.mul` as a value, `a * b` -/

theorem withNat_mul_app1 {P : Prog} (hd : P.decl? ``Nat.mul = none) (m : Nat) :
    applyVal P.withNat 1 (.fn ``Nat.mul []) [.nat m] = .ok (.fn ``Nat.mul [.nat m]) := by
  simp [applyVal, Prog.withNat, Keq.natPrimsInf, hd, natPrims, nat2]

theorem withNat_mul_app2 {P : Prog} (hd : P.decl? ``Nat.mul = none) (m n : Nat) :
    applyVal P.withNat 2 (.fn ``Nat.mul [.nat m]) [.nat n] = .ok (.nat (m * n)) := by
  simp [applyVal, Prog.withNat, Keq.natPrimsInf, hd, natPrims, nat2, Res.ofOption, bind, Res.bind]

section
variable {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog}

/-- **`OpSem` of `Nat.mul` through its kernel definition**, from the decided facts `BrecEnv`. -/
theorem opSem_mul_of_brec (hB : BrecEnv σ) (hN : NatOK σ P) :
    RootNatOp.OpSem σ C ``Nat.mul (· * ·) := by
  intro a b v h
  obtain ⟨cA, eA, huA, heA⟩ := hB.uMul
  obtain ⟨vs, hl, hargs, hv⟩ := DeltaInv.srcEval_unfold_spine_inv huA _ v
    (by rw [heA, lams.1]; simp) h
  match vs, hl with
  | [va, vb], _ =>
  have hva := hargs 0 _ _ rfl rfl
  have hvb := hargs 1 _ _ rfl rfl
  refine ⟨va, vb, hva, hvb, fun m n hm hn => ?_⟩
  have hsa := natShape_of_vrel' hm m rfl
  have hsb := natShape_of_vrel' hn n rfl
  have h' : SrcEval σ C (mkAppN (.const ``Nat.mul []) [va, vb].toArray) v :=
    DeltaFwd.srcEval_unfold_spine huA [va, vb] [va, vb] v (by rw [heA, lams.1]; simp) rfl
      (fun i x y h1 h2 => by
        rw [h1] at h2; cases h2
        match i, h1 with
        | 0, h1 => simp at h1; subst h1; exact SrcSelf.srcEval_self hva
        | 1, h1 => simp at h1; subst h1; exact SrcSelf.srcEval_self hvb
        | _ + 2, h1 => simp at h1) hv
  obtain ⟨hs, hval⟩ := natMulK_numeral hB hN hsa hsb h'
  rw [vrel_numVal' hm m rfl, vrel_numVal' hn n rfl] at hval
  show VRel σ v (.nat (m * n))
  rw [← hval]
  exact vrel_of_shape hs

open LcnfProof.Init.CloRel in
/-- **`Nat.mul` as a value** (`RootNatOp.lrel_natOp` with `OpSem` of `Nat.mul`), under the
decided `brecEnvB`. -/
theorem lrel_natMul_of_brec (hB : brecEnvB σ = true) (hN : NatOK σ P) {P' : Prog}
    (hd : P'.decl? ``Nat.mul = none) :
    LRel σ C P'.withNat (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
      (.const ``Nat.mul []) (.fn ``Nat.mul []) := by
  have hσ := brecEnv_of_B hB
  obtain ⟨ci, e, hu, he⟩ := hσ.uMul
  exact RootNatOp.lrel_natOp (opSem_mul_of_brec hσ hN) (withNat_mul_app1 hd) (withNat_mul_app2 hd)
    hu (by rw [he, lams.1])

open LcnfProof.Init.HOpInv in
/-- **`a * b` on `Nat` in the kernel, every hypothesis decided**, under `hOpEnvB mulOps` and
`brecEnvB` and `NatOK`. -/
theorem hmul_of_brec (hH : hOpEnvB mulOps σ = true) (hB : brecEnvB σ = true) (hN : NatOK σ P)
    {a b v : Expr}
    (h : SrcEval σ C (.app (.app (mkAppN (.const ``HMul.hMul [.zero, .zero, .zero])
      [natC, natC, natC, mkAppN (.const ``instHMul [.zero]) [natC, .const ``instMulNat []].toArray].toArray)
      a) b) v) :
    ∃ va vb, SrcEval σ C a va ∧ SrcEval σ C b vb ∧
      ∀ m n, VRel σ va (.nat m) → VRel σ vb (.nat n) → VRel σ v (.nat (m * n)) :=
  RootNatOp.hop_opSem (o := mulOps) (hOpEnv_of_B hH) (opSem_mul_of_brec (brecEnv_of_B hB) hN) h

end

/-! ## Witness: the decisions on the environment of a program that multiplies, without
pre-definitions -/

/-- The declarations of `RootNatMul.mulRoot` (its closure, metadata removed) without compiled
pre-definitions: `Nat.mul` and `Nat.add` unfold to their kernel definitions. -/
noncomputable def σT : EvalEnv := ⟨RootNatMul.kdeclsM, fun _ => false, fun _ => none⟩

theorem brecEnvB_wit : brecEnvB σT = true := by decide +kernel

theorem hOpEnvB_wit : LcnfProof.Init.HOpInv.hOpEnvB LcnfProof.Init.HOpInv.mulOps σT = true := by
  decide +kernel

theorem natOKB_wit : Front.Lcnf.Check.natOKB σT
    ⟨fun _ => none, fun n => if n == ``Nat.zero then some (0, 0) else none, fun _ => none⟩ = true := by
  decide +kernel

open LcnfProof.Init.HOpInv in
/-- **`a * b` in the witness environment**, every premise decided. -/
theorem hmul_wit (C : Expr → Expr → Prop) {a b v : Expr}
    (h : SrcEval σT C (.app (.app (mkAppN (.const ``HMul.hMul [.zero, .zero, .zero])
      [natC, natC, natC, mkAppN (.const ``instHMul [.zero]) [natC, .const ``instMulNat []].toArray].toArray)
      a) b) v) :
    ∃ va vb, SrcEval σT C a va ∧ SrcEval σT C b vb ∧
      ∀ m n, VRel σT va (.nat m) → VRel σT vb (.nat n) → VRel σT v (.nat (m * n)) :=
  hmul_of_brec hOpEnvB_wit brecEnvB_wit (Front.Lcnf.Check.natOK_of_B natOKB_wit) h

open LcnfProof.Init.CloRel in
/-- **`Nat.mul` as a value in the witness environment**, every premise decided. -/
theorem lrel_natMul_wit (C : Expr → Expr → Prop) :
    LRel σT C (⟨fun _ => none, fun _ => none, fun _ => none⟩ : Prog).withNat
      (.arr (.data (some .nat)) (.arr (.data (some .nat)) (.data (some .nat))))
      (.const ``Nat.mul []) (.fn ``Nat.mul []) :=
  lrel_natMul_of_brec brecEnvB_wit (Front.Lcnf.Check.natOK_of_B natOKB_wit) rfl

end Middle.LcnfInit.RootNatMulB
