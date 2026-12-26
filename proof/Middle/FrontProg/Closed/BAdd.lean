import Middle.FrontProg.Closed.BSim

/-!
# The unary `Nat.add` computes addition

At the unary configuration that keeps the Lean definitions of the builtins
(`nat := .peano`, `extern := .preferLogical`) and erases structural recursion through the kernel's
definitions (`structural := .kernel`), the eraser emits `Nat.add` as
`λ x. λ y. Nat.brecOn □ y Nat.add._f x`, where `Nat.brecOn` projects the first component of the
table `Nat.brecOn.go □ y F` (a fixpoint over `y` that pairs `F n` with the table of `n`), and
`Nat.add._f` matches on `y` through `Nat.add.match_1`. The bodies below are the eraser's output
(printed by `repr` from a run of `erasePure`), and `AddEnv L` states that the environment `L`
declares them with the constructors of `PProd`, `PUnit` and the unary `Nat`.

`add_run`: under `AddEnv L`, the body of `Nat.add` applied to the numerals of `x` and `y`
evaluates under `LBEval defaultFlags` to the numeral of `x + y`. By induction on `y`, the table of
`y` evaluates to a pair whose first component is the closure that adds `y` (`fix_run`, `go_run`).

Reference: none (the unary counterpart of the realizer `RNatS` on `Nat.add`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg.Closed.AddU

open Middle.FrontProg

/-! ## The unary bodies -/

/-- The unary body of `fBody` as the eraser emits it (`nat := .peano`, `extern := .preferLogical`,
`structural := .kernel`). -/
def fBody : LBTerm :=
  LBTerm.lambda
    (BinderName.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.14")
    (LBTerm.lambda
      (BinderName.named "f")
      (LBTerm.lambda
        (BinderName.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.13")
        (LBTerm.app
          (LBTerm.app
            (LBTerm.app
              (LBTerm.app
                (LBTerm.app
                  (LBTerm.app
                    (LBTerm.const
                      { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPfile List.nil) "Nat") "add", id := "match_1" })
                    (LBTerm.box))
                  (LBTerm.bvar 0))
                (LBTerm.bvar 2))
              (LBTerm.lambda
                (BinderName.named "a")
                (LBTerm.lambda (BinderName.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.61") (LBTerm.bvar 1))))
            (LBTerm.lambda
              (BinderName.named "a")
              (LBTerm.lambda
                (BinderName.named "b")
                (LBTerm.lambda
                  (BinderName.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.61")
                  (LBTerm.app
                    (LBTerm.construct { mutualBlockName := { mp := ModPath.MPfile List.nil, id := "Nat" }, idx := 0 } 1 List.nil)
                    (LBTerm.app
                      (LBTerm.proj
                        { indType := { mutualBlockName := { mp := ModPath.MPfile List.nil, id := "PProd" }, idx := 0 },
                          paramCount := 2,
                          fieldIdx := 0 }
                        (LBTerm.bvar 0))
                      (LBTerm.bvar 2)))))))
          (LBTerm.bvar 1))))

/-- The unary body of `mBody` as the eraser emits it (`nat := .peano`, `extern := .preferLogical`,
`structural := .kernel`). -/
def mBody : LBTerm :=
  LBTerm.lambda
    (BinderName.named "motive")
    (LBTerm.lambda
      (BinderName.named "x._@.Init.Prelude.2314059840._hygCtx.13.Init.Prelude.2314059840._hygCtx._hyg.32")
      (LBTerm.lambda
        (BinderName.named "x._@.Init.Prelude.2314059840._hygCtx.14.Init.Prelude.2314059840._hygCtx._hyg.35")
        (LBTerm.lambda
          (BinderName.named "h_1")
          (LBTerm.lambda
            (BinderName.named "h_2")
            (LBTerm.case
              ({ mutualBlockName := { mp := ModPath.MPfile List.nil, id := "Nat" }, idx := 0 }, 0)
              (LBTerm.bvar 2)
              (List.cons ((List.nil, LBTerm.app (LBTerm.bvar 1) (LBTerm.bvar 3))) (List.cons (((List.cons (BinderName.named "n._@.Init.Prelude.2314059840._hygCtx._hyg.58") List.nil),
                LBTerm.app (LBTerm.app (LBTerm.bvar 1) (LBTerm.bvar 4)) (LBTerm.bvar 0))) List.nil)))))))

/-- The unary body of `brecOnBody` as the eraser emits it (`nat := .peano`, `extern := .preferLogical`,
`structural := .kernel`). -/
def brecOnBody : LBTerm :=
  LBTerm.lambda
    (BinderName.named "motive")
    (LBTerm.lambda
      (BinderName.named "t")
      (LBTerm.lambda
        (BinderName.named "F_1")
        (LBTerm.proj
          { indType := { mutualBlockName := { mp := ModPath.MPfile List.nil, id := "PProd" }, idx := 0 },
            paramCount := 2,
            fieldIdx := 0 }
          (LBTerm.app
            (LBTerm.app
              (LBTerm.app
                (LBTerm.const { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPfile List.nil) "Nat") "brecOn", id := "go" })
                (LBTerm.box))
              (LBTerm.bvar 1))
            (LBTerm.bvar 0)))))

/-- The unary body of `goBody` as the eraser emits it (`nat := .peano`, `extern := .preferLogical`,
`structural := .kernel`). -/
def goBody : LBTerm :=
  LBTerm.lambda
    (BinderName.named "motive")
    (LBTerm.lambda
      (BinderName.named "t")
      (LBTerm.lambda
        (BinderName.named "F_1")
        (LBTerm.letIn
          (BinderName.named "zero")
          (LBTerm.app
            (LBTerm.app
              (LBTerm.app
                (LBTerm.app
                  (LBTerm.construct { mutualBlockName := { mp := ModPath.MPfile List.nil, id := "PProd" }, idx := 0 } 0 List.nil)
                  (LBTerm.box))
                (LBTerm.box))
              (LBTerm.app
                (LBTerm.app
                  (LBTerm.bvar 0)
                  (LBTerm.construct { mutualBlockName := { mp := ModPath.MPfile List.nil, id := "Nat" }, idx := 0 } 0 List.nil))
                (LBTerm.construct { mutualBlockName := { mp := ModPath.MPfile List.nil, id := "PUnit" }, idx := 0 } 0 List.nil)))
            (LBTerm.construct { mutualBlockName := { mp := ModPath.MPfile List.nil, id := "PUnit" }, idx := 0 } 0 List.nil))
          (LBTerm.letIn
            (BinderName.named "succ")
            (LBTerm.lambda
              (BinderName.named "n")
              (LBTerm.lambda
                (BinderName.named "n_ih")
                (LBTerm.app
                  (LBTerm.app
                    (LBTerm.app
                      (LBTerm.app
                        (LBTerm.construct
                          { mutualBlockName := { mp := ModPath.MPfile List.nil, id := "PProd" }, idx := 0 }
                          0
                          List.nil)
                        (LBTerm.box))
                      (LBTerm.box))
                    (LBTerm.app
                      (LBTerm.app
                        (LBTerm.bvar 3)
                        (LBTerm.app
                          (LBTerm.construct
                            { mutualBlockName := { mp := ModPath.MPfile List.nil, id := "Nat" }, idx := 0 }
                            1
                            List.nil)
                          (LBTerm.bvar 1)))
                      (LBTerm.bvar 0)))
                  (LBTerm.bvar 0))))
            (LBTerm.app
              (LBTerm.fix
                (List.cons (⟨BinderName.named "Nat.rec",
                   LBTerm.lambda
                             (BinderName.named "t")
                             (LBTerm.case
                               ({ mutualBlockName := { mp := ModPath.MPfile List.nil, id := "Nat" }, idx := 0 }, 0)
                               (LBTerm.bvar 0)
                               (List.cons ((List.nil, LBTerm.bvar 3)) (List.cons (((List.cons (BinderName.named "n") List.nil),
                                 LBTerm.app
                                   (LBTerm.app (LBTerm.bvar 3) (LBTerm.bvar 0))
                                   (LBTerm.app (LBTerm.bvar 2) (LBTerm.bvar 0)))) List.nil))),
                   0⟩) List.nil)
                0)
              (LBTerm.bvar 3))))))

/-- The unary body of `addBody` as the eraser emits it (`nat := .peano`, `extern := .preferLogical`,
`structural := .kernel`). -/
def addBody : LBTerm :=
  LBTerm.lambda
    (BinderName.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.13")
    (LBTerm.lambda
      (BinderName.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.14")
      (LBTerm.app
        (LBTerm.app
          (LBTerm.app
            (LBTerm.app (LBTerm.const { mp := ModPath.MPdot (ModPath.MPfile List.nil) "Nat", id := "brecOn" }) (LBTerm.box))
            (LBTerm.bvar 0))
          (LBTerm.const { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPfile List.nil) "Nat") "add", id := "_f" }))
        (LBTerm.bvar 1)))
/-! ## Names -/

def kAddF : Kername := { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Nat") "add", id := "_f" }
def kAddM : Kername :=
  { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Nat") "add", id := "match_1" }
def kBrecOn : Kername := { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "brecOn" }
def kGo : Kername := { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Nat") "brecOn", id := "go" }
def ppInd : InductiveId := { mutualBlockName := { mp := ModPath.MPfile [], id := "PProd" }, idx := 0 }
def puInd : InductiveId := { mutualBlockName := { mp := ModPath.MPfile [], id := "PUnit" }, idx := 0 }
def pp0 : ProjectionInfo := { indType := ppInd, paramCount := 2, fieldIdx := 0 }

theorem natIndP_eq : natIndP = { mutualBlockName := { mp := ModPath.MPfile [], id := "Nat" }, idx := 0 } := by
  decide

theorem addK_eq : addK = { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "add" } := by
  decide

/-- The pieces of `Nat.add._f`: the two alternatives and the body under the three binders. -/
def h1T : LBTerm :=
  .lambda (.named "a") (.lambda (.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.61") (.bvar 1))
def h2T : LBTerm :=
  .lambda (.named "a") (.lambda (.named "b") (.lambda (.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.61")
    (.app (.construct natIndP 1 List.nil) (.app (.proj pp0 (.bvar 0)) (.bvar 2)))))
def fInner : LBTerm :=
  .app (.app (.app (.app (.app (.app (.const kAddM) .box) (.bvar 0)) (.bvar 2)) h1T) h2T) (.bvar 1)

theorem fBody_eq : fBody = .lambda (.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.14")
    (.lambda (.named "f") (.lambda (.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.13") fInner)) := by
  rw [fInner, h2T, h1T, natIndP_eq]; rfl

theorem addBody_eq : addBody = .lambda (.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.13")
    (.lambda (.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.14")
      (.app (.app (.app (.app (.const kBrecOn) .box) (.bvar 0)) (.const kAddF)) (.bvar 1))) := rfl

/-! ## The environment -/

/-- **The environment declares the unary `Nat.add`'s helpers** and the constructors it builds. -/
structure AddEnv (L : GlobalDeclarations) : Prop where
  f : lookupConst L kAddF = some ⟨some fBody⟩
  m : lookupConst L kAddM = some ⟨some mBody⟩
  b : lookupConst L kBrecOn = some ⟨some brecOnBody⟩
  g : lookupConst L kGo = some ⟨some goBody⟩
  pp : ∃ mb ob cb, lookupCtor L ppInd 0 = some (mb, ob, cb) ∧ mb.npars = 2 ∧
    ob.propositional = false ∧ cb.nargs = 2
  pu : ∃ mb ob cb, lookupCtor L puInd 0 = some (mb, ob, cb)
  zero : ∃ mb ob cb, lookupCtor L natIndP 0 = some (mb, ob, cb) ∧ mb.npars = 0 ∧
    ob.propositional = false ∧ cb.nargs = 0
  succ : ∃ mb ob cb, lookupCtor L natIndP 1 = some (mb, ob, cb) ∧ mb.npars = 0 ∧
    ob.propositional = false ∧ cb.nargs = 1

variable {L : GlobalDeclarations}

local notation "ev" => LBEval defaultFlags L

theorem numP_ev (A : AddEnv L) : ∀ n, ev (numP n) (numP n)
  | 0 => by
    obtain ⟨mb, ob, cb, h, -⟩ := A.zero
    exact .atom (by simp [numP, lbAtom, defaultFlags, h])
  | n + 1 => by
    obtain ⟨mb, ob, cb, h, h1, -, h3⟩ := A.succ
    exact LBEval.construct (args := List.nil) rfl h (.atom (by simp [lbAtom, defaultFlags, h]))
      (by simp [h1, h3]) (numP_ev A n)

theorem succ_ev (A : AddEnv L) {t : LBTerm} {n : Nat} (h : ev t (numP n)) :
    ev (.app (.construct natIndP 1 List.nil) t) (numP (n + 1)) := by
  obtain ⟨mb, ob, cb, hc, h1, -, h3⟩ := A.succ
  exact LBEval.construct (args := List.nil) rfl hc (.atom (by simp [lbAtom, defaultFlags, hc]))
    (by simp [h1, h3]) h

theorem lam_ev {na : BinderName} {b : LBTerm} : ev (.lambda na b) (.lambda na b) := .atom rfl

/-! ## `Nat.add.match_1` -/

/-- The match of `Nat.add._f` at `x`, `k` on the table `t`. -/
def mApp (x k : Nat) (t : LBTerm) : LBTerm :=
  .app (.app (.app (.app (.app (.app (.const kAddM) .box) (numP x)) (numP k)) h1T) h2T) t

theorem h1T_closed : closedn 0 h1T = true := rfl
theorem h2T_closed : closedn 0 h2T = true := by rw [h2T, natIndP_eq]; rfl

theorem csubst_h1T (u : LBTerm) (j : Nat) : csubst u j h1T = h1T :=
  csubst_closedn u h1T 0 j h1T_closed (Nat.zero_le _)
theorem csubst_h2T (u : LBTerm) (j : Nat) : csubst u j h2T = h2T :=
  csubst_closedn u h2T 0 j h2T_closed (Nat.zero_le _)

/-- The match spine up to its alternatives evaluates to the `case` on `k`. -/
theorem m5_ev (A : AddEnv L) (x k : Nat) {res : LBTerm}
    (h : ev (.case (natIndP, 0) (numP k)
      (List.cons (List.nil, .app h1T (numP x))
        (List.cons (List.cons (.named "n._@.Init.Prelude.2314059840._hygCtx._hyg.58") List.nil,
          .app (.app h2T (numP x)) (.bvar 0)) List.nil)))
      res) :
    ev (.app (.app (.app (.app (.app (.const kAddM) .box) (numP x)) (numP k)) h1T) h2T) res := by
  have hm : ev (.const kAddM) mBody := .delta A.m rfl lam_ev
  refine .beta (.beta (.beta (.beta (.beta hm (.atom rfl) lam_ev) (numP_ev A x) lam_ev)
    (numP_ev A k) lam_ev) (.atom rfl) lam_ev) (.atom rfl) ?_
  convert h using 1
  simp [csubst, csubstB, csubst_numP, csubst_h1T, csubst_h2T, natIndP_eq]

/-! ## The match on the second argument -/

theorem fBody_closed : closedn 0 fBody = true := by rw [fBody_eq, fInner, h2T, natIndP_eq]; rfl

theorem csubst_fBody (u : LBTerm) (j : Nat) : csubst u j fBody = fBody :=
  csubst_closedn u fBody 0 j fBody_closed (Nat.zero_le _)

/-- `PUnit.unit`. -/
def punit : LBTerm := .construct puInd 0 List.nil

/-- A pair `PProd.mk □ □ c t`. -/
def pairT (c t : LBTerm) : LBTerm :=
  .app (.app (.app (.app (.construct ppInd 0 List.nil) .box) .box) c) t

theorem pair_ev (A : AddEnv L) {c c' t t' : LBTerm} (hc : ev c c') (ht : ev t t') :
    ev (pairT c t) (pairT c' t') := by
  obtain ⟨mb, ob, cb, hpp, h1, -, h3⟩ := A.pp
  have h0 : ev (.construct ppInd 0 List.nil) (.construct ppInd 0 List.nil) :=
    .atom (by simp [lbAtom, defaultFlags, hpp])
  exact LBEval.construct (args := List.cons .box (List.cons .box (List.cons c' List.nil))) rfl hpp
    (LBEval.construct (args := List.cons .box (List.cons .box List.nil)) rfl hpp
      (LBEval.construct (args := List.cons .box List.nil) rfl hpp
        (LBEval.construct (args := List.nil) rfl hpp h0 (by simp [h1, h3]) (.atom rfl))
        (by simp [h1, h3]) (.atom rfl))
      (by simp [h1, h3]) hc)
    (by simp [h1, h3]) ht

theorem punit_ev (A : AddEnv L) : ev punit punit := by
  obtain ⟨mb, ob, cb, h⟩ := A.pu
  exact .atom (by simp [punit, lbAtom, defaultFlags, h])

/-- The first projection of a pair of values. -/
theorem proj_pair (A : AddEnv L) {c t : LBTerm} (hc : ev c c) (ht : ev t t) :
    ev (.proj pp0 (pairT c t)) c := by
  obtain ⟨mb, ob, cb, hpp, h1, h2, h3⟩ := A.pp
  exact LBEval.proj (cdecl := cb) (args := List.cons .box (List.cons .box (List.cons c (List.cons t List.nil))))
    rfl (pair_ev A hc ht) (by simp [ctorIsPropParsDecl, pp0, hpp, h1, h2]) (by simp [pp0, h3])
    (by simp [pp0]) hc

/-- The match at `k = 0`. -/
theorem mApp_zero (A : AddEnv L) (x : Nat) {t : LBTerm} (ht : ev t t) :
    ev (mApp x 0 t) (numP x) := by
  obtain ⟨mb, ob, cb, hz, h1, h2, h3⟩ := A.zero
  have hm := m5_ev A x 0 (res := .lambda (.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.61")
    (numP x)) (by
      refine LBEval.iota (cdecl := cb) (args := List.nil) rfl (numP_ev A 0)
        (by simp [ctorIsPropParsDecl, hz, h1, h2]) rfl (by simp [h3]) rfl ?_
      simp only [iotaRed, List.drop, List.reverse_nil, substl, List.foldl_nil]
      exact .beta (.atom rfl) (numP_ev A x) (by
        simp only [csubst, if_true]
        exact lam_ev))
  exact .beta hm ht (by rw [csubst_numP]; exact numP_ev A x)

/-- The match at `k = m + 1`, on a table whose first projection is the closure `λ na. b`. -/
theorem mApp_succ (A : AddEnv L) (x m : Nat) {t b : LBTerm} {na : BinderName} (ht : ev t t)
    (hct : closedn 0 t = true)
    (hp : ev (.proj pp0 t) (.lambda na b)) (hb : ev (csubst (numP x) 0 b) (numP (x + m))) :
    ev (mApp x (m + 1) t) (numP (x + (m + 1))) := by
  obtain ⟨mb, ob, cb, hs, h1, h2, h3⟩ := A.succ
  have hm := m5_ev A x (m + 1) (res := .lambda (.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.61")
    (.app (.construct natIndP 1 List.nil) (.app (.proj pp0 (.bvar 0)) (numP x)))) (by
      refine LBEval.iota (cdecl := cb) (args := List.cons (numP m) List.nil) rfl (numP_ev A (m + 1))
        (by simp [ctorIsPropParsDecl, hs, h1, h2]) rfl (by simp [h3]) rfl ?_
      simp only [iotaRed, List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, substl,
        List.foldl_cons, List.foldl_nil]
      simp only [csubst, csubst_h2T, csubst_numP, ite_true]
      refine .beta (.beta (.atom rfl) (numP_ev A x) lam_ev) (numP_ev A m) ?_
      simp only [csubst, csubstL, csubst_numP, if_neg (show ¬ (2 : Nat) = 0 by decide),
        if_neg (show ¬ (1 : Nat) = 0 by decide), show (0 : Nat) < 1 by decide, show (0 : Nat) < 2 by decide,
        ite_true, ite_false, natIndP_eq]
      exact lam_ev)
  refine .beta hm ht ?_
  simp only [csubst, csubstL, ite_true, csubst_numP]
  rw [show x + (m + 1) = (x + m) + 1 by omega]
  exact succ_ev A (.beta hp (numP_ev A x) hb)

/-! ## The closures and the table -/

/-- The value of `Nat.add._f k t`: the closure that matches on `k` at the table `t`. -/
def clo (k : Nat) (t : LBTerm) : LBTerm :=
  .lambda (.named "x._@.Init.Prelude.2314059840._hygCtx._hyg.13") (csubst t 1 (csubst (numP k) 2 fInner))

theorem fapp_ev (A : AddEnv L) {a t t' : LBTerm} {k : Nat} (ha : ev a (numP k)) (ht : ev t t') :
    ev (.app (.app fBody a) t) (clo k t') := by
  rw [fBody_eq]
  exact .beta (.beta (.atom rfl) ha lam_ev) ht lam_ev

theorem cbody_eq (x k : Nat) {t : LBTerm} (hct : closedn 0 t = true) :
    csubst (numP x) 0 (csubst t 1 (csubst (numP k) 2 fInner)) = mApp x k t := by
  have e : ∀ u j, csubst u j t = t := fun u j => csubst_closedn u t 0 j hct (Nat.zero_le _)
  simp [fInner, mApp, csubst, csubst_numP, csubst_h1T, csubst_h2T, e]

/-- The table of `Nat.brecOn.go` at `k`. -/
def tbl : Nat → LBTerm
  | 0 => pairT (clo 0 punit) punit
  | m + 1 => pairT (clo (m + 1) (tbl m)) (tbl m)

/-- The table below `k`. -/
def prevT : Nat → LBTerm
  | 0 => punit
  | m + 1 => tbl m

theorem tbl_eq : ∀ k, tbl k = pairT (clo k (prevT k)) (prevT k)
  | 0 => rfl
  | _ + 1 => rfl

theorem punit_closed : closedn 0 punit = true := rfl

theorem fInner_closed : closedn 3 fInner = true := by
  have e1 : closedn 3 h1T = true := closedn_mono h1T 0 3 h1T_closed (by omega)
  have e2 : closedn 3 h2T = true := closedn_mono h2T 0 3 h2T_closed (by omega)
  simp only [fInner, closedn, e1, e2]
  rfl

theorem clo_closed {k : Nat} {t : LBTerm} (ht : closedn 0 t = true) : closedn 0 (clo k t) = true := by
  simp only [clo, closedn]
  exact closedn_csubst ht _ 1 1 (closedn_csubst (numP_closed k) fInner 2 2 fInner_closed (le_refl _))
    (le_refl _)

theorem tbl_closed : ∀ k, closedn 0 (tbl k) = true
  | 0 => by
    simp only [tbl, pairT, closedn, closednL, clo_closed punit_closed, punit_closed]; rfl
  | m + 1 => by
    simp only [tbl, pairT, closedn, closednL, clo_closed (tbl_closed m), tbl_closed m]; rfl

theorem prevT_closed : ∀ k, closedn 0 (prevT k) = true
  | 0 => punit_closed
  | m + 1 => tbl_closed m

theorem prevT_ev (A : AddEnv L) : ∀ k, ev (prevT k) (prevT k)
  | 0 => punit_ev A
  | m + 1 => by rw [prevT, tbl_eq]; exact pair_ev A lam_ev (prevT_ev A m)

theorem tbl_ev (A : AddEnv L) (k : Nat) : ev (tbl k) (tbl k) := by
  rw [tbl_eq]; exact pair_ev A lam_ev (prevT_ev A k)

/-- The first projection of an evaluated pair. -/
theorem proj_ev (A : AddEnv L) {d c t : LBTerm} (hd : ev d (pairT c t)) (hc : ev c c) :
    ev (.proj pp0 d) c := by
  obtain ⟨mb, ob, cb, hpp, h1, h2, h3⟩ := A.pp
  exact LBEval.proj (cdecl := cb) (args := List.cons .box (List.cons .box (List.cons c (List.cons t List.nil))))
    rfl hd (by simp [ctorIsPropParsDecl, pp0, hpp, h1, h2]) (by simp [pp0, h3]) (by simp [pp0]) hc

/-- **The closure of the table at `k` adds `k`.** -/
theorem clo_run (A : AddEnv L) : ∀ k x,
    ev (csubst (numP x) 0 (csubst (prevT k) 1 (csubst (numP k) 2 fInner))) (numP (x + k))
  | 0, x => by
    rw [cbody_eq x 0 (prevT_closed 0)]
    exact mApp_zero A x (prevT_ev A 0)
  | m + 1, x => by
    rw [cbody_eq x (m + 1) (prevT_closed (m + 1))]
    refine mApp_succ (na := .named "x._@.Init.Prelude.2314059840._hygCtx._hyg.13") A x m
      (prevT_ev A (m + 1)) (prevT_closed (m + 1)) ?_ (clo_run A m x)
    show ev (.proj pp0 (tbl m)) (clo m (prevT m))
    have h := tbl_ev A m
    rw [tbl_eq] at h
    rw [tbl_eq]
    exact proj_ev A h lam_ev

/-! ## `Nat.brecOn.go` -/

theorem csubst_pairT (u : LBTerm) (j : Nat) {c t : LBTerm} (hc : closedn 0 c = true)
    (ht : closedn 0 t = true) : csubst u j (pairT c t) = pairT c t :=
  csubst_closedn u _ 0 j (by simp [pairT, closedn, hc, ht]; rfl) (Nat.zero_le _)

/-- The unary `Nat`'s inductive, as the bodies name it. -/
def ndNat : InductiveId := { mutualBlockName := { mp := ModPath.MPfile [], id := "Nat" }, idx := 0 }

/-- The successor step of `Nat.brecOn.go` at `F = Nat.add._f`. -/
def sT : LBTerm :=
  .lambda (.named "n") (.lambda (.named "n_ih")
    (.app (.app (.app (.app (.construct ppInd 0 List.nil) .box) .box)
      (.app (.app fBody (.app (.construct ndNat 1 List.nil) (.bvar 1))) (.bvar 0)))
      (.bvar 0)))

/-- The fixpoint of `Nat.brecOn.go` over the recursor, after the two `let`s. -/
def fixBody : LBTerm :=
  .lambda (.named "t") (.case (ndNat, 0)
    (.bvar 0)
    (List.cons (List.nil, tbl 0)
      (List.cons (List.cons (.named "n") List.nil, .app (.app sT (.bvar 0)) (.app (.bvar 2) (.bvar 0)))
        List.nil)))

def fixT : LBTerm := .fix (List.cons ⟨.named "Nat.rec", fixBody, 0⟩ List.nil) 0

theorem sT_closed : closedn 0 sT = true := by
  have e : closedn 4 fBody = true := closedn_mono fBody 0 4 fBody_closed (by omega)
  simp only [sT, closedn, e]; rfl

theorem csubst_sT (u : LBTerm) (j : Nat) : csubst u j sT = sT :=
  csubst_closedn u sT 0 j sT_closed (Nat.zero_le _)

theorem csubst_tbl (u : LBTerm) (j k : Nat) : csubst u j (tbl k) = tbl k :=
  csubst_closedn u _ 0 j (tbl_closed k) (Nat.zero_le _)

theorem fixT_closed : closedn 0 fixT = true := by
  have e1 : closedn 3 sT = true := closedn_mono sT 0 3 sT_closed (by omega)
  have e2 : closedn 2 (tbl 0) = true := closedn_mono _ 0 2 (tbl_closed 0) (by omega)
  simp (config := { decide := true }) only [fixT, fixBody, closedn, closednD, closednB, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.zero_add, e1, e2, Bool.and_true, Bool.true_and]

theorem csubst_fixT (u : LBTerm) (j : Nat) : csubst u j fixT = fixT :=
  csubst_closedn u fixT 0 j fixT_closed (Nat.zero_le _)

theorem ndNat_eq : ndNat = natIndP := by rw [natIndP_eq]; rfl

/-- The branches of the fixpoint's `case`. -/
def fixBrs : List (List BinderName × LBTerm) :=
  List.cons (List.nil, tbl 0)
    (List.cons (List.cons (.named "n") List.nil, .app (.app sT (.bvar 0)) (.app fixT (.bvar 0))) List.nil)

/-- `eval_fix` and the β-step of the fixpoint at a numeral. -/
theorem fix_step (A : AddEnv L) (y : Nat) {res : LBTerm}
    (h : ev (.case (ndNat, 0) (numP y) fixBrs) res) : ev (.app fixT (numP y)) res := by
  have hunf : cunfoldFix (List.cons ⟨.named "Nat.rec", fixBody, 0⟩ List.nil) 0 =
      some (0, csubst fixT 0 fixBody) := rfl
  refine LBEval.fix (argsv := List.nil) rfl (.atom rfl) (numP_ev A y) hunf ?_
  simp only [mkApps]
  refine .beta (by simp only [fixBody, csubst]; exact lam_ev) (numP_ev A y) ?_
  simp (config := { decide := true }) only [fixBody, csubst, csubstB, csubst_sT,
    csubst_tbl, csubst_fixT, Nat.reduceAdd, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add]
  exact h

/-- **The table of `y`.** -/
theorem fix_run (A : AddEnv L) : ∀ y, ev (.app fixT (numP y)) (tbl y)
  | 0 => by
    refine fix_step A 0 ?_
    obtain ⟨mb, ob, cb, hz, h1, h2, h3⟩ := A.zero
    rw [ndNat_eq]
    exact LBEval.iota (cdecl := cb) (args := List.nil) rfl (numP_ev A 0)
      (by simp [ctorIsPropParsDecl, hz, h1, h2]) rfl (by simp [h3]) rfl (tbl_ev A 0)
  | m + 1 => by
    refine fix_step A (m + 1) ?_
    obtain ⟨mb, ob, cb, hs, h1, h2, h3⟩ := A.succ
    rw [ndNat_eq]
    refine LBEval.iota (cdecl := cb) (args := List.cons (numP m) List.nil) rfl (numP_ev A (m + 1))
      (by simp [ctorIsPropParsDecl, hs, h1, h2]) rfl (by simp [h3]) rfl ?_
    simp only [iotaRed, List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, substl,
      List.foldl_cons, List.foldl_nil, fixBrs]
    simp (config := { decide := true }) only [csubst, csubst_sT, csubst_fixT, csubst_numP, ↓reduceIte]
    refine .beta (.beta (.atom rfl) (numP_ev A m) (by simp only [sT, csubst]; exact lam_ev))
      (fix_run A m) ?_
    simp (config := { decide := true }) only [csubst, csubstL, csubst_numP, csubst_fBody, csubst_tbl,
      ↓reduceIte, Nat.reduceAdd]
    show ev (pairT _ (tbl m)) (pairT (clo (m + 1) (tbl m)) (tbl m))
    refine pair_ev A (fapp_ev A ?_ (tbl_ev A m)) (tbl_ev A m)
    rw [ndNat_eq]
    exact succ_ev A (numP_ev A m)

theorem go_run (A : AddEnv L) (y : Nat) :
    ev (.app (.app (.app (.const kGo) .box) (numP y)) fBody) (tbl y) := by
  refine .beta (.beta (.beta (.delta A.g rfl lam_ev) (.atom rfl) lam_ev) (numP_ev A y) lam_ev)
    (.atom rfl) ?_
  simp (config := { decide := true }) only [csubst, csubstB, csubstD, csubstL, csubst_numP,
    csubst_fBody, Nat.reduceAdd, ↓reduceIte, Nat.reduceEqDiff, List.length_cons, List.length_nil,
    Nat.zero_add]
  refine .zeta (pair_ev A (fapp_ev A (numP_ev A 0) (punit_ev A)) (punit_ev A)) ?_
  refine .zeta lam_ev ?_
  simp (config := { decide := true }) only [csubst, csubstB, csubstD, csubstL, csubst_numP,
    csubst_fBody, Nat.reduceAdd, ↓reduceIte, Nat.reduceEqDiff, List.length_cons, List.length_nil,
    Nat.zero_add, csubst_pairT _ _ (clo_closed punit_closed) punit_closed]
  exact fix_run A y

/-! ## `Nat.brecOn` and `Nat.add` -/

theorem brecOn_run (A : AddEnv L) (y : Nat) :
    ev (.app (.app (.app (.const kBrecOn) .box) (numP y)) (.const kAddF)) (clo y (prevT y)) := by
  refine .beta (.beta (.beta (.delta A.b rfl lam_ev) (.atom rfl) lam_ev) (numP_ev A y) lam_ev)
    (.delta A.f rfl lam_ev) ?_
  simp (config := { decide := true }) only [csubst, csubstB, csubstD, csubstL, csubst_numP,
    csubst_fBody, Nat.reduceAdd, ↓reduceIte, Nat.reduceEqDiff, List.length_cons, List.length_nil,
    Nat.zero_add]
  have h := go_run A y
  rw [tbl_eq] at h
  exact proj_ev A h lam_ev

/-- The body of the unary `Nat.add` under its two binders. -/
def addB : LBTerm := .app (.app (.app (.app (.const kBrecOn) .box) (.bvar 0)) (.const kAddF)) (.bvar 1)

/-- **The unary `Nat.add` adds.** -/
theorem add_run (A : AddEnv L) (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 addB)) (numP (x + y)) := by
  simp (config := { decide := true }) only [addB, csubst, csubst_numP, ↓reduceIte]
  exact .beta (brecOn_run A y) (numP_ev A x) (clo_run A y x)

end Middle.FrontProg.Closed.AddU
