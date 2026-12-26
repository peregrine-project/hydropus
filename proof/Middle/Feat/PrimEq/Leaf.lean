import Middle.Feat.PrimEq.Chk
import Middle.Prim.Eq.BitStop

/-!
# The leaves of the equation of `Nat.bitwise f`, for a variable `f`

`BitSchemas` (`BitFix.lean`) has 35 judgements for one Boolean operation, each with the functional of the
fix and the recursive call written out. Here the judgements are stated with variables for them:

* `f` is the first variable of the step, and the branches `if f false true then m else 0` stay `dite`s;
* the recursive call is a variable `R` in the step;
* the functional of the fix is a variable in the rules of `fix.go`.

A leaf is a context, a type and one or two terms (`leaf G i`, `i < 37`), `leafB T B k i` is its check. No leaf
depends on `xor`, `and` or `or`, so the checks are done once; `BitGen.lean` gives the value of
`Nat.bitwise f` on literals for every closed `f` from them.

Counterpart: Metalean `NatFix`, `Bitwise.lean`.
-/

open Lean Erasure EraseProof AsmNat
open Metalean (Head ConstKind Ctx Sigs Env Expr)
open EraseProof.MachineEnv
open EraseProof.MachineEnv.DivGo (CH CH.e chOf)
open EraseProof.MachineEnv.GcdFix EraseProof.MachineEnv.BitFix

namespace Middle.Prim.Eq.PF

variable {ζ : Sigs}

/-- `f` as the first variable of a context. -/
def fV {n : Nat} : Expr ζ 0 n := if h : 0 < n then .var ⟨0, h⟩ else .sort .zero

/-- The closed parts of the leaves: the atoms, the head of `fix.go`, the type, the motive and the measure
of the fix, its functional with `f` as the variable, and `Nat.bitwise`. -/
structure LParts (ζ : Sigs) where
  A : GAtoms ζ
  X : BExtra ζ
  goC : CH ζ
  α : Expr ζ 0 0
  μ : Expr ζ 0 0
  hf : Expr ζ 0 0
  Fo : Expr ζ 0 1
  bw : CH ζ

section
variable (G : LParts ζ)

/-- The extra atoms with `f` the first variable. -/
def LParts.Xv : BExtra ζ := { G.X with fT := fV }

/-- `fix.go` at a functional. -/
def goF {n : Nat} (F k x h : Expr ζ 0 n) : Expr ζ 0 n :=
  .app (.app (.app (.app (.app (.app (.app G.goC.e (lift0 G.α)) (lift0 G.μ)) (lift0 G.hf)) F) k) x) h

/-- The functional at `f` the first variable. -/
def FoV {n : Nat} : Expr ζ 0 (n + 1) := G.Fo.subst fun _ => .var ⟨0, by omega⟩

/-- `(y : α) → hf y < hf x → Nat`, with `x` given under one binder. -/
def recTy {n : Nat} (x : Expr ζ 0 (n + 1)) : Expr ζ 0 n :=
  .forallE (lift0 G.α) (.forallE
    (ltT G.A (.app (lift0 G.hf) (.var (Fin.last n))) (.app (lift0 G.hf) x)) G.A.nat)

/-- The type of the functional. -/
def funTy {n : Nat} : Expr ζ 0 n :=
  .forallE (lift0 G.α) (.forallE (recTy G (.var ⟨n, by omega⟩)) G.A.nat)

/-- `Bool → Bool → Bool` -/
def bbb {n : Nat} : Expr ζ 0 n := .forallE G.A.bool (.forallE G.A.bool G.A.bool)

/-- `if q = true then a else b`, as the `dite` it is; `q'` is `q` under one binder, and so are `a`, `b`. -/
def iteT {n : Nat} (q' : Expr ζ 0 (n + 1)) (q : Expr ζ 0 n) (a b : Expr ζ 0 (n + 1)) : Expr ζ 0 n :=
  caseT G.A (G.A.eqB q' (G.A.lit true)) (G.A.eqB q (G.A.lit true)) (G.A.eqB q (G.A.lit true)) b a
    (decT G.A q) (rdecT G.A q)

/-- `Nat.bitwise_rec_lemma h`, the proof of `n / 2 < n` at the recursive call. Lean v4.36 had the private auxiliary theorem
`Nat.bitwise._unary._proof_1 n m h` here (`BitFix.bp1Name`); Lean v4.37 applies the lemma. -/
def bgp1T (A : GAtoms ζ) {n : Nat} (a h : Expr ζ 0 n) : Expr ζ 0 n := ap2 A.gp1 a h

/-- The recursive call `R ⟨n / 2, m / 2⟩ (bitwise_rec_lemma rA)` in a context `f, n, m, R, …`, with `rA : ¬ n = 0`
the variable `iA`. -/
def rhoR {k : Nat} (iA : Nat) (hA : iA < k + 4) : Expr ζ 0 (k + 4) :=
  .app (.app (.var ⟨3, by omega⟩) (G.A.pmk (divT G.X (.var ⟨1, by omega⟩) (twoT G.A))
      (divT G.X (.var ⟨2, by omega⟩) (twoT G.A))))
    (bgp1T G.A (.var ⟨1, by omega⟩) (.var ⟨iA, by omega⟩))

/-- The third `dite` of the step, in a context `f, n, m, R, …` of size `k + 6`. -/
def stC {k : Nat} (iA : Nat) (hA : iA < k + 6) (c r : Expr ζ 0 (k + 6)) : Expr ζ 0 (k + 6) :=
  caseT G.A (G.A.eqB (condT G.A G.Xv (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) (G.A.lit true))
    (G.A.eqB (condT G.A G.Xv (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) (G.A.lit true))
    (G.A.eqB (condT G.A G.Xv (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) (G.A.lit true))
    (addT G.X (rhoR G (k := k + 3) iA (by omega)) (rhoR G (k := k + 3) iA (by omega)))
    (addT G.X (addT G.X (rhoR G (k := k + 3) iA (by omega)) (rhoR G (k := k + 3) iA (by omega))) (oneT G.A))
    c r

/-- The second `dite` (`m = 0`). -/
def stB {k : Nat} (iA : Nat) (hA : iA < k + 5) (c r : Expr ζ 0 (k + 5)) : Expr ζ 0 (k + 5) :=
  caseT G.A (G.A.eqN (.var ⟨2, by omega⟩) G.A.zero) (G.A.eqN (.var ⟨2, by omega⟩) G.A.zero)
    (G.A.eqN (.var ⟨2, by omega⟩) G.A.zero)
    (stC G (k := k) iA (by omega) (decT G.A (condT G.A G.Xv (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)))
      (rdecT G.A (condT G.A G.Xv (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))))
    (iteT G (fapp G.Xv (G.A.lit true) (G.A.lit false)) (fapp G.Xv (G.A.lit true) (G.A.lit false))
      (.var ⟨1, by omega⟩) G.A.zero) c r

/-- The first `dite` (`n = 0`). -/
def stA {k : Nat} (c r : Expr ζ 0 (k + 4)) : Expr ζ 0 (k + 4) :=
  caseT G.A (G.A.eqN (.var ⟨1, by omega⟩) G.A.zero) (G.A.eqN (.var ⟨1, by omega⟩) G.A.zero)
    (G.A.eqN (.var ⟨1, by omega⟩) G.A.zero)
    (stB G (k := k) (k + 4) (by omega) (beqT G.A (.var ⟨2, by omega⟩) G.A.zero)
      (prET G.A (.var ⟨2, by omega⟩) G.A.zero))
    (iteT G (fapp G.Xv (G.A.lit false) (G.A.lit true)) (fapp G.Xv (G.A.lit false) (G.A.lit true))
      (.var ⟨2, by omega⟩) G.A.zero) c r

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-! ## Contexts -/

/-- `(P : Prop) (b : Bool)` -/
def Δpb : Ctx ζ 0 0 2 := (Ctx.nil.snoc Expr.prop).snoc G.A.bool
/-- `(q : Bool) (a b : Nat)` -/
def Δqab : Ctx ζ 0 0 3 := ((Γb G.A).snoc G.A.nat).snoc G.A.nat
/-- `(F) (k n m : Nat) (h : n < k)` -/
def Δgo : Ctx ζ 0 0 5 :=
  ((((Ctx.nil.snoc (funTy G)).snoc G.A.nat).snoc G.A.nat).snoc G.A.nat).snoc (ltT G.A (v 2) (v 1))
/-- `(F) (k n m : Nat) (h : n < k + 1)` -/
def Δgs : Ctx ζ 0 0 5 :=
  ((((Ctx.nil.snoc (funTy G)).snoc G.A.nat).snoc G.A.nat).snoc G.A.nat).snoc (ltT G.A (v 2) (G.A.succ (v 1)))
/-- `Δgs, (rA : ¬ n = 0)` -/
def Δgr : Ctx ζ 0 0 6 := (Δgs G).snoc (reflT G.A (G.A.lit false) (G.A.eqN (v 2) G.A.zero))
/-- `(f)` -/
def Δf : Ctx ζ 0 0 1 := Ctx.nil.snoc (bbb G)
/-- `(f) (p q : Bool)` -/
def Δfb : Ctx ζ 0 0 3 := ((Δf G).snoc G.A.bool).snoc G.A.bool
/-- `(f) (n m : Nat) (R)` -/
def Δst : Ctx ζ 0 0 4 :=
  (((Δf G).snoc G.A.nat).snoc G.A.nat).snoc (recTy G (G.A.pmk (v 1) (v 2)))
/-- `(f) (a b : Nat) (p : a < eager (a + 1))` -/
def Δen : Ctx ζ 0 0 4 :=
  (((Δf G).snoc G.A.nat).snoc G.A.nat).snoc (ltT G.A (v 1) (eagerT G.A (G.A.succ (v 1))))
/-- `Δst, (c : Bool) (r : Bool.Reflects c (n = 0))` -/
def ΨAc : Ctx ζ 0 0 6 := ((Δst G).snoc G.A.bool).snoc (reflT G.A (v 4) (G.A.eqN (v 1) G.A.zero))
/-- `Δst, (r : Bool.Reflects b (n = 0))` -/
def ΨA (b : Bool) : Ctx ζ 0 0 5 := (Δst G).snoc (reflT G.A (G.A.lit b) (G.A.eqN (v 1) G.A.zero))
/-- `Δst, (rA : ¬ n = 0), (c : Bool) (r : Bool.Reflects c (m = 0))` -/
def ΨBc : Ctx ζ 0 0 7 := ((ΨA G false).snoc G.A.bool).snoc (reflT G.A (v 5) (G.A.eqN (v 2) G.A.zero))
/-- `Δst, (rA), (r : Bool.Reflects b (m = 0))` -/
def ΨB (b : Bool) : Ctx ζ 0 0 6 := (ΨA G false).snoc (reflT G.A (G.A.lit b) (G.A.eqN (v 2) G.A.zero))
/-- `Δst, (rA), (rB : ¬ m = 0), (c : Bool) (r : Bool.Reflects c (cond = true))` -/
def ΨCc : Ctx ζ 0 0 8 :=
  ((ΨB G false).snoc G.A.bool).snoc
    (reflT G.A (v 6) (G.A.eqB (condT G.A G.Xv (v 1) (v 2)) (G.A.lit true)))
/-- `Δst, (rA), (rB), (r : Bool.Reflects b (cond = true))` -/
def ΨC (b : Bool) : Ctx ζ 0 0 7 :=
  (ΨB G false).snoc (reflT G.A (G.A.lit b) (G.A.eqB (condT G.A G.Xv (v 1) (v 2)) (G.A.lit true)))

/-- The recursive call that the unfolding of `go` gives. -/
def recLam : Expr ζ 0 5 :=
  .lam (lift0 G.α) (.lam (ltT G.A (.app (lift0 G.hf) (v 5)) (.app (lift0 G.hf) (G.A.pmk (v 2) (v 3))))
    (goF G (v 0) (v 1) (v 5) (fp1T G.A (v 1) (G.A.pmk (v 2) (v 3)) (v 4) (v 5) (v 6))))

/-! ## The leaves -/

/-- One leaf: a context and a typing or a conversion in it. -/
inductive JD (ζ : Sigs) where
  | ty {n : Nat} (Γ : Ctx ζ 0 0 n) (e t : Expr ζ 0 n)
  | cv {n : Nat} (Γ : Ctx ζ 0 0 n) (t a b : Expr ζ 0 n)

/-- The check of a leaf. -/
def JD.chk (R : Rc ζ 0) : JD ζ → Bool
  | .ty Γ e t => okB R Γ && tyB R Γ e t
  | .cv Γ t a b => okB R Γ && cvB R Γ t a b

/-- The number of leaves. -/
def nLeaf : Nat := 37

/-- **The leaves.** -/
def leaf (i : Nat) : JD ζ :=
  match i with
  | 0 => .ty (Δpb G) (reflT G.A (v 1) (v 0)) Expr.prop
  | 1 => .ty (Γ2 G.A) (G.A.eqN (v 0) (v 1)) Expr.prop
  | 2 => .ty (Γbb G.A) (G.A.eqB (v 0) (v 1)) Expr.prop
  | 3 => .ty (Γ1 G.A) (prET G.A (v 0) G.A.zero) (reflT G.A (beqT G.A (v 0) G.A.zero) (G.A.eqN (v 0) G.A.zero))
  | 4 => .ty (Γb G.A) (decT G.A (v 0)) G.A.bool
  | 5 => .ty (Γb G.A) (rdecT G.A (v 0)) (reflT G.A (decT G.A (v 0)) (G.A.eqB (v 0) (G.A.lit true)))
  | 6 => .cv Ctx.nil G.A.bool (decT G.A (G.A.lit false)) (G.A.lit false)
  | 7 => .cv Ctx.nil G.A.bool (decT G.A (G.A.lit true)) (G.A.lit true)
  | 8 => .ty (Γ1 G.A) (decNT G.A G.X (v 0)) G.A.bool
  | 9 => .cv (Γ1 G.A) G.A.bool (decNT G.A G.X (v 0)) (beqT G.A (v 0) (oneT G.A))
  | 10 => .ty (Γ2 G.A) (addT G.X (v 0) (v 1)) G.A.nat
  | 11 => .ty (Γ2 G.A) (ltT G.A (v 0) (v 1)) Expr.prop
  | 12 => .ty (Δfb G) (.app (.app (v 0) (v 1)) (v 2)) G.A.bool
  | 13 => .ty (Δqab G) (iteT G (v 0) (v 0) (v 1) (v 2)) G.A.nat
  | 14 => .cv (Γ2 G.A) G.A.nat (iteT G (G.A.lit true) (G.A.lit true) (v 0) (v 1)) (v 0)
  | 15 => .cv (Γ2 G.A) G.A.nat (iteT G (G.A.lit false) (G.A.lit false) (v 0) (v 1)) (v 1)
  | 16 => .ty (ΨAc G) (stA G (v 4) (v 5)) G.A.nat
  | 17 => .cv (ΨA G true) G.A.nat (stA G (G.A.lit true) (v 4))
      (iteT G (fapp G.Xv (G.A.lit false) (G.A.lit true)) (fapp G.Xv (G.A.lit false) (G.A.lit true)) (v 2) G.A.zero)
  | 18 => .cv (ΨA G false) G.A.nat (stA G (G.A.lit false) (v 4))
      (stB G 4 (by decide) (beqT G.A (v 2) G.A.zero) (prET G.A (v 2) G.A.zero))
  | 19 => .ty (ΨBc G) (stB G 4 (by decide) (v 5) (v 6)) G.A.nat
  | 20 => .cv (ΨB G true) G.A.nat (stB G 4 (by decide) (G.A.lit true) (v 5))
      (iteT G (fapp G.Xv (G.A.lit true) (G.A.lit false)) (fapp G.Xv (G.A.lit true) (G.A.lit false)) (v 1) G.A.zero)
  | 21 => .cv (ΨB G false) G.A.nat (stB G 4 (by decide) (G.A.lit false) (v 5))
      (stC G 4 (by decide) (decT G.A (condT G.A G.Xv (v 1) (v 2))) (rdecT G.A (condT G.A G.Xv (v 1) (v 2))))
  | 22 => .ty (ΨCc G) (stC G 4 (by decide) (v 6) (v 7)) G.A.nat
  | 23 => .cv (ΨC G true) G.A.nat (stC G 4 (by decide) (G.A.lit true) (v 6))
      (addT G.X (addT G.X (rhoR G 4 (by decide)) (rhoR G 4 (by decide))) (oneT G.A))
  | 24 => .cv (ΨC G false) G.A.nat (stC G 4 (by decide) (G.A.lit false) (v 6))
      (addT G.X (rhoR G 4 (by decide)) (rhoR G 4 (by decide)))
  | 25 => .ty (ΓB G.A false) (fp1T G.A (v 0) (G.A.pmk (v 1) (v 2)) (v 3)
        (G.A.pmk (divT G.X (v 1) (twoT G.A)) (divT G.X (v 2) (twoT G.A))) (bgp1T G.A (v 1) (v 4)))
      (ltT G.A (divT G.X (v 1) (twoT G.A)) (v 0))
  | 26 => .ty (Δgo G) (goF G (v 0) (v 1) (G.A.pmk (v 2) (v 3)) (v 4)) G.A.nat
  | 27 => .ty (Γ2 G.A) (fp2T G.A (G.A.pmk (v 0) (v 1))) (ltT G.A (v 0) (eagerT G.A (G.A.succ (v 0))))
  | 28 => .cv (Γ1 G.A) G.A.nat (eagerT G.A (v 0))
      (eagerCase G.A (decT G.A (beqT G.A (v 0) (v 0))) (rdecT G.A (beqT G.A (v 0) (v 0))))
  | 29 => .ty (Γkc G.A) (eagerCase G.A (v 1) (v 2)) G.A.nat
  | 30 => .cv (Γkt G.A) G.A.nat (eagerCase G.A (G.A.lit true) (v 1)) (v 0)
  | 31 => .ty (Δf G) (FoV G) (funTy G)
  | 32 => .cv (Δgs G) G.A.nat (goF G (v 0) (G.A.succ (v 1)) (G.A.pmk (v 2) (v 3)) (v 4))
      (.app (.app (v 0) (G.A.pmk (v 2) (v 3))) (recLam G))
  | 33 => .ty (Δgs G) (recLam G) (recTy G (G.A.pmk (v 2) (v 3)))
  | 34 => .cv (Δst G) G.A.nat (.app (.app (FoV G) (G.A.pmk (v 1) (v 2))) (v 3))
      (stA G (k := 0) (beqT G.A (v 1) G.A.zero) (prET G.A (v 1) G.A.zero))
  | 35 => .cv (Δgr G) G.A.nat
      (.app (.app (recLam G).wk (G.A.pmk (divT G.X (v 2) (twoT G.A)) (divT G.X (v 3) (twoT G.A))))
        (bgp1T G.A (v 2) (v 5)))
      (goF G (v 0) (v 1) (G.A.pmk (divT G.X (v 2) (twoT G.A)) (divT G.X (v 3) (twoT G.A)))
        (fp1T G.A (v 1) (G.A.pmk (v 2) (v 3)) (v 4)
          (G.A.pmk (divT G.X (v 2) (twoT G.A)) (divT G.X (v 3) (twoT G.A))) (bgp1T G.A (v 2) (v 5))))
  | 36 => .cv (Δen G) G.A.nat (.app (.app (.app G.bw.e (v 0)) (v 1)) (v 2))
      (goF G (FoV G) (eagerT G.A (G.A.succ (v 1))) (G.A.pmk (v 1) (v 2)) (v 3))
  | _ => .ty Ctx.nil G.A.nat (.sort (.succ .zero))

end

/-! ## The parts, from an environment -/

/-- `fixParts` with `f` a variable. -/
def fixParts1 : Expr ζ 0 1 → Option (Expr ζ 0 1 × Expr ζ 0 1 × Expr ζ 0 1 × Expr ζ 0 1)
  | .app (.app (.app (.app _ α) μ) hf) F => some (α, μ, hf, F)
  | _ => none

/-- The parts at the bindings of `B`; the atom `gcd` and `X.fT` are not used by the leaves. -/
def lparts (T : Tab ζ) (B : Binds ζ) : Option (LParts ζ) :=
  match B ``Nat, B ``Bool, B ``Eq, B ``PSigma, B (.str ``Nat.bitwise "_unary") with
  | some (.ind (ι := ι) ηN _), some (.ind (ι := ι₂) ηB _), some (.ind (ι := ιE) ηE _),
      some (.ind (ι := ιP) ηP _), some (.const (kind := .def) (nl := 0) ηU) =>
    match natSig? ι, boolSig? ι₂, T.dv ηU with
    | some ⟨hN⟩, some ⟨hB⟩, .lam _ body =>
      if hE : 0 < ιE.nsorts then
        if hP : 0 < ιP.nsorts then
          if hc : 0 < ιP.nctors ⟨0, hP⟩ then do
            let (α, μ, hf, Fo) ← fixParts1 body
            let ltc ← chOf B ``LT.lt .zero
            let goC ← chOf B ``WellFounded.Nat.fix.go (.succ .zero)
            let α := α.inst (.sort .zero)
            let μ := μ.inst (.sort .zero)
            let hf := hf.inst (.sort .zero)
            let Q : GParts ζ :=
              { ηE, sE := ⟨0, hE⟩, ηP, sP := ⟨0, hP⟩, cP := ⟨0, hc⟩,
                lt := ltc, instLT := ← chOf B ``instLTNat .zero, gcd := ltc, go := goC,
                eager := ← chOf B ``WellFounded.Nat.eager .zero, beq := ← chOf B ``Nat.beq .zero,
                mod := ← chOf B ``Nat.mod .zero,
                refl := ← chOf B ``Bool.Reflects .zero,
                prE := ← chOf B (.str ``Nat.decEq "_proof_1") .zero,
                fp1 := ← chOf B (.str ``WellFounded.Nat.fix "_proof_1") (.succ .zero),
                fp2 := ← chOf B (.str ``WellFounded.Nat.fix "_proof_2") (.succ .zero),
                gp1 := ← chOf B ``Nat.bitwise_rec_lemma .zero,
                cases := ← chOf B ``Bool.casesOn (.succ .zero),
                dec := ← chOf B ``Decidable.decide .zero,
                rdec := ← chOf B ``Decidable.reflects_decide .zero,
                deqB := ← chOf B ``instDecidableEqBool .zero,
                α, μ, hf, F := .sort .zero }
            pure
              { A := gG ηN hN ηB hB Q
                X := bxM { div := ← chOf B ``Nat.div .zero, add := ← chOf B ``Nat.add .zero,
                           deqN := ← chOf B ``instDecidableEqNat .zero, fT := .sort .zero }
                goC, α, μ, hf, Fo, bw := ← chOf B ``Nat.bitwise .zero }
          else none
        else none
      else none
    | _, _, _ => none
  | _, _, _, _, _ => none

/-- The opaque constants of leaf `i`: the operations with an equation; `fix.go` and `eager` in the entry. -/
def leafStops (i : Nat) : List Name :=
  if i = 36 then [``Nat.div, ``Nat.mod, ``Nat.beq, ``WellFounded.Nat.fix.go, ``WellFounded.Nat.eager]
  else if i = 27 then [``Nat.div, ``Nat.mod, ``Nat.beq]
  else [``Nat.add, ``Nat.div, ``Nat.mod, ``Nat.beq]

/-- The check of leaf `i` over an environment. -/
def leafB (T : Tab ζ) (B : Binds ζ) (k i : Nat) : Bool :=
  match lparts T B with
  | some G => (leaf G i).chk (rc T (stopOf B (leafStops i)) k)
  | none => false

end Middle.Prim.Eq.PF
