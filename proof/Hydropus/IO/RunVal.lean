import Hydropus.IO.OneEq
import NaturalModel.Tower.LitInj

/-!
# The value of a run in a set model

`OneEq.lean` takes an equation `run F (F 0) rs = o` of the environment apart into the numbers of the questions. Here is the converse in a set model `N`: if the questions of a
trace have their numbers in `N`, then `run F t rs` has the value of the operations and the result (`RunC.val_run`). The environment has to prove the defining equations of `run`
and `pick`, which `runEqnsB` checks by name and statement. No numeral is computed.
-/

set_option autoImplicit false

namespace Hydropus.IO

/-! ## The defining equations -/

theorem run_noResp (F : KitFn) (t : Tree) : run F t noResp =
    pick (F (nat_lit 1) t (nat_lit 0)) (F (nat_lit 1) t (nat_lit 1)) (outWait (F (nat_lit 1) t (nat_lit 0)) (F (nat_lit 1) t (nat_lit 1))) := rfl

theorem run_resp (F : KitFn) (t : Tree) (r : Nat) (rs : Resp) : run F t (resp r rs) =
    pick (F (nat_lit 1) t (nat_lit 0)) (F (nat_lit 1) t (nat_lit 1))
      (outStep (F (nat_lit 1) t (nat_lit 0)) (F (nat_lit 1) t (nat_lit 1)) (run F (F (nat_lit 2) t r (nat_lit 0)) rs)) := rfl

theorem pick_zero (a : Nat) (w : Out) : pick (nat_lit 0) a w = outEnd a := rfl
theorem pick_succ (k a : Nat) (w : Out) : pick (Nat.succ k) a w = w := rfl

/-! Three functions read an outcome back, so that its value in a model determines it (`RunC.outM_inj`). -/

/-- The number of the first operation, and 0 at the end. -/
def outKind (o : Out) : Nat := List.casesOn (motive := fun _ => Nat) o.1 (nat_lit 0) fun p _ => p.1
/-- The argument of the first operation, and the result at the end. -/
def outArg (o : Out) : Nat :=
  List.casesOn (motive := fun _ => Nat) o.1 (Option.casesOn (motive := fun _ => Nat) o.2 (nat_lit 0) fun n => n) fun p _ => p.2
/-- The outcome after the first operation. -/
def outNext (o : Out) : Out := (List.casesOn (motive := fun _ => List (Nat × Nat)) o.1 List.nil fun _ l => l, o.2)

theorem kind_end (n : Nat) : outKind (outEnd n) = nat_lit 0 := rfl
theorem kind_wait (k a : Nat) : outKind (outWait k a) = k := rfl
theorem kind_step (k a : Nat) (o : Out) : outKind (outStep k a o) = k := rfl
theorem arg_end (n : Nat) : outArg (outEnd n) = n := rfl
theorem arg_wait (k a : Nat) : outArg (outWait k a) = a := rfl
theorem arg_step (k a : Nat) (o : Out) : outArg (outStep k a o) = a := rfl
theorem next_step (k a : Nat) (o : Out) : outNext (outStep k a o) = o :=
  match o with
  | (_, _) => rfl

open Lean Erasure EraseProof AsmNat
open Metalean (EnvWF Env Sigs Head Defeq)
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3 NaturalModel.E4
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.Tower.Cmp (SetModelOf val_eq_of_proof)

universe u

variable {ζ : Sigs}

/-! ## The declarations and what they mean

A check by name and type leaves open whether the declarations give a name the meaning that it has here. `sameB` compares the values too. -/

/-- A declaration to compare: the name, the universe parameters, the type, and the value of a definition. -/
abbrev DeclRef := Name × List Name × Lean.Expr × Option Lean.Expr

/-- The constants below `todo`, through types and the values of definitions. `own`: no constants of Lean's library. -/
partial def declRefs (env : Lean.Environment) (own : Bool) : List Name → NameSet → List DeclRef → List DeclRef
  | .nil, _, acc => acc
  | .cons n todo, seen, acc =>
    let lib := (env.getModuleIdxFor? n).any fun i => [`Init, `Std, `Lean].any (·.isPrefixOf env.header.moduleNames[i]!)
    if seen.contains n || own && lib then declRefs env own todo seen acc else
    match env.find? n with
    | none => declRefs env own todo seen acc
    | some ci =>
      let v := match ci with | .defnInfo d => some d.value | _ => none
      let more := match ci with | .inductInfo i => i.ctors | _ => (v.map (·.getUsedConstants.toList)).getD .nil
      declRefs env own (ci.type.getUsedConstants.toList ++ more ++ todo) (seen.insert n) ((n, ci.levelParams, ci.type, v) :: acc)

/-- The declarations on which the constants `ns` depend, as a term. -/
elab "declsOf% " "[" ns:ident,* "]" : term => do
  return toExpr (declRefs (← getEnv) false (← ns.getElems.toList.mapM fun n => do Elab.realizeGlobalConstNoOverloadWithInfo n) {} .nil)

/-- `declsOf%` without the declarations of Lean's library. -/
elab "ownDeclsOf% " "[" ns:ident,* "]" : term => do
  return toExpr (declRefs (← getEnv) true (← ns.getElems.toList.mapM fun n => do Elab.realizeGlobalConstNoOverloadWithInfo n) {} .nil)

/-- **The declarations `P` have `ds`**, with the same types and values. -/
def sameB (P : List ConstantInfo) (ds : List DeclRef) : Bool :=
  ds.all fun (n, us, ty, v) => match findDecl P n with
    | some ci => decide (ci.levelParams = us ∧ ci.type = ty) && match v, ci with
      | none, _ => true
      | some v, .defnInfo d => decide (d.value = v)
      | some _, _ => false
    | none => false

/-- What the reader has to know for an outcome of a run: `run` and the constructors of `Out` and `Resp`, with all that they mention. -/
def runRefs : List DeclRef := declsOf% [run, noResp, resp, outEnd, outWait, outStep]

/-- The definitions that the equations are about, with their types. -/
def eqnDefs : List (Name × Lean.Expr) :=
  (``pick, typeOf% pick) :: (``outKind, typeOf% outKind) :: (``outArg, typeOf% outArg) :: (``outNext, typeOf% outNext) :: .nil

/-- The equations, with their statements. -/
def eqnThms : List (Name × Lean.Expr) :=
  (``run_noResp, typeOf% run_noResp) :: (``run_resp, typeOf% run_resp) :: (``pick_zero, typeOf% pick_zero) :: (``pick_succ, typeOf% pick_succ) ::
    (``kind_end, typeOf% kind_end) :: (``kind_wait, typeOf% kind_wait) :: (``kind_step, typeOf% kind_step) ::
    (``arg_end, typeOf% arg_end) :: (``arg_wait, typeOf% arg_wait) :: (``arg_step, typeOf% arg_step) :: (``next_step, typeOf% next_step) :: .nil

/-- **The declarations have the equations of `run` and `pick`, and those that read an outcome back**, by name, kind and statement; and `run` and the outcomes have the meaning
that they have here (`runRefs`). -/
def runEqnsB (P : List ConstantInfo) : Bool :=
  (eqnDefs.all fun d => match findDecl P d.1 with
    | some (.defnInfo v) => decide (v.levelParams = .nil ∧ v.type = d.2)
    | _ => false) &&
  (eqnThms.all fun d => match findDecl P d.1 with
    | some ci => decide (ci.levelParams = .nil ∧ ci.type = d.2)
    | none => false) &&
  sameB P runRefs

/-- What `Entry.prove` has to declare for these equations and for the laws of the program. -/
def eqnNames : List Name := eqnThms.map (·.1)

/-! ## Values -/

section val

variable {E : Env ζ} (N : SetModelOf.{u} E)

/-- The value of an application depends on the values of its parts. -/
theorem val_app {f f' a a' : Metalean.Expr ζ 0 0} (h : N.val f = N.val f') (h' : N.val a = N.val a') : N.val (.app f a) = N.val (.app f' a') := by
  unfold SetModelOf.val at *
  rw [Metalean.StructSemantics.den_app, Metalean.StructSemantics.den_app, h, h']

end val

/-- `Nat.succ` of a numeral. -/
theorem succ_tr {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) {ηN : Head ζ (.inductive nSig)} {o : List Nat}
    (hs : B ``Nat.succ = some (.ctor ηN 0 1 o)) {vs : List (Metalean.Expr ζ 0 0)} {a : Lean.Expr} {k : Nat} (ha : TrM E B .nil .nil (lets vs) a (natLitM ηN k)) :
    TrM E B .nil .nil (lets vs) (.app (.const ``Nat.succ .nil) a) (natLitM ηN (k + 1)) := by
  obtain ⟨-, -, -, -, -, -, -, hp⟩ := natCtor_order henv hs
  obtain rfl : o = 0 :: List.nil := List.perm_singleton.mp hp
  have h := EraseProof.Test.NVL.tr_S (E := E) hs ha
  have e : (natLitM ηN (k + 1) : Metalean.Expr ζ 0 0) = EraseProof.Test.NVL.mS ηN (natLitM ηN k) := by
    simp only [natLitM, EraseProof.Test.NVL.mS]
    congr 1
  exact e ▸ h

section main

variable {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}

theorem eqn_of (henv : ProgEnv P ζ E B) (hE : EnvWF E) (h : runEqnsB P = true) {n : Name} {ty : Lean.Expr} (hm : (n, ty) ∈ eqnThms) :
    ∃ T t : Metalean.Expr ζ 0 0, TrM E B .nil .nil (lets .nil) ty T ∧ E[.nil] ⊢ t : T := by
  simp only [runEqnsB, Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.1.2 _ hm
  dsimp only at h
  split at h
  case h_2 => cases h
  rename_i v hv
  obtain ⟨hl, hty⟩ := of_decide_eq_true h
  obtain ⟨T, t, h1, -, h3⟩ := typed_of henv hE hv hl hty
  exact ⟨T, t, h1, h3⟩

theorem eqnDef_of (henv : ProgEnv P ζ E B) (hE : EnvWF E) (h : runEqnsB P = true) {n : Name} {ty : Lean.Expr} (hm : (n, ty) ∈ eqnDefs) :
    ∃ T t : Metalean.Expr ζ 0 0, TrM E B .nil .nil (lets .nil) ty T ∧ Cst E B n t ∧ E[.nil] ⊢ t : T := by
  simp only [runEqnsB, Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.1.1 _ hm
  dsimp only at h
  split at h
  case h_2 => cases h
  rename_i v hv
  obtain ⟨hl, hty⟩ := of_decide_eq_true h
  obtain ⟨T, t, h1, h2, h3⟩ := typed_of henv hE hv hl hty
  obtain ⟨η, hB, -⟩ := henv.lookup_def hv
  refine ⟨T, t, h1, ⟨fun us ⟨c, us', b, hc, hb, hs⟩ => ?_, fun vs => const_any h2 vs⟩, h3⟩
  cases hc
  rw [hB] at hb
  cases hb
  cases hs

variable {Tr : Metalean.Expr ζ 0 0} (C : RunC E B ηN Tr) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
  (hL : ∀ vs n, TrM E B .nil .nil (lets vs) (.lit (.natVal n)) (natLitM ηN n)) {o₁ : List Nat} (hs : B ``Nat.succ = some (.ctor ηN 0 1 o₁)) (hP : runEqnsB P = true)
  {ηQ : Head ζ (.inductive Metalean.Eq.sig)} (hQ : B ``Eq = some (.ind ηQ 0)) (hQb : (E.get ηQ).block = Metalean.Eq.block)
  (hTr : ∀ vs, TrM E B .nil .nil (lets vs) (.const ``Tree .nil) Tr) {f : Metalean.Expr ζ 0 0} (K : KitTy E ηN f Tr) (hf : E[.nil] ⊢ f : C.K) (N : SetModelOf.{u} E)

include hE hQ hQb in
/-- **An equation of `Out` that the environment proves holds in the model.** -/
theorem RunC.val_eq {vs : List (Metalean.Expr ζ 0 0)} {x y : Lean.Expr} {x' y' V p : Metalean.Expr ζ 0 0}
    (h : TrM E B .nil .nil (lets vs) (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Out .nil)) x) y) V) (hp : E[.nil] ⊢ p : V)
    (hx : TrM E B .nil .nil (lets vs) x x') (hy : TrM E B .nil .nil (lets vs) y y') (tx : E[.nil] ⊢ x' : C.O) (ty : E[.nil] ⊢ y' : C.O) : N.val x' = N.val y' :=
  val_eq_of_proof hE hQb C.tO tx ty (conv_tr hE h (tr_eq hQ (C.cO.2 _) hx hy) (Metalean.Quot.eqApp_congr hQb C.tO tx ty) hp) N

include henv hE hNat hn hL hP hQ hQb in
/-- **The value of an outcome determines it**: two traces of the same responses with the same value have the same operations and the same result. The traces give the shape only. -/
theorem RunC.outM_inj {R R' : Obs → Nat → Prop} {t t' : Obs} {rs : List Nat} {ops ops' : List (Nat × Nat)} {res res' : Option Nat} (T : Trace R t rs ops res)
    (T' : Trace R' t' rs ops' res') (h : N.val (C.outM ops res) = N.val (C.outM ops' res')) : ops = ops' ∧ res = res' := by
  have lit : ∀ n, E[.nil] ⊢ (natLitM ηN n : Metalean.Expr ζ 0 0) : mN ηN := fun n => NaturalModel.Struct3.SK.NT.natLit_typed hn n
  have inj := NaturalModel.Tower.Cmp.lit_inj hE hn N
  have hN := tr_nat (E := E) hNat
  have tN : E[.nil] ⊢ (mN ηN : Metalean.Expr ζ 0 0) : .sort (.succ .zero) := EraseProof.Test.NVL.mN_typed hn
  obtain ⟨_, kd, k0, ck, k1⟩ := eqnDef_of henv hE hP (n := ``outKind) (.tail _ (.head _))
  obtain ⟨_, ar, a0, ca, a1⟩ := eqnDef_of henv hE hP (n := ``outArg) (.tail _ (.tail _ (.head _)))
  obtain ⟨_, nx, n0, cn, n1⟩ := eqnDef_of henv hE hP (n := ``outNext) (.tail _ (.tail _ (.tail _ (.head _))))
  have tk : ∀ {o}, E[.nil] ⊢ o : C.O → E[.nil] ⊢ .app kd o : mN ηN := by
    intro o ho
    obtain ⟨_, g, q⟩ := spec henv hE k0 k1 (C.cO.2 _) ho
    exact conv_tr hE g (hN _) tN q
  have ta : ∀ {o}, E[.nil] ⊢ o : C.O → E[.nil] ⊢ .app ar o : mN ηN := by
    intro o ho
    obtain ⟨_, g, q⟩ := spec henv hE a0 a1 (C.cO.2 _) ho
    exact conv_tr hE g (hN _) tN q
  have tn : ∀ {o}, E[.nil] ⊢ o : C.O → E[.nil] ⊢ .app nx o : C.O := by
    intro o ho
    obtain ⟨_, g, q⟩ := spec henv hE n0 n1 (C.cO.2 _) ho
    exact conv_tr hE g (C.cO.2 _) C.tO q
  -- an equation between numbers
  have eN : ∀ {vs : List (Metalean.Expr ζ 0 0)} {x y : Lean.Expr} {x' y' V p : Metalean.Expr ζ 0 0},
      TrM E B .nil .nil (lets vs) (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Nat .nil)) x) y) V → E[.nil] ⊢ p : V →
      TrM E B .nil .nil (lets vs) x x' → TrM E B .nil .nil (lets vs) y y' → E[.nil] ⊢ x' : mN ηN → E[.nil] ⊢ y' : mN ηN → N.val x' = N.val y' :=
    fun h hp hx hy tx ty => val_eq_of_proof hE hQb tN tx ty (conv_tr hE h (tr_eq hQ (hN _) hx hy) (Metalean.Quot.eqApp_congr hQb tN tx ty) hp) N
  have trE : ∀ {vs : List (Metalean.Expr ζ 0 0)} {n : Lean.Expr} {n'}, TrM E B .nil .nil (lets vs) n n' →
      TrM E B .nil .nil (lets vs) (.app (.const ``outEnd .nil) n) (.app C.e n') := fun h => tr_app (C.ce.1 _) (C.ce.2 _) h
  have trW : ∀ {vs : List (Metalean.Expr ζ 0 0)} {k a : Lean.Expr} {k' a'}, TrM E B .nil .nil (lets vs) k k' → TrM E B .nil .nil (lets vs) a a' →
      TrM E B .nil .nil (lets vs) (.app (.app (.const ``outWait .nil) k) a) (.app (.app C.w k') a') := fun h1 h2 =>
    tr_app (Plain.app (C.cw.1 _)) (tr_app (C.cw.1 _) (C.cw.2 _) h1) h2
  have trS : ∀ {vs : List (Metalean.Expr ζ 0 0)} {k a o : Lean.Expr} {k' a' o'}, TrM E B .nil .nil (lets vs) k k' → TrM E B .nil .nil (lets vs) a a' →
      TrM E B .nil .nil (lets vs) o o' → TrM E B .nil .nil (lets vs) (.app (.app (.app (.const ``outStep .nil) k) a) o) (.app (.app (.app C.s k') a') o') := fun h1 h2 h3 =>
    tr_app (Plain.app (Plain.app (C.cs.1 _))) (tr_app (Plain.app (C.cs.1 _)) (tr_app (C.cs.1 _) (C.cs.2 _) h1) h2) h3
  -- the equations at numerals
  have kE : ∀ n, N.val (.app kd (.app C.e (natLitM ηN n))) = N.val (natLitM ηN 0) := by
    intro n
    obtain ⟨_, _, g0, q0⟩ := eqn_of henv hE hP (n := ``kind_end) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (hN _) (lit n)
    exact eN g1 q1 (tr_app (ck.1 _) (ck.2 _) (trE (.bvar rfl))) (hL _ 0) (tk (C.te (lit n))) (lit 0)
  have aE : ∀ n, N.val (.app ar (.app C.e (natLitM ηN n))) = N.val (natLitM ηN n) := by
    intro n
    obtain ⟨_, _, g0, q0⟩ := eqn_of henv hE hP (n := ``arg_end) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (hN _) (lit n)
    exact eN g1 q1 (tr_app (ca.1 _) (ca.2 _) (trE (.bvar rfl))) (.bvar rfl) (ta (C.te (lit n))) (lit n)
  have kW : ∀ k a, N.val (.app kd (.app (.app C.w (natLitM ηN k)) (natLitM ηN a))) = N.val (natLitM ηN k) := by
    intro k a
    obtain ⟨_, _, g0, q0⟩ := eqn_of henv hE hP (n := ``kind_wait) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (hN _) (lit k)
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hN _) (lit a)
    exact eN g2 q2 (tr_app (ck.1 _) (ck.2 _) (trW (.bvar rfl) (.bvar rfl))) (.bvar rfl) (tk (C.tw (lit k) (lit a))) (lit k)
  have aW : ∀ k a, N.val (.app ar (.app (.app C.w (natLitM ηN k)) (natLitM ηN a))) = N.val (natLitM ηN a) := by
    intro k a
    obtain ⟨_, _, g0, q0⟩ := eqn_of henv hE hP (n := ``arg_wait) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (hN _) (lit k)
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hN _) (lit a)
    exact eN g2 q2 (tr_app (ca.1 _) (ca.2 _) (trW (.bvar rfl) (.bvar rfl))) (.bvar rfl) (ta (C.tw (lit k) (lit a))) (lit a)
  have kS : ∀ k a {o}, E[.nil] ⊢ o : C.O → N.val (.app kd (.app (.app (.app C.s (natLitM ηN k)) (natLitM ηN a)) o)) = N.val (natLitM ηN k) := by
    intro k a o ho
    obtain ⟨_, _, g0, q0⟩ := eqn_of henv hE hP (n := ``kind_step) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (hN _) (lit k)
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hN _) (lit a)
    obtain ⟨_, g3, q3⟩ := spec henv hE g2 q2 (C.cO.2 _) ho
    exact eN g3 q3 (tr_app (ck.1 _) (ck.2 _) (trS (.bvar rfl) (.bvar rfl) (.bvar rfl))) (.bvar rfl) (tk (C.ts (lit k) (lit a) ho)) (lit k)
  have aS : ∀ k a {o}, E[.nil] ⊢ o : C.O → N.val (.app ar (.app (.app (.app C.s (natLitM ηN k)) (natLitM ηN a)) o)) = N.val (natLitM ηN a) := by
    intro k a o ho
    obtain ⟨_, _, g0, q0⟩ := eqn_of henv hE hP (n := ``arg_step) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (hN _) (lit k)
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hN _) (lit a)
    obtain ⟨_, g3, q3⟩ := spec henv hE g2 q2 (C.cO.2 _) ho
    exact eN g3 q3 (tr_app (ca.1 _) (ca.2 _) (trS (.bvar rfl) (.bvar rfl) (.bvar rfl))) (.bvar rfl) (ta (C.ts (lit k) (lit a) ho)) (lit a)
  have nS : ∀ k a {o}, E[.nil] ⊢ o : C.O → N.val (.app nx (.app (.app (.app C.s (natLitM ηN k)) (natLitM ηN a)) o)) = N.val o := by
    intro k a o ho
    obtain ⟨_, _, g0, q0⟩ := eqn_of henv hE hP (n := ``next_step) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (hN _) (lit k)
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hN _) (lit a)
    obtain ⟨_, g3, q3⟩ := spec henv hE g2 q2 (C.cO.2 _) ho
    exact C.val_eq hE hQ hQb N g3 q3 (tr_app (cn.1 _) (cn.2 _) (trS (.bvar rfl) (.bvar rfl) (.bvar rfl))) (.bvar rfl) (tn (C.ts (lit k) (lit a) ho)) ho
  induction T generalizing t' ops' res' with
  | @done t rs n _ _ =>
    have h1 := (kE n).symm.trans (val_app N (f := kd) rfl h)
    cases T' with
    | @done _ _ n' _ _ => exact ⟨rfl, congrArg some (inj _ _ ((aE n).symm.trans ((val_app N (f := ar) rfl h).trans (aE n'))))⟩
    | wait _ _ => cases inj _ _ (h1.trans (kW _ _))
    | step _ _ T' =>
      rw [C.outM_step T'.ne] at h1
      cases inj _ _ (h1.trans (kS _ _ (C.outM_ty hn T')))
  | @wait t c a _ _ =>
    have h1 := (kW (c + 1) a).symm.trans (val_app N (f := kd) rfl h)
    cases T' with
    | done _ _ => cases inj _ _ (h1.trans (kE _))
    | wait _ _ =>
      cases inj _ _ (h1.trans (kW _ _))
      cases inj _ _ ((aW _ a).symm.trans ((val_app N (f := ar) rfl h).trans (aW _ _)))
      exact ⟨rfl, rfl⟩
  | @step t c a r rs ops res _ _ T ih =>
    rw [C.outM_step T.ne] at h
    have h1 := (kS (c + 1) a (C.outM_ty hn T)).symm.trans (val_app N (f := kd) rfl h)
    cases T' with
    | done _ _ => cases inj _ _ (h1.trans (kE _))
    | step _ _ T' =>
      rw [C.outM_step T'.ne] at h h1
      cases inj _ _ (h1.trans (kS _ _ (C.outM_ty hn T')))
      cases inj _ _ ((aS _ a (C.outM_ty hn T)).symm.trans ((val_app N (f := ar) rfl h).trans (aS _ _ (C.outM_ty hn T'))))
      obtain ⟨rfl, rfl⟩ := ih T' ((nS _ a (C.outM_ty hn T)).symm.trans ((val_app N (f := nx) rfl h).trans (nS _ _ (C.outM_ty hn T'))))
      exact ⟨rfl, rfl⟩

include henv hE hNat hn hL hs hP hQ hQb hTr K hf

/-- **The induction over the trace**: the value of a run is that of its operations and its result. -/
theorem RunC.val_run {t : Obs} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat}
    (T : Trace (fun a n => N.val (a.tm ηN f) = N.val (natLitM ηN n)) t rs ops res) (ht : t.Node) :
    N.val (.app (.app (.app C.run f) (t.tm ηN f)) (C.respM rs)) = N.val (C.outM ops res) := by
  have lit : ∀ n, E[.nil] ⊢ (natLitM ηN n : Metalean.Expr ζ 0 0) : mN ηN := fun n => NaturalModel.Struct3.SK.NT.natLit_typed hn n
  have hN := tr_nat (E := E) hNat
  obtain ⟨T0, pk, h0, cp, t0⟩ := eqnDef_of henv hE hP (n := ``pick) (.head _)
  -- the type of `pick`
  have tp : ∀ {k a w}, E[.nil] ⊢ k : mN ηN → E[.nil] ⊢ a : mN ηN → E[.nil] ⊢ w : C.O → E[.nil] ⊢ .app (.app (.app pk k) a) w : C.O := by
    intro k a w hk ha hw
    obtain ⟨_, g1, q1⟩ := spec henv hE h0 t0 (hN _) hk
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hN _) ha
    obtain ⟨_, g3, q3⟩ := spec henv hE g2 q2 (C.cO.2 _) hw
    exact conv_tr hE g3 (C.cO.2 _) C.tO q3
  have pick_tr : ∀ {vs : List (Metalean.Expr ζ 0 0)} {k a w : Lean.Expr} {k' a' w' : Metalean.Expr ζ 0 0}, TrM E B .nil .nil (lets vs) k k' →
      TrM E B .nil .nil (lets vs) a a' → TrM E B .nil .nil (lets vs) w w' →
      TrM E B .nil .nil (lets vs) (.app (.app (.app (.const ``pick .nil) k) a) w) (.app (.app (.app pk k') a') w') := fun h1 h2 h3 =>
    tr_app (Plain.app (Plain.app (cp.1 _))) (tr_app (Plain.app (cp.1 _)) (tr_app (cp.1 _) (cp.2 _) h1) h2) h3
  -- its two equations
  have pz : ∀ {a w}, E[.nil] ⊢ a : mN ηN → E[.nil] ⊢ w : C.O → N.val (.app (.app (.app pk (natLitM ηN 0)) a) w) = N.val (.app C.e a) := by
    intro a w ha hw
    obtain ⟨_, _, g0, q0⟩ := eqn_of henv hE hP (n := ``pick_zero) (.tail _ (.tail _ (.head _)))
    obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (hN _) ha
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (C.cO.2 _) hw
    exact C.val_eq hE hQ hQb N g2 q2 (pick_tr (hL _ 0) (.bvar rfl) (.bvar rfl)) (tr_app (C.ce.1 _) (C.ce.2 _) (.bvar rfl)) (tp (lit 0) ha hw) (C.te ha)
  have ps : ∀ {k a w}, E[.nil] ⊢ a : mN ηN → E[.nil] ⊢ w : C.O → N.val (.app (.app (.app pk (natLitM ηN (k + 1))) a) w) = N.val w := by
    intro k a w ha hw
    obtain ⟨_, _, g0, q0⟩ := eqn_of henv hE hP (n := ``pick_succ) (.tail _ (.tail _ (.tail _ (.head _))))
    obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (hN _) (lit k)
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hN _) ha
    obtain ⟨_, g3, q3⟩ := spec henv hE g2 q2 (C.cO.2 _) hw
    exact C.val_eq hE hQ hQb N g3 q3 (pick_tr (succ_tr henv hs (.bvar rfl)) (.bvar rfl) (.bvar rfl)) (.bvar rfl) (tp (lit (k + 1)) ha hw) hw
  -- the two equations of `run`
  have rn : ∀ {t : Obs}, t.Node → N.val (.app (.app (.app C.run f) (t.tm ηN f)) C.nr) =
      N.val (.app (.app (.app pk ((t.ask 0).tm ηN f)) ((t.ask 1).tm ηN f)) (.app (.app C.w ((t.ask 0).tm ηN f)) ((t.ask 1).tm ηN f))) := by
    intro t ht
    have a0 := K.asked hn ht 0
    have a1 := K.asked hn ht 1
    obtain ⟨_, _, g0, q0⟩ := eqn_of henv hE hP (n := ``run_noResp) (.head _)
    obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (C.cK.2 _) hf
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hTr _) (K.node hn ht)
    have b0 := ask_tr hL (vs := t.tm ηN f :: f :: .nil) (x := 1) (i := 1) (j := 0) (.bvar rfl) (.bvar (i := 0) rfl)
    have b1 := ask_tr hL (vs := t.tm ηN f :: f :: .nil) (x := 1) (i := 1) (j := 1) (.bvar rfl) (.bvar (i := 0) rfl)
    exact C.val_eq hE hQ hQb N g2 q2 (C.run_tr (.bvar rfl) (.bvar rfl) (C.cnr.2 _))
      (pick_tr b0 b1 (tr_app (Plain.app (C.cw.1 _)) (tr_app (C.cw.1 _) (C.cw.2 _) b0) b1)) (C.trun hf (K.node hn ht) C.tnr) (tp a0 a1 (C.tw a0 a1))
  have rr : ∀ {t : Obs} (r : Nat) (rs : List Nat), t.Node → N.val (.app (.app (.app C.run f) (t.tm ηN f)) (C.respM (r :: rs))) =
      N.val (.app (.app (.app pk ((t.ask 0).tm ηN f)) ((t.ask 1).tm ηN f)) (.app (.app (.app C.s ((t.ask 0).tm ηN f)) ((t.ask 1).tm ηN f))
        (.app (.app (.app C.run f) ((t.next r).tm ηN f)) (C.respM rs)))) := by
    intro t r rs ht
    have a0 := K.asked hn ht 0
    have a1 := K.asked hn ht 1
    have tx := C.trun hf (K.node hn (.next r ht)) (C.respM_ty hn rs)
    obtain ⟨_, _, g0, q0⟩ := eqn_of henv hE hP (n := ``run_resp) (.tail _ (.head _))
    obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (C.cK.2 _) hf
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hTr _) (K.node hn ht)
    obtain ⟨_, g3, q3⟩ := spec henv hE g2 q2 (hN _) (lit r)
    obtain ⟨_, g4, q4⟩ := spec henv hE g3 q3 (C.cR.2 _) (C.respM_ty hn rs)
    have b0 := ask_tr hL (vs := C.respM rs :: natLitM ηN r :: t.tm ηN f :: f :: .nil) (x := 3) (i := 1) (j := 0) (.bvar rfl) (.bvar (i := 2) rfl)
    have b1 := ask_tr hL (vs := C.respM rs :: natLitM ηN r :: t.tm ηN f :: f :: .nil) (x := 3) (i := 1) (j := 1) (.bvar rfl) (.bvar (i := 2) rfl)
    have nx := tr_app (Plain.app (Plain.app (Plain.app (plain_bvar 3)))) (tr_app (Plain.app (Plain.app (plain_bvar 3))) (tr_app (Plain.app (plain_bvar 3))
      (tr_app (plain_bvar 3) (TrM.bvar rfl) (hL _ 2)) (TrM.bvar (i := 2) rfl)) (TrM.bvar (i := 1) rfl)) (hL (C.respM rs :: natLitM ηN r :: t.tm ηN f :: f :: .nil) 0)
    exact C.val_eq hE hQ hQb N g4 q4 (C.run_tr (.bvar rfl) (.bvar rfl) (tr_app (Plain.app (C.crs.1 _)) (tr_app (C.crs.1 _) (C.crs.2 _) (.bvar rfl)) (.bvar rfl)))
      (pick_tr b0 b1 (tr_app (Plain.app (Plain.app (C.cs.1 _))) (tr_app (Plain.app (C.cs.1 _)) (tr_app (C.cs.1 _) (C.cs.2 _) b0) b1) (C.run_tr (.bvar rfl) nx (.bvar rfl))))
      (C.trun hf (K.node hn ht) (C.respM_ty hn (r :: rs))) (tp a0 a1 (C.ts a0 a1 tx))
  induction T with
  | @done t rs n h0 h1 =>
    have a1 := K.asked hn ht 1
    cases rs with
    | nil => exact (rn ht).trans ((val_app N (val_app N (val_app N rfl h0) rfl) rfl).trans ((pz a1 (C.tw (K.asked hn ht 0) a1)).trans (val_app N rfl h1)))
    | cons r rs =>
      exact (rr r rs ht).trans ((val_app N (val_app N (val_app N rfl h0) rfl) rfl).trans
        ((pz a1 (C.ts (K.asked hn ht 0) a1 (C.trun hf (K.node hn (.next r ht)) (C.respM_ty hn rs)))).trans (val_app N rfl h1)))
  | @wait t c a h0 h1 =>
    have a0 := K.asked hn ht 0
    have a1 := K.asked hn ht 1
    exact (rn ht).trans ((val_app N (val_app N (val_app N rfl h0) rfl) rfl).trans ((ps a1 (C.tw a0 a1)).trans (val_app N (val_app N rfl h0) h1)))
  | @step t c a r₀ rs ops res h0 h1 T ih =>
    have a0 := K.asked hn ht 0
    have a1 := K.asked hn ht 1
    rw [C.outM_step T.ne]
    exact (rr r₀ rs ht).trans ((val_app N (val_app N (val_app N rfl h0) rfl) rfl).trans
      ((ps a1 (C.ts a0 a1 (C.trun hf (K.node hn (.next r₀ ht)) (C.respM_ty hn rs)))).trans (val_app N (val_app N (val_app N rfl h0) h1) (ih (.next r₀ ht)))))

end main

end Hydropus.IO
