import Hydropus.Univ.PartialRec
import LcnfProof.PassBN.FuelS
import EraseProof.MachineEnv.Sig

/-!
# A checker for erasures with their judgements

A tree (`Tr`) names the rule of `ErJ` at each node, and the places of its judgements among the conclusions `js` of an accepted certificate
(`Cert.run`). `ck` follows the tree and gives the erased term. It has the rules of `ErJ` that need no quotient or contradiction. A `fix` has one
member; its recursive calls are checked by `dcB` of `PartialRec.lean`, at the arguments that the invariant `MkOK` describes. A `case` needs conversions under the equations of its branches: they are trees of `PartialConvTree.lean`. The rule `run` replaces a closed part of
the emitted term by its value, so a projection function at an instance needs no `case`.
-/

set_option autoImplicit false
set_option Elab.async false

open Metalean EraseProof

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.Metalean.StructSemantics.Cert
open _root_.NaturalModel.Struct3 (ν0 headPos)
open _root_.NaturalModel.Struct3.EmitTLP (lbEqB)
open _root_.NaturalModel.E4.Gen (Cx Lab StrLab ctorTerm At WCtx wkF)
open _root_.NaturalModel.Struct3.SK.GP (lams)
open _root_.NaturalModel.E4.Gen.EnvEq (eqE eqE_sound)
open LcnfProof.PassB.N (evalS natOpOf)

variable {ζ : Sigs}

/-- Whether `e` is a proof, by the places of its type and of the sort of the type. -/
def isPf (js : Array (Jd ζ 0)) (i j : ℕ) {n : ℕ} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n) : Option Bool := do
  let T ← eqAt js i Γ e e
  let l ← srtAt js j Γ T
  return decide (l.eval ν0 = 0)

/-- `T` is an arity: the domains have their sorts at the places `is`. -/
def arB (js : Array (Jd ζ 0)) {n : ℕ} (Γ : Ctx ζ 0 0 n) : List ℕ → {b : ℕ} → Ctx ζ 0 n b → Expr ζ 0 b → Bool
  | _, _, _, .sort _ => true
  | i :: is, _, Δ, .forallE A T => (srtAt js i (Γ ++ Δ) A).isSome && arB js Γ is (Δ.snoc A) T
  | _, _, _, _ => false

/-! ## Values of closed terms -/

/-- The operations on `Nat`, with their arity only: a complete call has no value here. -/
def R0 : LcnfProof.Sim.Realizer := fun c => (natOpOf c).map fun op => (op.ar, fun _ => none)

/-! ## The tree -/

/-- A tree of rule instances of `ErJ`. The numbers are places of judgements; the first two are those for the oracle of proofs. -/
inductive Tr (ζ : Sigs) : Type
  | proof (i j : ℕ)
  | arity (i : ℕ) (is : List ℕ)
  | conv {m : ℕ} (e' : Expr ζ 0 m) (i : ℕ) (t : Tr ζ)
  | run (fuel : ℕ) (tb : LBTerm) (t : Tr ζ)
  | var
  | app (i j k l : ℕ) (f a : Tr ζ)
  | lam (i j k l : ℕ) (b : Tr ζ)
  | lamP (i j : ℕ) (tb : LBTerm)
  | letE (i j : ℕ) (v b : Tr ζ)
  | const (c : Lean.Name) (i j : ℕ)
  | ctor (c : Lean.Name) (k : ℕ) (is : Fin k → ℕ) (ts : Fin k → Tr ζ)
  | convG {m : ℕ} (e' : Expr ζ 0 m) (i : ℕ) (c : Cvt ζ) (t : Tr ζ)
  | cas {m : ℕ} (maj : Expr ζ 0 m) (i j i' j' s : ℕ) (tm : Tr ζ) (k : ℕ) (cs : Fin k → Lean.Name) (is : Fin k → ℕ) (ts : Fin k → Tr ζ)
  /-- The emitted term `tb` has the head form that `t` describes, with the constants `ks` unfolded. -/
  | head (fuel : ℕ) (ks : List Kername) (tb : LBTerm) (t : Tr ζ)
  /-- A fixpoint of type `Π Δ, B`, with recursion on the variable `p` of the context with `Δ`. -/
  | fix {n k : ℕ} (Δ : Ctx ζ 0 n (n + k)) (B : Expr ζ 0 (n + k)) (ra p i : ℕ) (is : List ℕ) (iv iB : ℕ) (t : Tr ζ)
  /-- A recursive call of the variable `v` at `as`; the places `is`, `ps` and the steps `d`, `ds` are for `dcB`, and `sp` is for `spB`. -/
  | rcall {m : ℕ} (v : ℕ) (i j : ℕ) (is ps sp : List ℕ) (d : SubStep ζ) (ds : List (SubStep ζ)) (k : ℕ) (as : Fin k → Expr ζ 0 m)
      (ts : Fin k → Tr ζ)

/-- What the checker reads: the program, its declarations in λ□, and the constants that may be kept. `lo`: a kept constant is at this position or
an older one. -/
structure Rd (ζ : Sigs) where
  P : List Lean.ConstantInfo
  B : Binds ζ
  ds : List Lean.ConstantInfo
  lu : GlobalDeclarations
  S : List At
  js : Array (Jd ζ 0)
  lo : ℕ

/-- The name of the constructor `c` in λ□, if `c` is the constructor `k` of the sort `s` of the head at the position `p`, and its block is declared
(for its constructors with `prop`, for a `case` without). -/
def ctorAt? (r : Rd ζ) (prop : Bool) (c : Lean.Name) (p s k : ℕ) : Option _root_.NaturalModel.E4.CtorName :=
  match r.B c, findDecl r.P c with
  | some (.ctor η s' k' o), some (.ctorInfo cv) => match r.B cv.induct, findDecl r.P cv.induct with
    | some (.ind η' _), some (.inductInfo iv) =>
      if headPos η = p ∧ headPos η' = p ∧ s'.val = s ∧ k'.val = k ∧ (WCtx.mk r.ds r.lu .nil .nil .nil none).declB iv prop = true then
        some ⟨WCtx.iid iv, cv.cidx, cv.numParams, (List.range o.length).map o.idxOf⟩
      else none
    | _, _ => none
  | _, _ => none

/-- The constant `c` is at the position `p`, and is kept at the pattern `z`. -/
def cstB (r : Rd ζ) (c : Lean.Name) (p : ℕ) (z : List Bool) : Bool :=
  match r.B c with
  | some (.const η) => decide (headPos η = p) && decide (r.lo ≤ p) && r.S.contains (c, z)
  | _ => false

/-- The node `fix`, with the check `rec` of the body. -/
def ckFix (r : Rd ζ) {n' k : ℕ} (Δ : Ctx ζ 0 n' (n' + k)) (B : Expr ζ 0 (n' + k)) (ra p i : ℕ) (is : List ℕ) (iv iB : ℕ)
    (rec : {m n : ℕ} → Cx ζ (Lab ζ) m n → Expr ζ 0 m → Option LBTerm) {m n : ℕ} (C : Cx ζ (Lab ζ) m n) (e : Expr ζ 0 m) : Option LBTerm :=
  if h : n' = n then do
    let Δ : Ctx ζ 0 n (n + k) := h ▸ Δ
    let B : Expr ζ 0 (n + k) := h ▸ B
    guard (eqE (← eqAt r.js i C.Γ (e.subst C.s) (e.subst C.s)) (Δ.pi B))
    guard (tlB r.js C.Γ Δ is)
    guard (eqE (← eqAt r.js iv (C.Γ ++ Δ) ((e.subst C.s).applyBound k) ((e.subst C.s).applyBound k)) B)
    guard (!(← isPf r.js iv iB (C.Γ ++ Δ) ((e.subst C.s).applyBound k)))
    guard (ra < k)
    if hp : p < n + k then match (C.Γ ++ Δ).get ⟨p, hp⟩ with
      | .ind η si ls ps ix => do
        let l : StrLab ζ := ⟨η, ls, fun _ => n + k, fun _ => C.Γ ++ Δ, fun _ => si, fun _ => ps, fun _ => ix, fun _ => .var ⟨p, hp⟩⟩
        let tb ← rec (C.fixBody (Ns := 1) (.str l) (List.ofFn fun v => .var v) (fun _ => e) (fun _ => k) (fun _ => Δ) 0)
          ((e.wkN 1).applyBound k)
        return .fix [⟨.anon, lams k tb, ra⟩] 0
      | _ => none
    else none
  else none

/-- The node `rcall`, with the check `rec` of each argument. -/
def ckCall (E : Env ζ) (r : Rd ζ) {m' : ℕ} (v i j : ℕ) (is ps sp : List ℕ) (d : SubStep ζ) (ds : List (SubStep ζ)) {k : ℕ}
    (as : Fin k → Expr ζ 0 m') {m n : ℕ} (rec : Fin k → Expr ζ 0 m → Option LBTerm) (C : Cx ζ (Lab ζ) m n) (e : Expr ζ 0 m) : Option LBTerm :=
  if h : m' = m ∧ v < m then
    match C.mk ⟨v, h.2⟩ with
    | some μ => if hk : μ.nargs = k then do
        let as : Fin μ.nargs → Expr ζ 0 m := fun a => h.1 ▸ as (a.cast hk)
        guard (eqE e ((Expr.var ⟨v, h.2⟩).apps as))
        guard (!(← isPf r.js i j C.Γ (e.subst C.s)))
        guard (dcB E r.js C.Γ C.eqs μ (List.ofFn fun a => (as a).subst C.s) is ps d ds)
        discard <| spB r.js C.Γ (C.s ⟨v, h.2⟩) sp fun a => (as a).subst C.s
        let tas ← seqF fun a => rec (a.cast hk) (as a)
        return mkApps (.bvar (m - 1 - v)) (List.ofFn tas.1)
      else none
    | none => none
  else none

/-- **The checker**: the erasure of `e` that the tree describes. -/
def ck (E : Env ζ) (r : Rd ζ) : Tr ζ → {m n : ℕ} → Cx ζ (Lab ζ) m n → Expr ζ 0 m → Option LBTerm
  | .proof i j, _, _, C, e => do
    guard (← isPf r.js i j C.Γ (e.subst C.s))
    return .box
  | .arity i is, _, _, C, e => do
    let T ← eqAt r.js i C.Γ (e.subst C.s) (e.subst C.s)
    guard (arB r.js C.Γ is .nil T)
    return .box
  | .conv (m := m') e' i t, m, _, C, e =>
    if h : m' = m then do
      discard <| eqAt r.js i C.Γ (e.subst C.s) ((h ▸ e' : Expr ζ 0 m).subst C.s)
      ck E r t C (h ▸ e')
    else none
  | .run fuel tb t, _, _, C, e => do
    let v ← ck E r t C e
    let v' ← evalS R0 fuel (_root_.NaturalModel.Struct3.Anon.mapLenvA r.lu) tb
    guard (closedn 0 tb && lbEqB v' v)
    return tb
  | .var, m, _, C, e => match e with
    | .var v => if (C.mk v).isNone then some (.bvar (m - 1 - v.val)) else none
    | _ => none
  | .app i j k l tf ta, _, _, C, e => match e with
    | .app f a => do
      guard (!(← isPf r.js i j C.Γ ((Expr.app f a).subst C.s)))
      match ← eqAt r.js k C.Γ (f.subst C.s) (f.subst C.s) with
      | .forallE t _ => do
        guard (eqE (← eqAt r.js l C.Γ (a.subst C.s) (a.subst C.s)) t)
        return .app (← ck E r tf C f) (← ck E r ta C a)
      | _ => none
    | _ => none
  | .lam i j k l tb, _, _, C, e => match e with
    | .lam t b => do
      guard (!(← isPf r.js i j C.Γ ((Expr.lam t b).subst C.s)))
      let t' ← eqAt r.js k (C.Γ.snoc (t.subst C.s)) (b.subst C.s.lift) (b.subst C.s.lift)
      discard <| srtAt r.js l (C.Γ.snoc (t.subst C.s)) t'
      return .lambda .anon (← ck E r tb (C.ext (t.subst C.s)) b)
    | _ => none
  | .lamP i j tb, m, _, C, e => match e with
    | .lam t b => do
      guard (← isPf r.js i j C.Γ ((Expr.lam t b).subst C.s))
      guard (closedn (m + 1) tb)
      return .lambda .anon tb
    | _ => none
  | .letE i j tv tb, _, _, C, e => match e with
    | .letE _ v b => do
      discard <| eqAt r.js i C.Γ (v.subst C.s) (v.subst C.s)
      discard <| eqAt r.js j C.Γ (b.subst (C.letv (v.subst C.s)).s) (b.subst (C.letv (v.subst C.s)).s)
      return .letIn .anon (← ck E r tv C v) (← ck E r tb (C.letv (v.subst C.s)) b)
    | _ => none
  | .const c i j, _, _, C, e => match e with
    | .const η ls => do
      guard (!(← isPf r.js i j C.Γ (.const η ls)))
      guard (cstB r c (headPos η) (List.ofFn (_root_.NaturalModel.E4.zpat ls)))
      return .const (toKername c)
    | _ => none
  | .ctor c k is ts, _, _, C, e => match e with
    | .ctor (ι := ι) η s c' _ ps fds rs => do
      let nm ← ctorAt? r true c (headPos η) s.val c'.val
      if h : nm.npars = ι.nparams ∧ k = ι.nparams + (ι.ctors s c').nfields + (ι.ctors s c').nrecFields then do
        let ip : Fin nm.npars → Fin k := fun p => ⟨p.val, by omega⟩
        let jf : Fin (ι.ctors s c').nfields → Fin k := fun f => ⟨ι.nparams + f.val, by omega⟩
        let jr : Fin (ι.ctors s c').nrecFields → Fin k := fun f => ⟨ι.nparams + (ι.ctors s c').nfields + f.val, by omega⟩
        let tyOf (i : Fin k) (a : Expr ζ 0 _) := eqAt r.js (is i) C.Γ (a.subst C.s) (a.subst C.s)
        discard <| seqF fun p => tyOf (ip p) (ps (p.cast h.1))
        discard <| seqF fun f => tyOf (jf f) (fds f)
        discard <| seqF fun f => tyOf (jr f) (rs f)
        let tq ← seqF fun p => ck E r (ts (ip p)) C (ps (p.cast h.1))
        let tf ← seqF fun f => ck E r (ts (jf f)) C (fds f)
        let tr ← seqF fun f => ck E r (ts (jr f)) C (rs f)
        return ctorTerm nm (List.ofFn tq.1) (List.ofFn tf.1 ++ List.ofFn tr.1)
      else none
    | _ => none
  | .convG (m := m') e' i c t, m, _, C, e =>
    if h : m' = m then do
      guard (eqE (← cvk E r.js c C.Γ C.eqs (e.subst C.s)) ((h ▸ e' : Expr ζ 0 m).subst C.s))
      discard <| eqAt r.js i C.Γ ((h ▸ e' : Expr ζ 0 m).subst C.s) ((h ▸ e' : Expr ζ 0 m).subst C.s)
      ck E r t C (h ▸ e')
    else none
  | .cas (m := m') maj i j i' j' s tm k cs is ts, m, n, C, e =>
    if h : m' = m then do
      let maj : Expr ζ 0 m := h ▸ maj
      guard (!(← isPf r.js i j C.Γ (e.subst C.s)))
      guard (!(← isPf r.js i' j' C.Γ (maj.subst C.s)))
      match ← eqAt r.js i' C.Γ (maj.subst C.s) (maj.subst C.s) with
      | .ind (ι := ι) η si ls ps ix =>
        discard <| srtAt r.js s C.Γ (.ind η si ls ps ix)
        if hk : k = ι.nctors si then do
          let f : Fin (ι.nctors si) → Fin k := fun c => c.cast hk.symm
          let nm ← seqF fun c => ctorAt? r false (cs (f c)) (headPos η) si.val c.val
          let nm₀ ← (List.ofFn nm.1).head?
          guard (∀ c, (nm.1 c).ind = nm₀.ind ∧ (nm.1 c).npars = nm₀.npars ∧ (nm.1 c).tag = c.val ∧
            ∀ j ∈ (nm.1 c).order, j < (ι.ctors si c).nfields + (ι.ctors si c).nrecFields)
          guard (∀ c, (eqAt r.js (is (f c)) (n := n + (ι.ctors si c).nfields + (ι.ctors si c).nrecFields)
            (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (wkF si c (e.subst C.s)) (wkF si c (e.subst C.s))).isSome)
          let tb ← seqF fun c => ck E r (ts (f c)) (C.branch E η si c ls ps ix (maj.subst C.s) (nm.1 c).order) (e.wkN (nm.1 c).order.length)
          return .case (nm₀.ind, nm₀.npars) (← ck E r tm C maj) (List.ofFn fun c => (List.replicate (nm.1 c).order.length .anon, tb.1 c))
        else none
      | _ => none
    else none
  | .head fuel ks tb t, m, _, C, e => do
    let v ← ck E r t C e
    guard (closedn m tb && lbEqB (hn (_root_.NaturalModel.Struct3.Anon.mapLenvA r.lu) ks m fuel tb) v)
    return tb
  | .fix Δ B ra p i is iv iB t, _, _, C, e => ckFix r Δ B ra p i is iv iB (ck E r t) C e
  | .rcall v i j is ps sp d ds _ as ts, _, _, C, e => ckCall E r v i j is ps sp d ds as (fun a => ck E r (ts a) C) C e

/-! ## The checker is correct -/

open _root_.NaturalModel.E4.Gen (Sys)
open _root_.NaturalModel.Struct3 (OracleOK)
open _root_.NaturalModel.E4 (canonTy canonTy_iff_of_typed zpat)

/-- What the correctness of `ck` uses of the system `X` and of the judgements `J`. -/
structure RdOK (E : Env ζ) (X : Sys ζ (Lab ζ)) (J : Judg ζ) (r : Rd ζ) : Prop where
  wf : EnvWF E
  js : ∀ j ∈ r.js, J j.Γ j.a j.b j.t
  defeq : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}, J Γ a b t → E[Γ] ⊢ a ≡ b : t
  right : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}, J Γ a b t → J Γ b b t
  pf : OracleOK E X.pf
  ty : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {e : Expr ζ 0 n}, X.ty Γ e = canonTy E Γ e
  cv : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : _} {a b : Expr ζ 0 n}, CvJ E J Γ G a b → X.Cv Γ G a b
  sim : ∀ {fuel m : ℕ} {t v : LBTerm}, closedn 0 t = true → evalS R0 fuel (_root_.NaturalModel.Struct3.Anon.mapLenvA r.lu) t = some v → X.Sim m t v
  hd : ∀ (ks : List Kername) (fuel m : ℕ) (t : LBTerm), X.Sim m t (hn (_root_.NaturalModel.Struct3.Anon.mapLenvA r.lu) ks m fuel t)
  dc : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : _} {μ : _} {as : List (Expr ζ 0 n)}, DcJ E J Γ G μ as → X.Dc Γ G μ as
  cst : ∀ {c : Lean.Name} {kind : ConstKind} {nl : ℕ} {η : Head ζ (.const kind nl)} {p : _root_.NaturalModel.E4.ZPat nl},
    r.B c = some (.const η) → (c, List.ofFn p) ∈ r.S → r.lo ≤ headPos η → X.A.const η p ∧ X.N.cst η p = toKername c
  ctor : ∀ {c : Lean.Name} {ι : IndSig} {η : Head ζ (.inductive ι)} {s k : ℕ} {nm : _root_.NaturalModel.E4.CtorName} (z : _) (prop : Bool),
    ctorAt? r prop c (headPos η) s k = some nm → (match prop with | true => X.A.ctor η z | false => X.A.cas η z) ∧ X.N.ctor η s k = nm

section
variable {E : Env ζ} {X : Sys ζ (Lab ζ)} {J : Judg ζ} {r : Rd ζ} (H : RdOK E X J r)

/-- Reads a hypothesis `ck … = some _` as the results of its parts. -/
local macro "parts " h:ident : tactic => `(tactic| simp only [ck, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, discard_some,
  Option.pure_def, Option.some.injEq, exists_const, reduceCtorEq] at $h:ident)

include H

theorem RdOK.eqAt {i n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n} (h : eqAt r.js i Γ a b = some t) : J Γ a b t := eqAt_ok H.js h

theorem RdOK.srtAt {i n : ℕ} {Γ : Ctx ζ 0 0 n} {t : Expr ζ 0 n} {l : Level 0} (h : srtAt r.js i Γ t = some l) : J Γ t t (.sort l) :=
  srtAt_ok H.js h

theorem RdOK.isPf {i j n : ℕ} {Γ : Ctx ζ 0 0 n} {e : Expr ζ 0 n} {b : Bool} (hΓ : E[Γ] ⊢ ok) (h : isPf r.js i j Γ e = some b) :
    ∃ T l, J Γ e e T ∧ J Γ T T (.sort l) ∧ X.pf Γ e = b := by
  simp only [Gen.isPf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨T, h1, l, h2, rfl⟩ := h
  have h1 := H.eqAt h1
  have h2 := H.srtAt h2
  exact ⟨T, l, h1, h2, Bool.eq_iff_iff.2 ((H.pf Γ e T l hΓ (H.defeq h1) (H.defeq h2)).trans decide_eq_true_iff.symm)⟩

theorem RdOK.arB {n : ℕ} {Γ : Ctx ζ 0 0 n} : ∀ {is : List ℕ} {b : ℕ} {Δ : Ctx ζ 0 n b} {T : Expr ζ 0 b}, arB r.js Γ is Δ T = true → TeleJ J Γ Δ →
    ∃ (b' : ℕ) (Δ' : Ctx ζ 0 n b') (v : Level 0), Δ.pi T = Δ'.pi (.sort v) ∧ TeleJ J Γ Δ' := by
  intro is
  induction is with
  | nil => intro b Δ T h hΔ; cases T <;> simp only [Gen.arB, Bool.false_eq_true] at h; exact ⟨_, Δ, _, rfl, hΔ⟩
  | cons i is ih =>
    intro b Δ T h hΔ
    cases T <;> simp only [Gen.arB, Bool.false_eq_true, Bool.and_eq_true, Option.isSome_iff_exists] at h
    · exact ⟨_, Δ, _, rfl, hΔ⟩
    · obtain ⟨⟨l, h1⟩, h2⟩ := h
      exact ih (Δ := Δ.snoc _) h2 ⟨hΔ, l, H.srtAt h1⟩

omit H in
theorem ctx_le : ∀ {a b : ℕ}, Ctx ζ 0 a b → a ≤ b
  | _, _, .nil => Nat.le_refl _
  | _, _, .snoc Δ _ => Nat.le_succ_of_le (ctx_le Δ)

/-- **An accepted tree gives the erasure with its judgements.** -/
theorem RdOK.sound : ∀ (τ : Tr ζ) {m n : ℕ} (C : Cx ζ (Lab ζ) m n) (e : Expr ζ 0 m) (tb : LBTerm), MkOK E C → (E[C.Γ] ⊢ ok) →
    ck E r τ C e = some tb → ErJ E X J C e tb := by
  intro τ
  induction τ with
  | proof i j =>
    intro m n C e tb _ hΓ h
    parts h
    obtain ⟨b, h1, hb, rfl⟩ := h
    obtain ⟨T, l, h4, h5, h6⟩ := H.isPf hΓ h1
    exact .proof (h6.trans hb) h4 h5
  | arity i is =>
    intro m n C e tb _ hΓ h
    parts h
    obtain ⟨T, h1, h3, rfl⟩ := h
    have h1 := H.eqAt h1
    obtain ⟨b', Δ, v, e1, h5⟩ := H.arB h3 trivial
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (ctx_le Δ)
    obtain rfl : T = Δ.pi (.sort v) := e1
    exact .arity Δ v (H.ty.trans ((canonTy_iff_of_typed H.wf hΓ (H.defeq h1)).2 ⟨k, Δ, v, IsType.typeEq (H.defeq h1).regular⟩)) h1 h5
  | conv e' i τ ih =>
    intro m n C e tb hm hΓ h
    simp only [ck] at h
    split at h
    · rename_i hmm
      subst hmm
      parts h
      obtain ⟨⟨T, h1⟩, h2⟩ := h
      have h1 := H.eqAt h1
      exact .conv (H.cv (.defeq h1)) (H.right h1) (ih C _ tb hm hΓ h2)
    · cases h
  | run fuel t τ ih =>
    intro m n C e tb hm hΓ h
    parts h
    obtain ⟨v, h1, v', h2, h3, rfl⟩ := h
    simp only [Bool.and_eq_true] at h3
    obtain rfl := _root_.NaturalModel.Struct3.EmitTLP.lbEqB_sound h3.2
    exact .run (H.sim h3.1 h2) (LcnfProof.Sim.closedn_mono _ 0 m h3.1 (Nat.zero_le _)) (ih C e _ hm hΓ h1)
  | var =>
    intro m n C e tb hm hΓ h
    cases e <;> simp only [ck, reduceCtorEq] at h
    split at h <;> cases h
    rename_i hv
    exact .var _ (Option.isNone_iff_eq_none.1 hv)
  | app i j k l τf τa ihf iha =>
    intro m n C e tb hm hΓ h
    cases e <;> simp only [ck, reduceCtorEq] at h
    rename_i f a
    parts h
    obtain ⟨b, h1, hb, T, h3, h2⟩ := h
    split at h2
    · parts h2
      obtain ⟨A, h4, hA, uf, h5, ua, h6, rfl⟩ := h2
      obtain rfl := eqE_sound hA
      obtain ⟨_, _, _, _, h7⟩ := H.isPf hΓ h1
      exact .app (h7.trans (by simpa using hb)) (H.eqAt h3) (H.eqAt h4) (ihf C f uf hm hΓ h5) (iha C a ua hm hΓ h6)
    · cases h2
  | lam i j k l τ ih =>
    intro m n C e tb hm hΓ h
    cases e <;> simp only [ck, reduceCtorEq] at h
    rename_i t b
    parts h
    obtain ⟨p, h1, hp, T, h3, ⟨s, h4⟩, u, h5, rfl⟩ := h
    obtain ⟨_, _, h6, _, h7⟩ := H.isPf hΓ h1
    obtain ⟨_, ht, _, _⟩ := (H.defeq h6).lam_inv
    refine .lam (h7.trans (by simpa using hp)) (H.srtAt h4) (H.eqAt h3) (ih _ b u (hm.ext hΓ _) (hΓ.snoc ht) h5)
  | lamP i j t =>
    intro m n C e tb hm hΓ h
    cases e <;> simp only [ck, reduceCtorEq] at h
    parts h
    obtain ⟨p, h1, hp, hc, rfl⟩ := h
    obtain ⟨_, _, h3, h4, h5⟩ := H.isPf hΓ h1
    exact .lamP (h5.trans hp) hc h3 h4
  | letE i j τv τb ihv ihb =>
    intro m n C e tb hm hΓ h
    cases e <;> simp only [ck, reduceCtorEq] at h
    rename_i t v b
    parts h
    obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, uv, h3, ub, h4, rfl⟩ := h
    refine .letE (H.eqAt h1) (H.eqAt h2) (ihv C v uv hm hΓ h3) (ihb _ b ub (hm.letv _) hΓ h4)
  | const c i j =>
    intro m n C e tb hm hΓ h
    cases e <;> simp only [ck, reduceCtorEq] at h
    rename_i kind nl η ls
    parts h
    obtain ⟨p, h1, hp, hc, rfl⟩ := h
    obtain ⟨_, _, _, _, h3⟩ := H.isPf hΓ h1
    unfold cstB at hc
    split at hc
    · rename_i η' hB
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hc
      obtain ⟨⟨h4, h5⟩, h6⟩ := hc
      cases _root_.NaturalModel.Struct3.headPos_inj η' η h4
      obtain ⟨h7, h8⟩ := H.cst hB h6 h5
      rw [← h8]
      exact .const η ls (h3.trans (by simpa using hp)) h7
    · cases hc
  | ctor c k is ts ih =>
    intro m n C e tb hm hΓ h
    cases e <;> simp only [ck, reduceCtorEq] at h
    rename_i ι η s c' ls ps fds rs
    parts h
    obtain ⟨nm, h1, h2⟩ := h
    obtain ⟨hA, rfl⟩ := H.ctor (zpat ls) true h1
    split at h2
    · rename_i hk
      parts h2
      obtain ⟨⟨Q, -⟩, ⟨F, -⟩, ⟨R, -⟩, tq, -, tf, -, tr, -, rfl⟩ := h2
      exact .ctor η s c' ls ps fds rs tf.1 tr.1 (fun p => ps (p.cast hk.1)) Q.1 tq.1 F.1 R.1 hA (fun p => H.eqAt (Q.2 p))
        (fun f => H.eqAt (F.2 f)) (fun f => H.eqAt (R.2 f)) (fun p => ih _ C _ _ hm hΓ (tq.2 p)) (fun f => ih _ C _ _ hm hΓ (tf.2 f))
        fun f => ih _ C _ _ hm hΓ (tr.2 f)
    · cases h2
  | convG e' i c τ ih =>
    intro m n C e tb hm hΓ h
    simp only [ck] at h
    split at h
    · rename_i hmm
      subst hmm
      parts h
      obtain ⟨b, h1, h2, ⟨T, h3⟩, h4⟩ := h
      obtain rfl := eqE_sound h2
      exact .conv (H.cv (cvk_ok H.js H.defeq c _ _ _ _ h1)) (H.eqAt h3) (ih C _ tb hm hΓ h4)
    · cases h
  | cas maj i j i' j' s tm k cs is ts ihm ih =>
    intro m n C e tb hm hΓ h
    simp only [ck] at h
    split at h
    · rename_i hmm
      subst hmm
      parts h
      obtain ⟨p, h1, hp, p', h2, hp', T, h3, h4⟩ := h
      split at h4 <;> try cases h4
      rename_i ι η si ls ps ix
      parts h4
      obtain ⟨⟨l, h5⟩, h4⟩ := h4
      split at h4 <;> try cases h4
      rename_i hk
      parts h4
      obtain ⟨⟨nm, hnm⟩, -, nm₀, h6, h7, hT, ⟨tb', htb⟩, -, tm', h8, rfl⟩ := h4
      choose Tb hTb using fun c => Option.isSome_iff_exists.1 (hT c)
      have hN := fun c => H.ctor (η := η) (zpat ls) false (hnm c)
      obtain rfl : nm = fun c => X.N.ctor η si.val c.val := funext fun c => (hN c).2.symm
      obtain ⟨_, _, _, _, h9⟩ := H.isPf hΓ h1
      obtain ⟨_, _, _, _, h10⟩ := H.isPf hΓ h2
      have h5 := H.srtAt h5
      -- the context of a branch
      have hI : InductiveWF E (E.get η).block := (H.wf.entryWF η).block
      have hok : ∀ c, E[C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢ ok := fun c =>
        TeleWF.appendCtxWF ((hI.ctors si c).fieldTele rfl hΓ (Defeq.ind_typed H.wf (H.defeq h5)).1) hΓ
      have h0 : 0 < ι.nctors si := Nat.pos_of_ne_zero fun h0 => by
        have h := List.mem_of_mem_head? h6
        exact (h0 ▸ (List.mem_ofFn.1 h).choose).elim0
      refine .cas η si ls ps ix nm₀.ind nm₀.npars tm' _ (fun c => List.replicate (X.N.ctor η si.val c.val).order.length .anon) tb' l Tb
        (hN ⟨0, h0⟩).1 (h9.trans (by simpa using hp)) (h10.trans (by simpa using hp')) (H.eqAt h3) h5
        (fun c => H.eqAt (hTb c)) (fun c => ⟨(h7 c).1, (h7 c).2.1⟩) (fun c => ?_) (fun br hbr => ?_) (fun c => List.length_replicate)
        (fun c => (h7 c).2.2.2) (ihm C maj tm' hm hΓ h8) (fun c => ih _ _ _ _ (hm.branch hΓ _ _ _ _ _ _ _ _) (hok c) (htb c))
      · rw [(h7 c).2.2.1, List.getElem?_ofFn]; simp
      · obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hbr; exact ⟨c, rfl⟩
    · cases h
  | head fuel ks t τ ih =>
    intro m n C e tb hm hΓ h
    parts h
    obtain ⟨v, h1, h2, rfl⟩ := h
    rw [Bool.and_eq_true] at h2
    obtain rfl := _root_.NaturalModel.Struct3.EmitTLP.lbEqB_sound h2.2
    exact .run (H.hd ks fuel m t) h2.1 (ih C e _ hm hΓ h1)
  | @fix n' k Δ B ra p i is iv iB τ ih =>
    intro m n C e tb hm hΓ h
    simp only [ck, ckFix] at h
    split at h
    · rename_i hn
      subst hn
      parts h
      obtain ⟨T, h1, h2, h3, T', h4, h5, b, h6, h7, h8, h9⟩ := h
      obtain rfl := eqE_sound h2
      obtain rfl := eqE_sound h5
      split at h9 <;> try cases h9
      rename_i hp
      split at h9 <;> try cases h9
      rename_i ι η si ls ps ix hx
      parts h9
      obtain ⟨tb', h10, rfl⟩ := h9
      have hΔ := tlB_ok H.js h3
      have hok := ctx_of_tele H.defeq hΓ hΔ
      obtain ⟨T₁, l₁, h11, h12, h13⟩ := H.isPf hok h6
      have h14 := H.eqAt h4
      -- the sort of the result type
      have hB : ∃ l, J (C.Γ ++ Δ) T' T' (.sort l) := by
        simp only [Gen.isPf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h6
        obtain ⟨T₂, h15, l, h16, -⟩ := h6
        rw [h4] at h15
        cases h15
        exact ⟨l, H.srtAt h16⟩
      obtain ⟨l, hB⟩ := hB
      -- the measure is typed
      have hv := CtxWF.var (⟨p, hp⟩ : Fin (n' + k)) hok
      obtain ⟨u, hu⟩ := hv.regular
      rw [hx] at hu
      obtain ⟨hps, hix⟩ := Defeq.ind_typed H.wf hu
      have hL : LabOK E ⟨η, ls, fun _ => n' + k, fun _ => C.Γ ++ Δ, fun _ => si, fun _ => ps, fun _ => ix, fun _ => .var ⟨p, hp⟩⟩ 0 :=
        ⟨hok, fun q => ⟨_, hps q⟩, fun q => ⟨_, hix q⟩, ⟨_, hv⟩⟩
      exact .fix (Ns := 1) 0 (fun _ => e) (fun _ => k) (fun _ => ra) (fun _ => Δ) (fun _ => T') (fun _ => l) _ _ (fun _ => tb')
        (fun _ => H.eqAt h1) (fun _ => hΔ) (fun _ => hB) (fun _ => h14) (fun _ => h13.trans (by simpa using h7))
        (fun q hq => by obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hq; exact ⟨_, CtxWF.var v hΓ⟩) (fun _ => h8)
        fun i => by
          obtain rfl : i = 0 := Subsingleton.elim _ _
          exact ih _ _ _ (hm.fixBody hΓ hok e hL rfl rfl) hok h10
    · cases h
  | rcall v i j is ps sp d ds k as ts ih =>
    intro m n C e tb hm hΓ h
    simp only [ck, ckCall] at h
    split at h
    · rename_i hv
      obtain ⟨hmm, hv⟩ := hv
      subst hmm
      split at h
      · rename_i μ hμ
        split at h
        · rename_i hk
          subst hk
          parts h
          obtain ⟨-, h1, b, h2, -, h3, -, h4, -, ⟨T, h5⟩, ⟨tas, htas⟩, -, rfl⟩ := h
          obtain rfl := eqE_sound h1
          obtain ⟨_, _, _, _, h6⟩ := H.isPf hΓ h2
          exact .recCall ⟨v, hv⟩ μ _ tas hμ (h6.trans (by simpa using h3)) (H.dc (dcB_ok H.js H.defeq (hm _ μ hμ) h4)) (spB_ok H.js h5)
            fun a => ih _ C _ _ hm hΓ (htas a)
        · cases h
      · cases h
    · cases h

end

/-! ## The test for a program -/

/-- The level with the value `n`. -/
def lvl : ℕ → Level 0
  | 0 => .zero
  | n + 1 => .succ (lvl n)

/-- What the checker needs for the instance `us` of the kept constant `c`: a certificate, in the form `γ`, and the tree of its value. -/
structure KeptC (ζ : Sigs) (γ : Type) where
  c : Lean.Name
  us : List ℕ
  cert : γ
  tree : Tr ζ

/-- The same with rule instances as the certificate. -/
abbrev Kept (E : Env ζ) := KeptC ζ (List (Step E 0 × List ℕ))

/-- A certificate for `DerivedJ` after the environment, at the instances `L`. The form `γ` of the certificates is free: rule instances, or judgements that
already have derivations. `S₀`, `kept` and `ops` are as in `JCert`. -/
structure TreeC (ζ : Sigs) (γ : Type) where
  L : Adm
  cert : γ
  tree : Tr ζ
  S₀ : List At
  kept : List (KeptC ζ γ)
  ops : List (Lean.Name × γ)

/-- **A certificate for `DerivedJ`**: `S₀` are the kept constants with a body, `ops` the kept operations on `Nat`, with certificates of their
equations. -/
structure JCert (E : Env ζ) where
  main : ProgCert E
  tree : Tr ζ
  S₀ : List At
  kept : List (Kept E)
  ops : List (Lean.Name × List (Step E 0 × List ℕ))

/-- The part after the environment. -/
def JCert.toC {E : Env ζ} (c : JCert E) : TreeC ζ (List (Step E 0 × List ℕ)) := ⟨c.main.L, c.main.main, c.tree, c.S₀, c.kept, c.ops⟩

/-- The kept operations. -/
def TreeC.S₁ {γ : Type} (c : TreeC ζ γ) : List At := c.ops.map fun p => (p.1, .nil)

/-- The constant `c` without levels, as a head. -/
def cst0 (B : Binds ζ) (c : Lean.Name) : Option ((k : ConstKind) × Head ζ (.const k 0)) := match B c with
  | some (.const (kind := k) (nl := 0) θ) => some ⟨k, θ⟩
  | _ => none

/-- The head of `Bool`. -/
def bool? (B : Binds ζ) : Option (Head ζ (.inductive Metalean.Bool.sig)) := match B ``Bool with
  | some (.ind (ι := ι) β _) => match _root_.EraseProof.MachineEnv.boolSig? ι with
    | some ⟨h⟩ => some (h ▸ β)
    | none => none
  | _ => none

section
open _root_.NaturalModel.E4.Gen.Mach (cN cNN)
variable (E : Env ζ) (r : Rd ζ) (η : Head ζ (.inductive EraseProof.Test.NVL.nSig)) {kind : ConstKind} (θ : Head ζ (.const kind 0))

/-- The judgements of `AddJ`. -/
def addE : List (Jd ζ 0) := [⟨.nil, .const θ Fin.elim0, .const θ Fin.elim0, _root_.NaturalModel.Tower.Cmp.natArr η 2⟩,
  ⟨cN η, Expr.op₂ θ (.var 0) (Expr.zero η), .var 0, Expr.nat η⟩,
  ⟨cNN η, Expr.op₂ θ (.var 0) (Expr.succ η (.var 1)), Expr.succ η (Expr.op₂ θ (.var 0) (.var 1)), Expr.nat η⟩]

/-- The judgements of `MulJ`, without those of `Nat.add`. -/
def mulE {k : ConstKind} (θA : Head ζ (.const k 0)) : List (Jd ζ 0) := [
  ⟨.nil, .const θ Fin.elim0, .const θ Fin.elim0, _root_.NaturalModel.Tower.Cmp.natArr η 2⟩,
  ⟨cN η, Expr.op₂ θ (.var 0) (Expr.zero η), Expr.zero η, Expr.nat η⟩,
  ⟨cNN η, Expr.op₂ θ (.var 0) (Expr.succ η (.var 1)), Expr.op₂ θA (Expr.op₂ θ (.var 0) (.var 1)) (.var 0), Expr.nat η⟩]

/-- The judgements of `MinusJ`. -/
def subE {k : ConstKind} (θP : Head ζ (.const k 0)) : List (Jd ζ 0) := [⟨.nil, Expr.op₁ θP (Expr.zero η), Expr.zero η, Expr.nat η⟩,
  ⟨cN η, Expr.op₁ θP (Expr.succ η (.var 0)), .var 0, Expr.nat η⟩,
  ⟨.nil, .const θ Fin.elim0, .const θ Fin.elim0, _root_.NaturalModel.Tower.Cmp.natArr η 2⟩,
  ⟨cN η, Expr.op₂ θ (.var 0) (Expr.zero η), .var 0, Expr.nat η⟩,
  ⟨cNN η, Expr.op₂ θ (.var 0) (Expr.succ η (.var 1)), Expr.op₁ θP (Expr.op₂ θ (.var 0) (.var 1)), Expr.nat η⟩]

/-- The judgements of `CmpJ`. -/
def cmpE (β : Head ζ (.inductive Metalean.Bool.sig)) (b : Bool) : List (Jd ζ 0) := [
  ⟨.nil, .const θ Fin.elim0, .const θ Fin.elim0, .forallE (Expr.nat η) (.forallE (Expr.nat η) (Expr.bool β))⟩,
  ⟨.nil, Expr.boolLit β false, Expr.boolLit β false, Expr.bool β⟩, ⟨.nil, Expr.boolLit β true, Expr.boolLit β true, Expr.bool β⟩,
  ⟨.nil, Expr.op₂ θ (Expr.zero η) (Expr.zero η), Expr.boolLit β true, Expr.bool β⟩,
  ⟨cN η, Expr.op₂ θ (Expr.zero η) (Expr.succ η (.var 0)), Expr.boolLit β b, Expr.bool β⟩,
  ⟨cN η, Expr.op₂ θ (Expr.succ η (.var 0)) (Expr.zero η), Expr.boolLit β false, Expr.bool β⟩,
  ⟨cNN η, Expr.op₂ θ (Expr.succ η (.var 0)) (Expr.succ η (.var 1)), Expr.op₂ θ (.var 0) (.var 1), Expr.bool β⟩]

/-- The conditions `BoolOK`. -/
def boolB (β : Head ζ (.inductive Metalean.Bool.sig)) : Bool :=
  decide (((E.get β).block.level.inst (Fin.elim0 : Fin 0 → Level 0)).eval ν0 = 1) && [false, true].all fun b =>
    match ctorAt? r true (if b then ``Bool.true else ``Bool.false) (headPos β) 0 (if b then 1 else 0) with
    | some nm => decide (nm.ind = AsmNat.boolInd ∧ nm.tag = (if b then 1 else 0) ∧ nm.npars = 0 ∧ nm.order = .nil)
    | none => false

/-- The judgements that the kept operation `c` needs; none if it may not be kept. -/
def opE (c : Lean.Name) : Option (List (Jd ζ 0)) :=
  if c = ``Nat.add then some (addE η θ)
  else if c = ``Nat.mul then (cst0 r.B ``Nat.add).map fun a => addE η a.2 ++ mulE η θ a.2
  else if c = ``Nat.sub then (cst0 r.B ``Nat.pred).map fun p => subE η θ p.2
  else if c = ``Nat.beq then (bool? r.B).bind fun β => if boolB E r β then some (cmpE η θ β false) else none
  else if c = ``Nat.ble then (bool? r.B).bind fun β => if boolB E r β then some (cmpE η θ β true) else none
  else none

end

section
variable {γ : Type} (H : γ → (Array (Jd ζ 0) → Bool) → Bool) (E : Env ζ) (c : TreeC ζ γ)

/-- The value of the kept constant `a` has the declared erasure at each instance of `L`. `H q f` tests `f` on the judgements of the certificate `q`. -/
def keptB (r : Rd ζ) (a : At) : Bool :=
  match r.B a.1 with
  | some (.const (kind := .def) (nl := nl) η) => match lookupConst (_root_.NaturalModel.Struct3.Anon.mapLenvA r.lu) (toKername a.1) with
    | some ⟨some body⟩ => c.L.all fun x => x.1 != η.position || (x.2.map fun u => decide (u = 0)) != a.2 || c.kept.any fun k =>
        k.c == a.1 && k.us == x.2 && H k.cert fun js =>
          match ck E { r with js, lo := headPos η + 1 } k.tree Cx.nil ((E.get η).defValue{fun i : Fin nl => lvl (x.2.getD i.val 0)}) with
          | some b => lbEqB b body
          | none => false
    | _ => false
  | _ => false

/-- The test for the main term `t` with the emitted term `ub`, without the environment. -/
def TreeC.ok (P : List Lean.ConstantInfo) (B : Binds ζ) (ds : List Lean.ConstantInfo) (lu : GlobalDeclarations)
    (η : Head ζ (.inductive EraseProof.Test.NVL.nSig)) (t : Expr ζ 0 0) (ub : LBTerm) : Bool :=
  let r : Rd ζ := ⟨P, B, ds, lu, c.S₀ ++ c.S₁, #[], 0⟩
  H c.cert (fun js => hasTy js .nil t (EraseProof.Test.NVL.mN η) && match ck E { r with js } c.tree Cx.nil t with
    | some b => lbEqB b (_root_.NaturalModel.Struct3.Anon.an ub)
    | none => false) &&
  c.S₀.all (keptB H E c r) &&
  c.ops.all fun p => (_root_.NaturalModel.E4.Gen.Mach.opsAt lu).contains (p.1, .nil) && match cst0 B p.1 with
    | some θ => match opE E r η θ.2 p.1 with
      | some es => H p.2 fun js => es.all fun i => js.any (·.same i)
      | none => false
    | none => false

end

/-- **The test of a certificate** for the main term `t` with the emitted term `ub`. -/
def JCert.ok (m : ℕ) {E : Env ζ} (c : JCert E) (P : List Lean.ConstantInfo) (B : Binds ζ) (ds : List Lean.ConstantInfo) (lu : GlobalDeclarations)
    (η : Head ζ (.inductive EraseProof.Test.NVL.nSig)) (t : Expr ζ 0 0) (ub : LBTerm) : Bool :=
  c.main.env.ok m c.main.L && c.toC.ok (okAt m c.main.L · · ν0) E P B ds lu η t ub

end Pm.NaturalModel.E4.Gen
