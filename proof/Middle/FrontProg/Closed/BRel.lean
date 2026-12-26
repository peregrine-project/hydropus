import Middle.FrontProg.Rel

/-!
# The relation of the two erasures with builtin constants

The relation `NR` of the unary and the binary erasure relates constants only when `RNatS` does not
realise them. A builtin operation `c` (`RNatS c = some _`, such as `Nat.add`) is a λ□ axiom
of the binary program, which `LBEvalS RNatS` applies to decoded numbers (`axConst`, `axPartial`,
`axFull`); in the unary program at a configuration that keeps the Lean definition of `c`
(`extern := .preferLogical`) it is a defined constant. `NRB T LM` is `NR` with rules for these
builtins and for `Nat.rec` (`recCase`, `recLet`):

* `bconst`: the constant `c` itself on both sides, wherever it occurs (applied or unapplied, for
  example in the instance structure `instAddNat := ⟨Nat.add⟩`);
* `bval0`, `bval1`: the values of the partial applications, a binary axiom spine with fewer
  arguments than `c`'s arity against the unary closure that the unary program computes for it:
  `λ na. λ nb. b` for `c` (the unary body of `c`, `T c = some (na, nb, b)`), and `λ nb. b[p/1]` for
  `c m` with `NRB p m`.

`T` is the table of the unary bodies of the builtins of arity two; the environments' relation of
`BSimLem.lean` (`EnvRB`) states that the unary environment declares each `c` with that body and
that the body computes `c`'s operation on numerals. The binary argument `m` of `bval1` is a value of
`LBEvalS RNatS` in `LM` (it evaluates to itself), the only binary terms that pair with a unary
closure.

`NRB` is closed under the substitution of related closed terms (`NRB.csubst`), as `NR`.

Reference: none in MetaRocq; the values `bval0`, `bval1` are the λ□ closures of MetaRocq's
`eval_beta` (`MR E/EWcbvEval.v:127`) against the stuck axiom applications of `LBEvalS RNatS`.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg.Closed

open Middle.FrontProg

/-- **A table of unary implementations of builtins of arity two**: `T c = some (na, nb, b)` says that
the unary program's value of the constant `c` is `λ na. λ nb. b`. -/
abbrev ImplTab := Kername → Option (BinderName × BinderName × LBTerm)

/-- The kername of `Nat.rec`, a λ□ constant of the binary program (`natRecMachineBody`). -/
abbrev natRecK : Kername := kNat ``Nat.rec

/-- The fixpoint that the unary eraser emits for an application of `Nat.rec` (`recFix`), under the
two `let`s of the minor premises: `fix [rec := λ t. case t [zero; n. succ n (rec n)]] 0`, where
`zero` and `succ` are the bound variables 1 and 0 outside the fixpoint. -/
def fixU (nr nt nn : BinderName) : LBTerm :=
  let brs : List (List BinderName × LBTerm) :=
    List.cons (List.nil, .bvar 3) (List.cons (List.cons nn List.nil,
      .app (.app (.bvar 3) (.bvar 0)) (.app (.bvar 2) (.bvar 0))) List.nil)
  .fix (List.cons (FixDef.mk nr (.lambda nt (.case (natIndP, 0) (.bvar 0) brs)) 0) List.nil) 0

/-- The unary body of `Nat.rec` that the checks add to the unary environment: the eraser's
`natRecMachineBody` with the case on a unary number, `fix [Nat.rec := λ motive z s n. case n
[z; p. s p (Nat.rec motive z s p)]] 0`. -/
def uRecBody : LBTerm :=
  let call : LBTerm := .app (.app (.app (.app (.bvar 5) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 0)
  let brs : List (List BinderName × LBTerm) :=
    List.cons (List.nil, .bvar 2) (List.cons (List.cons (.named "p") List.nil,
      .app (.app (.bvar 2) (.bvar 0)) call) List.nil)
  .fix (List.cons (FixDef.mk (.named "Nat.rec") (.lambda (.named "motive") (.lambda (.named "z")
    (.lambda (.named "s") (.lambda (.named "n") (.case (natIndP, 0) (.bvar 0) brs))))) 3) List.nil) 0

theorem uRecBody_closed : closedn 0 uRecBody = true := by
  simp [uRecBody, closedn, closednD, closednB]

theorem fixU_closed (nr nt nn : BinderName) : closedn 2 (fixU nr nt nn) = true := by
  simp [fixU, closedn, closednD, closednB]

/-- **The unary value of a builtin** with table entry `(na, nb, b)`: the abstraction
`λ na. λ nb. b` (a definition by `brecOn`, `structural := .kernel`), or a fixpoint of one
definition with principal argument `0` whose unfolding is that abstraction (`structural :=
.unsafeRec`: `fix [c := λ na. λ nb. M] 0`, unfolded to `λ na. λ nb. M[u/2]`). Either value applied
to a value `p` evaluates to `λ nb. b[p/1]`. -/
def UVal (u : LBTerm) (na nb : BinderName) (b : LBTerm) : Prop :=
  u = .lambda na (.lambda nb b) ∨
    ∃ nm M, u = .fix (List.cons ⟨nm, .lambda na (.lambda nb M), 0⟩ List.nil) 0 ∧ closedn 0 u = true ∧
      b = csubst u 2 M

theorem UVal.closed {u : LBTerm} {na nb : BinderName} {b : LBTerm} (h : UVal u na nb b)
    (hb : closedn 2 b = true) : closedn 0 u = true := by
  rcases h with rfl | ⟨nm, M, rfl, hc, -⟩
  · simpa [closedn] using hb
  · exact hc

/-- **The relation `NR` with builtin constants.** -/
inductive NRB (T : ImplTab) (LM : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : NRB T LM .box .box
  | bvar (i : Nat) : NRB T LM (.bvar i) (.bvar i)
  | lam {na na' : BinderName} {b b' : LBTerm} : notLimbs na' = true → NRB T LM b b' →
      NRB T LM (.lambda na b) (.lambda na' b')
  | letIn {na na' : BinderName} {a a' b b' : LBTerm} : NRB T LM a a' → NRB T LM b b' →
      NRB T LM (.letIn na a b) (.letIn na' a' b')
  | app {f f' a a' : LBTerm} : NRB T LM f f' → NRB T LM a a' → NRB T LM (.app f a) (.app f' a')
  | const {c : Kername} : RNatS c = none → NRB T LM (.const c) (.const c)
  | construct {ind : InductiveId} {c : Nat} : ind.mutualBlockName ≠ natK →
      NRB T LM (.construct ind c List.nil) (.construct ind c List.nil)
  | case {ind : InductiveId} {n : Nat} {d d' : LBTerm}
      {brs brs' : List (List BinderName × LBTerm)} : ind.mutualBlockName ≠ natK → NRB T LM d d' →
      brs.length = brs'.length →
      (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' →
        b.1.length = b'.1.length) →
      (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' →
        NRB T LM b.2 b'.2) →
      NRB T LM (.case (ind, n) d brs) (.case (ind, n) d' brs')
  | proj {pr : ProjectionInfo} {d d' : LBTerm} : pr.indType.mutualBlockName ≠ natK → NRB T LM d d' →
      NRB T LM (.proj pr d) (.proj pr d')
  | fix {defs defs' : List (@FixDef LBTerm)} {i : Nat} : defs.length = defs'.length →
      (∀ (j : Nat) (x x' : @FixDef LBTerm), defs[j]? = some x → defs'[j]? = some x' →
        x.principalArgIdx = x'.principalArgIdx) →
      (∀ (j : Nat) (x x' : @FixDef LBTerm), defs[j]? = some x → defs'[j]? = some x' →
        NRB T LM x.body x'.body) →
      NRB T LM (.fix defs i) (.fix defs' i)
  | num (n : Nat) : NRB T LM (numP n) (enc n)
  | succ {p m : LBTerm} : NRB T LM p m →
      NRB T LM (.app (.construct natIndP 1 List.nil) p) (app2 ``Nat.add m (primN 1))
  | casesNat {pd md pz mz pb mb : LBTerm} {x nn y : BinderName} : notLimbs y = true →
      NRB T LM pd md → NRB T LM (lbLift 1 0 pz) mz → NRB T LM (lbLift 1 1 pb) mb →
      NRB T LM (.case (natIndP, 0) pd (List.cons (List.nil, pz) (List.cons (List.cons x List.nil, pb) List.nil)))
        (casesM nn y md mz mb)
  /-- A builtin constant with a unary implementation, on both sides. -/
  | bconst {c : Kername} : RNatS c ≠ none → (T c).isSome = true → NRB T LM (.const c) (.const c)
  /-- The value of a builtin constant: the unary value (`UVal`) against the binary axiom. -/
  | bval0 {c : Kername} {na nb : BinderName} {b u : LBTerm} : T c = some (na, nb, b) →
      closedn 2 b = true → UVal u na nb b → NRB T LM u (.const c)
  /-- The value of a builtin constant applied to one argument. -/
  | bval1 {c : Kername} {na nb : BinderName} {b p m : LBTerm} : T c = some (na, nb, b) →
      closedn 2 b = true → NRB T LM p m → closedn 0 p = true → closedn 0 m = true →
      LBEvalS RNatS defaultFlags LM m m →
      NRB T LM (.lambda nb (csubst p 1 b)) (.app (.const c) m)
  /-- The case on a number in the body of `Nat.rec`: a unary `case` against the binary test
  `Nat.beq md 0` and the predecessor `Nat.sub md 1` bound by `let` (`natRecMachineBody`). -/
  | recCase {pd md pz mz pb mb : LBTerm} {x y : BinderName} : NRB T LM pd md → NRB T LM pz mz →
      NRB T LM pb mb →
      NRB T LM (.case (natIndP, 0) pd (List.cons (List.nil, pz) (List.cons (List.cons x List.nil, pb) List.nil)))
        (.case (boolInd, 0) (app2 ``Nat.beq md (primN 0))
          (List.cons (List.nil, .letIn y (app2 ``Nat.sub md (primN 1)) mb) (List.cons (List.nil, mz) List.nil)))
  /-- An application of `Nat.rec`: the unary fixpoint under the `let`s of its minor premises
  (`recFix`) against the binary constant `Nat.rec` applied to □, the minor premises and the major
  premise. -/
  | recLet {z z' s s' t t' : LBTerm} {na nb nr nt nn : BinderName} : NRB T LM z z' →
      NRB T LM s s' → NRB T LM t t' →
      NRB T LM (.letIn na z (.letIn nb (lbLift 1 0 s) (.app (fixU nr nt nn) (lbLift 2 0 t))))
        (.app (.app (.app (.app (.const natRecK) .box) z') s') t')

variable {T : ImplTab} {LM : GlobalDeclarations}

/-- `NR` is included in `NRB`. -/
theorem NRB.of_NR {p m : LBTerm} (h : NR p m) : NRB T LM p m := by
  induction h with
  | box => exact .box
  | bvar i => exact .bvar i
  | lam hn _ ih => exact .lam hn ih
  | letIn _ _ ih1 ih2 => exact .letIn ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | const hc => exact .const hc
  | construct hi => exact .construct hi
  | case hi _ hl hbl _ ihd ihb => exact .case hi ihd hl hbl ihb
  | proj hi _ ih => exact .proj hi ih
  | fix hl hr _ ih => exact .fix hl hr ih
  | num n => exact .num n
  | succ _ ih => exact .succ ih
  | casesNat hy _ _ _ ihd ihz ihb => exact .casesNat hy ihd ihz ihb

/-- The unary value of a builtin applied to one argument is closed. -/
theorem closed_bval1 {nb : BinderName} {b p : LBTerm} (hb : closedn 2 b = true)
    (hp : closedn 0 p = true) : closedn 0 (.lambda nb (csubst p 1 b)) = true := by
  simp only [closedn]
  exact closedn_csubst hp b 1 1 hb (le_refl _)

/-- **`NRB` is closed under the substitution of related closed terms.** -/
theorem NRB.csubst {a b : LBTerm} (ha : closedn 0 a = true) (hb : closedn 0 b = true)
    (hab : NRB T LM a b) {p m : LBTerm} (h : NRB T LM p m) :
    ∀ k, NRB T LM (EraseProof.csubst a k p) (EraseProof.csubst b k m) := by
  induction h with
  | box => intro k; exact .box
  | bvar i =>
    intro k
    simp only [EraseProof.csubst]
    by_cases h1 : k = i
    · simp only [h1, if_true]; exact hab
    · simp only [h1, if_false]
      by_cases h2 : k < i
      · simp only [h2, if_true]; exact .bvar _
      · simp only [h2, if_false]; exact .bvar _
  | lam hn _ ih => intro k; exact .lam hn (ih (k + 1))
  | letIn _ _ ih1 ih2 => intro k; exact .letIn (ih1 k) (ih2 (k + 1))
  | app _ _ ih1 ih2 => intro k; exact .app (ih1 k) (ih2 k)
  | const hc => intro k; exact .const hc
  | construct hi => intro k; exact .construct hi
  | @case ind n d d' brs brs' hi _ hlen hbl _ ihd ihb =>
    intro k
    simp only [EraseProof.csubst]
    refine .case hi (ihd k) (by rw [length_csubstB, length_csubstB, hlen]) ?_ ?_
    · intro i x x' hx hx'
      rw [csubstB_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact hbl i y y' hy hy'
    · intro i x x' hx hx'
      rw [csubstB_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      have e := hbl i y y' hy hy'
      have := ihb i y y' hy hy' (k + y.1.length)
      rw [e] at this ⊢
      exact this
  | proj hi _ ih => intro k; exact .proj hi (ih k)
  | @fix defs defs' i hlen hra _ ih =>
    intro k
    simp only [EraseProof.csubst]
    rw [← hlen]
    refine .fix (by rw [length_csubstD, length_csubstD, hlen]) ?_ ?_
    · intro j x x' hx hx'
      rw [csubstD_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact hra j y y' hy hy'
    · intro j x x' hx hx'
      rw [csubstD_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact ih j y y' hy hy' (k + defs.length)
  | num n => intro k; rw [csubst_numP, csubst_enc]; exact .num n
  | succ _ ih =>
    intro k
    simp only [EraseProof.csubst, csubstL, app2, primN]
    exact .succ (ih k)
  | @casesNat pd md pz mz pb mb x nn y hy _ _ _ ihd ihz ihb =>
    intro k
    rw [csubst_casesM]
    simp only [EraseProof.csubst, csubstB, List.length_nil, List.length_singleton, Nat.add_zero]
    refine .casesNat hy (ihd k) ?_ ?_
    · have := ihz (k + 1)
      rwa [EraseProof.TargetLift.csubst_lbLift ha 1 pz k 0 (Nat.zero_le _)] at this
    · have := ihb (k + 2)
      rwa [show k + 2 = (k + 1) + 1 by omega, EraseProof.TargetLift.csubst_lbLift ha 1 pb (k + 1) 1 (by omega)] at this
  | bconst hc ht => intro k; exact .bconst hc ht
  | bval0 ht hcb hu =>
    intro k
    rw [csubst_closedn _ _ 0 k (hu.closed hcb) (Nat.zero_le _)]
    exact .bval0 ht hcb hu
  | bval1 ht hcb hpm hcp hcm hself _ =>
    intro k
    rw [csubst_closedn _ _ 0 k (closed_bval1 hcb hcp) (Nat.zero_le _),
      csubst_closedn _ (.app (.const _) _) 0 k (by simpa [closedn] using hcm) (Nat.zero_le _)]
    exact .bval1 ht hcb hpm hcp hcm hself
  | recCase _ _ _ ihd ihz ihb =>
    intro k
    simp only [EraseProof.csubst, csubstB, app2, primN, List.length_nil, List.length_singleton,
      Nat.add_zero]
    exact .recCase (ihd k) (ihz k) (ihb (k + 1))
  | recLet _ _ _ ihz ihs iht =>
    intro k
    simp only [EraseProof.csubst]
    rw [csubst_closedn _ (fixU _ _ _) 2 (k + 2) (fixU_closed _ _ _) (by omega),
      show k + 1 = k + 1 from rfl,
      EraseProof.TargetLift.csubst_lbLift ha 1 _ k 0 (Nat.zero_le _),
      EraseProof.TargetLift.csubst_lbLift ha 2 _ k 0 (Nat.zero_le _)]
    exact .recLet (ihz k) (ihs k) (iht k)

/-- `NRB` is closed under `substl` of related closed terms. -/
theorem NRB.substl : ∀ {as bs : List LBTerm}, List.Forall₂ (NRB T LM) as bs →
    (∀ a ∈ as, closedn 0 a = true) → (∀ b ∈ bs, closedn 0 b = true) →
    ∀ {p m : LBTerm}, NRB T LM p m →
      NRB T LM (EraseProof.substl as p) (EraseProof.substl bs m)
  | List.nil, List.nil, .nil, _, _, _, _, h => h
  | a :: as, b :: bs, .cons hab hr, ha, hb, p, m, h => by
    show NRB T LM (EraseProof.substl as (EraseProof.csubst a 0 p))
      (EraseProof.substl bs (EraseProof.csubst b 0 m))
    exact NRB.substl hr (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (NRB.csubst (ha a List.mem_cons_self) (hb b List.mem_cons_self) hab h 0)

end Middle.FrontProg.Closed
