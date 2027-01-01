import NaturalModel.Er.Gen.MachProgFun

/-!
# The value of a selector of `F : (Nat → Nat) → Nat → Nat` and `h : Nat → Nat`, at every input, from one check

The main term `t` gives `F` at 0 and `h` at 1. The type of `t` can depend on the number, so the check is on `t 0` and `t 1`.

* `pair_fun`: `value_fun` for the closed terms `(t 0) (t 1) x`.
* `acceptPairM`, `pair_of_acceptPairM`: the same with computed premises, as `acceptFunM` and `fun_of_acceptFunM`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof AsmNat
open Metalean (EnvWF Defeq Env Sigs Ctx Head ConstKind)
open EraseProof.ProgModel.Gen
open EraseProof.Test.NVL (nSig nBlock mN mN_typed)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon (an mapLenvA)

universe u

variable {ζ : Sigs}

/-- `Nat → Nat`. -/
abbrev fnTy (ηN : Head ζ (.inductive nSig)) : Metalean.Expr ζ 0 0 := .forallE (mN ηN) (mN ηN).wk

/-- `(Nat → Nat) → Nat → Nat`. -/
abbrev fnlTy (ηN : Head ζ (.inductive nSig)) : Metalean.Expr ζ 0 0 := .forallE (fnTy ηN) (fnTy ηN).wk

/-- `(t 0) (t 1)`. -/
abbrev pairM (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0) : Metalean.Expr ζ 0 0 := .app (.app t (natLitM ηN 0)) (.app t (natLitM ηN 1))

theorem fnTy_typed {E : Env ζ} {ηN : Head ζ (.inductive nSig)} (hn : (E.get ηN).block = nBlock) :
    E[.nil] ⊢ fnTy ηN : .sort (.imax (.succ .zero) (.succ .zero)) := by
  have hB : E[Metalean.Ctx.nil.snoc (mN ηN)] ⊢ (mN ηN : Metalean.Expr ζ 0 0).wk : .sort (.succ .zero) := (mN_typed hn).wk _
  exact Defeq.forallEDF (mN_typed hn) hB hB

theorem fnlTy_typed {E : Env ζ} {ηN : Head ζ (.inductive nSig)} (hn : (E.get ηN).block = nBlock) :
    E[.nil] ⊢ fnlTy ηN : .sort (.imax (.imax (.succ .zero) (.succ .zero)) (.imax (.succ .zero) (.succ .zero))) := by
  have hB : E[Metalean.Ctx.nil.snoc (fnTy ηN)] ⊢ (fnTy ηN).wk : .sort (.imax (.succ .zero) (.succ .zero)) := (fnTy_typed hn).wk _
  exact Defeq.forallEDF (fnTy_typed hn) hB hB

/-- `(t 0) (t 1)` is a function `Nat → Nat`. -/
theorem pairM_typed {E : Env ζ} {ηN : Head ζ (.inductive nSig)} (hn : (E.get ηN).block = nBlock) {t : Metalean.Expr ζ 0 0}
    (h0 : E[.nil] ⊢ .app t (natLitM ηN 0) : fnlTy ηN) (h1 : E[.nil] ⊢ .app t (natLitM ηN 1) : fnTy ηN) : E[.nil] ⊢ pairM ηN t : fnTy ηN := by
  have hB : E[Metalean.Ctx.nil.snoc (fnTy ηN)] ⊢ (fnTy ηN).wk : .sort (.imax (.succ .zero) (.succ .zero)) := (fnTy_typed hn).wk _
  have h := Defeq.appDF (fnTy_typed hn) hB h0 h1 (hB.inst_congr h1)
  rwa [Metalean.Expr.inst_wk] at h

section value

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- **One check of the selector gives the value of `(t 0) (t 1) x` at every `x`.** The premises are those of `value_fun`, with `h0` and `h1` on the types
of `t 0` and `t 1`. There is one function `f` on the numbers such that the emitted term runs to `f x`, for all `x`, and `f x` is the numeral that is equal
to `(t 0) (t 1) x` in the kernel, if there is one. -/
theorem pair_fun {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations}
    (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (hTM : NaturalModel.Tower.Cmp.TowerModels hm hi E)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    (hctors : natCtorsB P = true) (hops : OpsSound E B) (hadd : (B ``Nat.add).isSome = true)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) (hnat : natCk decls LU = true) (hck : opsCk decls LU = true)
    {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t)
    (h0 : E[.nil] ⊢ .app t (natLitM ηN 0) : fnlTy ηN) (h1 : E[.nil] ⊢ .app t (natLitM ηN 1) : fnTy ηN) {A : Metalean.Expr ζ 0 0} (ht : E[.nil] ⊢ t : A)
    {S₀ : List At} {sws : List SelfW} {u q : LBTerm} (hu : UR T u q) (hcl : closedn 0 u = true)
    (h : checkProgM walkY (youngB B) decls LU S₀ sws e u = .ok ()) :
    ∃ f : ℕ → ℕ, (∀ x, EvM L (.app (.app (.app q (enc 0)) (.app q (enc 1))) (enc x)) (enc (f x))) ∧
      ∀ x j : ℕ, E[.nil] ⊢ .app (pairM ηN t) (natLitM ηN x) ≡ natLitM ηN j : mN ηN → j = f x := by
  obtain ⟨hS, hmain⟩ := checkProgM_ok h
  obtain ⟨N, hN, hSu, M, H⟩ := value_of_erG hm hi EU henv hE hQ hTM hNat hn hctors hops hadd hsub hnat hck hS
  obtain ⟨η', o₀, o₁, iv, hNat', -, z0, z1, hivP, hid, hdt, -⟩ := hSu.ex
  rw [hNat] at hNat'
  cases hNat'
  have hmainE := mainM_of_check EU henv hE hQ hN hsub hSu hmain he ⟨_, ht⟩
  -- an application that is no proof
  have app : ∀ {f a T : Metalean.Expr ζ 0 0} {l : Metalean.Level 0} {tf ta : LBTerm}, E[.nil] ⊢ .app f a : T → E[.nil] ⊢ T : .sort l →
      l.eval ν0 ≠ 0 → ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil f tf → ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil a ta →
      ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil (.app f a) (.app tf ta) := by
    intro f a T l tf ta hty hT hl hf ha
    refine .app ?_ hf ha
    rw [show (Cx.nil : Cx ζ (Lab ζ) 0 0).s = Metalean.Subst.id from rfl, Metalean.Expr.subst_id]
    exact Bool.eq_false_iff.2 fun h' => hl ((pfL2_ok hE _ _ _ _ .nil hty hT).1 h')
  have lit : ∀ x, ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil (natLitM ηN x) (an (numP x)) := fun x => by
    have hlt : E[.nil] ⊢ (natLitM ηN x : Metalean.Expr ζ 0 0) : mN ηN := NaturalModel.Struct3.SK.NT.natLit_typed hn x
    have h := lit_snd (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA)) (v := x) (tb := numP x) (wenv_main henv hE hQ hN hsub (lenv := LU) (S := S₀ ++ opsAt LU))
      (node_nil (lps := (List.nil : List Name)) (Fin.elim0 : Fin 0 → Metalean.Level 0)) (.lit hNat z0 z1) hivP hdt (by rw [hid]; exact isNum_numP x)
    rw [tm, natLitM_instL, natLitM_subst] at h
    exact h.all cvIn_gen ⟨_, hlt⟩ (Metalean.Expr.subst_id _)
  have hp := pairM_typed hn h0 h1
  have hx : ∀ x, ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil (.app (pairM ηN t) (natLitM ηN x))
      (an (.app (.app (.app u (numP 0)) (.app u (numP 1))) (numP x))) := fun x =>
    app (app_lit_typed hn hp x) (mN_typed hn) (by simp)
      (app hp (fnTy_typed hn) (by simp) (app h0 (fnlTy_typed hn) (by simp) hmainE (lit 0)) (app h1 (fnTy_typed hn) (by simp) hmainE (lit 1))) (lit x)
  have hv := fun x => H (UR.app (UR.app (UR.app hu (.num 0)) (UR.app hu (.num 1))) (.num x)) (by simp [closedn, hcl, numP_closed])
    (app_lit_typed hn hp x) (hx x)
  choose f h1 h2 _ _ using hv
  exact ⟨f, h1, h2⟩

end value

/-! ## The check, once for all inputs -/

/-- `fnTermAt` for the selector: the types of `t 0` and `t 1`, and a type of `t`. -/
def pairTermAt {P : List ConstantInfo} (g : GEnv P) (k tk : Nat) (e : Lean.Expr) :
    Option {p : Head g.ζ (.inductive nSig) × Metalean.Expr g.ζ 0 0 // g.B ``Nat = some (.ind p.1 0) ∧ (g.E.get p.1).block = nBlock ∧
      TrM g.E g.B .nil .nil .nil e p.2 ∧ g.E[.nil] ⊢ .app p.2 (natLitM p.1 0) : fnlTy p.1 ∧ g.E[.nil] ⊢ .app p.2 (natLitM p.1 1) : fnTy p.1} :=
  match natHeadE? g.E g.B, trAny g.E g.B g.hwf k tk .nil e with
  | some ⟨η, h1, h2⟩, some ⟨t, ht⟩ =>
    match EraseProof.ProgModel.SlowF.checkTypedP (EraseProof.ProgModel.SlowW.recSel k) g.hwf EraseProof.ProgModel.SlowF.ctxWF_nil
        (.app t (natLitM η 0)) (fnlTy η),
      EraseProof.ProgModel.SlowF.checkTypedP (EraseProof.ProgModel.SlowW.recSel k) g.hwf EraseProof.ProgModel.SlowF.ctxWF_nil
        (.app t (natLitM η 1)) (fnTy η) with
    | .ok ⟨hF⟩, .ok ⟨hh⟩ => some ⟨(η, t), h1, h2, ht, hF, hh⟩
    | _, _ => none
  | _, _ => none

/-- `acceptFunM` for the selector: only `fnTermAt` is replaced. -/
def acceptPairM (chk : ∀ {P : List ConstantInfo}, GEnv P → Bool) (k : Nat) (P : List ConstantInfo) (view : EnvView)
    (cfg : ErasureConfig) (e : Lean.Expr) : Except String (GlobalDeclarations × LBTerm) :=
  match buildEnvQ k P.length P with
  | .error m => .error s!"environment: {m}"
  | .ok g => match pre? g.E with
    | none => .error "axioms"
    | some _ => if eqB g.E g.B then if natCtorsB P then if (g.B ``Nat.add).isSome then if chk g then
        match pairTermAt g k k e with
        | none => .error "main term"
        | some _ => match acceptRunM (youngB g.B) P view cfg e with
          | .error m => .error s!"erased program: {m}"
          | .ok o => .ok o.1
      else .error "kernel operations" else .error "Nat.add" else .error "constructors of Nat" else .error "Eq"

/-- `f` is the function of `(e 0) (e 1)` in the program `P` (`KernelFun` for the selector `e`). It does not say that there is a numeral. -/
def KernelPair (P : List ConstantInfo) (e : Lean.Expr) (f : ℕ → ℕ) : Prop :=
  ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
    ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ (E.get ηN).block = nBlock ∧ TrM E B .nil .nil .nil e t ∧
      E[.nil] ⊢ pairM ηN t : fnTy ηN ∧ ∀ x j : ℕ, E[.nil] ⊢ .app (pairM ηN t) (natLitM ηN x) ≡ natLitM ηN j : mN ηN → j = f x

/-- **`pair_fun` with computed premises.** If `acceptPairM` accepts, then `(lenv, tb)` is the output of the front of the command, and there is a function
`f` such that `(tb 0) (tb 1) x` runs to `f x`, for all `x`, and `f` is the function of `(e 0) (e 1)` in the kernel. -/
theorem pair_of_acceptPairM {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {chk : ∀ {P : List ConstantInfo}, GEnv P → Bool}
    (hchk : ∀ {P : List ConstantInfo} (g : GEnv P), chk g = true → OpsSound g.E g.B)
    {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {lenv : GlobalDeclarations}
    {tb : LBTerm} (h : acceptPairM chk k P view cfg e = .ok (lenv, tb)) :
    (∃ decls, runM view cfg e = some (decls, lenv, tb)) ∧
      ∃ f : ℕ → ℕ, (∀ x, EvM lenv (.app (.app (.app tb (enc 0)) (.app tb (enc 1))) (enc x)) (enc (f x))) ∧ KernelPair P e f := by
  unfold acceptPairM at h
  split at h
  · cases h
  rename_i g _
  split at h
  · cases h
  rename_i p _
  split at h
  case isFalse => cases h
  rename_i hQ
  split at h
  case isFalse => cases h
  rename_i hct
  split at h
  case isFalse => cases h
  rename_i had
  split at h
  case isFalse => cases h
  rename_i hck
  split at h
  · cases h
  rename_i q _
  split at h
  · cases h
  rename_i o _
  simp only [Except.ok.injEq] at h
  obtain ⟨o, ho⟩ := o
  subst h
  obtain ⟨decls, ds, lu, ub, S₀, sws, hrun, hsub, EU, hub, hcl, h3, h4, h5⟩ := ho
  obtain ⟨⟨ηN, t⟩, q1, q2, q3, q4, q5⟩ := q
  obtain ⟨_, _, ht, -, -⟩ := q4.app_inv
  obtain ⟨f, h6, h7⟩ := pair_fun hm hi EU g.henv g.hwf (eqOK_of_B hQ) (NaturalModel.Tower.Cmp.towerModels_of_classical_extension hm hi p.1 p.2 g.hwf)
    q1 q2 hct (hchk g hck) had hsub h3 h4 q3 q4 q5 ht hub hcl h5
  exact ⟨⟨decls, hrun⟩, f, h6, _, _, _, ηN, t, g.henv, g.hwf, q1, q2, q3, pairM_typed q2 q4 q5, h7⟩

end NaturalModel.E4.Gen.Mach
