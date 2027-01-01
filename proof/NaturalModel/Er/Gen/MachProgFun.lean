import NaturalModel.Er.Gen.MachProg

/-!
# The value of a program `Nat → Nat` at every input, from one check

* `value_fun`: `program_value_model` for a main term of the type `Nat → Nat`. No realizer is used: the erasure of `t` applied to that of the numeral
  `x` is an erasure of the closed term `t x`, of the type `Nat`, and `value_of_erG` applies to it.
* `acceptFunM`, `fun_of_acceptFunM`: the same with computed premises, as `acceptAllM` and `value_of_acceptAllM`.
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

/-- The application of a function `Nat → Nat` of the kernel to a numeral. -/
theorem app_lit_typed {E : Env ζ} {ηN : Head ζ (.inductive nSig)} (hn : (E.get ηN).block = nBlock) {t : Metalean.Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .forallE (mN ηN) (mN ηN).wk) (x : ℕ) : E[.nil] ⊢ .app t (natLitM ηN x) : mN ηN := by
  have hw : (mN ηN : Metalean.Expr ζ 0 0).wk = mN ηN := by
    show Metalean.Expr.ind ηN 0 _ _ _ = Metalean.Expr.ind ηN 0 _ _ _
    congr 1 <;> funext i <;> exact i.elim0
  have hi : (mN ηN : Metalean.Expr ζ 0 1).inst (natLitM ηN x) = mN ηN := by
    show Metalean.Expr.ind ηN 0 _ _ _ = Metalean.Expr.ind ηN 0 _ _ _
    congr 1 <;> funext i <;> exact i.elim0
  rw [hw] at ht
  have hl := NaturalModel.Struct3.SK.NT.natLit_typed (E := E) (ℓ := 0) (Γ := .nil) hn x
  have hB' : E[Metalean.Ctx.nil.snoc (mN ηN)] ⊢ (mN ηN : Metalean.Expr ζ 0 1) : .sort (.succ .zero) := mN_typed hn
  have h := Defeq.appDF (mN_typed hn) hB' ht hl (hB'.inst_congr hl)
  rwa [hi] at h

section value

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- **One check of a program `Nat → Nat` gives its value at every input.** The premises are those of `program_value_model`, with `ht` at the type
`Nat → Nat`. There is one function `f` on the numbers such that the emitted term `q`, applied to the number `x`, runs to `f x`, for all `x`; `f x` is the
numeral that is equal to `t x` in the kernel, if there is one; and in one set model the value of `t x` is `f x`, for all `x`. -/
theorem value_fun {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations}
    (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (hTM : NaturalModel.Tower.Cmp.TowerModels hm hi E)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    (hctors : natCtorsB P = true) (hops : OpsSound E B) (hadd : (B ``Nat.add).isSome = true)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) (hnat : natCk decls LU = true) (hck : opsCk decls LU = true)
    {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : .forallE (mN ηN) (mN ηN).wk)
    {S₀ : List At} {sws : List SelfW} {u q : LBTerm} (hu : UR T u q) (hcl : closedn 0 u = true)
    (h : checkProgM walkY (youngB B) decls LU S₀ sws e u = .ok ()) :
    ∃ f : ℕ → ℕ, (∀ x, EvM L (.app q (enc x)) (enc (f x))) ∧
      (∀ x j : ℕ, E[.nil] ⊢ .app t (natLitM ηN x) ≡ natLitM ηN j : mN ηN → j = f x) ∧
        ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, ∀ x, N.val (.app t (natLitM ηN x)) = N.val (natLitM ηN (f x)) := by
  obtain ⟨hS, hmain⟩ := checkProgM_ok h
  obtain ⟨N, hN, hSu, M, H⟩ := value_of_erG hm hi EU henv hE hQ hTM hNat hn hctors hops hadd hsub hnat hck hS
  obtain ⟨η', o₀, o₁, iv, hNat', -, h0, h1, hivP, hid, hdt, -⟩ := hSu.ex
  rw [hNat] at hNat'
  cases hNat'
  -- the erasure of `t x`
  have hmainE := mainM_of_check EU henv hE hQ hN hsub hSu hmain he ⟨_, ht⟩
  have hx : ∀ x, ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil (.app t (natLitM ηN x)) (an (.app u (numP x))) := fun x => by
    have hty := app_lit_typed hn ht x
    have hlt : E[.nil] ⊢ (natLitM ηN x : Metalean.Expr ζ 0 0) : mN ηN := NaturalModel.Struct3.SK.NT.natLit_typed hn x
    have hp : pfL2 E .nil (.app t (natLitM ηN x)) = false := Bool.eq_false_iff.2 fun h' => by
      have := (pfL2_ok hE _ _ _ _ .nil hty (mN_typed hn)).1 h'
      simp at this
    have hlit : ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil (natLitM ηN x) (an (numP x)) := by
      have h := lit_snd (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA)) (v := x) (tb := numP x) (wenv_main henv hE hQ hN hsub (lenv := LU) (S := S₀ ++ opsAt LU))
        (node_nil (lps := (List.nil : List Name)) (Fin.elim0 : Fin 0 → Metalean.Level 0)) (.lit hNat h0 h1) hivP hdt (by rw [hid]; exact isNum_numP x)
      rw [tm, natLitM_instL, natLitM_subst] at h
      exact h.all cvIn_gen ⟨_, hlt⟩ (Metalean.Expr.subst_id _)
    refine .app ?_ hmainE hlit
    rw [show (Cx.nil : Cx ζ (Lab ζ) 0 0).s = Metalean.Subst.id from rfl, Metalean.Expr.subst_id]
    exact hp
  have hv := fun x => H (UR.app hu (.num x)) (by simp [closedn, hcl, numP_closed]) (app_lit_typed hn ht x) (hx x)
  choose f h1 h2 _ h4 using hv
  exact ⟨f, h1, h2, M, h4⟩

end value

/-! ## The check, once for all inputs -/

/-- `natTermAt` at the type `Nat → Nat`. -/
def fnTermAt {P : List ConstantInfo} (g : GEnv P) (k tk : Nat) (e : Lean.Expr) :
    Option {p : Head g.ζ (.inductive nSig) × Metalean.Expr g.ζ 0 0 // g.B ``Nat = some (.ind p.1 0) ∧
      (g.E.get p.1).block = nBlock ∧ TrM g.E g.B .nil .nil .nil e p.2 ∧ g.E[.nil] ⊢ p.2 : .forallE (mN p.1) (mN p.1).wk} :=
  match natHeadE? g.E g.B, trAny g.E g.B g.hwf k tk .nil e with
  | some ⟨η, h1, h2⟩, some ⟨t, ht⟩ =>
    match EraseProof.ProgModel.SlowF.checkTypedP (EraseProof.ProgModel.SlowW.recSel k) g.hwf EraseProof.ProgModel.SlowF.ctxWF_nil t
        (.forallE (mN η) (mN η).wk) with
    | .ok ⟨hty⟩ => some ⟨(η, t), h1, h2, ht, hty⟩
    | .error _ => none
  | _, _ => none

/-- `acceptAllM` for a main term of the type `Nat → Nat`: only `natTermAt` is replaced. -/
def acceptFunM (chk : ∀ {P : List ConstantInfo}, GEnv P → Bool) (k : Nat) (P : List ConstantInfo) (view : EnvView)
    (cfg : ErasureConfig) (e : Lean.Expr) : Except String (GlobalDeclarations × LBTerm) :=
  match buildEnvQ k P.length P with
  | .error m => .error s!"environment: {m}"
  | .ok g => match pre? g.E with
    | none => .error "axioms"
    | some _ => if eqB g.E g.B then if natCtorsB P then if (g.B ``Nat.add).isSome then if chk g then
        match fnTermAt g k k e with
        | none => .error "main term"
        | some _ => match acceptRunM (youngB g.B) P view cfg e with
          | .error m => .error s!"erased program: {m}"
          | .ok o => .ok o.1
      else .error "kernel operations" else .error "Nat.add" else .error "constructors of Nat" else .error "Eq"

/-- `f` is the function of the closed term `e : Nat → Nat` in the program `P` (`KernelNat` for functions). -/
def KernelFun (P : List ConstantInfo) (e : Lean.Expr) (f : ℕ → ℕ) : Prop :=
  ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
    ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ (E.get ηN).block = nBlock ∧ TrM E B .nil .nil .nil e t ∧
      E[.nil] ⊢ t : .forallE (mN ηN) (mN ηN).wk ∧ ∀ x j : ℕ, E[.nil] ⊢ .app t (natLitM ηN x) ≡ natLitM ηN j : mN ηN → j = f x

/-- **`value_fun` with computed premises.** If `acceptFunM` accepts, then `(lenv, tb)` is the output of the front of the command, and there is a function
`f` such that `tb` applied to `x` runs to `f x`, for all `x`, and `f` is the function of `e` in the kernel. -/
theorem fun_of_acceptFunM {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {chk : ∀ {P : List ConstantInfo}, GEnv P → Bool}
    (hchk : ∀ {P : List ConstantInfo} (g : GEnv P), chk g = true → OpsSound g.E g.B)
    {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {lenv : GlobalDeclarations}
    {tb : LBTerm} (h : acceptFunM chk k P view cfg e = .ok (lenv, tb)) :
    (∃ decls, runM view cfg e = some (decls, lenv, tb)) ∧
      ∃ f : ℕ → ℕ, (∀ x, EvM lenv (.app tb (enc x)) (enc (f x))) ∧ KernelFun P e f := by
  unfold acceptFunM at h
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
  obtain ⟨f, h6, h7, -⟩ := value_fun hm hi EU g.henv g.hwf (eqOK_of_B hQ) (NaturalModel.Tower.Cmp.towerModels_of_classical_extension hm hi p.1 p.2 g.hwf)
    q.2.1 q.2.2.1 hct (hchk g hck) had hsub h3 h4 q.2.2.2.1 q.2.2.2.2 hub hcl h5
  exact ⟨⟨decls, hrun⟩, f, h6, _, _, _, q.1.1, q.1.2, g.henv, g.hwf, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, h7⟩

end NaturalModel.E4.Gen.Mach
