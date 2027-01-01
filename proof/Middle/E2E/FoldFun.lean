import Middle.E2E.FoldWord

/-!
# The value of a fold at every list of words, from one check

* `stateM`, `foldM`: the selector `t` applied to the words, in the kernel; `stateE`, `foldE`: the same for the emitted term.
* `fold_fun`: one check of the selector gives a function `f` on lists of words. The emitted term runs to `f ws`, and `f ws` is the numeral that the kernel
  gives to the fold, if there is one.
* `KernelFold`, `fold_of_acceptFoldM`: the same with the premises computed by `acceptFoldM`.
-/

set_option autoImplicit false

namespace Hydropus.IO.Fold

open Lean Erasure EraseProof AsmNat
open Metalean (EnvWF Defeq Env Sigs Ctx Head ConstKind)
open EraseProof.ProgModel.Gen
open EraseProof.Test.NVL (nSig nBlock mN mN_typed)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach
open NaturalModel.Struct3.Anon (an mapLenvA)

universe u

variable {ζ : Sigs}

/-! ## The terms -/

section terms
variable (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0)
/-- The state after the words `ws`. -/
def stateM (ws : List ℕ) : Metalean.Expr ζ 0 0 :=
  ws.foldl (fun s w => .app (.app (.app t (natLitM ηN 1)) s) (natLitM ηN w)) (.app t (natLitM ηN 0))
/-- The result after the words `ws`. -/
def foldM (ws : List ℕ) : Metalean.Expr ζ 0 0 := .app (.app t (natLitM ηN 2)) (stateM ηN t ws)
end terms

/-- The erased state, for the numerals `nm`. -/
def stateE (nm : ℕ → LBTerm) (u : LBTerm) (ws : List ℕ) : LBTerm :=
  ws.foldl (fun s w => .app (.app (.app u (nm 1)) s) (nm w)) (.app u (nm 0))
/-- The erased result, for the numerals `nm`. -/
def foldE (nm : ℕ → LBTerm) (u : LBTerm) (ws : List ℕ) : LBTerm := .app (.app u (nm 2)) (stateE nm u ws)

/-- A function between closed types, applied. -/
theorem app_closed {E : Env ζ} {f a A C : Metalean.Expr ζ 0 0} {l l' : Metalean.Level 0} (hA : E[.nil] ⊢ A : .sort l) (hC : E[.nil] ⊢ C : .sort l')
    (hf : E[.nil] ⊢ f : .forallE A C.wk) (ha : E[.nil] ⊢ a : A) : E[.nil] ⊢ .app f a : C := by
  have hB : E[Metalean.Ctx.nil.snoc A] ⊢ C.wk : .sort l' := hC.wk _
  have h := Defeq.appDF hA hB hf ha (hB.inst_congr ha)
  rwa [Metalean.Expr.inst_wk] at h

/-- The type of functions between closed types. -/
theorem pi_closed {E : Env ζ} {A C : Metalean.Expr ζ 0 0} {l l' : Metalean.Level 0} (hA : E[.nil] ⊢ A : .sort l) (hC : E[.nil] ⊢ C : .sort l') :
    E[.nil] ⊢ .forallE A C.wk : .sort (.imax l l') := by
  have hB : E[Metalean.Ctx.nil.snoc A] ⊢ C.wk : .sort l' := hC.wk _
  exact Defeq.forallEDF hA hB hB

section value

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- **One check of the selector gives the value of the fold at every list of words** (`pair_fun` for this interface). -/
theorem fold_fun {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations}
    (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (hTM : NaturalModel.Tower.Cmp.TowerModels hm hi E)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    (hctors : Mach.natCtorsB P = true) (hops : OpsSound E B) (hadd : (B ``Nat.add).isSome = true)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) (hnat : natCk decls LU = true) (hck : opsCk decls LU = true)
    {e : Lean.Expr} {t S : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t) (hT : FoldTyped E ηN t S)
    {S₀ : List At} {sws : List SelfW} {u q : LBTerm} (hu : UR T u q) (hcl : closedn 0 u = true)
    (h : checkProgM walkY (youngB B) decls LU S₀ sws e u = .ok ()) :
    ∃ f : List ℕ → ℕ, (∀ ws, EvM L (foldE enc q ws) (enc (f ws))) ∧ (∀ ws, E[.nil] ⊢ foldM ηN t ws : mN ηN) ∧
      ∀ (ws : List ℕ) (j : ℕ), E[.nil] ⊢ foldM ηN t ws ≡ natLitM ηN j : mN ηN → j = f ws := by
  obtain ⟨tS, t0, t1, t2⟩ := hT
  obtain ⟨_, _, ht, -, -⟩ := t0.app_inv
  obtain ⟨hS, hmain⟩ := checkProgM_ok h
  obtain ⟨N, hN, hSu, M, H⟩ := value_of_erG hm hi EU henv hE hQ hTM hNat hn hctors hops hadd hsub hnat hck hS
  obtain ⟨η', o₀, o₁, iv, hNat', -, z0, z1, hivP, hid, hdt, -⟩ := hSu.ex
  rw [hNat] at hNat'
  cases hNat'
  have hmainE := mainM_of_check EU henv hE hQ hN hsub hSu hmain he ⟨_, ht⟩
  have app : ∀ {f a T : Metalean.Expr ζ 0 0} {l : Metalean.Level 0} {tf ta : LBTerm}, E[.nil] ⊢ .app f a : T → E[.nil] ⊢ T : .sort l →
      l.eval ν0 ≠ 0 → ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil f tf → ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil a ta →
      ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil (.app f a) (.app tf ta) := by
    intro f a T l tf ta hty hT hl hf ha
    refine .app ?_ hf ha
    rw [show (Cx.nil : Cx ζ (Lab ζ) 0 0).s = Metalean.Subst.id from rfl, Metalean.Expr.subst_id]
    exact Bool.eq_false_iff.2 fun h' => hl ((pfL2_ok hE _ _ _ _ .nil hty hT).1 h')
  have hlt : ∀ x, E[.nil] ⊢ (natLitM ηN x : Metalean.Expr ζ 0 0) : mN ηN := fun x => NaturalModel.Struct3.SK.NT.natLit_typed hn x
  have lit : ∀ x, ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil (natLitM ηN x) (an (numP x)) := fun x => by
    have h := lit_snd (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA)) (v := x) (tb := numP x) (wenv_main henv hE hQ hN hsub (lenv := LU) (S := S₀ ++ opsAt LU))
      (node_nil (lps := (List.nil : List Name)) (Fin.elim0 : Fin 0 → Metalean.Level 0)) (.lit hNat z0 z1) hivP hdt (by rw [hid]; exact isNum_numP x)
    rw [tm, natLitM_instL, natLitM_subst] at h
    exact h.all cvIn_gen ⟨_, hlt x⟩ (Metalean.Expr.subst_id _)
  have tN : E[.nil] ⊢ (mN ηN : Metalean.Expr ζ 0 0) : .sort (.succ .zero) := mN_typed hn
  have tNS := pi_closed tN tS
  -- a state is typed, its term is related to the emitted one, and the two emitted ones are related
  have st : ∀ (ws : List ℕ) (s : Metalean.Expr ζ 0 0) (u' q' : LBTerm), E[.nil] ⊢ s : S →
      ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil s (an u') → UR T u' q' → closedn 0 u' = true →
      ∃ u'' : LBTerm, E[.nil] ⊢ ws.foldl (fun s w => .app (.app (.app t (natLitM ηN 1)) s) (natLitM ηN w)) s : S ∧
        ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil (ws.foldl (fun s w => .app (.app (.app t (natLitM ηN 1)) s) (natLitM ηN w)) s) (an u'') ∧
        UR T u'' (ws.foldl (fun s w => .app (.app (.app q (enc 1)) s) (enc w)) q') ∧ closedn 0 u'' = true := by
    intro ws
    induction ws with
    | nil => exact fun s u' q' h1 h2 h3 h4 => ⟨u', h1, h2, h3, h4⟩
    | cons w ws ih =>
      intro s u' q' h1 h2 h3 h4
      have k1 := app_closed tS tNS t1 h1
      have k2 := app_closed tN tS k1 (hlt w)
      exact ih _ (.app (.app (.app u (numP 1)) u') (numP w)) _ k2
        (app k2 tS (by simp) (app k1 tNS (by simp) (app t1 (pi_closed tS tNS) (by simp) hmainE (lit 1)) h2) (lit w))
        (.app (.app (.app hu (.num 1)) h3) (.num w)) (by simp [closedn, hcl, h4, numP_closed])
  have hv : ∀ ws, E[.nil] ⊢ foldM ηN t ws : mN ηN ∧ ∃ k : ℕ, EvM L (foldE enc q ws) (enc k) ∧
      ∀ j : ℕ, E[.nil] ⊢ foldM ηN t ws ≡ natLitM ηN j : mN ηN → j = k := fun ws => by
    obtain ⟨u'', h1, h2, h3, h4⟩ := st ws _ (.app u (numP 0)) (.app q (enc 0)) t0 (app t0 tS (by simp) hmainE (lit 0)) (.app hu (.num 0))
      (by simp [closedn, hcl, numP_closed])
    have k := app_closed tS tN t2 h1
    obtain ⟨n, a, b, -⟩ := H (UR.app (UR.app hu (.num 2)) h3) (by simp [closedn, hcl, h4, numP_closed]) k
      (app k tN (by simp) (app t2 (pi_closed tS tN) (by simp) hmainE (lit 2)) h2)
    exact ⟨k, n, a, b⟩
  choose h1 f h2 h3 using hv
  exact ⟨f, h2, h1, h3⟩

end value

/-- `f` is the function of the fold `e` in the kernel, for the program `P`. -/
def KernelFold (P : List ConstantInfo) (e : Lean.Expr) (f : List ℕ → ℕ) : Prop :=
  ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
    ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ (E.get ηN).block = nBlock ∧ TrM E B .nil .nil .nil e t ∧
      (∀ ws, E[.nil] ⊢ foldM ηN t ws : mN ηN) ∧ ∀ (ws : List ℕ) (j : ℕ), E[.nil] ⊢ foldM ηN t ws ≡ natLitM ηN j : mN ηN → j = f ws

/-- **`fold_fun` with computed premises, at any environment of the program.** -/
theorem fold_of_genv {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {chk : ∀ {P : List ConstantInfo}, GEnv P → Bool} (hchk : ∀ {P : List ConstantInfo} (g : GEnv P), chk g = true → OpsSound g.E g.B)
    {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} (g : GEnv P) (p : Pre g.E)
    (hQ : eqB g.E g.B = true) (hct : Mach.natCtorsB P = true) (had : (g.B ``Nat.add).isSome = true) (hck : chk g = true)
    (q : {p : Head g.ζ (.inductive nSig) × Metalean.Expr g.ζ 0 0 × Metalean.Expr g.ζ 0 0 // g.B ``Nat = some (.ind p.1 0) ∧
      (g.E.get p.1).block = nBlock ∧ TrM g.E g.B .nil .nil .nil e p.2.1 ∧ FoldTyped g.E p.1 p.2.1 p.2.2})
    (o : {o : GlobalDeclarations × LBTerm // RunM P (youngB g.B) view cfg e o.1 o.2}) :
    (∃ decls, runM view cfg e = some (decls, o.1.1, o.1.2)) ∧
      ∃ f : List ℕ → ℕ, (∀ ws, EvM o.1.1 (foldE enc o.1.2 ws) (enc (f ws))) ∧ KernelFold P e f := by
  obtain ⟨o, ho⟩ := o
  obtain ⟨decls, ds, lu, ub, S₀, sws, hrun, hsub, EU, hub, hcl, h3, h4, h5⟩ := ho
  obtain ⟨⟨ηN, t, S⟩, q1, q2, q3, q4⟩ := q
  obtain ⟨f, h6, h8, h7⟩ := fold_fun hm hi EU g.henv g.hwf (eqOK_of_B hQ) (NaturalModel.Tower.Cmp.towerModels_of_classical_extension hm hi p.1 p.2 g.hwf)
    q1 q2 hct (hchk g hck) had hsub h3 h4 q3 q4 hub hcl h5
  exact ⟨⟨decls, hrun⟩, f, h6, _, _, _, ηN, t, g.henv, g.hwf, q1, q2, q3, h8, h7⟩

/-- `fold_of_genv` at the environment that `acceptFoldM` computes. -/
theorem fold_of_acceptFoldM {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {chk : ∀ {P : List ConstantInfo}, GEnv P → Bool} (hchk : ∀ {P : List ConstantInfo} (g : GEnv P), chk g = true → OpsSound g.E g.B)
    {k : ℕ} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e s : Lean.Expr} {lenv : GlobalDeclarations}
    {tb : LBTerm} (h : acceptFoldM chk k P view cfg e s = .ok (lenv, tb)) :
    (∃ decls, runM view cfg e = some (decls, lenv, tb)) ∧ ∃ f : List ℕ → ℕ, (∀ ws, EvM lenv (foldE enc tb ws) (enc (f ws))) ∧ KernelFold P e f := by
  unfold acceptFoldM at h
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
  have h' := fold_of_genv hm hi hchk g p hQ hct had hck q o
  simp only [Except.ok.injEq] at h
  rwa [h] at h'

end Hydropus.IO.Fold
