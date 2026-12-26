import Middle.ComposeK.Iface18.Ckpt
import EraseProof.MachineEnv.EqnStep

/-!
# The environment of a program on a literal, without the run that generates it

`OkAt P L` (`Iface18/Ckpt.lean`) says that the generator of the environment ends on `P` with the data of `L`. The compiler
theorem uses less: that `L` is the environment of `P`, and that it is well formed. This is `LitAt P L`. So a declaration
can be checked in another way than by the generator, whose checker compares two different terms by unfolding both. On
`Nat.bitwise._unary` this needs more than 25 GB in the kernel of Lean 4.37: the proof of termination is compared with
the relation of `WellFounded.Nat.fix`, and both sides contain `n / 2`.

* `litAt_step`, `#lit_step`: a run of the generator over some items, from a literal (`okAt_step` for `LitAt`);
* `stepDefX`, `litAt_def`: one definition, checked with a table of equations (`EraseProof/MachineEnv/EqnStep.lean`);
* `eqnOf`: an equation with any number of variables, from two closed terms; `tableOf`: the table of a list of pairs;
* `frontOK_of_lit`: the front program at a literal.



Counterpart: `on_global_decls` (`common/theories/EnvironmentTyping.v`), one obligation per declaration.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open EraseProof.MachineEnv EraseProof.MachineEnv.DivM EraseProof.MachineEnv.EqnStep
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open Metalean (Sigs Env EnvWF Ctx)
open Middle.ComposeK.Iface18

namespace Middle.Prim

/-- The literal `L` is the environment of the program `P`, and it is well formed. -/
def LitAt (P : List ConstantInfo) (L : CLit) : Prop := ProgEnv P L.ζ L.E L.B ∧ EnvWF L.E

theorem LitAt.props {P : List ConstantInfo} {L : CLit} (h : LitAt P L) : ProgEnv P L.ζ L.E L.B ∧ EnvWF L.E := h

theorem litAt_of_okAt {P : List ConstantInfo} {L : CLit} (h : OkAt P L) : LitAt P L := h.props

/-- **One run of the generator**: from the literal `L₀` of the older rest over the newest `n` items. -/
theorem litAt_step {P : List ConstantInfo} {n : Nat} {L₀ L : CLit} (h₀ : LitAt (cutN n P).2 L₀)
    (hr : (buildOnItems 300 300 (L₀.genv h₀.props) (cutN n P).1).map (cMatch · L) = .ok true) : LitAt P L := by
  obtain ⟨g, -, hm⟩ := except_map_ok hr
  have h := cLit_props hm
  rwa [cutN_eq] at h

/-- `#lit_step L h from L₀ h₀ : s, n, k`: the theorem `h : LitAt (restN n k s.P) L`, by a run from the literal `L₀` of
`restN n (k + 1) s.P`. -/
macro "#lit_step " L:ident hL:ident " from " L₀:ident h₀:ident " : " s:ident ", " n:num ", " k:num : command =>
  `(theorem $hL : LitAt (restN $n $k (FrontSrc.P $s)) $L :=
      litAt_step (n := $n) (L₀ := $L₀) $h₀ (by decide +kernel))

/-! ## A definition checked with a table of equations -/

/-- `stepDecl` at a definition, with the checker `recFX` over the table `tbl`. The result carries its derivations, so a
table can make a run fail or shorter, and nothing else. -/
def stepDefX (k tk : Nat) {P : List ConstantInfo} (g : GEnv P) (tbl : (ℓ : Nat) → List (Eqn g.E ℓ))
    (v : DefinitionVal) : Except String (GEnv (.defnInfo v :: P)) :=
  if hf : (findDecl P v.name).isNone = true then
  if hn : v.levelParams.Nodup then
  if hs : safeB v.safety = true then
  if ha : v.all = [v.name] then do
    let ⟨t, ht⟩ ← orErr s!"definition {v.name}: type not translated"
      (trAny g.E g.B g.hwf k tk v.levelParams v.type)
    let ⟨e, he⟩ ← orErr s!"definition {v.name}: value not translated"
      (trAny g.E g.B g.hwf k tk v.levelParams v.value)
    let ⟨hd⟩ ← chk s!"definition {v.name}: not typed" (checkDef (recFX (tbl _) k) g.hwf t e)
    pure ⟨_, _, _, .defn g.henv (Option.isNone_iff_eq_none.mp hf) hn (safe_of_B hs) ha ht he,
      .snoc g.hwf (.def hd.1 hd.2)⟩
  else .error s!"definition {v.name}: recursive (all)"
  else .error s!"definition {v.name}: not safe"
  else .error s!"definition {v.name}: level parameters"
  else .error s!"definition {v.name}: name not fresh"

/-- **One definition**, by a run with a table of equations. -/
theorem litAt_def {P P' : List ConstantInfo} {v : DefinitionVal} {L₀ L : CLit} (hP : P = .defnInfo v :: P')
    (h₀ : LitAt P' L₀) (tbl : (ℓ : Nat) → List (Eqn L₀.E ℓ))
    (hr : (stepDefX 300 300 (L₀.genv h₀.props) tbl v).map (cMatch · L) = .ok true) : LitAt P L := by
  obtain ⟨g, -, hm⟩ := except_map_ok hr
  exact hP ▸ cLit_props hm

section
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- An equation from two terms with the same λ-prefix: its binders are the variables. -/
def eqnGo (R : Rec E ℓ) (hE : EnvWF E) : {n : Nat} → (Γ : Ctx ζ ℓ 0 n) → E[Γ] ⊢ ok →
    (l r : Metalean.Expr ζ ℓ n) → Except Metalean.Frontend.Failure (Eqn E ℓ)
  | n, Γ, hΓ, .lam A l, .lam A' r => do
    let ⟨_⟩ ← deq? A A'
    let ⟨_, hA⟩ ← R.checkIsType hE hΓ A
    eqnGo R hE (Γ.snoc A) (hΓ.snoc ⟨_, hA⟩) l (cast (by rfl) r)
  | n, Γ, hΓ, l, r => do
    let ⟨T, hl⟩ ← R.infer hE hΓ l
    let ⟨_, hr⟩ ← R.infer hE hΓ r
    let ⟨h⟩ ← R.isDefEqTyped hE hΓ T l r hl ⟨_, hr⟩
    pure ⟨n, Γ, l, r, T, h⟩

/-- An equation from two closed terms with the same λ-prefix. -/
def eqnOf (R : Rec E ℓ) (hE : EnvWF E) (l r : Metalean.Expr ζ ℓ 0) : Except Metalean.Frontend.Failure (Eqn E ℓ) :=
  eqnGo R hE .nil ctxWF_nil l r

/-- The equations of the pairs that check. -/
def tableOf (hE : EnvWF E) : List (Metalean.Expr ζ ℓ 0 × Metalean.Expr ζ ℓ 0) → List (Eqn E ℓ)
  | [] => []
  | (l, r) :: hs =>
    match eqnOf (SlowW.recSel 300) hE l r with
    | .ok q => q :: tableOf hE hs
    | .error _ => tableOf hE hs

end

/-! ## The front program at a literal -/

/-- **The front program at a literal** that is the environment of `s.P`: `genOn_of_okAt` without the run of the
generator. -/
theorem frontOK_of_lit {s : FrontSrc} {L : CLit} (h : LitAt s.P L) (hm : MainAt s L h.props.2) :
    ∃ r : FrontOK s, ∀ F : (ζ : Sigs) → (E : Env ζ) → EnvWF E → Binds ζ → Bool,
      F r.1.ζ r.1.E r.2.2.2.2.2.2.hwf r.1.B = F L.ζ L.E h.props.2 L.B := by
  obtain ⟨hv, hp, ht⟩ := hm
  have h : ProgEnv s.P L.ζ L.E L.B ∧ EnvWF L.E := h
  unfold mainB at ht
  rcases hp' : preDefsCheck 300 300 L.E L.B h.2 s.view s.cfg s.P with e | ⟨⟨hpre⟩⟩
  · rw [hp'] at hp; cases hp
  rcases ht' : trAny L.E L.B h.2 300 300 List.nil s.e with _ | ⟨t, htr⟩
  · rw [ht'] at ht; cases ht
  rw [ht'] at ht
  simp only at ht
  rcases hi : EraseProof.ProgModel.SlowF.inferClosed
    (EraseProof.ProgModel.SlowW.recSel (300 + 5 * litBound s.e)) h.2 t with e | ⟨⟨hty⟩⟩
  · rw [hi] at ht; cases ht
  exact ⟨⟨⟨s.P, L.ζ, L.E, L.B, s.view, s.cfg, List.nil, s.e, t⟩, rfl, rfl, rfl, rfl, rfl,
    ⟨h.1, h.2, viewAgrees_of_B hv, fun P₁ ci P₀ pre h hp => hpre P₁ ci P₀ pre h hp, htr, hty⟩⟩, fun _ => rfl⟩

end Middle.Prim
