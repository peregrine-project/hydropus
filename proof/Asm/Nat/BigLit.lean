import Asm.Nat.Run

/-!
# `Nat` literals of any size under `nat := .machine`

Under `nat := .machine` the eraser emits a literal `k ≤ machineMaxLiteral` as the `primInt` `k`
and a larger one as the λ□ term of the Lean expression `natLimbSplit k = Nat.add (Nat.shiftLeft
(k >>> 62) 62) (k % 2 ^ 62)`, whose high part is a literal erased the same way
(`Erasure.visitLiteral`). The emitted term is `(litN k).toLB`, the Horner fold of `Nat.add` and
`Nat.shiftLeft` over the base-`2 ^ 62` digits of `k`, each a `primInt`:

* `litN`, `litN_den` (`(litN k).den = k`), `litN_frag` (its literals are at most the bound, its
  operations those of `RNat`), so `litN_eval`: the term evaluates under `LBEvalD RNat` (hence
  `LBEvalP RNat`) to `enc k` in every environment that declares `Nat.add` and `Nat.shiftLeft` as
  axioms, and `litN_realises`: it realises `k` at `anat` in `asmModelR ρ RNat`;
* `visitLiteral_machine_gt` (`Erase.lean`): the literal step above the bound;
* `run_lit`: the traversal (`visitExpr` at the pure backend) emits `(litN k).toLB` for every `k`,
  registering `Nat.add` and `Nat.shiftLeft` as axioms when `k` is above the bound; `run_nexpX`:
  on every expression of `NExp`, with literals of any size, the traversal emits `NExp.expand`'s
  term (each literal replaced by `litN`); `erasePure_nexpX`, `erasePure_machine_realisesX`: the
  pure eraser, with the evaluation and the realisation.

The declarations must give `Nat.add` and `Nat.shiftLeft` the type `Nat → Nat → Nat` and let the
eraser emit them as axioms (`BigLitDecls`): Lean's `Nat.add` and `Nat.shiftLeft` are `@[extern]`
definitions, axioms under `extern := .preferAxiom`.
-/

open Lean Erasure EraseProof EraseProof.TravFrame LcnfProof.Sim
open NaturalModel.SetModel.Real (RParams)

namespace AsmNat

/-! ## The emitted term -/

/-- The low digit and the high part of a literal above the bound. -/
abbrev litLo (k : Nat) : Nat := k % 2 ^ natLimbBits
abbrev litHi (k : Nat) : Nat := k >>> natLimbBits

/-- The literal `k` as the eraser emits it, with recursion bound `f`. -/
def litNAux : Nat → Nat → NExp
  | 0, k => .lit k
  | f + 1, k =>
    if k ≤ machineMaxLiteral then .lit k
    else .app2 ``Nat.add (· + ·)
      (.app2 ``Nat.shiftLeft (· <<< ·) (litNAux f (litHi k)) (.lit natLimbBits)) (.lit (litLo k))

/-- **The literal `k` as the eraser emits it**: `k` below the bound, otherwise `Nat.add
(Nat.shiftLeft (litN (k >>> 62)) 62) (k % 2 ^ 62)`. -/
def litN (k : Nat) : NExp := litNAux k k

/-- The fuel of the traversal on the literal `k`, with recursion bound `f`. -/
def needLAux : Nat → Nat → Nat
  | 0, _ => 3
  | f + 1, k => if k ≤ machineMaxLiteral then 3 else needLAux f (litHi k) + 10

/-- The fuel the traversal needs on the literal `k`: `3`, and `10` more per digit above the
first. -/
def needL (k : Nat) : Nat := needLAux k k

theorem litHi_lt {k : Nat} (hk : machineMaxLiteral < k) : litHi k < k := by
  have hpos : 0 < k := by omega
  simp only [litHi, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self hpos (Nat.one_lt_two_pow (by decide))

theorem litAux_stable : ∀ (f g k : Nat), k ≤ f → k ≤ g →
    litNAux f k = litNAux g k ∧ needLAux f k = needLAux g k
  | 0, 0, _, _, _ => ⟨rfl, rfl⟩
  | 0, g + 1, k, hf, _ => by
    have : k = 0 := by omega
    subst this
    simp [litNAux, needLAux, machineMaxLiteral]
  | f + 1, 0, k, _, hg => by
    have : k = 0 := by omega
    subst this
    simp [litNAux, needLAux, machineMaxLiteral]
  | f + 1, g + 1, k, hf, hg => by
    by_cases hk : k ≤ machineMaxLiteral
    · simp [litNAux, needLAux, hk]
    · have hlt := litHi_lt (Nat.lt_of_not_le hk)
      obtain ⟨h1, h2⟩ := litAux_stable f g (litHi k) (by omega) (by omega)
      simp [litNAux, needLAux, hk, h1, h2]

theorem litN_small {k : Nat} (hk : k ≤ machineMaxLiteral) : litN k = .lit k := by
  unfold litN
  cases k with
  | zero => rfl
  | succ j => simp [litNAux, hk]

theorem needL_small {k : Nat} (hk : k ≤ machineMaxLiteral) : needL k = 3 := by
  unfold needL
  cases k with
  | zero => rfl
  | succ j => simp [needLAux, hk]

theorem litN_big {k : Nat} (hk : machineMaxLiteral < k) :
    litN k = .app2 ``Nat.add (· + ·)
      (.app2 ``Nat.shiftLeft (· <<< ·) (litN (litHi k)) (.lit natLimbBits)) (.lit (litLo k)) := by
  have hlt := litHi_lt hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold litN
  rw [(litAux_stable j (litHi (j + 1)) (litHi (j + 1)) (by omega) le_rfl).1.symm]
  simp [litNAux, Nat.not_le.mpr hk]

theorem needL_big {k : Nat} (hk : machineMaxLiteral < k) : needL k = needL (litHi k) + 10 := by
  have hlt := litHi_lt hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold needL
  rw [(litAux_stable j (litHi (j + 1)) (litHi (j + 1)) (by omega) le_rfl).2.symm]
  simp [needLAux, Nat.not_le.mpr hk]

theorem needL_ge (k : Nat) : 3 ≤ needL k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ machineMaxLiteral
    · rw [needL_small hk]
    · have hk' := Nat.lt_of_not_le hk
      rw [needL_big hk']
      have := ih _ (litHi_lt hk')
      omega

theorem natLimbBits_le : natLimbBits ≤ machineMaxLiteral := by decide

theorem litLo_le (k : Nat) : litLo k ≤ machineMaxLiteral := by
  have : litLo k < 2 ^ natLimbBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [machineMaxLiteral, natLimbBits] at this ⊢
  omega

/-- **The value of the emitted term is the literal.** -/
theorem litN_den (k : Nat) : (litN k).den = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ machineMaxLiteral
    · rw [litN_small hk]; rfl
    · have hk' := Nat.lt_of_not_le hk
      rw [litN_big hk']
      simp only [NExp.den]
      rw [ih _ (litHi_lt hk'), litHi, litLo, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      exact Nat.div_add_mod' k _

/-- The emitted term is in the fragment of `NExp.eval`. -/
theorem litN_frag (k : Nat) : (litN k).Frag := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ machineMaxLiteral
    · rw [litN_small hk]; exact hk
    · have hk' := Nat.lt_of_not_le hk
      rw [litN_big hk']
      exact ⟨RNat_add, ⟨RNat_shiftLeft, ih _ (litHi_lt hk'), natLimbBits_le⟩, litLo_le k⟩

/-- `Nat.add` and `Nat.shiftLeft` are axioms of `lenv`. -/
structure BigLitAxs (lenv : GlobalDeclarations) : Prop where
  add : IsAx lenv ``Nat.add
  shl : IsAx lenv ``Nat.shiftLeft

theorem litN_axs {lenv : GlobalDeclarations} (H : BigLitAxs lenv) (k : Nat) : (litN k).Axs lenv := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ machineMaxLiteral
    · rw [litN_small hk]; trivial
    · have hk' := Nat.lt_of_not_le hk
      rw [litN_big hk']
      exact ⟨H.add, ⟨H.shl, ih _ (litHi_lt hk'), trivial⟩, trivial⟩

theorem litN_axs_small {lenv : GlobalDeclarations} {k : Nat} (hk : k ≤ machineMaxLiteral) :
    (litN k).Axs lenv := by
  rw [litN_small hk]; trivial

/-- **Evaluation**: the emitted term of a literal evaluates to `enc k`. -/
theorem litN_eval {fl : WcbvFlags} {lenv : GlobalDeclarations} (H : BigLitAxs lenv) (k : Nat) :
    LBEvalD RNat fl lenv (litN k).toLB (enc k) := by
  have := NExp.eval (fl := fl) (litN k) (litN_frag k) (litN_axs H k)
  rwa [litN_den] at this

/-- **Realisation** in `asmModelR ρ RNat`: the emitted term of a literal realises it at `anat`. -/
theorem litN_realises {ρ : RParams} (H : BigLitAxs ρ.lenv) (k : Nat) :
    CompR.{u} ρ RNat anat (natEl k) (litN k).toLB := by
  have := NExp.realises (ρ := ρ) (litN k) (litN_frag k) (litN_axs H k)
  rwa [litN_den] at this

/-! ## Expressions with literals of any size -/

/-- Each literal replaced by `litN`. -/
def NExp.expand : NExp → NExp
  | .lit k => litN k
  | .app1 n f a => .app1 n f a.expand
  | .app2 n f a b => .app2 n f a.expand b.expand

/-- The fuel the traversal needs, with `needL` at literals. -/
def NExp.needX : NExp → Nat
  | .lit k => needL k
  | .app1 _ _ a => a.needX + 4
  | .app2 _ _ a b => max a.needX b.needX + 4

theorem NExp.needX_ge : ∀ e : NExp, 3 ≤ e.needX
  | .lit k => needL_ge k
  | .app1 _ _ a => by simp only [NExp.needX]; omega
  | .app2 _ _ a b => by simp only [NExp.needX]; omega

/-- Every literal of the expression satisfies `P`. -/
def NExp.LitsIn (P : Nat → Prop) : NExp → Prop
  | .lit k => P k
  | .app1 _ _ a => a.LitsIn P
  | .app2 _ _ a b => a.LitsIn P ∧ b.LitsIn P

theorem NExp.expand_den : ∀ e : NExp, e.expand.den = e.den
  | .lit k => litN_den k
  | .app1 _ f a => by simp only [NExp.expand, NExp.den, NExp.expand_den a]
  | .app2 _ f a b => by simp only [NExp.expand, NExp.den, NExp.expand_den a, NExp.expand_den b]

/-- In the fragment of `NExp.eval` once expanded: each operation is that of `RNat` under its name,
literals of any size. -/
def NExp.FragX : NExp → Prop
  | .lit _ => True
  | .app1 n f a => RNat (toKername n) = some (1, (op1 n fun x => .nat (f x)).g) ∧ a.FragX
  | .app2 n f a b => RNat (toKername n) = some (2, (op2 n fun x y => .nat (f x y)).g) ∧
      a.FragX ∧ b.FragX

theorem NExp.Frag.fragX : ∀ {e : NExp}, e.Frag → e.FragX
  | .lit _, _ => trivial
  | .app1 _ _ a, h => ⟨h.1, NExp.Frag.fragX (e := a) h.2⟩
  | .app2 _ _ a b, h => ⟨h.1, NExp.Frag.fragX (e := a) h.2.1, NExp.Frag.fragX (e := b) h.2.2⟩

theorem NExp.FragX.expand : ∀ {e : NExp}, e.FragX → e.expand.Frag
  | .lit k, _ => litN_frag k
  | .app1 _ _ a, h => ⟨h.1, NExp.FragX.expand (e := a) h.2⟩
  | .app2 _ _ a b, h => ⟨h.1, NExp.FragX.expand (e := a) h.2.1, NExp.FragX.expand (e := b) h.2.2⟩

theorem NExp.expand_axs {lenv : GlobalDeclarations} (H : BigLitAxs lenv) :
    ∀ {e : NExp}, e.Axs lenv → e.expand.Axs lenv
  | .lit k, _ => litN_axs H k
  | .app1 _ _ a, h => ⟨h.1, NExp.expand_axs H (e := a) h.2⟩
  | .app2 _ _ a b, h => ⟨h.1, NExp.expand_axs H (e := a) h.2.1, NExp.expand_axs H (e := b) h.2.2⟩

/-! ## The traversal -/

section Run

variable {pc : PureCtx} {st : ErasureState} {tc : TravCtx} {ps : PureState} {fuel : Nat}

/-- The Lean expression of a literal above the bound is that of an expression of `NExp`. -/
def splitN (k : Nat) : NExp :=
  .app2 ``Nat.add (· + ·)
    (.app2 ``Nat.shiftLeft (· <<< ·) (.lit (litHi k)) (.lit natLimbBits)) (.lit (litLo k))

theorem splitN_toExpr (k : Nat) : (splitN k).toExpr = natLimbSplit k := rfl

theorem splitN_expand {k : Nat} (hk : machineMaxLiteral < k) : (splitN k).expand = litN k := by
  rw [litN_big hk]
  simp only [splitN, NExp.expand, litN_small natLimbBits_le, litN_small (litLo_le k)]

/-- What the run needs of the declarations: `Nat.add` and `Nat.shiftLeft` are declarations of
type `Nat → Nat → Nat` that the eraser emits as axioms, without inline attribute. -/
structure BigLitDecls (pc : PureCtx) (cfg : ErasureConfig) : Prop where
  addTy : OpTy pc.decls ``Nat.add nat2Ty
  shlTy : OpTy pc.decls ``Nat.shiftLeft nat2Ty
  addEmit : OpEmit pc cfg ``Nat.add
  shlEmit : OpEmit pc cfg ``Nat.shiftLeft
  addInl : pc.view.inlineAttr? ``Nat.add = none
  shlInl : pc.view.inlineAttr? ``Nat.shiftLeft = none

/-- The traversal's run on the literal `k`. -/
def LitRun (pc : PureCtx) (tc : TravCtx) (ps : PureState) (k : Nat) : Prop :=
  ∀ fuel, needL k ≤ fuel → ∀ st, AxSt st → ∃ st',
    (visitExpr (m := PureM) fuel (.lit (.natVal k))).runPure st tc pc ps =
      .ok (((litN k).toLB, st'), ps) ∧ AxSt st' ∧ Mono st st' ∧ (litN k).Reg st'

theorem isErasable_lit (hD : OracleDecls pc.decls) (k : Nat) :
    Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.lit (.natVal k)) = .ok false := by
  rw [oracleFuel_eq]
  exact isErasable_nexp hD (.lit k) trivial _ _

theorem run_lit_small (hD : OracleDecls pc.decls) (hcfg : tc.config.nat = .machine) {k : Nat}
    (hk : k ≤ machineMaxLiteral) : LitRun pc tc ps k := by
  intro fuel hfu st H
  rw [needL_small hk] at hfu
  obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by omega⟩
  refine ⟨st, ?_, H, Mono.refl st, by rw [litN_small hk]; trivial⟩
  rw [visitExpr_lit_step (isErasable_lit hD k), visitLiteral_machine_le hcfg hk, litN_small hk,
    enc_small hk]
  rfl

/-- **The run on `NExp` with literals of any size**, given the run on its literals. -/
theorem run_nexpG (hD : OracleDecls pc.decls) (hfix : tc.fixvars = none) :
    ∀ (e : NExp), e.LitsIn (LitRun pc tc ps) → e.OpsAx pc.decls → e.Emit pc tc.config →
      e.NoInline pc.view → ∀ fuel, e.needX ≤ fuel →
      ∀ st, AxSt st → ∃ st', (visitExpr (m := PureM) fuel e.toExpr).runPure st tc pc ps =
        .ok ((e.expand.toLB, st'), ps) ∧ AxSt st' ∧ Mono st st' ∧ e.expand.Reg st' := by
  have hE : ∀ e : NExp, e.OpsAx pc.decls →
      Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals e.toExpr = .ok false := by
    intro e hax
    rw [oracleFuel_eq]
    exact isErasable_nexp hD e hax _ _
  intro e
  induction e with
  | lit k =>
    intro hk _ _ _ fuel hfu st H
    exact hk fuel hfu st H
  | app1 n F a iha =>
    intro hk hax hem hinl fuel hfu st H
    obtain ⟨hop, haxa⟩ := hax
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 4 := ⟨fuel - 4, by simp [NExp.needX] at hfu; omega⟩
    have hg : a.needX ≤ g := by simp [NExp.needX] at hfu; omega
    have hg3 : 3 ≤ g := le_trans (NExp.needX_ge a) hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
    obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run (ps := ps) hem.1 hinl.1 hfix H g'
    obtain ⟨st₂, h2, H2, m2, r2⟩ := iha hk haxa hem.2 hinl.2 (g' + 3) hg st₁ H1
    refine ⟨st₂, ?_, H2, m1.trans m2, ?_, r2⟩
    · have he := hE (.app1 n F a) ⟨hop, haxa⟩
      simp only [NExp.toExpr, NExp.expand] at he ⊢
      rw [visitExpr_app_step he, visitApp_app1, visitConstApp_op1 hem.1, runPure_bind, h1, hbind,
        visitAppArgs_one, h2, hbind]
      rfl
    · have hm : Mono st₁ st₂ := m2
      obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
      rw [hm n kn hk']; rfl
  | app2 n F a b iha ihb =>
    intro hk hax hem hinl fuel hfu st H
    obtain ⟨hop, haxa, haxb⟩ := hax
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 4 := ⟨fuel - 4, by simp [NExp.needX] at hfu; omega⟩
    have hga : a.needX ≤ g := by simp [NExp.needX] at hfu; omega
    have hgb : b.needX ≤ g := by simp [NExp.needX] at hfu; omega
    have hg3 : 3 ≤ g := le_trans (NExp.needX_ge a) hga
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
    obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run (ps := ps) hem.1 hinl.1 hfix H g'
    obtain ⟨st₂, h2, H2, m2, r2⟩ := iha hk.1 haxa hem.2.1 hinl.2.1 (g' + 3) hga st₁ H1
    obtain ⟨st₃, h3, H3, m3, r3⟩ := ihb hk.2 haxb hem.2.2 hinl.2.2 (g' + 3) hgb st₂ H2
    refine ⟨st₃, ?_, H3, (m1.trans m2).trans m3, ?_, NExp.Reg.mono m3 r2, r3⟩
    · have he := hE (.app2 n F a b) ⟨hop, haxa, haxb⟩
      simp only [NExp.toExpr, NExp.expand] at he ⊢
      rw [visitExpr_app_step he, visitApp_app2, visitConstApp_op2 hem.1, runPure_bind, h1, hbind,
        visitAppArgs_two, h2, hbind, h3, hbind]
      rfl
    · obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
      rw [m3 n kn (m2 n kn hk')]; rfl

/-- **The traversal on a literal of any size** emits `(litN k).toLB`. -/
theorem run_lit (hD : OracleDecls pc.decls) (hcfg : tc.config.nat = .machine)
    (hfix : tc.fixvars = none) (HB : BigLitDecls pc tc.config) (k : Nat) : LitRun pc tc ps k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ machineMaxLiteral
    · exact run_lit_small hD hcfg hk
    · have hk' := Nat.lt_of_not_le hk
      intro fuel hfu st H
      rw [needL_big hk'] at hfu
      have h3 := needL_ge (litHi k)
      obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by omega⟩
      have hlits : (splitN k).LitsIn (LitRun pc tc ps) :=
        ⟨⟨ih _ (litHi_lt hk'), run_lit_small hD hcfg natLimbBits_le⟩,
          run_lit_small hD hcfg (litLo_le k)⟩
      have hops : (splitN k).OpsAx pc.decls := ⟨HB.addTy, ⟨HB.shlTy, trivial, trivial⟩, trivial⟩
      have hem : (splitN k).Emit pc tc.config :=
        ⟨HB.addEmit, ⟨HB.shlEmit, trivial, trivial⟩, trivial⟩
      have hinl : (splitN k).NoInline pc.view := ⟨HB.addInl, ⟨HB.shlInl, trivial, trivial⟩, trivial⟩
      have hneed : (splitN k).needX ≤ g := by
        simp only [splitN, NExp.needX, needL_small natLimbBits_le, needL_small (litLo_le k)]
        omega
      obtain ⟨st', hr, H', m', r'⟩ := run_nexpG hD hfix (splitN k) hlits hops hem hinl g hneed st H
      rw [splitN_expand hk'] at hr r'
      refine ⟨st', ?_, H', m', r'⟩
      rw [visitExpr_lit_step (isErasable_lit hD k), visitLiteral_machine_gt hcfg hk',
        ← splitN_toExpr, hr]

/-- **The run on `NExp` with literals of any size.** -/
theorem run_nexpX (hD : OracleDecls pc.decls) (hcfg : tc.config.nat = .machine)
    (hfix : tc.fixvars = none) (HB : BigLitDecls pc tc.config) (e : NExp)
    (hax : e.OpsAx pc.decls) (hem : e.Emit pc tc.config) (hinl : e.NoInline pc.view)
    (fuel : Nat) (hfu : e.needX ≤ fuel) (st : ErasureState) (H : AxSt st) :
    ∃ st', (visitExpr (m := PureM) fuel e.toExpr).runPure st tc pc ps =
      .ok ((e.expand.toLB, st'), ps) ∧ AxSt st' ∧ Mono st st' ∧ e.expand.Reg st' := by
  have hl : ∀ e : NExp, e.LitsIn (LitRun pc tc ps) := by
    intro e
    induction e with
    | lit k => exact run_lit hD hcfg hfix HB k
    | app1 _ _ a iha => exact iha
    | app2 _ _ a b iha ihb => exact ⟨iha, ihb⟩
  exact run_nexpG hD hfix e (hl e) hax hem hinl fuel hfu st H

end Run

/-! ## The pure eraser -/

/-- `Nat.add` and `Nat.shiftLeft` are registered, as the eraser registers them on a literal above
the bound. -/
theorem NExp.Reg.bigLitAxs {st : ErasureState} (H : AxSt st)
    (ha : (st.constants[``Nat.add]?).isSome) (hs : (st.constants[``Nat.shiftLeft]?).isSome) :
    BigLitAxs st.gdecls := by
  obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨rfl, hl⟩ := H.reg _ kn hk
  obtain ⟨kn', hk'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨rfl, hl'⟩ := H.reg _ kn' hk'
  exact ⟨hl, hl'⟩

/-- **The pure eraser on `NExp` with literals of any size** emits `e.expand.toLB` and declares
every operation of it as a λ□ axiom. -/
theorem erasePure_nexpX {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (hD : OracleDecls decls) (hcfg : cfg.nat = .machine) (HB : BigLitDecls ⟨decls, view⟩ cfg)
    (e : NExp) (hax : e.OpsAx decls) (hem : e.Emit ⟨decls, view⟩ cfg) (hinl : e.NoInline view)
    (hfuel : e.needX ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls e.toExpr = .ok (.untyped lenv (some e.expand.toLB), inl) ∧
      e.expand.Axs lenv := by
  obtain ⟨st', hrun, H, _, hr⟩ := run_nexpX (pc := ⟨decls, view⟩) (tc := { «config» := cfg })
    (ps := {}) hD hcfg rfl HB e hax hem hinl travFuel hfuel {} axSt_empty
  refine ⟨st'.gdecls, st'.inlinings, ?_, NExp.Reg.axs H hr⟩
  unfold erasePure
  rw [hrun]
  rfl

/-- **The main theorem for literals above the bound**: the pure eraser on an expression of `NExp` whose literals may
exceed the bound emits a program that evaluates under `LBEvalP RNat` to `enc` of its value and
realises the value at `anat` in `asmModelR ρ RNat` over the emitted environment. -/
theorem erasePure_machine_realisesX {view : EnvView} {cfg : ErasureConfig}
    {decls : List ConstantInfo} (hD : OracleDecls decls) (hcfg : cfg.nat = .machine)
    (HB : BigLitDecls ⟨decls, view⟩ cfg) (e : NExp) (hf : e.FragX) (hax : e.OpsAx decls)
    (hem : e.Emit ⟨decls, view⟩ cfg) (hinl : e.NoInline view) (hfuel : e.needX ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls e.toExpr = .ok (.untyped lenv (some e.expand.toLB), inl) ∧
      (∀ fl, LBEvalP RNat fl lenv e.expand.toLB (enc e.den)) ∧
      ∀ ρ : RParams, ρ.lenv = lenv → CompR.{u} ρ RNat anat (natEl e.den) e.expand.toLB := by
  obtain ⟨lenv, inl, hrun, hax'⟩ := erasePure_nexpX hD hcfg HB e hax hem hinl hfuel
  have hfr := hf.expand
  refine ⟨lenv, inl, hrun, fun fl => ?_, fun ρ hρ => ?_⟩
  · have := e.expand.evalP (fl := fl) hfr hax'
    rwa [NExp.expand_den] at this
  · subst hρ
    have := e.expand.realises (ρ := ρ) hfr hax'
    rwa [NExp.expand_den] at this

/-- **The literal alone**: `erasePure` on the literal `k`, of any size, emits `(litN k).toLB`,
which evaluates to `enc k` and realises `k`. -/
theorem erasePure_lit_realises {view : EnvView} {cfg : ErasureConfig}
    {decls : List ConstantInfo} (hD : OracleDecls decls) (hcfg : cfg.nat = .machine)
    (HB : BigLitDecls ⟨decls, view⟩ cfg) (k : Nat) (hfuel : needL k ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls (.lit (.natVal k)) =
        .ok (.untyped lenv (some (litN k).toLB), inl) ∧
      (∀ fl, LBEvalP RNat fl lenv (litN k).toLB (enc k)) ∧
      ∀ ρ : RParams, ρ.lenv = lenv → CompR.{u} ρ RNat anat (natEl k) (litN k).toLB :=
  erasePure_machine_realisesX hD hcfg HB (.lit k) trivial trivial trivial trivial hfuel

end AsmNat
