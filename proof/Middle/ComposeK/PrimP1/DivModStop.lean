import Middle.Prim.Eq.BitStop
import Middle.ComposeK.PrimP1.StopLit
import Middle.ComposeK.Iface19.ModSplit
import Middle.ComposeK.PrimP1.DivParts

/-!
# The equations of `Nat.div` and `Nat.mod` with opaque constants (memory limit)

Judgement 10 of `Nat.div` (the definition at a positive divisor) needs more than 12 GB with the checker that unfolds every
constant, also in a run of its own. Here, as `gcdJ` for `Nat.gcd`, each judgement is checked with a list of opaque constants
(`Middle/Prim/Eq/Stop.lean`). A result of the checker carries its derivation, so the equations hold for every choice of the
lists: the premises ask for some list per judgement. `divStops`, `modStops` are lists that work.

* `divJS`, `opEqAt_div_of_JS`: `Nat.div`, 13 judgements;
* `modJS`, `opEqAt_mod_of_JS`: `Nat.mod`, 18 judgements.

They do not give `divEqB` and `modEqB`, and do not need them.

Counterpart: `Middle.Prim.Eq.opEqAt_bit_of_J`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head EnvWF Defeq Ctx Sigs Env Expr)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.MachineEnv EraseProof.MachineEnv.DivM EraseProof.MachineEnv.DivGo
open EraseProof.MachineEnv.ModGo
open Middle.Prim.Eq (defeqS tyS stopOf ok_of_defeqS ok_of_tyS)
open Middle.ComposeK.Iface19 (modEqOn)

namespace Middle.Prim

variable {ζ : Sigs} {E : Env ζ}

/-! ## `Nat.div` -/

/-- Judgement `i` of `DivSchemas`, with the constants at `st` opaque. -/
def divJS (st : List Nat) (k : Nat) (hE : EnvWF E) (i : Nat) (A : DivGo.Atoms ζ) : Bool :=
  match i with
  | 0 => defeqS st k hE (ctx5E k hE A) A.nat (jUL A) (jUR A)
  | 1 => tyS st k hE (ctx7E k hE A) (jCT A) A.nat
  | 2 => defeqS st k hE (ctx6E k hE A true) A.nat (jTL A) (jTR A)
  | 3 => defeqS st k hE (ctx6E k hE A false) A.nat (jFL A) A.zero
  | 4 => tyS st k hE (ctx5gE k hE A) (jGo A) A.nat
  | 5 => tyS st k hE (ctx6E k hE A true) (jFl A) (jFlT A)
  | 6 => tyS st k hE (ctx2E k hE A) (jLt A) Expr.prop
  | 7 => tyS st k hE (ctx3bE k hE A) (jRefl A) Expr.prop
  | 8 => tyS st k hE (ctx2E k hE A) (jPr A) (jPrT A)
  | 9 => defeqS st k hE (ctx1E k hE A) A.nat (jD0 A) A.zero
  | 10 => defeqS st k hE (ctxDE k hE A) A.nat (jD1L A) (jD1R A)
  | 11 => tyS st k hE (ctx1E k hE A) (jPz A) (jPzT A)
  | 12 => tyS st k hE (ctx1E k hE A) (jLs A) (jLsT A)
  | _ + 13 => true

/-- Opaque in every judgement: subtraction and the proofs. -/
def baseStops : List Name :=
  [``Nat.sub, ``Nat.div_rec_fuel_lemma, ``Nat.lt_succ_self, .str ``Nat.decLe "_proof_1"]

/-- Opaque in the judgements that do not decide a comparison: also `<`, `≤` and `Nat.ble`. -/
def caseStops : List Name := ``Nat.ble :: ``LT.lt :: ``LE.le :: baseStops

/-- The constants that stay opaque in judgement `i`: `Nat.div.go` is unfolded in judgement 0 only. -/
def divStops (i : Nat) : List Name :=
  if i = 0 then caseStops
  else if i ≤ 5 then ``Nat.div.go :: caseStops
  else ``Nat.div.go :: baseStops

theorem divSchemas_of_JS {st : Nat → List Nat} {k : Nat} {hE : EnvWF E} {A : DivGo.Atoms ζ}
    (h : ∀ i < 13, divJS (st i) k hE i A = true) : DivSchemas A E := by
  obtain ⟨o5, j1⟩ := ok_of_defeqS (h 0 (by decide))
  obtain ⟨o7, j2⟩ := ok_of_tyS (h 1 (by decide))
  obtain ⟨o6t, j3⟩ := ok_of_defeqS (h 2 (by decide))
  obtain ⟨o6f, j4⟩ := ok_of_defeqS (h 3 (by decide))
  obtain ⟨o5g, j5⟩ := ok_of_tyS (h 4 (by decide))
  obtain ⟨-, j6⟩ := ok_of_tyS (h 5 (by decide))
  obtain ⟨o2, j7⟩ := ok_of_tyS (h 6 (by decide))
  obtain ⟨o3b, j8⟩ := ok_of_tyS (h 7 (by decide))
  obtain ⟨-, j9⟩ := ok_of_tyS (h 8 (by decide))
  obtain ⟨-, j10⟩ := ok_of_defeqS (h 9 (by decide))
  obtain ⟨oD, j11⟩ := ok_of_defeqS (h 10 (by decide))
  obtain ⟨-, j12⟩ := ok_of_tyS (h 11 (by decide))
  obtain ⟨-, j13⟩ := ok_of_tyS (h 12 (by decide))
  exact ⟨o5, o7, o6t, o6f, o5g, oD, o2, o3b, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12, j13⟩

/-- **The equation of `Nat.div` from one run per judgement.** -/
theorem opEqAt_div_of_JS {k : Nat} {hE : EnvWF E} {B : Binds ζ}
    (h : ∀ i < 13, ∃ st, divEqOn (divJS st k hE i) B = true)
    (hsub : OpEqAt E B ``Nat.sub opSub) (hble : OpEqAt E B ``Nat.ble opBle) :
    OpEqAt E B ``Nat.div opDiv := by
  obtain ⟨st, h⟩ := exists_stops h
  unfold divEqOn at h
  split at h
  · rename_i hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i k1 n1 ηD k2 n2 ηS k3 n3 ηL ι ηN s ι₂ ηB s₂ R hD hS hL hNb hBb hR
    split at h
    · rename_i hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      split at h
      · rename_i hN hB _ _
        subst hN hB
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hs, hs₂⟩ := (h 0 (by decide)).1
        have e : s = 0 := Fin.ext hs
        have e₂ : s₂ = 0 := Fin.ext hs₂
        subst e e₂
        have hsch := divSchemas_of_JS fun i hi => (h i hi).2
        rw [atomsG_eq] at hsch
        have hsubN := natOpEq_of_opEqAt hsub hS hNb (f := fun a b => a - b) rfl (fun _ _ => rfl)
        have hbleN := boolOpEq_of_opEqAt hble hL hNb hBb (f := Nat.ble) rfl (fun _ _ => rfl)
        have hdiv := divEval hsch (fun a b => by
            show E[Ctx.nil] ⊢ Expr.appList (.const ηS (fun _ => .zero))
              (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _
            rw [fin0_levels]
            exact hsubN .nil a b)
          (fun a b => by
            show E[Ctx.nil] ⊢ Expr.appList (.const ηL (fun _ => .zero))
              (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _
            rw [fin0_levels]
            exact hbleN .nil a b)
        refine opEqAt_nat hD hNb rfl (fun _ _ => rfl) (NatOpEq.ofClosed fun a b => ?_)
        have hd := hdiv a b
        change E[Ctx.nil] ⊢ Expr.appList (.const ηD (fun _ => .zero))
          (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _ at hd
        rw [fin0_levels] at hd
        exact hd
      · exact absurd (h 0 (by decide)) (by simp)
    · exact absurd (h 0 (by decide)) (by simp)
  · exact absurd (h 0 (by decide)) (by simp)

/-- The check at a program without `Nat.div`. -/
theorem divEqOn_of_none {B : Binds ζ} {chk : DivGo.Atoms ζ → Bool} (h : (B ``Nat.div).isNone = true) :
    divEqOn chk B = true := by
  unfold divEqOn
  rw [Option.isNone_iff_eq_none.1 h]

/-! ## `Nat.mod` -/

/-- Judgement `i` of `ModSchemas`, with the constants at `st` opaque. -/
def modJS (st : List Nat) (k : Nat) (hE : EnvWF E) (i : Nat) (A : DivGo.Atoms ζ) (mc : CH ζ) : Bool :=
  match i with
  | 0 => defeqS st k hE (ctx5E k hE A) A.nat (jUL A) (mUR A)
  | 1 => tyS st k hE (ctx7E k hE A) (mCT A) A.nat
  | 2 => defeqS st k hE (ctx6E k hE A true) A.nat (mTL A) (mTR A)
  | 3 => defeqS st k hE (ctx6E k hE A false) A.nat (mFL A) (.var ⟨3, by decide⟩)
  | 4 => tyS st k hE (ctx5gE k hE A) (jGo A) A.nat
  | 5 => tyS st k hE (ctx6E k hE A true) (jFl A) (jFlT A)
  | 6 => tyS st k hE (ctx2E k hE A) (jLt A) Expr.prop
  | 7 => tyS st k hE (ctx3bE k hE A) (jRefl A) Expr.prop
  | 8 => tyS st k hE (ctx2E k hE A) (jPr A) (jPrT A)
  | 9 => defeqS st k hE (ctx1E k hE A) A.nat (jD0 A) (.var ⟨0, by decide⟩)
  | 10 => defeqS st k hE (ctxDE k hE A) A.nat (jD1L A) (jD1R A)
  | 11 => tyS st k hE (ctx1E k hE A) (jPz A) (jPzT A)
  | 12 => tyS st k hE (ctx1E k hE A) (jLs A) (jLsT A)
  | 13 => defeqS st k hE (ctx2E k hE A) A.nat (eUL A mc) (eUR A)
  | 14 => tyS st k hE (ctxM4E k hE A) (eCT A) A.nat
  | 15 => defeqS st k hE (ctxM3E k hE A true) A.nat (eTL A) (eTR A)
  | 16 => defeqS st k hE (ctxM3E k hE A false) A.nat (eFL A) (A.succ (.var ⟨0, by decide⟩))
  | 17 => defeqS st k hE (ctx1E k hE A) A.nat (e0L A mc) A.zero
  | _ + 18 => true

/-- The constants that stay opaque in judgement `i`: `Nat.modCore.go` is unfolded in judgement 0 only, `Nat.modCore` in
the judgements 9 and 10 only. -/
def modStops (i : Nat) : List Name :=
  if i = 0 then caseStops
  else if i ≤ 5 ∨ (13 ≤ i ∧ i ≤ 16) then ``Nat.modCore :: ``Nat.modCore.go :: caseStops
  else if i = 9 ∨ i = 10 then ``Nat.modCore.go :: baseStops
  else ``Nat.modCore :: ``Nat.modCore.go :: baseStops

theorem modSchemas_of_JS {st : Nat → List Nat} {k : Nat} {hE : EnvWF E} {A : DivGo.Atoms ζ} {mc : CH ζ}
    (h : ∀ i < 18, modJS (st i) k hE i A mc = true) : ModSchemas A mc E := by
  obtain ⟨o5, j1⟩ := ok_of_defeqS (h 0 (by decide))
  obtain ⟨o7, j2⟩ := ok_of_tyS (h 1 (by decide))
  obtain ⟨o6t, j3⟩ := ok_of_defeqS (h 2 (by decide))
  obtain ⟨o6f, j4⟩ := ok_of_defeqS (h 3 (by decide))
  obtain ⟨o5g, j5⟩ := ok_of_tyS (h 4 (by decide))
  obtain ⟨-, j6⟩ := ok_of_tyS (h 5 (by decide))
  obtain ⟨o2, j7⟩ := ok_of_tyS (h 6 (by decide))
  obtain ⟨o3b, j8⟩ := ok_of_tyS (h 7 (by decide))
  obtain ⟨-, j9⟩ := ok_of_tyS (h 8 (by decide))
  obtain ⟨-, j10⟩ := ok_of_defeqS (h 9 (by decide))
  obtain ⟨oD, j11⟩ := ok_of_defeqS (h 10 (by decide))
  obtain ⟨-, j12⟩ := ok_of_tyS (h 11 (by decide))
  obtain ⟨-, j13⟩ := ok_of_tyS (h 12 (by decide))
  obtain ⟨-, j14⟩ := ok_of_defeqS (h 13 (by decide))
  obtain ⟨oM4, j15⟩ := ok_of_tyS (h 14 (by decide))
  obtain ⟨oM3t, j16⟩ := ok_of_defeqS (h 15 (by decide))
  obtain ⟨oM3f, j17⟩ := ok_of_defeqS (h 16 (by decide))
  obtain ⟨-, j18⟩ := ok_of_defeqS (h 17 (by decide))
  exact ⟨o5, o7, o6t, o6f, o5g, oD, o2, o3b, oM4, oM3t, oM3f, j1, j2, j3, j4, j5, j6, j7, j8, j9,
    j10, j11, j12, j13, j14, j15, j16, j17, j18⟩

/-- **The equation of `Nat.mod` from one run per judgement.** -/
theorem opEqAt_mod_of_JS {k : Nat} {hE : EnvWF E} {B : Binds ζ}
    (h : ∀ i < 18, ∃ st, modEqOn (modJS st k hE i) B = true)
    (hsub : OpEqAt E B ``Nat.sub opSub) (hble : OpEqAt E B ``Nat.ble opBle) :
    OpEqAt E B ``Nat.mod opMod := by
  obtain ⟨st, h⟩ := exists_stops h
  unfold modEqOn at h
  split at h
  · rename_i hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i k0 n0 ηM k1 n1 ηC k2 n2 ηS k3 n3 ηL ι ηN s ι₂ ηB s₂ R hM hC hS hL hNb hBb hR
    split at h
    · rename_i hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      split at h
      · rename_i hN hB _ _
        subst hN hB
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hs, hs₂⟩ := (h 0 (by decide)).1
        have e : s = 0 := Fin.ext hs
        have e₂ : s₂ = 0 := Fin.ext hs₂
        subst e e₂
        have hsch := modSchemas_of_JS fun i hi => (h i hi).2
        rw [atomsG_eq] at hsch
        have hsubN := natOpEq_of_opEqAt hsub hS hNb (f := fun a b => a - b) rfl (fun _ _ => rfl)
        have hbleN := boolOpEq_of_opEqAt hble hL hNb hBb (f := Nat.ble) rfl (fun _ _ => rfl)
        have hmod := modEval hsch (fun a b => by
            show E[Ctx.nil] ⊢ Expr.appList (.const ηS (fun _ => .zero))
              (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _
            rw [fin0_levels]
            exact hsubN .nil a b)
          (fun a b => by
            show E[Ctx.nil] ⊢ Expr.appList (.const ηL (fun _ => .zero))
              (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _
            rw [fin0_levels]
            exact hbleN .nil a b)
        refine opEqAt_nat hM hNb rfl (fun _ _ => rfl) (NatOpEq.ofClosed fun a b => ?_)
        have hd := hmod a b
        change E[Ctx.nil] ⊢ Expr.appList (.const ηM (fun _ => .zero))
          (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _ at hd
        rw [fin0_levels] at hd
        exact hd
      · exact absurd (h 0 (by decide)) (by simp)
    · exact absurd (h 0 (by decide)) (by simp)
  · exact absurd (h 0 (by decide)) (by simp)

/-- The check at a program without `Nat.mod`. -/
theorem modEqOn_of_none {B : Binds ζ} {chk : DivGo.Atoms ζ → CH ζ → Bool} (h : (B ``Nat.mod).isNone = true) :
    modEqOn chk B = true := by
  unfold modEqOn
  rw [Option.isNone_iff_eq_none.1 h]

end Middle.Prim
