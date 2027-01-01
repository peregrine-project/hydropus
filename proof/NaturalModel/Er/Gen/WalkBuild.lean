import NaturalModel.Er.Gen.WalkRun
import NaturalModel.Er.Gen.SrcWalk
import NaturalModel.Er.Gen.EnvEq

/-!
# The value theorem with computed premises

`acceptProg P` runs the shipped eraser on the view of the environment, and checks its output against the declarations of
the program `P`: it reads each declaration in `P`, by name. So there is no premise that connects the view with `P`
(`program_value_prog`): the view, the pre-definitions and the unfolding equations are data of the run, and if `P` lacks a
declaration, then the check refuses.

**Blocks.** `ProgEnv` has only definitions with `all = [name]`, so `program_value_run`, whose view agrees with `P`, says
nothing about a program with mutual definitions. The field is no part of the meaning of a definition, and the checks do not
rest on it. Here `P` has the declarations without it (`noBlock`), while the eraser reads the original ones.

`program_value_checked`: the premises on the environment are computed too, for a checked environment `g : GEnv P`
(`buildEnv` and `stepQuot` compute one).

* `ProgEnv` and `EnvWF` are fields of `g`.
* `eqB`: `Eq` has the block of the kernel.
* `natTermAt`: `Nat` has the block of the kernel, and the main term has a translation, of type `Nat`.

What remains is the premise on axioms: the environment begins with `ClassicalEnv.E` and has no other axiom.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Ctx Head Defeq)
open EraseProof.ProgModel.Gen (GEnv trAny)
open EraseProof.ProgModel.SlowW (recSel)
open NaturalModel.Struct3 NaturalModel.E4
open EraseProof.Test.NVL (nSig nBlock mN)

universe u

variable {ζ : Sigs} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ}

/-- A declaration without the names of its block. -/
def noBlock : ConstantInfo → ConstantInfo
  | .defnInfo d => .defnInfo { d with all := d.name :: .nil }
  | .thmInfo d => .thmInfo { d with all := d.name :: .nil }
  | .opaqueInfo d => .opaqueInfo { d with all := d.name :: .nil }
  | ci => ci

/-! ## The check against a program -/

/-- The declarations of `P` with the names of `ds`. -/
def declsIn (P ds : List ConstantInfo) : List ConstantInfo := ds.filterMap fun ci => findDecl P ci.name

theorem declsIn_sub (P ds : List ConstantInfo) : SubEnv (declsIn P ds) P := by
  intro ci hci
  obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hci
  rw [(findDecl_eq_some hd).2]; exact hd

/-- **A run of the shipped eraser with all checks against the program `P`**: the emitted declarations and term, and the
emitted type `Nat`. The kept constants are proposed by a search (`findS`), or by a walk through the source (`srcS'`). -/
def acceptProg (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Expr) :
    Option (GlobalDeclarations × LBTerm × InductiveId) :=
  match runData view cfg e with
  | some (decls, eqs, sws, lenv, tb) =>
    let ds := declsIn P (decls ++ eqs)
    match natId? ds lenv with
    | some i => if acceptNat ds lenv (findS ds lenv sws e tb) sws e tb i || acceptNat ds lenv (srcS' ds e) sws e tb i then
        some (lenv, tb, i) else none
    | none => none
  | none => none

/-- What an accepted run says: the emitted program is the output of the shipped functions, and the checks hold. -/
theorem acceptProg_ok {view : EnvView} {cfg : ErasureConfig} {e : Expr} {lenv : GlobalDeclarations} {tb : LBTerm}
    {i : InductiveId} (h : acceptProg P view cfg e = some (lenv, tb, i)) :
    (∃ decls inl, collectDeps view cfg e = .ok decls ∧ erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) ∧
      ∃ ds S sws, SubEnv ds P ∧ acceptNat ds lenv S sws e tb i = true := by
  unfold acceptProg at h
  split at h
  · rename_i decls eqs sws lenv' tb' hd
    dsimp only at h
    split at h
    · split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨h1, ⟨inl, h2⟩, -⟩ := runData_ok hd
        rcases Bool.or_eq_true_iff.1 hc with hc | hc <;>
          exact ⟨⟨decls, inl, h1, h2⟩, _, _, _, declsIn_sub P _, hc⟩
      · cases h
    · cases h
  · cases h

/-! ## The checks on the environment -/

/-- The head of `Nat`, if its block is the one of the kernel. -/
def natHeadE? (E : Env ζ) (B : Binds ζ) :
    Option {η : Head ζ (.inductive nSig) // B ``Nat = some (.ind η 0) ∧ (E.get η).block = nBlock} :=
  match h : B ``Nat with
  | some (.ind (ι := ι) η s) =>
    if hι : ι = nSig then by
      subst hι
      exact
        if hs : s = 0 then
          if hb : EnvEq.indEqB (E.get η).block nBlock = true then some ⟨η, by rw [hs], EnvEq.indEqB_sound hb⟩ else none
        else none
    else none
  | _ => none

/-- `EqOK` as a computation. -/
def eqB (E : Env ζ) (B : Binds ζ) : Bool := (B ``Eq).isNone || (eqHeadE? E B).isSome

theorem eqOK_of_B (h : eqB E B = true) : EqOK E B := by
  intro hne
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact absurd (Option.isNone_iff_eq_none.1 h) hne
  · obtain ⟨⟨η, h1, h2⟩, -⟩ := Option.isSome_iff_exists.1 h
    exact ⟨η, h1, h2⟩

/-- The main term with its translation, of type `Nat` (`k`, `tk`: the fuels of the type checker). -/
def natTermAt (g : GEnv P) (k tk : Nat) (e : Expr) :
    Option {p : Head g.ζ (.inductive nSig) × Metalean.Expr g.ζ 0 0 // g.B ``Nat = some (.ind p.1 0) ∧
      (g.E.get p.1).block = nBlock ∧ TrM g.E g.B .nil .nil .nil e p.2 ∧ g.E[.nil] ⊢ p.2 : mN p.1} :=
  match natHeadE? g.E g.B, trAny g.E g.B g.hwf k tk .nil e with
  | some ⟨η, h1, h2⟩, some ⟨t, ht⟩ =>
    match EraseProof.ProgModel.SlowF.checkTypedP (recSel k) g.hwf EraseProof.ProgModel.SlowF.ctxWF_nil t (mN η) with
    | .ok ⟨hty⟩ => some ⟨(η, t), h1, h2, ht, hty⟩
    | .error _ => none
  | _, _ => none

section value

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- **The value theorem for a run of the shipped eraser, checked against a program**, for both settings of `structural`.
Premises: `P` is a program with the Metalean environment `E` (`henv`, `hE`), which has no axiom beyond those of
`ClassicalEnv.E` (`hax`), has `Nat` (`hNat`, `hn`), and has no other `Eq` than that of the kernel (`hEq`); `e` is a closed
term of type `Nat` (`he`, `ht`); and a computation (`hrun`). There is no premise on `view`. -/
theorem program_value_prog (henv : ProgEnv P ζ E B) (hE : EnvWF E) (pre : Metalean.ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ Metalean.StructSemantics.IsAxiom entry)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    (hEq : EqOK E B) {e : Expr} {t : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : mN ηN)
    {view : EnvView} {cfg : ErasureConfig} {lenv : GlobalDeclarations} {tb : LBTerm} {i : InductiveId}
    (hrun : acceptProg P view cfg e = some (lenv, tb, i)) :
    ∃ k : ℕ, (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i k) ∧
      (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = k) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = k := by
  obtain ⟨-, ds, S, sws, hsub, hck⟩ := acceptProg_ok hrun
  exact program_value_of hm hi henv hE hEq pre hax hNat hn hsub he ht
    (fun hN hcl a ha => tied_of_check henv hE hEq hN hsub hcl ha) hck

/-- **The value theorem with computed premises.** `g` is a checked environment of the program `P`. If the checks `eqB`,
`natTermAt` and `acceptProg` accept, then the emitted program has exactly one value, a numeral, and this is the numeral
that the kernel gives to the main term, if it gives one. The other premise: the environment begins with `ClassicalEnv.E`,
and has no other axiom. -/
theorem program_value_checked (g : GEnv P) (pre : Metalean.ClassicalEnv.E.as ⟶ g.E.as)
    (hax : pre.Forall fun entry => ¬ Metalean.StructSemantics.IsAxiom entry) (hB : eqB g.E g.B = true)
    {k tk : Nat} {e : Expr} {p} (_hp : natTermAt g k tk e = some p)
    {view : EnvView} {cfg : ErasureConfig} {lenv : GlobalDeclarations} {tb : LBTerm} {i : InductiveId}
    (hrun : acceptProg P view cfg e = some (lenv, tb, i)) :
    ∃ n : ℕ, (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i n) ∧
      (∀ j : ℕ, g.E[.nil] ⊢ p.1.2 ≡ natLitM p.1.1 j : mN p.1.1 → j = n) ∧ ∀ j : ℕ, ProvEq g.E p.1.1 p.1.2 j → j = n :=
  program_value_prog hm hi g.henv g.hwf pre hax p.2.1 p.2.2.1 (eqOK_of_B hB) p.2.2.2.1 p.2.2.2.2 hrun

end value

end NaturalModel.E4.Gen
