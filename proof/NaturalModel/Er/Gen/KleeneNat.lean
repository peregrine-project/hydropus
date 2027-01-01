import NaturalModel.Er.Gen.KleeneData
import NaturalModel.Er.Gen.WalkBuild
import NaturalModel.Er.Gen.WalkFull

/-!
# Programs of finite type over `Nat`: the computed check and its theorem

* `natData`, `natData_ok`: `Nat` is a type of data.
* `realAccept`: the whole check of a program at a finite type over `Nat`. It runs the shipped eraser.
* `realizes_of_accept`: **an accepted program realizes the Lean element that its source is.** The only premise that is no computation is the
  tower of inaccessible cardinals.
* `Denotes.natRec`: the rule for structural recursion.

**The declaration of `Nat`.** The eraser declares only the types that the emitted term uses, and `fun n => n` uses none. The numerals are values
of λ□ only if `Nat` is declared. So `realAccept` takes `Nat` from the program `P`: if the output does not declare it, the check adds
the declaration that the eraser gives for `Nat.succ` (`withNat`), and the theorem is about the output with this declaration.
-/

set_option autoImplicit false

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev Final)
open NaturalModel.Struct3 NaturalModel.E4

namespace KleeneReal
universe u
open EraseProof.Test.NVL (nSig nBlock mN mZ mS mN_typed mZ_typed mS_typed)
open NaturalModel.Struct3.Anon (an anL mapLenvA)
open NaturalModel.E4.Gen
open NaturalModel.Tower.Cmp (vnum den_lit)
open Lean (ConstantInfo)

variable {ζ : Sigs} {E : Env ζ} {ι : Type}

/-! ## `Nat` is a type of data -/

/-- `Nat`, with the constructors of the emitted type `i`. -/
def natData (η : Head ζ (.inductive nSig)) (i : InductiveId) : Data ζ ℕ := ⟨mN η, natLitM η, fun k w => w = numLB i k⟩

theorem numLB_inj {i : InductiveId} : ∀ {m n : ℕ}, numLB i m = numLB i n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => by simp [numLB] at h
  | m + 1, 0, h => by simp [numLB] at h
  | m + 1, n + 1, h => by
    simp only [numLB, LBTerm.app.injEq, true_and] at h
    rw [numLB_inj h]

/-- The numerals are values. -/
theorem numVal {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) {N : Names ζ} {A : AllowG ζ}
    (HB : BlockLaws E H S N A) {η : Head ζ (.inductive nSig)} {i : InductiveId}
    (h0 : N.ctor η 0 0 = ⟨i, 0, 0, .nil⟩) (h1 : N.ctor η 0 1 = ⟨i, 1, 0, 0 :: .nil⟩) (hA' : ∀ z, A.ctor η z) : ∀ k, Val ρ (numLB i k)
  | 0 => by
    obtain ⟨b, cd, d1, d2, -⟩ := HB.decl.ctor η 0 (0 : Fin 2) (zpat Fin.elim0) (.inl (hA' _))
    have h := (ev_ctorTerm HB.decl.fl d1 d2 (tps := .nil) (ps := .nil) (as := .nil) (vs := .nil) .nil (by simp)
      (by show 0 = (N.ctor η 0 0).npars; rw [h0]) .nil (by simp)).2
    change Val ρ (ctorTerm (N.ctor η 0 0) _ _) at h
    rw [h0] at h
    exact h
  | k + 1 => by
    have ih := numVal S HB h0 h1 hA' k
    obtain ⟨b, cd, d1, d2, -⟩ := HB.decl.ctor η 0 (1 : Fin 2) (zpat Fin.elim0) (.inl (hA' _))
    have h := (ev_ctorTerm HB.decl.fl d1 d2 (tps := .nil) (ps := .nil) (as := numLB i k :: .nil) (vs := numLB i k :: .nil) .nil (by simp)
      (by show 0 = (N.ctor η 0 1).npars; rw [h1]) (.cons ih.1.1 .nil) (by simpa using ih)).2
    change Val ρ (ctorTerm (N.ctor η 0 1) _ _) at h
    rw [h1] at h
    exact h

/-- **`Nat` is a type of data**, in each environment that has the block of the kernel, if the emitted constructors have the names `i`. -/
theorem natData_ok (hE : EnvWF E) {η : Head ζ (.inductive nSig)} (hn : (E.get η).block = nBlock) {N : Names ζ} {A : AllowG ζ} {i : InductiveId}
    (h0 : N.ctor η 0 0 = ⟨i, 0, 0, .nil⟩) (h1 : N.ctor η 0 1 = ⟨i, 1, 0, 0 :: .nil⟩) (hA : ∀ z, A.cas η z) (hA' : ∀ z, A.ctor η z) :
    (natData η i).OK.{u} E N A where
  ty := mN_typed hn
  lit := NaturalModel.Struct3.SK.NT.natLit_typed hn
  alpha := by
    rintro x w _ rfl e
    exact an_eq_numLB (e.trans (an_numLB _))
  sem {M H ρ} S Q I hM HS HB _ := by
    have hnum : ∀ k, numG N η k = numLB i k := by
      intro k
      induction k with
      | zero =>
        show LBTerm.construct (N.ctor η 0 0).ind (N.ctor η 0 0).tag List.nil = _
        rw [h0]; rfl
      | succ k ih =>
        show LBTerm.app (.construct (N.ctor η 0 1).ind (N.ctor η 0 1).tag List.nil) (numG N η k) = _
        rw [h1, ih]; rfl
    have hNN : NatNames N η := ⟨by rw [h0]; exact ⟨rfl, rfl⟩, by rw [h1]; exact ⟨rfl, rfl⟩⟩
    have hc := nat_canon (S := S) hE HB hn (hA _) hNN
    have hd := decode_of_typ hE HS .nil (mN_typed (Γ := .nil) hn) (γ := Fin.elim0) trivial
    have hreal : ∀ k, S.RelO (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)) (den E M H ν0 .nil (natLitM η k) Fin.elim0) (numLB i k) := by
      intro k
      induction k with
      | zero =>
        have h := HB.ctor (Γ := .nil) (γ := Fin.elim0) .nil trivial η 0 (0 : Fin 2) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (mN η) List.nil
          Fin.elim0 Fin.elim0 (hA' _) (mZ_typed hn) (by show 0 = (N.ctor η 0 0).npars; rw [h0]) (by simp) (fun f => f.elim0) (fun f => f.elim0)
        change S.RelO _ _ (ctorTerm (N.ctor η 0 0) _ _) at h
        rw [h0] at h
        rw [NaturalModel.Struct3.SK.NT.natLitM_zero]
        exact h
      | succ k ih =>
        have hk := NaturalModel.Struct3.SK.NT.natLit_typed (E := E) (ℓ := 0) (Γ := .nil) hn k
        have hv : Val ρ (numLB i k) := numVal S HB h0 h1 hA' k
        have h := HB.ctor (Γ := .nil) (γ := Fin.elim0) .nil trivial η 0 (1 : Fin 2) Fin.elim0 Fin.elim0 Fin.elim0 ![natLitM η k] (mN η) List.nil
          Fin.elim0 (fun _ => numLB i k) (hA' _) (mS_typed hn hk) (by show 0 = (N.ctor η 0 1).npars; rw [h1]) (by simp) (fun f => f.elim0)
          (fun f T' hT' => by
            obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
            refine ⟨hv, ?_⟩
            rw [← den_of_typeEq hE HS .nil (Defeq.uniqTy hE .nil hk hT') (γ := Fin.elim0) trivial]
            exact ih)
        change S.RelO _ _ (ctorTerm (N.ctor η 0 1) _ _) at h
        rw [h1] at h
        rw [NaturalModel.Struct3.SK.NT.natLitM_succ]
        exact h
    exact ⟨⟨fun k w => w = numLB i k, fun k => den E M H ν0 .nil (natLitM η k) Fin.elim0, 0, by rw [natData, hd]; simp,
      fun k => S.relO_mem (hreal k), fun k w _ h => by obtain rfl := h; exact hreal k,
      fun o w hw h => by
        obtain ⟨k, rfl, rfl⟩ := hc _ _ _ (Nat.le_refl _) hw h
        exact ⟨k, hnum k, (den_lit k).symm⟩,
      fun a b h => NaturalModel.Tower.Cmp.lit_inj hE hn ⟨M, Q, I, H, hM⟩ a b h,
      fun k => ⟨_, numVal S HB h0 h1 hA' k, rfl⟩,
      fun a b w h h' => numLB_inj (h.symm.trans h')⟩, rfl, fun _ => rfl⟩

/-- **Structural recursion on `Nat`.** The two equations are conversions in the environment: for a function that is defined by the recursor they hold by
computation, for each numeral. With `Denotes.fo`, `Denotes.abs` and the rules for `Denotes1` this is a system of rules that follows the source. -/
theorem Denotes.natRec {η : Head ζ (.inductive nSig)} {i : InductiveId} (hE : EnvWF E) (hn : (E.get η).block = nBlock)
    {t z s : Expr ζ 0 0} {c : ℕ} {F : ℕ → ℕ → ℕ} (ht : E[.nil] ⊢ t : tm (fun _ : Unit => mN η) (.arr (.data ()) (.data ())))
    (h0 : E[.nil] ⊢ .app t (natLitM η 0) ≡ z : mN η)
    (hs : ∀ k, E[.nil] ⊢ .app t (natLitM η (k + 1)) ≡ .app (.app s (natLitM η k)) (.app t (natLitM η k)) : mN η)
    (dz : Denotes.{u} E (fun _ : Unit => natData η i) (.data ()) c z)
    (ds : Denotes.{u} E (fun _ : Unit => natData η i) (.arr (.data ()) (.arr (.data ()) (.data ()))) F s) :
    Denotes.{u} E (fun _ : Unit => natData η i) (.arr (.data ()) (.data ())) (fun n => Nat.rec c F n) t := by
  refine Denotes.fo hE (fun _ => EraseProof.Test.NVL.mN_typed hn) ht fun k => ?_
  induction k with
  | zero => exact Denotes.conv hE h0 dz
  | succ k ih =>
    refine Denotes.conv hE (hs k) fun S Q I hM HS D hD => ?_
    rw [den_app, den_app]
    have h1 := (ds S Q I hM HS D hD).2 k _ ((hD ()).2 k).symm ((D ()).has k)
    exact h1.2 _ _ (ih S Q I hM HS D hD) ((D ()).has _)

end KleeneReal

/-! ## The computed check of a program at a finite type over `Nat` -/

namespace KleeneReal
universe u
open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Head Defeq)
open EraseProof.ProgModel.Gen (GEnv trAny)
open EraseProof.ProgModel.SlowW (recSel)
open EraseProof.Test.NVL (nSig nBlock mN mN_typed)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon (an mapLenvA)
open NaturalModel.SetModel.Real (RParams)

/-- The finite types over `Nat`, the only type of data here. -/
abbrev NTy := STy Unit
abbrev NTy.nat : NTy := .data ()
/-- `Nat → Nat`. -/
abbrev NTy.fn : NTy := .arr (.data ()) (.data ())

variable {ζ : Sigs} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ}

/-- **`Nat` satisfies `Data.OK` after the check `natId?`** on the emitted declarations. -/
theorem natData_of_check (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {ηN : Head ζ (.inductive nSig)}
    (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock) {decls : List ConstantInfo} (hsub : SubEnv decls P)
    {lenv : GlobalDeclarations} {S : List At} {i : InductiveId} (hj : natId? decls lenv = some i) {N : Names ζ} (hN : NamesOfG P B N) :
    (natData ηN i).OK.{u} E N (declAllow (mapLenvA lenv) N (KeptBy B S)) := by
  unfold natId? at hj
  split at hj
  case h_2 => cases hj
  rename_i iv hiv
  split at hj
  case isFalse => cases hj
  rename_i hd
  cases hj
  have W := wenv_main henv hE hQ hN hsub (lenv := lenv) (S := S)
  have hivP := OracleWhnf.findConst_sub hsub hiv
  have hdecl := declaredBlock_mapA (declB_snd W hivP hNat hd)
  obtain ⟨o0, ho0, hN0⟩ := lit_ctors W hNat hivP 0
  obtain ⟨o1, ho1, hN1⟩ := lit_ctors W hNat hivP 1
  have hl0 : o0 = .nil := by
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := ho0
    exact List.length_eq_zero_iff.1 (by rw [hp.length_eq]; rfl)
  have hl1 : o1 = 0 :: .nil := by
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := ho1
    exact List.perm_singleton.1 hp
  subst hl0 hl1
  refine natData_ok hE hn hN0 hN1 (fun _ => hdecl) fun _ si c => ?_
  obtain ⟨b, cd, h1, h2, h3⟩ := hdecl si c
  exact ⟨b, cd, h1, h2, fun _ => rfl⟩

/-- The main term with its translation, of the type `σ`. -/
def termAt (g : GEnv P) (k tk : Nat) (e : Lean.Expr) (σ : NTy) :
    Option {p : Head g.ζ (.inductive nSig) × Metalean.Expr g.ζ 0 0 // g.B ``Nat = some (.ind p.1 0) ∧
      (g.E.get p.1).block = nBlock ∧ TrM g.E g.B .nil .nil .nil e p.2 ∧ g.E[.nil] ⊢ p.2 : tm (fun _ => mN p.1) σ} :=
  match natHeadE? g.E g.B, trAny g.E g.B g.hwf k tk .nil e with
  | some ⟨η, h1, h2⟩, some ⟨t, ht⟩ =>
    match EraseProof.ProgModel.SlowF.checkTypedP (recSel k) g.hwf EraseProof.ProgModel.SlowF.ctxWF_nil t (tm (fun _ => mN η) σ) with
    | .ok ⟨hty⟩ => some ⟨(η, t), h1, h2, ht, hty⟩
    | .error _ => none
  | _, _ => none

/-- The declarations of the program and of λ□ with those of `Nat`. If the output of the eraser does not declare `Nat`, what the eraser gives for
`Nat.succ` is added: the declaration of `Nat`. -/
def withNat (view : EnvView) (cfg : ErasureConfig) (ds : List ConstantInfo) (lenv : GlobalDeclarations) : List ConstantInfo × GlobalDeclarations :=
  match natId? ds lenv with
  | some _ => (ds, lenv)
  | none => match runData view cfg (.const ``Nat.succ .nil) with
    | some (dN, _, _, lN, _) => (ds ++ dN, lN ++ lenv)
    | none => (ds, lenv)

/-- The declarations `L` are the output `lenv` of the eraser, or it with those for `Nat.succ`, which the eraser gives too. -/
def OutputNat (view : EnvView) (cfg : ErasureConfig) (lenv L : GlobalDeclarations) : Prop :=
  L = lenv ∨ ∃ dN lN tN inl, collectDeps view cfg (.const ``Nat.succ .nil) = .ok dN ∧
    erasePure view cfg dN (.const ``Nat.succ .nil) = .ok (.untyped lN (some tN), inl) ∧ L = lN ++ lenv

theorem withNat_ok (view : EnvView) (cfg : ErasureConfig) (ds : List ConstantInfo) (lenv : GlobalDeclarations) :
    OutputNat view cfg lenv (withNat view cfg ds lenv).2 := by
  unfold withNat
  split
  · exact .inl rfl
  · split
    · rename_i h
      obtain ⟨h1, ⟨inl, h2⟩, -⟩ := runData_ok h
      exact .inr ⟨_, _, _, inl, h1, h2, rfl⟩
    · exact .inl rfl

/-- **The whole check of a program of type `σ`**: the environment, its axioms, the type of the main term, the run of the shipped eraser and the
walk through its output, with the declaration of `Nat`. The result is the output, or the name of the first check that refuses. -/
def realAccept (k : Nat) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) (σ : NTy) :
    Except String (GlobalDeclarations × LBTerm × InductiveId) :=
  match buildEnvQ k P.length P with
  | .error m => .error s!"environment: {m}"
  | .ok g => match pre? g.E, termAt g k k e σ with
    | none, _ => .error "axioms"
    | _, none => .error "main term"
    | some _, some _ => if eqB g.E g.B then match runData view cfg e with
        | none => .error "run"
        | some (decls, eqs, sws, lenv, tb) =>
          let r := withNat view cfg (decls ++ eqs) lenv
          let ds := declsIn P r.1
          match natId? ds r.2 with
          | none => .error "no Nat"
          | some i => if lenvClosedB (mapLenvA r.2) &&
              (checkProg ds r.2 (findS ds r.2 sws e tb) sws e tb || checkProg ds r.2 (srcS' ds e) sws e tb) then .ok (r.2, tb, i)
            else .error "erased program"
      else .error "Eq"

/-- The realizers of `Nat`. -/
abbrev natRe (i : InductiveId) : Unit → ℕ → LBTerm → Prop := fun _ k w => w = numLB i k

/-- **Accepted programs realize their Lean elements**, at the finite types over `Nat`. If `realAccept` accepts the source `e` at the type `σ`, then
`(ρ.lenv, tb)` is the output of the shipped eraser, with the declaration of `Nat`; there is a Lean element `f` of `σ` that `tb` realizes; and `tb`
realizes each `f` that the main term is (`Denotes`). The only premise that is no computation is the tower of inaccessible cardinals.

At `Nat → Nat` there is only one `f` (`rz_unique`). At higher types there are several: they agree at arguments with a realizer. -/
theorem realizes_of_accept {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {k : Nat} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {σ : NTy} {ρ : RParams} (hfl : ρ.fl = defaultFlags)
    (hpl : NaturalModel.SetModel.Real.Plain ρ) {tb : LBTerm} {i : InductiveId} (h : realAccept k P view cfg e σ = .ok (ρ.lenv, tb, i)) :
    (∃ decls lenv inl, collectDeps view cfg e = .ok decls ∧ erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl) ∧
      OutputNat view cfg lenv ρ.lenv) ∧
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (η : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
      ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind η 0) ∧ (E.get η).block = nBlock ∧ TrM E B .nil .nil .nil e t ∧
        E[.nil] ⊢ t : tm (fun _ => mN η) σ ∧
      (∃ f : σ.El (fun _ => ℕ), CompR ρ (Rz ρ (natRe i) σ f) tb) ∧
      ∀ f : σ.El (fun _ => ℕ), Denotes.{u} E (fun _ : Unit => natData η i) σ f t → CompR ρ (Rz ρ (natRe i) σ f) tb := by
  unfold realAccept at h
  split at h
  · cases h
  rename_i g _
  split at h
  · cases h
  · cases h
  rename_i p q _ _
  split at h
  case isFalse => cases h
  rename_i hQ
  split at h
  · cases h
  rename_i decls eqs sws lenv tb' hrun
  dsimp only at h
  have hw := withNat_ok view cfg (decls ++ eqs) lenv
  generalize withNat view cfg (decls ++ eqs) lenv = r at h hw
  split at h
  · cases h
  rename_i i' hid
  split at h
  case isFalse => cases h
  rename_i hck
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨hr, rfl, rfl⟩ := h
  rw [hr] at hck hid hw
  obtain ⟨h1, ⟨inl, h2⟩, -⟩ := runData_ok hrun
  rw [Bool.and_eq_true, Bool.or_eq_true] at hck
  obtain ⟨hcl, hck⟩ := hck
  obtain ⟨S, hck⟩ : ∃ S, checkProg (declsIn P r.1) ρ.lenv S sws e tb' = true := by rcases hck with h | h <;> exact ⟨_, h⟩
  refine ⟨⟨decls, lenv, inl, h1, h2, hw⟩, g.ζ, g.E, g.B, q.1.1, q.1.2, g.henv, g.hwf, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, ?_⟩
  exact realizes_checked hm hi g.henv g.hwf (eqOK_of_B hQ) p.1 p.2 (declsIn_sub P _) (d := fun _ : Unit => natData q.1.1 i') q.2.2.2.1
    q.2.2.2.2 hfl hpl (fun hN _ => natData_of_check g.henv g.hwf (eqOK_of_B hQ) q.2.1 q.2.2.1 (declsIn_sub P _) hid hN) hcl hck

end KleeneReal
