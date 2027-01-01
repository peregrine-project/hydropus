import NaturalModel.Er.Gen.MachAll

/-!
# The numbers of all observations of a main term, from one check

`program_value_model` (`MachProg.lean`) speaks of a main term of type `Nat`. The check `checkProgM` does not use this type: it relates the main term `f` of
any type to its erasure (`mainM_of_check`), and the relation is closed under application. So one check of `f` is enough for all closed terms that are made of
`f` and numerals by application (`ObsT`).

**`obs_value_model`**: each such term of type `Nat` runs to a number, and this is the only numeral that the environment makes equal to it (`CvG`: by computation,
by proofs of equations, and by replacement of equal terms); and in a set model of the environment the term has this value.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof AsmNat
open Metalean (EnvWF Defeq Env Sigs Ctx Head ConstKind)
open EraseProof.ProgModel.Gen
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.SetModel.Real (Ev)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon (an mapLenvA)

universe u

variable {ζ : Sigs}

/-- **The closed terms made of the main term and numerals by application**: the kernel term, the decoded term and the emitted term. The main term is `f`, with
the decoding `u` of the emitted term `q`. No argument is a proof: the erasure of a proof is a box. -/
inductive ObsT (E : Env ζ) (ηN : Head ζ (.inductive nSig)) (f : Metalean.Expr ζ 0 0) (u q : LBTerm) :
    Metalean.Expr ζ 0 0 → LBTerm → LBTerm → Prop
  | main : ObsT E ηN f u q f u q
  | num (n : ℕ) : ObsT E ηN f u q (natLitM ηN n) (numP n) (enc n)
  | app {s t : Metalean.Expr ζ 0 0} {a a' b b' : LBTerm} : ObsT E ηN f u q s a b → ObsT E ηN f u q t a' b' → pfL2 E .nil t = false →
      ObsT E ηN f u q (.app s t) (.app a a') (.app b b')

namespace ObsT

variable {E : Env ζ} {ηN : Head ζ (.inductive nSig)} {f s : Metalean.Expr ζ 0 0} {u q a b : LBTerm}

/-- The decoding of an observation. -/
theorem ur {T : Prop} (hu : UR T u q) (h : ObsT E ηN f u q s a b) : UR T a b := by
  induction h with
  | main => exact hu
  | num n => exact .num n
  | app _ _ _ ih ih' => exact .app ih ih'

theorem closed (hu : closedn 0 u = true) (h : ObsT E ηN f u q s a b) : closedn 0 a = true := by
  induction h with
  | main => exact hu
  | num n => exact numP_closed n
  | app _ _ _ ih ih' => simp [closedn, ih, ih']

/-- **The relation at the main term and at the numerals gives it at every observation.** -/
theorem erG {L : Type} {X : Sys ζ L} (hE : EnvWF E) (hX : ∀ e : Metalean.Expr ζ 0 0, X.pf .nil e = pfL2 E .nil e) (hf : ErG E X Cx.nil f (an u))
    (hN : ∀ n, ErG E X Cx.nil (natLitM ηN n) (numP n)) (h : ObsT E ηN f u q s a b) :
    ∀ {T : Metalean.Expr ζ 0 0}, E[.nil] ⊢ s : T → pfL2 E .nil s = false → ErG E X Cx.nil s (an a) := by
  induction h with
  | main => intro _ _ _; exact hf
  | num n => intro _ _ _; rw [an_numP]; exact hN n
  | app _ _ hp ih ih' =>
    intro T hT hs
    obtain ⟨_, _, h1, h2, -⟩ := hT.app_inv
    refine ErG.app ?_ (ih h1 (pf_fun hE .nil hT hs)) (ih' h2 hp)
    exact (hX _).trans ((congrArg (pfL2 E .nil) (Metalean.Expr.subst_id _)).trans hs)

end ObsT

/-- **A proof of the equation gives the conversion** `CvG` without guards: definitional equality, the equations with a proof, and replacement in terms. -/
theorem ProvEq.cvG {E : Env ζ} {ηN : Head ζ (.inductive nSig)} (hn : (E.get ηN).block = nBlock) {s : Metalean.Expr ζ 0 0} (hs : E[.nil] ⊢ s : mN ηN)
    {j : ℕ} (h : ProvEq E ηN s j) : CvG E .nil List.nil s (natLitM ηN j) := by
  obtain ⟨ηQ, p, hQb, hp⟩ := h
  obtain ⟨_, hT⟩ := hp.regular
  exact .eqn ηQ hQb hp (.defeq hT) (EraseProof.Test.NVL.mN_typed hn) hs (NaturalModel.Struct3.SK.NT.natLit_typed hn j)

section value

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- **The numbers of all observations of a main term that the check accepts, with one set model for all of them.** `program_value_model` is the case of the main term
itself. The premises on the environment and on the check are the same, but the main term has any type. -/
theorem obs_values_model {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations}
    (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (hTM : NaturalModel.Tower.Cmp.TowerModels hm hi E)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    (hctors : natCtorsB P = true) (hops : OpsSound E B) (hadd : (B ``Nat.add).isSome = true)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) (hnat : natCk decls LU = true) (hck : opsCk decls LU = true)
    {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t) (ht : ∃ T, E[.nil] ⊢ t : T)
    {S₀ : List At} {sws : List SelfW} {u q : LBTerm} (hu : UR T u q) (hcl : closedn 0 u = true)
    (h : checkProgM walkY (youngB B) decls LU S₀ sws e u = .ok ()) :
    ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, ∀ {s : Metalean.Expr ζ 0 0} {a b : LBTerm}, ObsT E ηN t u q s a b → E[.nil] ⊢ s : mN ηN →
      ∃ k : ℕ, EvM L b (enc k) ∧ (∀ j : ℕ, CvG E .nil List.nil s (natLitM ηN j) → j = k) ∧ N.val s = N.val (natLitM ηN k) := by
  obtain ⟨hS, hmain⟩ := checkProgM_ok h
  obtain ⟨N, hN⟩ := exists_names henv
  have hnat' := hnat
  unfold natCk at hnat'
  split at hnat'
  case h_2 => cases hnat'
  rename_i iv hiv
  simp only [Bool.and_eq_true] at hnat'
  obtain ⟨⟨hid, hdf⟩, hdt⟩ := hnat'
  have hid := iidB_eq hid
  have hivP := OracleWhnf.findConst_sub hsub hiv
  have W := wenv_main henv hE hQ hN hsub (lenv := LU) (S := (.nil : List At))
  have hdecl := declaredBlock_mapA (declB_snd W hivP hNat hdf)
  -- the names of `Nat`
  obtain ⟨o0, ho0, hN0⟩ := lit_ctors W hNat hivP 0
  obtain ⟨o1, ho1, hN1⟩ := lit_ctors W hNat hivP 1
  have hl0 : o0 = .nil := by
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := ho0
    exact List.length_eq_zero_iff.1 (by rw [hp.length_eq]; rfl)
  have hl1 : o1 = 0 :: .nil := by
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := ho1
    exact List.perm_singleton.1 hp
  subst hl0 hl1
  have hNN : NatNames N ηN :=
    ⟨⟨congrArg CtorName.npars hN0, congrArg CtorName.order hN0⟩,
      ⟨congrArg CtorName.npars hN1, (congrArg CtorName.order hN1).trans rfl⟩⟩
  have hnum : ∀ k, numG N ηN k = numP k := by
    intro k
    induction k with
    | zero =>
      show LBTerm.construct (N.ctor ηN 0 0).ind (N.ctor ηN 0 0).tag List.nil = _
      rw [show N.ctor ηN 0 0 = _ from hN0]
      show LBTerm.construct (WCtx.iid iv) 0 List.nil = _
      rw [hid]; rfl
    | succ k ih =>
      show LBTerm.app (.construct (N.ctor ηN 0 1).ind (N.ctor ηN 0 1).tag List.nil) (numG N ηN k) = _
      rw [show N.ctor ηN 0 1 = _ from hN1, ih]
      show LBTerm.app (.construct (WCtx.iid iv) 1 List.nil) _ = _
      rw [hid]; rfl
  obtain ⟨⟨z₀, h0⟩, z₁, h1⟩ := natCtorsB_snd henv hNat hctors
  -- the arm for the successor
  have hSu : SuccP E P B decls LU (S₀ ++ opsAt LU) :=
    ⟨ηN, z₀, z₁, iv, hNat, hn, h0, h1, hivP, hid, hdt, fun _ => hops.add ηN hNat fun h => by rw [h] at hadd; cases hadd⟩
  -- the model
  obtain ⟨nf, hnf⟩ := exists_nameFam E N.ctor
  obtain ⟨H, hM⟩ := hTM (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} (ρU (mapLenvA LU) (strictGood_RU EU.mapA))) (WG hm hi nf)
  have hs₀ : SrcTiedG E (mapLenvA LU) (sysU EU E B N .nil) (fun _ _ => False) :=
    { kinds := fun _ _ h => by obtain ⟨_, _, h⟩ := h; cases h
      bodies := fun _ _ h => by obtain ⟨_, _, h⟩ := h; cases h }
  have C₀ := certG_of_models hm hi hE hM (declOK_declAllow (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA)) rfl N
    (KeptBy B .nil)) (fun η _ _ => hnf η) (fun _ _ h => h.elim) hs₀
  have hG : GivenRealG E H (BlockKB.SR hm hi (ρU (mapLenvA LU) (strictGood_RU EU.mapA))) N (KeptBy B (opsAt LU)) :=
    given_ops EU C₀ henv hE hQ hN hsub hNat hn hNN hnum hdecl hnat hck fun a _ op hop => hops.ops a.1 op hop
  have C := certG_of_models hm hi hE hM (declOK_declAllow (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA)) rfl N
    (KeptBy B (S₀ ++ opsAt LU))) (fun η _ _ => hnf η) hG
    (srcTiedU_of_tied EU hN fun a ha => tiedM_of_check EU henv hE hQ hN hsub hSu (fun hy _ η hB => youngB_snd hy η hB) (hS a ha))
  -- the numerals, and the observation
  have hlit : ∀ n, ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil (natLitM ηN n) (numP n) := fun n => by
    have W' := wenv_main henv hE hQ hN hsub (lenv := LU) (S := S₀ ++ opsAt LU)
    have := lit_snd (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA)) W' (node_nil (lps := .nil) Fin.elim0) (TrM.lit (k := n) hNat h0 h1) hivP hdt
      (tb := numP n) (by rw [show WCtx.iid iv = natIndP from hid]; exact isNum_numP n)
    rw [an_numP] at this
    exact erG_close ⟨_, NaturalModel.Struct3.SK.NT.natLit_typed hn n⟩ this
  refine ⟨⟨_, _, _, H, hM⟩, fun {s a b} ho hs => ?_⟩
  have hpf : pfL2 E .nil s = false := Bool.eq_false_iff.2 fun hp =>
    absurd ((pfL2_ok hE _ _ _ _ .nil hs (EraseProof.Test.NVL.mN_typed hn)).1 hp) (Nat.succ_ne_zero 0)
  have hrel := ho.erG hE (fun _ => rfl) (mainM_of_check EU henv hE hQ hN hsub hSu hmain he ht) hlit hs hpf
  obtain ⟨k, h1, h2⟩ := value_nat C hM hn hdecl hNN hs hrel
  have h1' : EvU (mapLenvA LU) (an a) (numP k) := (h1 _).2 (hnum k).symm
  exact ⟨k, sim_nat EU.mapA (ho.ur hu).an (by rw [closedn_an]; exact ho.closed hcl) h1', fun j hj =>
    (h2 j).1 ((C.sys.cv (G := List.nil) .nil hj hs).2 Fin.elim0 trivial nofun), (h2 k).2 rfl⟩

/-- `obs_values_model` for one observation. -/
theorem obs_value_model {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations}
    (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (hTM : NaturalModel.Tower.Cmp.TowerModels hm hi E)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    (hctors : natCtorsB P = true) (hops : OpsSound E B) (hadd : (B ``Nat.add).isSome = true)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) (hnat : natCk decls LU = true) (hck : opsCk decls LU = true)
    {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t) (ht : ∃ T, E[.nil] ⊢ t : T)
    {S₀ : List At} {sws : List SelfW} {u q : LBTerm} (hu : UR T u q) (hcl : closedn 0 u = true)
    (h : checkProgM walkY (youngB B) decls LU S₀ sws e u = .ok ())
    {s : Metalean.Expr ζ 0 0} {a b : LBTerm} (ho : ObsT E ηN t u q s a b) (hs : E[.nil] ⊢ s : mN ηN) :
    ∃ k : ℕ, EvM L b (enc k) ∧
      (∀ j : ℕ, CvG E .nil List.nil s (natLitM ηN j) → j = k) ∧
        ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, N.val s = N.val (natLitM ηN k) := by
  obtain ⟨N, hN⟩ := obs_values_model hm hi EU henv hE hQ hTM hNat hn hctors hops hadd hsub hnat hck he ht hu hcl h
  obtain ⟨k, h1, h2, h3⟩ := hN ho hs
  exact ⟨k, h1, h2, N, h3⟩

end value

end NaturalModel.E4.Gen.Mach
