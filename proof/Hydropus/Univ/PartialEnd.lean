import Hydropus.Univ.PartialValue
import Hydropus.Univ.PartialCertProg

/-!
# The theorem of the compiler for a program with derivations in the bound, with no assumption on sets

* `DerivedJ m k P s`: the environment and the main term of `s` have derivations with levels up to `m`, and so have all judgements of an erasure of
  the main term and of the kept constants, as the command emits them.
* `runs_finiteJ`: such a program of the class computes a number, from `m + 1` universes of sets.
* **`given_program`**: at `m = 7` there is no premise on sets or cardinals (`eightChain`).
* **`idApp_correct`: computed premises only**, for `fun x => x` applied to a numeral (`idAppB`).

Two conditions are part of `DerivedJ` and restrict the programs: of the operations on `Nat`, the erasure uses only `Nat.add`, `Nat.mul`, `Nat.sub`,
`Nat.beq` and `Nat.ble` (`S₁`), and then their recursion equations are in the bound (`OpJ`). `runs_finiteJ` has the premise `1 ≤ m`, since `Nat` is in the universe `1`.
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Lean Lean.Compiler.LCNF EraseProof Erasure Pipeline Pipeline.Spec
open EraseProof.Machine.NV Middle.FrontProg.Closed Middle.FrontProg.Inst AsmNat Middle.EtaOps Middle.ComposeK
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3.Anon NaturalModel.E4 NaturalModel.Struct3
open EraseProof.Test.NVL (mN nSig nBlock)
open SetUniverses (SetChain)
open Metalean (Sigs Env Head EnvWF ConstKind Subst Ctx)
open Pm.Metalean.StructSemantics (EnvP DG DefeqP Insts)
open Pm.Metalean.StructSemantics.Cert (EnvCert Adm insts)
open Pm.NaturalModel.E4.Gen (Judg ErJ SrcJ sysJ OpJ value_of_erJ dg_mN dg_lit)

namespace Hydropus.Univ

/-- **The premise on the levels**: there are instances `W` at which the environment and the main term have derivations with levels up to `m`. The
emitted program (`runM`) is, up to the decoding of the numerals, an erasure of the main term, and each kept constant at `W` has one of its value,
with all judgements in the bound (`ErJ`, `SrcJ`). The operations on `Nat` that these erasures use are `S₁`, each with its equations (`OpJ`). -/
def DerivedJ (m k : ℕ) (P : List ConstantInfo) (s : FrontSrc) : Prop :=
  ∃ g, buildEnvL k P.length P = .ok g ∧ ∃ p, natTermAt g k k s.e = some p ∧ ∃ W, EnvP (· ≤ m) g.E W ∧
    DG g.E (· ≤ m) W ν0 .nil p.1.2 p.1.2 (mN p.1.1) ∧
    ∃ (decls ds : List ConstantInfo) (LU L : GlobalDeclarations) (ub tb : LBTerm) (S₀ S₁ : List At) (EU : EnvUR (NatTest L) LU L) (N : Names g.ζ),
      runM s.view s.cfg s.e = some (decls, L, tb) ∧ UR (NatTest L) ub tb ∧ closedn 0 ub = true ∧ SubEnv ds P ∧ natCk ds LU = true ∧
      (∀ a ∈ S₁, a ∈ opsAt LU) ∧ (∀ a ∈ S₁, ∀ {kind : ConstKind} (θ : Head g.ζ (.const kind 0)),
        g.B a.1 = some (.const θ) → OpJ g.E (DG g.E (· ≤ m) W ν0) (mapLenvA LU) N p.1.1 θ a.1) ∧ NamesOfG P g.B N ∧
      ErJ g.E (sysJ EU g.E (DG g.E (· ≤ m) W ν0) g.B N (S₀ ++ S₁)) (DG g.E (· ≤ m) W ν0) Cx.nil p.1.2 (an ub) ∧
      SrcJ g.E W (DG g.E (· ≤ m) W ν0) (mapLenvA LU) (sysJ EU g.E (DG g.E (· ≤ m) W ν0) g.B N (S₀ ++ S₁)) (KeptBy g.B S₁)

/-- The names and the declaration of `Nat` in an accepted program. -/
theorem nat_decl {ζ : Sigs} {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) {decls : List ConstantInfo} (hsub : SubEnv decls P)
    {LU : GlobalDeclarations} (hnat : natCk decls LU = true) {N : Names ζ} (hN : NamesOfG P B N) :
    NatNames N ηN ∧ (∀ k, numG N ηN k = numP k) ∧ DeclaredBlock (mapLenvA LU) N ηN false ∧ DeclaredBlock (mapLenvA LU) N ηN true := by
  unfold natCk at hnat
  split at hnat <;> try cases hnat
  rename_i iv hiv
  simp only [Bool.and_eq_true] at hnat
  obtain ⟨⟨hid, hdf⟩, hdt⟩ := hnat
  have hivP := OracleWhnf.findConst_sub hsub hiv
  have W := wenv_main henv hE hQ hN hsub (lenv := LU) (S := (.nil : List At))
  obtain ⟨o0, ⟨-, -, -, -, -, -, -, h0⟩, hN0⟩ := lit_ctors W hNat hivP 0
  obtain ⟨o1, ⟨-, -, -, -, -, -, -, h1⟩, hN1⟩ := lit_ctors W hNat hivP 1
  obtain rfl : o0 = .nil := List.length_eq_zero_iff.1 (by rw [h0.length_eq]; rfl)
  obtain rfl : o1 = 0 :: .nil := List.perm_singleton.1 h1
  have key : ∀ {c : CtorName} {i : ℕ} {np : ℕ} {o : List ℕ}, c = ⟨WCtx.iid iv, i, np, o⟩ → LBTerm.construct c.ind c.tag .nil = .construct natIndP i .nil :=
    fun h => by rw [h, iidB_eq hid]
  refine ⟨⟨⟨congrArg CtorName.npars hN0, congrArg CtorName.order hN0⟩, ⟨congrArg CtorName.npars hN1, (congrArg CtorName.order hN1).trans rfl⟩⟩,
    fun k => ?_, declaredBlock_mapA (declB_snd W hivP hNat hdf), declaredBlock_mapA (declB_snd W hivP hNat hdt)⟩
  induction k with
  | zero => exact key hN0
  | succ k ih => exact congrArg₂ LBTerm.app (key hN1) ih

/-- The environment that the class builds is standard, for the head of `Nat` of the main term. -/
theorem std_of_inClass {k : ℕ} {ns : List Name} {v : EnvView} {s : FrontSrc} (h : inClass k ns v s = true) {g}
    (hg : buildEnvL k (classP v ns).length (classP v ns) = .ok g) {p} (_hp : natTermAt g k k s.e = some p) :
    StdEnv (classP v ns) g.E g.B p.1.1 := by
  unfold inClass acceptK acceptAllM at h
  simp only [hg] at h
  cases hq : pre? g.E with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    by_cases h1 : eqB g.E g.B = true
    · by_cases h4 : opsChk (opsKB k) g = true
      · exact ⟨g.henv, g.hwf, eqOK_of_B h1, NaturalModel.Tower.Cmp.axOK_classical.of_forall q.1 q.2, p.2.1, p.2.2.1,
          opsChk_snd (fun h => opsK_of_B g h) h4⟩
      · by_cases h2 : natCtorsB (classP v ns) = true <;> by_cases h3 : (g.B ``Nat.add).isSome = true <;> simp [h1, h2, h3, h4] at h
    · simp [h1] at h

/-- **`n` is the only number of `e` in the bound, in the environment that the class builds** (with the fuel `k`): each numeral that a derivation
with levels up to `m` gives to the main term, by conversion or by a proof of the equation, is `n`. -/
def NatAtB (m k : ℕ) (P : List ConstantInfo) (e : Lean.Expr) (n : ℕ) : Prop :=
  ∃ g, buildEnvL k P.length P = .ok g ∧ ∃ p, natTermAt g k k e = some p ∧ StdEnv P g.E g.B p.1.1 ∧ ∀ W, EnvP (· ≤ m) g.E W →
    (∀ j : ℕ, ClosedB m g.E W p.1.2 (natLitM p.1.1 j) (mN p.1.1) → j = n) ∧
    ∀ (j : ℕ) (ηQ : Head g.ζ (.inductive Metalean.Eq.sig)) (q : Metalean.Expr g.ζ 0 0), (g.E.get ηQ).block = Metalean.Eq.block →
      ClosedB m g.E W q q (Metalean.Quot.eqApp ηQ (.succ .zero) (mN p.1.1) p.1.2 (natLitM p.1.1 j)) → j = n

/-- The form without the fuel. -/
theorem NatAtB.kernel {m k : ℕ} {P : List ConstantInfo} {e : Lean.Expr} {n : ℕ} (h : NatAtB m k P e n) : KernelNatB m P e n := by
  obtain ⟨g, -, p, -, S, hn⟩ := h
  exact ⟨g.ζ, g.E, g.B, p.1.1, p.1.2, S, p.2.2.2.1, p.2.2.2.2, fun W hW =>
    ⟨fun hv j hj => conv_of_bounded g.hwf p.2.2.1 (hn W hW).1 hv j hj, (hn W hW).2⟩⟩

/-- **A program of the class with derivations in the bound computes a number**, from `m + 1` universes of sets. -/
theorem runs_finiteJ {m k : ℕ} (h1 : 1 ≤ m) (hU : ∃ V : ℕ → ZFSet.{u}, SetChain (m + 1) V) {ns : List Name} {v : EnvView} {s : FrontSrc}
    (hcl : inClass k ns v s = true) (hl : DerivedJ m k (classP v ns) s) :
    ∃ (lenv : GlobalDeclarations) (tb : LBTerm),
      (∃ decls inl, collectDepsMachine s.view s.cfg s.e = .ok decls ∧
        erasePureD s.view s.cfg decls s.e = .ok (.untyped lenv (some tb), inl)) ∧
      ∃ n : ℕ, EvM lenv tb (enc n) ∧ NatAtB m k (classP v ns) s.e n := by
  obtain ⟨g, hg, p, hp, W₀, h₀, ht, decls, ds, LU, L, ub, tb, S₀, S₁, EU, N, hr, hu, hc, hsub, hnat, hop, hadd, hN, her, hsrc⟩ := hl
  have S := std_of_inClass hcl hg hp
  obtain ⟨hNN, hnum, hcas, hct⟩ := nat_decl g.henv g.hwf S.eq p.2.1 hsub hnat hN
  obtain ⟨n, hev, hn⟩ := value_of_erJ EU g.hwf h1 hU h₀ p.2.2.1 hN hNN hnum hcas hct hop hadd hsrc hu hc ht her
  obtain ⟨h8, inl, h9⟩ := runM_ok hr
  exact ⟨L, tb, ⟨decls, inl, h8, h9⟩, n, hev, g, hg, p, hp, S, hn⟩

/-- **The module is correct for the number of the program**, from `m + 1` universes of sets. -/
theorem finite_chain {m k : ℕ} (h1 : 1 ≤ m) (hU : ∃ V : ℕ → ZFSet.{u}, SetChain (m + 1) V) {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} {ns : List Name} {v : EnvView} (hbox : boxB s = true) (hcl : inClass k ns v s = true)
    (hl : DerivedJ m k (classP v ns) s) (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : ℕ, o.Correct c n ∧ NatAtB m k (classP v ns) s.e n := by
  obtain ⟨lenv, tb, ⟨decls, inl, hcd, hep⟩, n, hev, hn⟩ := runs_finiteJ h1 hU hcl hl
  have hL : frontMDOf s.view s.cfg s.e = .ok (lenv, tb) := by simp only [frontMDOf, hcd, hep]
  simp only [boxB, hL, Bool.and_eq_true] at hbox
  let p : FrontProg := ⟨s.P, .nil, .nil, fun _ => none, s.view, s.cfg, List.nil, s.e, .sort .zero⟩
  have hc := Middle.Word.compileKS_of_run (p := p) (s := s) rfl rfl rfl (kernelPure_ok hp)
  obtain ⟨hpure, hw⟩ := pure_of_front_value (n := n) (fun L hL' => by
    rw [frontM_eq] at hL'
    cases hL.symm.trans hL'
    exact ⟨wfLBN_of_B hbox.1, opsDeclP_of_B hbox.2, hev⟩) hc
  exact ⟨n, emit_correct hpure hw.wcheck ho, hn⟩

/-- **The theorem for a given program, with no assumption on sets or cardinals.** The class and the test `boxB` accept the program, it has
derivations with levels up to `7` (`DerivedJ`), and the compiler gives the module `o`. Then `o` is correct for a number `n`, and no derivation with
levels up to `7` gives the program another number (`KernelNatB`). -/
theorem given_program {k : ℕ} {c : Config} {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} {ns : List Name} {v : EnvView}
    (hbox : boxB s = true) (hcl : inClass k ns v s = true) (hl : DerivedJ 7 k (classP v ns) s) (hp : kernelPure c.route.box s = .ok ds)
    (ho : emit c ds = .ok o) : ∃ n : ℕ, o.Correct c n ∧ KernelNatB 7 (classP v ns) s.e n :=
  have ⟨n, h, hn⟩ := finite_chain (by decide) SetUniverses.eightChain hbox hcl hl hp ho
  ⟨n, h, hn.kernel⟩

/-- `fun x => x` applied to the numeral `n`. -/
abbrev idApp {ζ : Sigs} (η : Head ζ (.inductive nSig)) (n : ℕ) : Metalean.Expr ζ 0 0 := .app (.lam (mN η) (.var 0)) (natLitM η n)

section
variable {ζ : Sigs} {E : Env ζ} {m : ℕ} (h1 : 1 ≤ m) {W : Insts ζ} {η : Head ζ (.inductive nSig)} (hn : (E.get η).block = nBlock)
  (hW : ∀ us, W.ind η us)
include h1 hn hW

/-- The judgements of `idApp`, in the bound: the function, its body, and the term. -/
theorem dg_idApp (n : ℕ) : DG E (· ≤ m) W ν0 .nil (.lam (mN η) (.var 0)) (.lam (mN η) (.var 0)) (.forallE (mN η) (mN η)) ∧
    DG E (· ≤ m) W ν0 (cN η) (.var 0) (.var 0) (mN η) ∧ DG E (· ≤ m) W ν0 .nil (idApp η n) (idApp η n) (mN η) := by
  have hN : ∀ {k : ℕ} {Γ : Ctx ζ 0 0 k}, DG E (· ≤ m) W ν0 Γ (mN η) (mN η) (.sort (.succ .zero)) := dg_mN hn h1 hW
  have e := cN_get (ηN := η) 0
  have hv : DG E (· ≤ m) W ν0 (cN η) (.var 0) (.var 0) (mN η) :=
    e ▸ DefeqP.var (v := 0) (e.symm ▸ hN) ⟨trivial, trivial, e.symm ▸ (hN (Γ := cN η)).jp.1⟩
  have hf := DefeqP.lamDF hN hN hN hv hv ⟨trivial, trivial, trivial⟩
  have e : (mN η : Metalean.Expr ζ 0 1).inst (natLitM η n) = mN η := by
    simp only [mN, Metalean.Expr.inst, Metalean.Expr.subst]
    congr 1 <;> (funext i; exact i.elim0)
  exact ⟨hf, hv, e ▸ DefeqP.appDF hN hN hf (dg_lit hn h1 hW n) (e.symm ▸ hN) ⟨trivial, trivial, e.symm ▸ (hN (Γ := .nil)).jp.1⟩⟩

/-- **The erasure of `idApp` with its judgements.** -/
theorem erJ_idApp {L : Type} {X : Sys ζ L} (hpf : OracleOK E X.pf) (hA : ∀ z, X.A.ctor η z) (hN : NatNames X.N η) (n : ℕ) :
    ErJ E X (DG E (· ≤ m) W ν0) Cx.nil (idApp η n) (.app (.lambda .anon (.bvar 0)) (numG X.N η n)) := by
  have hl := fun k => dg_lit (E := E) (G := (· ≤ m)) (W := W) (Γ := .nil) hn h1 hW k
  have hT : ∀ {k : ℕ} {Γ : Ctx ζ 0 0 k}, DG E (· ≤ m) W ν0 Γ (mN η) (mN η) (.sort (.succ .zero)) := dg_mN hn h1 hW
  obtain ⟨hf, hv, ha⟩ := dg_idApp h1 hn hW n
  have e : ∀ t : Metalean.Expr ζ 0 0, t.subst Subst.id = t := fun t => Metalean.Expr.subst_id t
  have num : ∀ k, ErJ E X (DG E (· ≤ m) W ν0) Cx.nil (natLitM η k) (numG X.N η k) := by
    intro k
    induction k with
    | zero =>
      have h := ErJ.ctor (E := E) (X := X) (J := DG E (· ≤ m) W ν0) (C := Cx.nil) η 0 0 ![] ![] ![] ![] Fin.elim0 Fin.elim0
        (fun p => (Fin.cast hN.z.1 p).elim0) (fun p => (Fin.cast hN.z.1 p).elim0) (fun p => (Fin.cast hN.z.1 p).elim0) Fin.elim0 Fin.elim0
        (hA _) (fun p => (Fin.cast hN.z.1 p).elim0) (·.elim0) (·.elim0) (fun p => (Fin.cast hN.z.1 p).elim0) (·.elim0) (·.elim0)
      unfold ctorTerm at h
      erw [List.eq_nil_of_length_eq_zero ((List.length_ofFn (f := _)).trans hN.z.1), hN.z.2] at h
      exact h
    | succ k ih =>
      have h := ErJ.ctor (E := E) (X := X) (J := DG E (· ≤ m) W ν0) (C := Cx.nil) η 0 1 ![] ![] ![] ![natLitM η k] Fin.elim0 (fun _ => numG X.N η k)
        (fun p => (Fin.cast hN.s.1 p).elim0) (fun p => (Fin.cast hN.s.1 p).elim0) (fun p => (Fin.cast hN.s.1 p).elim0) Fin.elim0 (fun _ => mN η)
        (hA _) (fun p => (Fin.cast hN.s.1 p).elim0) (·.elim0)
        (fun f => by obtain rfl : f = 0 := Subsingleton.elim (α := Fin 1) _ _; exact (e _).symm ▸ hl k)
        (fun p => (Fin.cast hN.s.1 p).elim0) (·.elim0) (fun f => by obtain rfl : f = 0 := Subsingleton.elim (α := Fin 1) _ _; exact ih)
      unfold ctorTerm at h
      erw [List.eq_nil_of_length_eq_zero ((List.length_ofFn (f := _)).trans hN.s.1), hN.s.2] at h
      exact h
  refine .app (t := mN η) (t' := mN η) ?_ ((e _).symm ▸ hf) ((e _).symm ▸ hl n) (.lam (t' := mN η) (l := .succ .zero) ?_ ?_ ?_ (.var 0 rfl)) (num n)
  · rw [Bool.eq_false_iff]
    show ¬ X.pf .nil (Metalean.Expr.subst Subst.id _) = true
    rw [e, hpf _ _ _ _ .nil ha.defeq hT.defeq]
    exact Nat.succ_ne_zero _
  · rw [Bool.eq_false_iff]
    show ¬ X.pf .nil (Metalean.Expr.subst Subst.id _) = true
    rw [e, hpf _ _ _ _ .nil hf.defeq (.forallEDF hT.defeq hT.defeq hT.defeq)]
    simp [Metalean.Level.eval_imax, Nat.imax]
  · show DG E (· ≤ m) W ν0 (Ctx.nil.snoc (Metalean.Expr.subst Subst.id _)) _ _ _
    rw [e]; exact hT
  · show DG E (· ≤ m) W ν0 (Ctx.nil.snoc (Metalean.Expr.subst Subst.id _)) _ _ _
    rw [e]; exact hv

end

/-- A certificate without steps. It is accepted if the only instances are those of `Nat`. -/
def noSteps : {ζ : Sigs} → (E : Env ζ) → EnvCert E
  | _, .nil => .nil
  | _, .snoc E (.def _ _) => .defn (noSteps E) .nil
  | _, .snoc E (.opaque t) => .opaq (noSteps E) t .nil
  | _, .snoc E (.axiom _) => .ax (noSteps E)
  | _, .snoc E (.quot _) => .quot (noSteps E)
  | _, .snoc E (.inductive _) => .ind (noSteps E) .nil

/-- The instances: `Nat` only. -/
def natAt {ζ : Sigs} (η : Head ζ (.inductive nSig)) : Adm := .cons (η.position, .nil) .nil

/-- **The test**: the main term is `fun x => x` applied to the numeral `n`, and is emitted as such. -/
def idAppB (m k n : ℕ) (P : List ConstantInfo) (s : FrontSrc) : Bool :=
  match buildEnvL k P.length P with
  | .error _ => false
  | .ok g => match natTermAt g k k s.e, runM s.view s.cfg s.e with
    | some p, some (decls, lenv, tb) => match decEnv (natTest? lenv) lenv, decC (natTest? lenv) tb with
      | some lu, some ub => eqB g.E g.B && (noSteps g.E).ok m (natAt p.1.1) && LcnfProof.PassB.N.axResOKB lenv &&
          LcnfProof.PassB.N.axResOKB lu && natCk (declsIn P decls) lu && decide (p.1.2 = idApp p.1.1 n) &&
          EmitTLP.lbEqB (an (xp ub.1)) (.app (.lambda .anon (.bvar 0)) (numP n))
      | _, _ => false
    | _, _ => false

/-- **The test implies the premise on the levels.** -/
theorem derivedJ_of_idAppB {m k n : ℕ} (h1 : 1 ≤ m) {P : List ConstantInfo} {s : FrontSrc} (h : idAppB m k n P s = true) : DerivedJ m k P s := by
  unfold idAppB at h
  split at h <;> try cases h
  rename_i g hg
  split at h <;> try cases h
  rename_i p decls lenv tb hp hr
  split at h <;> try cases h
  rename_i lu ub hlu _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hQ, hc⟩, h2⟩, h3⟩, h4⟩, ht⟩, hu⟩ := h
  obtain ⟨N, hN⟩ := exists_names g.henv
  obtain ⟨hNN, hnum, -, hdecl⟩ := nat_decl g.henv g.hwf (eqOK_of_B hQ) p.2.1 (declsIn_sub P _) (natCk_xp h4) hN
  have hW : ∀ us, (insts (natAt p.1.1) g.ζ).ind p.1.1 us := fun us => by
    show (p.1.1.position, List.ofFn (n := 0) us) ∈ natAt p.1.1
    rw [List.ofFn_zero]; exact List.mem_singleton_self _
  have her := erJ_idApp h1 p.2.2.1 hW (X := sysJ (envUR_of_dec id hlu h2 h3) g.E (DG g.E (· ≤ m) (insts (natAt p.1.1) g.ζ) ν0) g.B N
    (.nil ++ .nil)) (pfL2_ok g.hwf) (fun _ => hdecl) hNN n
  refine ⟨g, hg, p, hp, _, (noSteps g.E).sound hc, ht ▸ (dg_idApp h1 p.2.2.1 hW n).2.2, decls, declsIn P decls, xpEnv lu, lenv, xp ub.1, tb, .nil, .nil,
    envUR_of_dec id hlu h2 h3, N, hr, ub.2.1, (closedn_xp _ _).trans ub.2.2, declsIn_sub P _, natCk_xp h4, nofun, nofun, hN, ?_,
    ⟨fun _ _ h => .inr h, fun _ _ h hG => (hG h).elim⟩⟩
  rw [EmitTLP.lbEqB_sound hu, ← hnum, ht]; exact her

/-- **The theorem of the compiler for the programs of the test, with computed premises only**, and no assumption on sets or cardinals. -/
theorem idApp_correct {k i : ℕ} {c : Config} {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} {ns : List Name} {v : EnvView}
    (hbox : boxB s = true) (hcl : inClass k ns v s = true) (hi : idAppB 7 k i (classP v ns) s = true) (hp : kernelPure c.route.box s = .ok ds)
    (ho : emit c ds = .ok o) : ∃ n : ℕ, o.Correct c n ∧ KernelNatB 7 (classP v ns) s.e n :=
  given_program hbox hcl (derivedJ_of_idAppB (by decide) hi) hp ho

end Hydropus.Univ

/-- info: 'Hydropus.Univ.idApp_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.idApp_correct
