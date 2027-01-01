import Hydropus.Univ.PartialTreeCert

/-!
# The theorem of the compiler for programs with a certificate

* `rdOK`: what `ck` reads of a program fits the system of the command.
* `JCert.sound`: the parts of an accepted certificate.
* **`derivedJ_of_B`: the test `derivedJB` implies `DerivedJ`, for each program `find` that writes certificates.**
* **`cert_correct`: the theorem of the compiler with this test**, with computed premises only.
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Lean Lean.Compiler.LCNF EraseProof Erasure Pipeline Pipeline.Spec
open EraseProof.Machine.NV Middle.FrontProg.Closed Middle.FrontProg.Inst AsmNat Middle.EtaOps Middle.ComposeK
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3.Anon NaturalModel.E4 NaturalModel.Struct3
open EraseProof.Test.NVL (mN nSig nBlock)
open Metalean (Sigs Env Head EnvWF ConstKind Subst Ctx)
open Pm.Metalean.StructSemantics (EnvP DG DefeqP Insts TopOK)
open Pm.Metalean.StructSemantics.Cert (EnvCert Adm insts Jd okAt okAt_sound hasTy hasTy_ok Holds)
open Pm.NaturalModel.E4.Gen (Judg ErJ SrcJ sysJ CvJ Rd RdOK Tr ck ctorAt? JCert TreeC keptB lvl)
open LcnfProof.PassB.N (LBEvalS evalS evalS_sound natOpOf)

namespace Hydropus.Univ

/-! ## The values without the operations -/

local notation "R0" => Pm.NaturalModel.E4.Gen.R0

theorem isRAxApp_R0 {L : GlobalDeclarations} {t : LBTerm} : isRAxApp R0 L t = isRAxApp RU L t := by
  have h : ∀ c, (R0 c).isSome = (RU c).isSome := fun c => by simp [Pm.NaturalModel.E4.Gen.R0, RU]
  unfold isRAxApp
  split <;> simp [h]

/-- **A value found without the operations of `Nat` is the value.** -/
theorem evalU_of_R0 {fl : WcbvFlags} {L : GlobalDeclarations} {t v : LBTerm} (h : LBEvalS R0 fl L t v) : LBEvalS RU fl L t v := by
  have inv : ∀ {c ar g}, R0 c = some (ar, g) → ∃ op, RU c = some (ar, gU op) ∧ ∀ vs, g vs = none := fun h => by
    obtain ⟨op, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    exact ⟨op, by simp [RU, h1], fun _ => rfl⟩
  induction h with
  | box _ _ i1 i2 => exact .box i1 i2
  | beta _ h _ _ i1 i2 i3 => exact .beta i1 h i2 i3
  | zeta _ _ i1 i2 => exact .zeta i1 i2
  | iota a _ c d e f _ i1 i2 => exact .iota a i1 c d e f i2
  | iotaSing a _ c d _ i1 i2 => exact .iotaSing a i1 c d i2
  | fix a _ _ d _ i1 i2 i3 => exact .fix a i1 i2 d i3
  | fixValue a _ _ d e i1 i2 => exact .fixValue a i1 i2 d e
  | fix' a _ c _ _ i1 i2 i3 => exact .fix' a i1 c i2 i3
  | delta a b _ i => exact .delta a b i
  | proj a _ c d e _ i1 i2 => exact .proj a i1 c d e i2
  | projProp a _ c i => exact .projProp a i c
  | construct a b _ d _ i1 i2 => exact .construct a b i1 d i2
  | appCong _ h _ i1 i2 => exact .appCong i1 (isRAxApp_R0 ▸ h) i2
  | prim => exact .prim
  | atom h => exact .atom h
  | axConst a h c => obtain ⟨op, h, -⟩ := inv h; exact .axConst a h c
  | axPartial _ a h c _ i1 i2 => obtain ⟨op, h, -⟩ := inv h; exact .axPartial i1 a h c i2
  | axFull _ _ h _ _ e => obtain ⟨op, -, h⟩ := inv h; rw [h] at e; cases e

/-! ## The system of the command -/

section
variable {ζ : Sigs} {E : Env ζ} {P ds : List ConstantInfo} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations} (EU : EnvUR T LU L)
  {N : Names ζ} {G : ℕ → Prop} {W : Insts ζ} {S : List At}

/-- **What `ck` reads of a program fits the system of the command.** -/
theorem rdOK (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) (hN : NamesOfG P B N) (hsub : SubEnv ds P) {js : Array (Jd ζ 0)}
    (hj : ∀ j ∈ js, DG E G W ν0 j.Γ j.a j.b j.t) :
    RdOK E (sysJ EU E (DG E G W ν0) B N S) (DG E G W ν0) ⟨P, B, ds, LU, S, js, 0⟩ where
  wf := hE
  js := hj
  defeq h := h.defeq
  right h := (DefeqP.symm h ⟨h.jp.2.1, h.jp.1, h.jp.2.2⟩).left
  pf := pfL2_ok hE
  ty := rfl
  cv h := h
  sim {fuel m t v} hc h := fun w _ v' hv => by
    have h1 : EvU (mapLenvA LU) t v := evalU_of_R0 (evalS_sound h)
    have hcv := evU_closed EU.mapA.closed h1 hc
    rw [NaturalModel.SetModel.Real.substl_closed _ _ hcv] at hv
    rw [NaturalModel.SetModel.Real.substl_closed _ _ hc]
    cases NaturalModel.SetModel.Real.Ev.det hv (NaturalModel.SetModel.Real.Ev.idem (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA)) h1)
    exact h1
  hd ks fuel m t := Pm.NaturalModel.E4.Gen.hn_ok (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA)) rfl ks fuel t
  dc h := h
  cst hB hS _ := ⟨⟨_, hB, hS⟩, hN.cst hB _⟩
  ctor {c ι η s k nm} z prop h := by
    unfold ctorAt? at h
    split at h <;> try cases h
    rename_i ι₁ η₁ s₁ k₁ o cv hB hcv
    split at h <;> try cases h
    rename_i ι₂ η₂ s₂ iv hBi hiv
    split at h <;> try cases h
    rename_i hc
    obtain ⟨h1, h2, rfl, rfl, h5⟩ := hc
    cases headPos_inj η₁ η h1
    cases headPos_inj η₂ _ h2
    have hd := declaredBlock_mapA (declB_snd (wenv_main henv hE hQ hN hsub (lenv := LU) (S := (.nil : List At))) hiv hBi h5)
    exact ⟨by cases prop <;> exact hd, hN.ctor hB hcv hiv⟩

/-- The same for the body of a constant: only older constants may be kept. -/
theorem rdOK_below {X : Sys ζ (Lab ζ)} {J : Judg ζ} {r : Rd ζ} (H : RdOK E X J r) (h0 : r.lo = 0) {kind : ConstKind} {nl : ℕ}
    (η : Head ζ (.const kind nl)) : RdOK E (X.below η) J { r with lo := headPos η + 1 } where
  wf := H.wf
  js := H.js
  defeq := H.defeq
  right := H.right
  pf := H.pf
  ty := H.ty
  cv := H.cv
  sim := H.sim
  hd := H.hd
  dc := H.dc
  cst hB hS hlo := have h := H.cst hB hS (h0 ▸ Nat.zero_le _); ⟨⟨h.1, hlo⟩, h.2⟩
  ctor z prop h := by cases prop <;> exact H.ctor z _ h

open Pm.NaturalModel.E4.Gen (OpJ BoolOK MulJ MinusJ CmpJ cst0 opE addE mulE subE cmpE boolB) in
/-- The judgements for a kept operation are those of `OpJ`. -/
theorem opE_ok {r : Rd ζ} (H : RdOK E (sysJ EU E (DG E G W ν0) B N S) (DG E G W ν0) r) {η : Head ζ (.inductive nSig)}
    {kind : ConstKind} {θ : Head ζ (.const kind 0)} {c : Name} {es : List (Jd ζ 0)} (h : opE E r η θ c = some es)
    (hj : ∀ i ∈ es, DG E G W ν0 i.Γ i.a i.b i.t) : OpJ E (DG E G W ν0) (mapLenvA LU) N η θ c := by
  have hB : ∀ {β : Head ζ (.inductive Metalean.Bool.sig)}, boolB E r β = true → BoolOK E (mapLenvA LU) N β := fun {β} h => by
    simp only [boolB, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at h
    obtain ⟨hl, h0, h1⟩ := h
    split at h0 <;> try cases h0
    rename_i n0 e0
    split at h1 <;> try cases h1
    rename_i n1 e1
    have a0 := H.ctor (zpat Fin.elim0) true e0
    have a1 := H.ctor (zpat Fin.elim0) true e1
    simp only [decide_eq_true_eq] at h0 h1
    refine ⟨fun b => ?_, a0.1, hl⟩
    cases b
    · obtain ⟨_, _, _, _⟩ := n0; obtain ⟨rfl, rfl, rfl, rfl⟩ := h0; exact a0.2
    · obtain ⟨_, _, _, _⟩ := n1; obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; exact a1.2
  unfold opE at h
  split at h
  · rename_i hc; subst hc
    cases h
    simp only [addE, List.forall_mem_cons] at hj
    exact .add ⟨hj.1, hj.2.1, hj.2.2.1⟩
  split at h
  · rename_i hc; subst hc
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [addE, mulE, List.cons_append, List.nil_append, List.forall_mem_cons] at hj
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hj
    exact .mul a.2 ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
  split at h
  · rename_i hc; subst hc
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [subE, List.forall_mem_cons] at hj
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hj
    exact .sub a.2 ⟨h1, h2, h3, h4, h5⟩
  split at h
  · rename_i hc; subst hc
    obtain ⟨β, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> cases h
    rename_i hβ
    simp only [cmpE, List.forall_mem_cons] at hj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hj
    exact .beq β (hB hβ) ⟨h1, fun a => by cases a <;> assumption, h4, h5, h6, h7⟩
  split at h
  · rename_i hc; subst hc
    obtain ⟨β, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> cases h
    rename_i hβ
    simp only [cmpE, List.forall_mem_cons] at hj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hj
    exact .ble β (hB hβ) ⟨h1, fun a => by cases a <;> assumption, h4, h5, h6, h7⟩
  · cases h

end

/-! ## An accepted certificate -/

theorem lvl_eval (ν : Metalean.Param 0 → ℕ) : ∀ n, (lvl n).eval ν = n
  | 0 => rfl
  | n + 1 => by rw [lvl, Metalean.Level.eval_succ, lvl_eval ν n]

/-- A closed level is the one with its value. -/
theorem lvl_of_eval (l : Metalean.Level 0) : lvl (l.eval ν0) = l :=
  Metalean.Level.ext fun ν => by rw [lvl_eval, Subsingleton.elim ν ν0]

section
variable {ζ : Sigs} {E : Env ζ} {P ds : List ConstantInfo} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations} (EU : EnvUR T LU L)
  {N : Names ζ} {m : ℕ} {S : List At}

/-- `H` tests judgements that have derivations with levels up to `m` at the instances `L`. -/
def TestOK (E : Env ζ) (m : ℕ) (L : Adm) {γ : Type} (H : γ → (Array (Jd ζ 0) → Bool) → Bool) : Prop :=
  ∀ q f, H q f = true → ∃ js, f js = true ∧ ∀ j ∈ js, Holds E (TopOK (· ≤ m) (insts L ζ) ν0) j

/-- **The premise on the declarations**, from the certificates of the kept constants. -/
theorem srcJ_of_kept (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) (hN : NamesOfG P B N) (hsub : SubEnv ds P) {γ : Type}
    {H : γ → (Array (Jd ζ 0) → Bool) → Bool} (c : TreeC ζ γ) (hH : TestOK E m c.L H)
    {S₁ : List At} (h : ∀ a ∈ c.S₀, keptB H E c ⟨P, B, ds, LU, c.S₀ ++ S₁, #[], 0⟩ a = true) :
    SrcJ E (insts c.L ζ) (DG E (· ≤ m) (insts c.L ζ) ν0) (mapLenvA LU)
      (sysJ EU E (DG E (· ≤ m) (insts c.L ζ) ν0) B N (c.S₀ ++ S₁)) (KeptBy B S₁) where
  kinds {kind nl} η p hA := by
    obtain ⟨x, hB, hx⟩ := hA
    rcases List.mem_append.1 hx with hx | hx
    · have h := h _ hx
      unfold keptB at h
      dsimp only at h
      rw [hB] at h
      cases kind <;> first | exact .inl rfl | cases h
    · exact .inr ⟨x, hB, hx⟩
  bodies {nl} η ls hA hG hW := by
    obtain ⟨x, hB, hx⟩ := hA
    have hx := (List.mem_append.1 hx).resolve_right fun hx => hG ⟨x, hB, hx⟩
    have h := h _ hx
    unfold keptB at h
    dsimp only at h
    rw [hB] at h
    dsimp only at h
    split at h
    · rename_i body hl
      refine ⟨⟨some body⟩, body, by rw [← hl]; exact congrArg _ (hN.cst hB _), rfl, ?_⟩
      have h := List.all_eq_true.1 h _ hW
      simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      have h := h.resolve_left fun hne => hne (by rw [List.map_ofFn]; rfl)
      obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true] at h
      obtain ⟨js, h1, hj⟩ := hH _ _ h.2
      split at h1
      · rename_i b hb
        obtain rfl := EmitTLP.lbEqB_sound h1
        have e : (fun i : Fin nl => lvl ((List.ofFn fun i => (ls i).eval ν0).getD i.val 0)) = ls := by
          funext i
          simp [lvl_of_eval]
        rw [e] at hb
        exact (rdOK_below (rdOK EU henv hE hQ hN hsub hj) rfl η).sound k.tree Cx.nil _ _ (fun v => v.elim0) .nil hb
      · cases h1
    · cases h

end

/-- The checks of the front of the source `s` in the environment `g`, and `f` for the declarations, the emitted constants, and the main term with its erasure. -/
def progB (k : ℕ) {P : List ConstantInfo} (g : EraseProof.ProgModel.Gen.GEnv P) (s : FrontSrc)
    (f : List ConstantInfo → GlobalDeclarations → Head g.ζ (.inductive nSig) → Metalean.Expr g.ζ 0 0 → LBTerm → Bool) : Bool :=
  match natTermAt g k k s.e, runM s.view s.cfg s.e with
  | some p, some (decls, lenv, tb) => match decEnv (natTest? lenv) lenv, decC (natTest? lenv) tb with
    | some lu, some ub => eqB g.E g.B && LcnfProof.PassB.N.axResOKB lenv && LcnfProof.PassB.N.axResOKB lu && natCk (declsIn P decls) lu &&
        f (declsIn P decls) (xpEnv lu) p.1.1 p.1.2 (xp ub.1)
    | _, _ => false
  | _, _ => false

/-- **The test for a program**, with any program `find` that writes certificates. -/
def derivedJB (find : {ζ : Sigs} → (E : Env ζ) → Binds ζ → (P ds : List ConstantInfo) → GlobalDeclarations → Head ζ (.inductive nSig) →
    Metalean.Expr ζ 0 0 → LBTerm → Except String (JCert E)) (m k : ℕ) (P : List ConstantInfo) (s : FrontSrc) : Bool :=
  match buildEnvL k P.length P with
  | .error _ => false
  | .ok g => progB k g s fun ds lu η t ub => match find g.E g.B P ds lu η t ub with
    | .ok c => c.ok m P g.B ds lu η t ub
    | .error _ => false

/-- **The premise on the levels**, if `f` accepts only with a certificate `c` whose judgements have derivations. -/
theorem derivedJ_of_progB {m k : ℕ} {P : List ConstantInfo} {s : FrontSrc} {g : EraseProof.ProgModel.Gen.GEnv P} (hg : buildEnvL k P.length P = .ok g) {f}
    (h : progB k g s f = true) (hf : ∀ {ds lu η t ub}, f ds lu η t ub = true → ∃ (γ : Type) (H : γ → (Array (Jd g.ζ 0) → Bool) → Bool) (c : TreeC g.ζ γ),
      EnvP (· ≤ m) g.E (insts c.L g.ζ) ∧ TestOK g.E m c.L H ∧ c.ok H g.E P g.B ds lu η t ub = true) : DerivedJ m k P s := by
  unfold progB at h
  split at h <;> try cases h
  rename_i p decls lenv tb hp hr
  split at h <;> try cases h
  rename_i lu ub hlu _
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hQ, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨γ, H, c, hE, hH, h⟩ := hf h5
  simp only [Bool.and_eq_true, TreeC.ok] at h
  obtain ⟨⟨hM, hK⟩, hA⟩ := h
  have hQ := eqOK_of_B hQ
  obtain ⟨N, hN⟩ := exists_names g.henv
  obtain ⟨js, hf, hj⟩ := hH _ _ hM
  have EU := envUR_of_dec id hlu h2 h3
  have hsub := declsIn_sub P decls
  rw [Bool.and_eq_true] at hf
  obtain ⟨ht, hc⟩ := hf
  split at hc
  · rename_i b hb
    obtain rfl := EmitTLP.lbEqB_sound hc
    refine ⟨g, hg, p, hp, insts c.L g.ζ, hE, hasTy_ok hj ht, decls, declsIn P decls, xpEnv lu, lenv, xp ub.1, tb, c.S₀, c.S₁, EU, N,
      hr, ub.2.1, (closedn_xp _ _).trans ub.2.2, hsub, natCk_xp h4, ?_, ?_, hN, (rdOK EU g.henv g.hwf hQ hN hsub hj).sound c.tree Cx.nil _ _ (fun v => v.elim0) .nil hb,
      srcJ_of_kept EU g.henv g.hwf hQ hN hsub c hH (List.all_eq_true.1 hK)⟩
    · intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      have h5 := List.all_eq_true.1 hA q hq
      rw [Bool.and_eq_true, List.contains_iff_mem] at h5
      exact h5.1
    · intro a ha kind θ hB
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      have h5 := List.all_eq_true.1 hA q hq
      rw [Bool.and_eq_true, show Pm.NaturalModel.E4.Gen.cst0 g.B q.1 = some ⟨kind, θ⟩ by unfold Pm.NaturalModel.E4.Gen.cst0; rw [hB]; rfl] at h5
      have h5 := h5.2
      dsimp only at h5
      split at h5
      · rename_i es hes
        obtain ⟨js', h6, hj'⟩ := hH _ _ h5
        refine opE_ok EU (rdOK EU g.henv g.hwf hQ hN hsub (js := #[]) (S := c.S₀ ++ c.S₁) (G := (· ≤ m)) (W := insts c.L g.ζ) (by simp)) hes
          fun i hi => ?_
        obtain ⟨j, hm, hs⟩ := Array.any_eq_true'.1 (List.all_eq_true.1 h6 i hi)
        exact Jd.same_eq hs ▸ hj' j hm
      · cases h5
  · cases hc

/-- **The test implies the premise on the levels, for each `find`.** -/
theorem derivedJ_of_B {find : {ζ : Sigs} → (E : Env ζ) → Binds ζ → (P ds : List ConstantInfo) → GlobalDeclarations →
    Head ζ (.inductive nSig) → Metalean.Expr ζ 0 0 → LBTerm → Except String (JCert E)} {m k : ℕ} {P : List ConstantInfo} {s : FrontSrc}
    (h : derivedJB find m k P s = true) : DerivedJ m k P s := by
  unfold derivedJB at h
  split at h <;> try cases h
  rename_i g hg
  refine derivedJ_of_progB hg h fun {ds lu η t ub} hf => ?_
  split at hf <;> try cases hf
  rename_i c _
  simp only [JCert.ok, Bool.and_eq_true] at hf
  exact ⟨_, _, c.toC, c.main.env.sound hf.1, fun _ _ => okAt_sound, hf.2⟩

/-- **The theorem of the compiler with a certificate, with computed premises only**, and no assumption on sets or cardinals. The program `find` that
writes the certificate is not verified. The module `o` is correct for a number `n`, and no derivation with levels up to `7` gives the program
another number. -/
theorem cert_correct {find : {ζ : Sigs} → (E : Env ζ) → Binds ζ → (P ds : List ConstantInfo) → GlobalDeclarations →
    Head ζ (.inductive nSig) → Metalean.Expr ζ 0 0 → LBTerm → Except String (JCert E)} {k : ℕ} {c : Config} {s : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} {ns : List Name} {v : EnvView} (hbox : boxB s = true) (hcl : inClass k ns v s = true)
    (hi : derivedJB find 7 k (classP v ns) s = true) (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : ℕ, o.Correct c n ∧ KernelNatB 7 (classP v ns) s.e n :=
  given_program hbox hcl (derivedJ_of_B hi) hp ho

end Hydropus.Univ

/-- info: 'Hydropus.Univ.cert_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.cert_correct
