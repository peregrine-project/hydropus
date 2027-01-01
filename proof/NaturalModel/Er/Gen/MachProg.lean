import NaturalModel.Er.Gen.EnvL
import NaturalModel.Er.Gen.MachLit
import NaturalModel.Tower.AxExt

/-!
# The value of the program of the command

`program_value_machine`: a program that the check `checkProgM` accepts has a value, and it is the numeral that the kernel gives to
the main term. `acceptAllM` computes all premises except those on the operations on `Nat` (`OpsSound`): it has a parameter `chk`
for a check that implies them. `kernelOpsB` is such a check; it is defined in a module that this package cannot import.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof AsmNat
open Metalean (EnvWF Defeq Env Sigs Ctx Head ConstKind)
open Metalean.StructSemantics (HeadSem Models)
open EraseProof.ProgModel.Gen
open EraseProof.Test.NVL (nSig nBlock mN)
open Pipeline.Spec (kernelOp?)
open LcnfProof.PassB.N (axResOKB)
open NaturalModel.SetModel.Real (Ev)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon (an mapLenvA)

universe u

variable {ζ : Sigs}

/-! ## The premises on the operations -/

/-- **What the kernel says on the operations of `Nat`**: they compute on literals, and `a + 1 ≡ Nat.succ a`. -/
structure OpsSound (E : Env ζ) (B : Binds ζ) : Prop where
  ops : ∀ (c : Name) (op : NatOp), kernelOp? c = some op → OpFacts E B c op
  add : ∀ ηN : Head ζ (.inductive nSig), B ``Nat = some (.ind ηN 0) → B ``Nat.add ≠ none →
    ∃ (kind : ConstKind) (η : Head ζ (.const kind 0)), B ``Nat.add = some (.const η) ∧ AddFact E ηN η

/-! ## The order of the constants, and the constructors of `Nat` -/

/-- The constant `c` is younger than `Nat.add`. -/
def youngB (B : Binds ζ) (c : Name) : Bool :=
  match B c, B ``Nat.add with
  | some (.const η), some (.const θ) => decide (headPos η < headPos θ)
  | _, _ => false

theorem youngB_snd {B : Binds ζ} {c : Name} (h : youngB B c = true) {nl : Nat} (η : Head ζ (.const .def nl))
    (hB : B c = some (.const η)) : OlderB B η ``Nat.add := by
  unfold youngB at h
  split at h
  · rename_i η' θ h1 h2
    rw [hB] at h1
    cases h1
    refine ⟨by rw [h2]; simp, fun θ' h3 => ?_⟩
    rw [h2] at h3
    cases h3
    exact of_decide_eq_true h
  · cases h

/-- `Nat.zero` and `Nat.succ` are the constructors of `Nat`. -/
def natCtorsB (P : List ConstantInfo) : Bool :=
  match findDecl P ``Nat.zero, findDecl P ``Nat.succ with
  | some (.ctorInfo z), some (.ctorInfo s) => z.induct == ``Nat && z.cidx == 0 && s.induct == ``Nat && s.cidx == 1
  | _, _ => false

theorem ctor_bind {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) {c : Name} {cv : ConstructorVal}
    (hc : findDecl P c = some (.ctorInfo cv)) (hi : cv.induct = ``Nat) (k : Fin 2) (hk : cv.cidx = k.val) :
    ∃ o, B c = some (.ctor ηN 0 k o) := by
  obtain ⟨ι, η, s, k', o, hB, hci, -, -, -, hI⟩ := henv.lookup_ctor hc
  rw [hi, hNat] at hI
  cases hI
  obtain rfl : k' = k := Fin.ext (hci.symm.trans hk)
  exact ⟨o, hB⟩

theorem natCtorsB_snd {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (h : natCtorsB P = true) :
    (∃ o, B ``Nat.zero = some (.ctor ηN 0 0 o)) ∧ ∃ o, B ``Nat.succ = some (.ctor ηN 0 1 o) := by
  unfold natCtorsB at h
  split at h
  · rename_i z s hz hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨ctor_bind henv hNat hz h.1.1.1 0 h.1.1.2, ctor_bind henv hNat hs h.1.2 1 h.2⟩
  · cases h

/-! ## The value -/

theorem checkProgM_ok {yg : Name → Bool} {decls : List ConstantInfo} {lenv : GlobalDeclarations} {S₀ : List At}
    {sws : List SelfW} {e : Lean.Expr} {tb : LBTerm} (h : checkProgM walkY yg decls lenv S₀ sws e tb = .ok ()) :
    (∀ a ∈ S₀, checkAtM walkY (yg a.1) decls lenv (S₀ ++ opsAt lenv) sws a = true) ∧
      walkM ⟨decls, lenv, S₀ ++ opsAt lenv, .nil, .nil, none⟩ travFuel .nil .nil 0 e tb = true := by
  unfold checkProgM at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hf
    split at h
    · rename_i hw
      refine ⟨fun a ha => ?_, hw⟩
      have := List.find?_eq_none.1 hf a ha
      simpa using this
    · cases h

section value

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- **The certificate of a program whose kept constants `S₀` pass the checks** (`hS`), the common part of the value theorems: names `N` for the program and
a set model `H` of the environment in which the laws hold. `SuccP`: what the walk through a program needs on the successor. -/
theorem cert_of_check {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations}
    (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (hTM : NaturalModel.Tower.Cmp.TowerModels hm hi E)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    (hctors : natCtorsB P = true) (hops : OpsSound E B) (hadd : (B ``Nat.add).isSome = true)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) (hnat : natCk decls LU = true) (hck : opsCk decls LU = true)
    {S₀ : List At} {sws : List SelfW} (hS : ∀ a ∈ S₀, checkAtM walkY (youngB B a.1) decls LU (S₀ ++ opsAt LU) sws a = true) :
    ∃ (N : Names ζ) (nf : NameFam) (H : HeadSem ζ (BlockKB.MR hm hi (ρU (mapLenvA LU) (strictGood_RU EU.mapA)))),
      NamesOfG P B N ∧ SuccP E P B decls LU (S₀ ++ opsAt LU) ∧
      (NatNames N ηN ∧ (∀ k, numG N ηN k = numP k) ∧ DeclaredBlock (mapLenvA LU) N ηN false) ∧
      Models (Multi.QL hm hi _) (IndG hm hi nf) E H ∧
      CertG E H (BlockKB.SR hm hi _) (genR E H) (sysU EU E B N (S₀ ++ opsAt LU)) (KeptBy B (opsAt LU)) := by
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
  -- the arm for the successor
  have hSu : SuccP E P B decls LU (S₀ ++ opsAt LU) := by
    obtain ⟨⟨o₀, h0⟩, o₁, h1⟩ := natCtorsB_snd henv hNat hctors
    exact ⟨ηN, o₀, o₁, iv, hNat, hn, h0, h1, hivP, hid, hdt, fun _ =>
      hops.add ηN hNat fun h => by rw [h] at hadd; cases hadd⟩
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
  exact ⟨N, nf, H, hN, hSu, ⟨hNN, hnum, hdecl⟩, hM, C⟩

/-- **The value of every term of the type `Nat` with an erasure**, the common part of `program_value_model` and `value_fun`: there are names `N` for the
program and a set model `M` of the environment such that each closed term `t : Nat` with the erasure `u` runs to a number `k` in `L`; `k` is the value of
`t` in `M`, and the numeral that is equal to `t` in the kernel, by computation or by a proof, if there is one. -/
theorem value_of_erG {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations}
    (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (hTM : NaturalModel.Tower.Cmp.TowerModels hm hi E)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    (hctors : natCtorsB P = true) (hops : OpsSound E B) (hadd : (B ``Nat.add).isSome = true)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) (hnat : natCk decls LU = true) (hck : opsCk decls LU = true)
    {S₀ : List At} {sws : List SelfW} (hS : ∀ a ∈ S₀, checkAtM walkY (youngB B a.1) decls LU (S₀ ++ opsAt LU) sws a = true) :
    ∃ N : Names ζ, NamesOfG P B N ∧ SuccP E P B decls LU (S₀ ++ opsAt LU) ∧ ∃ M : NaturalModel.Tower.Cmp.SetModelOf.{u} E,
      ∀ {t : Metalean.Expr ζ 0 0} {u q : LBTerm}, UR T u q → closedn 0 u = true → E[.nil] ⊢ t : mN ηN →
        ErG E (sysU EU E B N (S₀ ++ opsAt LU)) Cx.nil t (an u) →
        ∃ k : ℕ, EvM L q (enc k) ∧ (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = k) ∧ (∀ j : ℕ, ProvEq E ηN t j → j = k) ∧
          M.val t = M.val (natLitM ηN k) := by
  obtain ⟨N, nf, H, hN, hSu, ⟨hNN, hnum, hdecl⟩, hM, C⟩ := cert_of_check hm hi EU henv hE hQ hTM hNat hn hctors hops hadd hsub hnat hck hS
  refine ⟨N, hN, hSu, ⟨_, _, _, H, hM⟩, fun {t u q} hu hcl ht he => ?_⟩
  obtain ⟨k, h1, h2⟩ := value_nat C hM hn hdecl hNN ht he
  have h1' : EvU (mapLenvA LU) (an u) (numP k) := (h1 _).2 (hnum k).symm
  refine ⟨k, sim_nat EU.mapA hu.an (by rw [closedn_an]; exact hcl) h1', fun j hj =>
    (h2 j).1 (NaturalModel.Struct3.snd C.wf C.sound .nil hj (γ := Fin.elim0) trivial).1, ?_, (h2 k).2 rfl⟩
  rintro j ⟨ηQ, p, hQb, hp⟩
  have hN1 : E[.nil] ⊢ (mN ηN : Metalean.Expr ζ 0 0) : .sort (.succ .zero) := EraseProof.Test.NVL.mN_typed hn
  have hj : E[.nil] ⊢ (natLitM ηN j : Metalean.Expr ζ 0 0) : mN ηN :=
    NaturalModel.Struct3.SK.NT.natLit_typed hn j
  obtain ⟨_, hT⟩ := hp.regular
  exact (h2 j).1 ((C.sys.cv (G := List.nil) .nil (CvG.eqn ηQ hQb hp (.defeq hT) hN1 ht hj) ht).2 Fin.elim0 trivial nofun)

/-- **The value theorem at the settings of the command.** `u` is the decoding of the emitted term `q`, `LU` that of the
declarations `L`. If the checks accept, then `q` runs in `L`, with the operations on machine numbers, to a number `k`; `k` is the
numeral that is equal to the source term in the kernel, by computation or by a proof, if there is one; and there is a set model of the
environment in which the source term **has the value `k`**. The last part does not need such a numeral. `hTM`: the environment has a
model in every assembly tower; this holds if all its axioms are justified (`towerModels_of_axOK`). -/
theorem program_value_model {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations}
    (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (hTM : NaturalModel.Tower.Cmp.TowerModels hm hi E)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    (hctors : natCtorsB P = true) (hops : OpsSound E B) (hadd : (B ``Nat.add).isSome = true)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) (hnat : natCk decls LU = true) (hck : opsCk decls LU = true)
    {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : mN ηN)
    {S₀ : List At} {sws : List SelfW} {u q : LBTerm} (hu : UR T u q) (hcl : closedn 0 u = true)
    (h : checkProgM walkY (youngB B) decls LU S₀ sws e u = .ok ()) :
    ∃ k : ℕ, EvM L q (enc k) ∧
      (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = k) ∧ (∀ j : ℕ, ProvEq E ηN t j → j = k) ∧
        ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, N.val t = N.val (natLitM ηN k) := by
  obtain ⟨hS, hmain⟩ := checkProgM_ok h
  obtain ⟨N, hN, hSu, M, H⟩ := value_of_erG hm hi EU henv hE hQ hTM hNat hn hctors hops hadd hsub hnat hck hS
  obtain ⟨k, h1, h2, h3, h4⟩ := H hu hcl ht (mainM_of_check EU henv hE hQ hN hsub hSu hmain he ⟨_, ht⟩)
  exact ⟨k, h1, h2, h3, M, h4⟩

/-- `program_value_model` without the set model. -/
theorem program_value_machine {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations}
    (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (pre : Metalean.ClassicalEnv.E.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ Metalean.StructSemantics.IsAxiom entry)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    (hctors : natCtorsB P = true) (hops : OpsSound E B) (hadd : (B ``Nat.add).isSome = true)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) (hnat : natCk decls LU = true) (hck : opsCk decls LU = true)
    {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : mN ηN)
    {S₀ : List At} {sws : List SelfW} {u q : LBTerm} (hu : UR T u q) (hcl : closedn 0 u = true)
    (h : checkProgM walkY (youngB B) decls LU S₀ sws e u = .ok ()) :
    ∃ k : ℕ, EvM L q (enc k) ∧
      (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = k) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = k := by
  obtain ⟨k, h1, h2, h3, -⟩ := program_value_model hm hi EU henv hE hQ
    (NaturalModel.Tower.Cmp.towerModels_of_classical_extension hm hi pre hax hE) hNat hn hctors hops hadd hsub hnat hck he ht hu hcl h
  exact ⟨k, h1, h2, h3⟩

end value

/-! ## All premises by computation -/

/-- What an accepted run has: the emitted program, its decoding with unary numerals, and the checked declarations. The checks themselves run on the
decoding with machine numbers (`checkProgM_xp`). -/
structure RunM (P : List ConstantInfo) (yg : Name → Bool) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr)
    (lenv : GlobalDeclarations) (tb : LBTerm) : Prop where
  ex : ∃ (decls ds : List ConstantInfo) (lu : GlobalDeclarations) (ub : LBTerm) (S₀ : List At) (sws : List SelfW),
    runM view cfg e = some (decls, lenv, tb) ∧ SubEnv ds P ∧ EnvUR (NatTest lenv) lu lenv ∧ UR (NatTest lenv) ub tb ∧
      closedn 0 ub = true ∧ natCk ds lu = true ∧ opsCk ds lu = true ∧ checkProgM walkY yg ds lu S₀ sws e ub = .ok ()

/-- **A run of the front of the command with all checks against the program `P`.** The kept constants are proposed as in
`acceptProgM`. -/
def acceptRunM (yg : Name → Bool) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Except String {o : GlobalDeclarations × LBTerm // RunM P yg view cfg e o.1 o.2} :=
  match hr : runM view cfg e with
  | none => .error "the front refuses"
  | some (decls, lenv, tb) => match hu : decEnv (natTest? lenv) lenv, decC (natTest? lenv) tb with
    | some lu, some ub =>
      let eqs := eqnsOf view cfg decls lu
      let ds := declsIn P (decls ++ eqs.1)
      let bodied := fun S : List At => S.filter fun a => (bodyOf? lu (toKername a.1)).isSome
      if h1 : axResOKB lenv = true then if h2 : axResOKB lu = true then
      if h3 : natCk ds lu = true then if h4 : opsCk ds lu = true then
        have hok : ∀ S₀, checkProgM walkC yg ds lu S₀ eqs.2 e ub.1 = .ok () → RunM P yg view cfg e lenv tb := fun S₀ h =>
          ⟨decls, ds, xpEnv lu, xp ub.1, S₀, eqs.2, hr, declsIn_sub P _, envUR_of_dec id hu h1 h2, ub.2.1,
            (closedn_xp _ _).trans ub.2.2, natCk_xp h3, opsCk_xp h4, checkProgM_xp h⟩
        match h : checkProgM walkC yg ds lu (bodied (findS ds lu eqs.2 e ub.1)) eqs.2 e ub.1 with
        | .ok () => .ok ⟨(lenv, tb), hok _ h⟩
        | .error m => match h : checkProgM walkC yg ds lu (bodied (srcS' ds e)) eqs.2 e ub.1 with
          | .ok () => .ok ⟨(lenv, tb), hok _ h⟩
          | .error _ => .error m
      else .error "operations" else .error "declaration of Nat" else .error "results of the operations (decoded)"
      else .error "results of the operations"
    | _, _ => .error "decoding"

/-- **The class**: the check of a source term `e` with the view of the command, against the program `P`. `chk`: a check of the
operations on `Nat`. -/
def acceptAllM (chk : ∀ {P : List ConstantInfo}, GEnv P → Bool) (k : Nat) (P : List ConstantInfo) (view : EnvView)
    (cfg : ErasureConfig) (e : Lean.Expr) : Except String (GlobalDeclarations × LBTerm) :=
  match buildEnvL k P.length P with
  | .error m => .error s!"environment: {m}"
  | .ok g => match pre? g.E with
    | none => .error "axioms"
    | some _ => if eqB g.E g.B then if natCtorsB P then if (g.B ``Nat.add).isSome then if chk g then
        match natTermAt g k k e with
        | none => .error "main term"
        | some _ => match acceptRunM (youngB g.B) P view cfg e with
          | .error m => .error s!"erased program: {m}"
          | .ok o => .ok o.1
      else .error "kernel operations" else .error "Nat.add" else .error "constructors of Nat" else .error "Eq"

/-- **The value theorem at the settings of the command, with computed premises.** If `acceptAllM` accepts, then `(lenv, tb)` is the
output of the front of the command, and there are an environment `E` of the program `P` and a translation `t` of the main term, of type
`Nat`, such that the emitted program has a value, the number `n`, and `n` is the numeral that is equal to `t` in the kernel, by
computation or by a proof of the equation, if there is one. -/
theorem value_of_acceptAllM {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {chk : ∀ {P : List ConstantInfo}, GEnv P → Bool}
    (hchk : ∀ {P : List ConstantInfo} (g : GEnv P), chk g = true → OpsSound g.E g.B)
    {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {lenv : GlobalDeclarations}
    {tb : LBTerm} (h : acceptAllM chk k P view cfg e = .ok (lenv, tb)) :
    (∃ decls, runM view cfg e = some (decls, lenv, tb)) ∧
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
      ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN ∧
      ∃ n : ℕ, EvM lenv tb (enc n) ∧
        (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = n := by
  unfold acceptAllM at h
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
  exact ⟨⟨decls, hrun⟩, g.ζ, g.E, g.B, q.1.1, q.1.2, g.henv, g.hwf, q.2.1, q.2.2.2.1, q.2.2.2.2,
    program_value_machine hm hi EU g.henv g.hwf (eqOK_of_B hQ) p.1 p.2 q.2.1 q.2.2.1 hct (hchk g hck) had hsub h3 h4 q.2.2.2.1
      q.2.2.2.2 hub hcl h5⟩

end NaturalModel.E4.Gen.Mach
