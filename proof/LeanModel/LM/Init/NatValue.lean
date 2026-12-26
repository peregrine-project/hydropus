import LM.Init.NatReadBack
import LM.Metalean.Readings
import LM.ConLeche.Observation

open Metalean.OldSet

/-!
# `nat_value` in every `LeanModel`

* `lm_nat_value`: a closed term that Metalean proves equal to the numeral `natLitM ηN n` denotes,
  in every model of its environment in every `LeanModel` `M`, the element of the code of `Nat`
  that the algebra isomorphism with the interface's natural numbers sends to `numW n`
  (`denC_natLitM_numW`, and soundness through the tagged model).
* `nat_value`: for a Lean program whose erasure evaluates to the literal `n` (the hypotheses of
  `berase_correct_model`, `v' = n`), the λ□ program evaluates to the erasure of `n`, and the
  program's translation denotes `numW n` in that sense in every model in every `LeanModel`.
* Instances: `nat_value_metalean` (Metalean's `metaleanModel C`, together with the material
  reading `Expr.denote` in every set model with exact block atoms, through `fo_agree`: the
  material value of the program is the material numeral `n` and determines `n`),
  `nat_value_conleche` (con-leche's `conlecheModel V`, together with con-leche's own value of a
  stream constant `r` with a checked equation `r = n`: both name the same element of the
  interface's natural numbers of the instance).

The only hypothesis beyond the erasure's is `NatAbove E ηN`: the block of `Nat`'s head lies above
`Prop` (it holds for `natBlockE`, `natAbove_of_natBlockE`).
-/

noncomputable section

namespace LM.Init

open Lean Erasure EraseProof Metalean Metalean.StructSemantics

universe u w

variable {ζ : Sigs}

/-- The block of `Nat`'s head lies above `Prop`. -/
def NatAbove (E : Env ζ) (ηN : Head ζ (.inductive natSig)) : Prop :=
  ((E.get ηN).block.level{(![] : Fin 0 → Level 0)}).eval ![] ≠ 0

theorem natAbove_of_natBlockE {E : Env ζ} {ηN : Head ζ (.inductive natSig)}
    (hb : (E.get ηN).block = CLB.natBlockE) : NatAbove E ηN := by
  unfold NatAbove
  rw [hb]
  exact Nat.succ_ne_zero _

/-- The reading of a value of `Nat` in a model: the code `A` of `Nat`, the algebra isomorphism
`e` with the interface's natural numbers, and the value `x` is the element named `numW n`. -/
def NatReading (M : LeanModel.{w}) (E : Env ζ) (H : HeadSem ζ M.tagged)
    (ηN : Head ζ (.inductive natSig)) (x : M.tagged.Obj) (n : Nat) : Prop :=
  ∃ (k : Nat) (A : M.tagged.U (k + 1)) (e : M.tagged.El A ≃ M.El M.natW),
    denC M E H (natTyM ηN) = M.tagged.tyVal ⟨k + 1, A⟩ ∧
    (∀ j, denC M E H (natLitM ηN j) = M.tagged.enc ⟨k + 1, A⟩ (e.symm (M.numW j))) ∧
    (∀ y : M.tagged.El A, ∃ j, M.tagged.enc ⟨k + 1, A⟩ y = denC M E H (natLitM ηN j)) ∧
    x = M.tagged.enc ⟨k + 1, A⟩ (e.symm (M.numW n))

/-- **`nat_value` against the interface.** A closed term that Metalean proves equal to the numeral
`n` denotes `numW n`, read through the algebra isomorphism, in every model of its environment in
every `LeanModel`. -/
theorem lm_nat_value (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) {ηN : Head ζ (.inductive natSig)}
    (hlev : NatAbove E ηN) {t T : Metalean.Expr ζ 0 0} {n : Nat}
    (hd : E[.nil] ⊢ t ≡ natLitM ηN n : T) : NatReading M E H ηN (denC M E H t) n := by
  obtain ⟨k, A, e, hty, hn, hall⟩ := denC_natLitM_numW M hM hE ηN hlev
  have ht : denC M E H t = denC M E H (natLitM ηN n) :=
    (soundness_tagged M M.blocksT hM hE (fun _ => 0) hd .nil Fin.elim0 trivial).1
  exact ⟨k, A, e, hty, hn, hall, ht.trans (hn n)⟩

/-- Two numerals have the same reading only if they are equal. -/
theorem natReading_inj {M : LeanModel.{w}} {E : Env ζ} {H : HeadSem ζ M.tagged}
    {ηN : Head ζ (.inductive natSig)} {x : M.tagged.Obj} {n j : Nat}
    (h₁ : NatReading M E H ηN x n) (h₂ : NatReading M E H ηN x j) : n = j := by
  obtain ⟨k, A, e, hty, hn, -, hx⟩ := h₁
  obtain ⟨k', A', e', hty', hn', -, hx'⟩ := h₂
  have hA := M.tagged.tyVal_inj (hty.symm.trans hty')
  obtain rfl : k = k' := Nat.succ.inj (congrArg Sigma.fst hA)
  obtain rfl : A = A' := eq_of_heq (Sigma.mk.inj_iff.mp hA).2
  have h1 := M.tagged.enc_inj _ (((hn j).symm.trans (hn' j)))
  have h2 := M.tagged.enc_inj _ (hx.symm.trans hx')
  rw [← h1] at h2
  exact M.numW_injective (e.symm.injective h2)

/-- **`nat_value` in every `LeanModel`.** Under the hypotheses of `berase_correct_model`
with the literal value `v' = n`: the λ□ program evaluates to the erasure of `n`, the source term's
translation is Metalean-equal to the numeral `natLitM ηN n` at the head `ηN` of `Nat`, and in every
model of the environment in every `LeanModel` it denotes the element `numW n` of the interface's
natural numbers (`NatReading`). -/
theorem nat_value {P P' decls : List ConstantInfo} {E E' : Env ζ} {B : Binds ζ}
    {view view' : EnvView} {cfg : ErasureConfig} {e v v' : Lean.Expr} {t T : Metalean.Expr ζ 0 0}
    {p : Program} {inl : List Kername} {n : Nat}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (henv' : ProgEnv P' ζ E' B) (hwf' : EnvWF E') (hview' : ViewAgrees view' P')
    (hpre' : PreDefsOK E' B view' cfg P')
    (hbodies : BodiesAgree E E')
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : T)
    (he' : TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : T)
    (hfrag' : collectDeps view' cfg e = .ok decls) (hrun' : eraseEntry view' cfg e = pure (p, inl))
    (hev : SrcEval0 (evalEnvOf view cfg P) E B e v)
    (hev' : SrcEval0 (evalEnvOf view' cfg P') E' B e v')
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') (hv' : v' = .lit (.natVal n))
    (hNat : ∀ ηN, B ``Nat = some (.ind ηN 0) → NatAbove E ηN) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ ηN : Head ζ (.inductive natSig), B ``Nat = some (.ind ηN 0) ∧
        E[.nil] ⊢ t ≡ natLitM ηN n : T ∧
        ∀ (M : LeanModel.{w}) (H : HeadSem ζ M.tagged), Models M.taggedQuot M.blocksT E H →
          NatReading M E H ηN (denC M E H t) n := by
  obtain ⟨lenv, tb, hp', hlb, tv, tv', -, htv', ht', -⟩ :=
    berase_correct_model.{w} henv hwf hview henv' hwf' hview' hpre' hbodies he hty he' hty'
      hfrag' hrun' hev hev' hfo'
  subst hv'
  obtain ⟨ηN, hBN, rfl⟩ := CLB.trM_lit_inv htv'
  exact ⟨lenv, tb, hp', hlb, ηN, hBN, ht', fun M H hM =>
    lm_nat_value M hM hwf (hNat ηN hBN) ht'⟩

/-! ## The numerals: not proofs, first-order pairs, distinct -/

theorem denC_natLitM_ne_none (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) {ηN : Head ζ (.inductive natSig)}
    (hlev : NatAbove E ηN) (n : Nat) : denC M E H (natLitM ηN n) ≠ none := by
  have hT : E[.nil] ⊢ natTyM ηN : .sort ((E.get ηN).block.level{(![] : Fin 0 → Level 0)}) :=
    .indDF (fun p => p.elim0) (fun i => i.elim0)
  exact LM.SetInst.denC_ne_none_of_typed hE M hM
    (EraseProof.OracleInfer.natLitM_typed (lps := []) ηN n) hT
    (by unfold NatAbove at hlev; rwa [show (fun _ => 0 : Fin 0 → Nat) = ![] from funext fun i => i.elim0])

theorem denC_natLitM_inj (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) {ηN : Head ζ (.inductive natSig)}
    (hlev : NatAbove E ηN) {j n : Nat}
    (h : denC M E H (natLitM ηN j) = denC M E H (natLitM ηN n)) : j = n := by
  obtain ⟨k, A, e, -, hn, -⟩ := denC_natLitM_numW M hM hE ηN hlev
  rw [hn, hn] at h
  exact M.numW_injective (e.symm.injective (M.tagged.enc_inj _ h))

/-- **The numerals form first-order pairs** (the hypothesis of `fo_agree`). -/
theorem fopair_natLitM {E : Env ζ} (hE : EnvWF E) (m : Env.Model.{u} E)
    {ηN : Head ζ (.inductive natSig)}
    (hex : CaseTrees.IndAtomsExact E m.atoms ηN (![] : Fin 0 → Level 0))
    (hlev : NatAbove E ηN) (M : LeanModel.{w}) {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) :
    ∀ j n, LM.SetInst.FOPair m M H (natLitM ηN j) (natLitM ηN n)
  | 0, 0 =>
    .ctor rfl hex hlev (arity_natSig _ _) (fun p => p.elim0) (fun p => p.elim0)
      (denC_natLitM_ne_none M hM hE hlev 0) (denC_natLitM_ne_none M hM hE hlev 0)
      (fun _ f => f.elim0) (fun _ f => f.elim0)
  | 0, n + 1 =>
    .ctor rfl hex hlev (arity_natSig _ _) (fun p => p.elim0) (fun p => p.elim0)
      (denC_natLitM_ne_none M hM hE hlev 0) (denC_natLitM_ne_none M hM hE hlev (n + 1))
      (fun hc _ => absurd hc (by decide)) (fun hc _ => absurd hc (by decide))
  | j + 1, 0 =>
    .ctor rfl hex hlev (arity_natSig _ _) (fun p => p.elim0) (fun p => p.elim0)
      (denC_natLitM_ne_none M hM hE hlev (j + 1)) (denC_natLitM_ne_none M hM hE hlev 0)
      (fun hc _ => absurd hc (by decide)) (fun hc _ => absurd hc (by decide))
  | j + 1, n + 1 =>
    .ctor rfl hex hlev (arity_natSig _ _) (fun p => p.elim0) (fun p => p.elim0)
      (denC_natLitM_ne_none M hM hE hlev (j + 1)) (denC_natLitM_ne_none M hM hE hlev (n + 1))
      (fun _ f => f.elim0)
      (fun hc f => by
        cases hc
        fin_cases f
        exact fopair_natLitM hE m hex hlev M hM j n)

/-- **The material reading of a value of `Nat`.** In a set model `m` of `E` with exact atoms for
`Nat`'s head, a closed term that Metalean proves equal to the numeral `n` denotes the material
numeral `n`, and the material denotation determines `n` (through `fo_agree` and the read-back in
any `LeanModel` with a model of `E`). -/
theorem material_nat_value {E : Env ζ} (hE : EnvWF E) (m : Env.Model.{u} E)
    {ηN : Head ζ (.inductive natSig)}
    (hex : CaseTrees.IndAtomsExact E m.atoms ηN (![] : Fin 0 → Level 0))
    (hlev : NatAbove E ηN) (M : LeanModel.{w}) {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) {t T : Metalean.Expr ζ 0 0} {n : Nat}
    (hd : E[.nil] ⊢ t ≡ natLitM ηN n : T) :
    LM.SetInst.setDen m t = LM.SetInst.setDen m (natLitM ηN n) ∧
      ∀ j, LM.SetInst.setDen m t = LM.SetInst.setDen m (natLitM ηN j) ↔ n = j := by
  have h1 := (LM.SetInst.defeq_set hE hd m).1
  refine ⟨h1, fun j => ?_⟩
  rw [h1, LM.SetInst.fo_agree hE m M hM (fopair_natLitM hE m hex hlev M hM n j)]
  exact ⟨denC_natLitM_inj M hM hE hlev, fun h => h ▸ rfl⟩

/-! ## The instances -/

/-- **`nat_value` at Metalean's set model**, in both readings: the structural one in
`metaleanModel C` (every model of `E`) and the material one in every set model of `E` with exact
atoms for `Nat`, which `fo_agree` relates through any `LeanModel` with a model of `E`. -/
theorem nat_value_metalean (C : LM.SetInst.SetChain.{u}) {P P' decls : List ConstantInfo}
    {E E' : Env ζ} {B : Binds ζ}
    {view view' : EnvView} {cfg : ErasureConfig} {e v v' : Lean.Expr} {t T : Metalean.Expr ζ 0 0}
    {p : Program} {inl : List Kername} {n : Nat}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (henv' : ProgEnv P' ζ E' B) (hwf' : EnvWF E') (hview' : ViewAgrees view' P')
    (hpre' : PreDefsOK E' B view' cfg P')
    (hbodies : BodiesAgree E E')
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : T)
    (he' : TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : T)
    (hfrag' : collectDeps view' cfg e = .ok decls) (hrun' : eraseEntry view' cfg e = pure (p, inl))
    (hev : SrcEval0 (evalEnvOf view cfg P) E B e v)
    (hev' : SrcEval0 (evalEnvOf view' cfg P') E' B e v')
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') (hv' : v' = .lit (.natVal n))
    (hNat : ∀ ηN, B ``Nat = some (.ind ηN 0) → NatAbove E ηN) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ ηN : Head ζ (.inductive natSig), B ``Nat = some (.ind ηN 0) ∧
        (∀ H : HeadSem ζ (LM.SetInst.metaleanModel C).tagged,
          Models (LM.SetInst.metaleanModel C).taggedQuot (LM.SetInst.metaleanModel C).blocksT E H →
          NatReading (LM.SetInst.metaleanModel C) E H ηN (denC (LM.SetInst.metaleanModel C) E H t) n) ∧
        ∀ m : Env.Model.{u} E, CaseTrees.IndAtomsExact E m.atoms ηN (![] : Fin 0 → Level 0) →
          ∀ H : HeadSem ζ (LM.SetInst.metaleanModel C).tagged,
          Models (LM.SetInst.metaleanModel C).taggedQuot (LM.SetInst.metaleanModel C).blocksT E H →
          LM.SetInst.setDen m t = LM.SetInst.setDen m (natLitM ηN n) ∧
            ∀ j, LM.SetInst.setDen m t = LM.SetInst.setDen m (natLitM ηN j) ↔ n = j := by
  obtain ⟨lenv, tb, hp, hlb, ηN, hBN, hd, hR⟩ :=
    nat_value.{u + 1} henv hwf hview henv' hwf' hview' hpre' hbodies he hty he' hty' hfrag' hrun'
      hev hev' hfo' hv' hNat
  exact ⟨lenv, tb, hp, hlb, ηN, hBN, fun H hM => hR _ H hM, fun m hex H hM =>
    material_nat_value hwf m hex (hNat ηN hBN) _ hM hd⟩

/-- **`nat_value` at con-leche's model, with con-leche's own value.** Under the hypotheses of
`fo_value_conleche` (a con-leche model of a stream declaring `r : Nat` with the checked equation
`r = n`): in every model of `E` in `conlecheModel V`, the program's translation denotes the element
of the code of `Nat` that the algebra isomorphism sends to con-leche's value of `r`, read in the
instance's natural numbers by `clNatIso`. The two interpretations name the same element. -/
theorem nat_value_conleche {V : Type (u + 1)} [_root_.ConLeche.SetTheory V]
    {model : _root_.ConLeche.Name → List Nat → V} {R : _root_.ConLeche.ConstantInfo → Prop}
    (hcl : _root_.ConLeche.IsModel V model R) (hp : LM.CL.NatPrelude R)
    {r obs : _root_.ConLeche.Name}
    {P P' decls : List ConstantInfo} {E E' : Env ζ} {B : Binds ζ} {view view' : EnvView}
    {cfg : ErasureConfig} {e v v' : Lean.Expr} {t T : Metalean.Expr ζ 0 0} {p : Program}
    {inl : List Kername} {n : Nat}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (henv' : ProgEnv P' ζ E' B) (hwf' : EnvWF E') (hview' : ViewAgrees view' P')
    (hpre' : PreDefsOK E' B view' cfg P')
    (hbodies : BodiesAgree E E')
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : T)
    (he' : TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : T)
    (hfrag' : collectDeps view' cfg e = .ok decls) (hrun' : eraseEntry view' cfg e = pure (p, inl))
    (hev : SrcEval0 (evalEnvOf view cfg P) E B e v)
    (hev' : SrcEval0 (evalEnvOf view' cfg P') E' B e v')
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') (hv' : v' = .lit (.natVal n))
    (hNat : ∀ ηN, B ``Nat = some (.ind ηN 0) → NatAbove E ηN)
    (hr : _root_.ConLeche.HasConstant R r List.nil (.const _root_.ConLeche.natName List.nil))
    (hobs : _root_.ConLeche.HasConstant R obs List.nil
      (_root_.ConLeche.eqApp (.succ .zero) (.const _root_.ConLeche.natName List.nil)
        (.const r List.nil) (.lit (.natVal n)))) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ ηN : Head ζ (.inductive natSig), B ``Nat = some (.ind ηN 0) ∧
        ∀ H : HeadSem ζ (LM.CL.conlecheModel V).tagged,
          Models (LM.CL.conlecheModel V).taggedQuot (LM.CL.conlecheModel V).blocksT E H →
          ∃ (k : Nat) (A : (LM.CL.conlecheModel V).tagged.U (k + 1))
            (eA : (LM.CL.conlecheModel V).tagged.El A ≃
              (LM.CL.conlecheModel V).El (LM.CL.conlecheModel V).natW),
            denC (LM.CL.conlecheModel V) E H (natTyM ηN) =
              (LM.CL.conlecheModel V).tagged.tyVal ⟨k + 1, A⟩ ∧
            denC (LM.CL.conlecheModel V) E H t = (LM.CL.conlecheModel V).tagged.enc ⟨k + 1, A⟩
              (eA.symm (LM.CL.clNatIso hcl hp ⟨model r List.nil, LM.CL.mem_clNat_of_decl hcl hp hr⟩)) := by
  obtain ⟨lenv, tb, hp', hlb, ηN, hBN, -, hR⟩ :=
    nat_value.{u + 1} henv hwf hview henv' hwf' hview' hpre' hbodies he hty he' hty' hfrag' hrun'
      hev hev' hfo' hv' hNat
  refine ⟨lenv, tb, hp', hlb, ηN, hBN, fun H hM => ?_⟩
  obtain ⟨k, A, eA, hty, -, -, hx⟩ := hR _ H hM
  exact ⟨k, A, eA, hty, by rw [hx, LM.CL.cl_value_interface hcl hp hr hobs]⟩

end LM.Init

end
