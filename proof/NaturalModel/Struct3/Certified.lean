import NaturalModel.Struct3.ConstHead
import NaturalModel.Struct3.OracleAll

set_option autoImplicit false

/-!
# Environments with certificates for a class of heads

`Certd S Q Ind E H Ep C`: `E` is well-formed, `H` is a model of it, the erasure `Ep` is closed and
every head in the class `C` has a certificate (`HeadOCc`). Heads outside `C` may occur in `E`
without a realizer (`Classical.choice`, a constant whose body uses it, a block without a
certificate): a program may use them where the erasure does not visit them (proofs, types).

* `Certd.openCasesX`: `OpenCasesX` for every `A` that allows heads in `C` only;
* `Certd.real`, `Certd.vdecide`: the fundamental theorem at closed terms and the meta-theorem, at
  every correct oracle, for every typed term: `let` and quotients included (no `InFrag`);
* the extensions, each by one entry: `snocCert` (a head with a certificate), `snocBlocked` (any
  entry, its head outside `C`), `snocQuot`, `snocQuotSound`, `snocProp` (a constant whose type is a
  proposition), `snocArity` (an opaque type former), `snocOpaque`, `snocDef` (a constant realised by
  the erasure of its body).
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof CategoryTheory
open NaturalModel.SetModel.Real (RParams ErParams Ev)
open NaturalModel.Struct3.SK.GP (HeadOCc headOCc_there headOCc_of_headOC vdecide_structX)
open NaturalModel.Struct3.PropAx (EpSnoc erExtendsP_EpSnoc EpSnoc_closed quotSoundType_prop
  models_snoc_quotSound)

universe u

/-! ## Heads outside the allowed ones -/

/-- `A` allows some use of the head `θ`. -/
def Allow.head {ζ : Sigs} (A : Allow ζ) : {sig : Sig} → Head ζ sig → Prop
  | .const _ _, η => A.const η
  | .inductive _, η => A.ctor η ∨ A.recr η
  | .quot, η => A.quot η

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ))

/-- **A head of any kind that the program uses at proofs only** needs no realizer. -/
theorem oCAt_blocked {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ}
    {pf : ProofOracle ζ} {A : Allow ζ} (hE : EnvWF E) (HS : HeadSound E M H ν0)
    (hpf : OracleOK E pf) {sig : Sig} {θ : Head ζ sig} (hA : ¬ A.head θ) :
    OCAt S E H Ep pf A θ := by
  cases sig with
  | const kind nl => exact oCAt_const_blocked S hE HS hpf hA
  | «inductive» ι =>
    refine ⟨?_, ?_⟩
    · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _ _ _
      exact oc_ctor_none_at hE HS hpf (fun h => hA (.inl h)) hd
    · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
        hres _ _ _ _ _
      exact oc_recr_none_at hE HS hpf (fun h => hA (.inr h))
        (Defeq.recrDF hal hps hms hmins his hmaj hres)
  | quot =>
    refine ⟨?_, ?_⟩
    · intro n Γ l α₁ α₂ r₁ r₂ a₁ a₂ hα hr ha _ _ hΓ
      have hd := Defeq.quotMkDF (η := θ) hα hr ha
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;> rcases hu with hp | ⟨h, -⟩
      · exact real_pf hE HS hpf hΓ hd.left hp
      · exact absurd h hA
      · exact real_pf hE HS hpf hΓ hd.right hp
      · exact absurd h hA
    · intro n Γ l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ hα hr hβ hf hh ha _ _ _ hΓ
      have hd := Defeq.quotLiftDF (η := θ) hα hr hβ hf hh ha
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;> rcases hu with hp | ⟨h, -⟩
      · exact real_pf hE HS hpf hΓ hd.left hp
      · exact absurd h hA
      · exact real_pf hE HS hpf hΓ hd.right hp
      · exact absurd h hA

/-! ## Certified environments -/

/-- A class of heads of `ζ`. -/
abbrev HeadClass (ζ : Sigs) : Type := (sig : Sig) → Head ζ sig → Prop

/-- The class `C` on the old heads, `p` at the new one. -/
def HeadClass.snoc {ζ : Sigs} {sig₀ : Sig} (C : HeadClass ζ) (p : Prop) :
    HeadClass (ζ.snoc sig₀) :=
  fun _ η => match η.unstep with
    | some η' => C _ η'
    | none => p

/-- **An environment with a model, a closed erasure and certificates of the heads in `C`.** -/
structure Certd (Q : QuotModel M) (Ind : IndInterp M) {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M)
    (Ep : ErParams ζ) (C : HeadClass ζ) : Prop where
  wf : EnvWF E
  model : Models Q Ind E H
  closed : Ep.Closed
  cert : ∀ {sig : Sig} (θ : Head ζ sig), C sig θ → HeadOCc S E H Ep θ

namespace Certd

variable {S} {Q : QuotModel M} {Ind : IndInterp M} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}
  {Ep : ErParams ζ} {C : HeadClass ζ}

theorem sound (h : Certd S Q Ind E H Ep C) {ℓ : Nat} (ν : Param ℓ → Nat) : HeadSound E M H ν :=
  headSound_of_ok h.wf (h.model.ok h.wf) ν

/-- **`OpenCasesX`** for every `A` that allows heads of the class only. -/
theorem openCasesX (h : Certd S Q Ind E H Ep C) (A : Allow ζ)
    (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) :
    OpenCasesX E H S Ep (canonPf E) A :=
  openCasesX_of_OCAt S E H Ep _ A fun {sig} θ => by
    by_cases hθ : A.head θ
    · exact h.cert θ (hA sig θ hθ) E H Ep A (𝟙 E.as) (HeadSem.ExtendsP.refl H) (ErExtendsP.refl Ep)
        h.closed h.wf (h.sound ν0)
    · exact oCAt_blocked S h.wf (h.sound ν0) (canonPf_ok h.wf) hθ

/-- **Every typed closed term that uses allowed heads is realised by its erasure**, at every
correct oracle. -/
theorem real (h : Certd S Q Ind E H Ep C) {A : Allow ζ}
    (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) {b T : Expr ζ 0 0} (hb : E[.nil] ⊢ b : T) (hu : Uses pf A Ctx.nil b) :
    Comp S (M.decode (den E M H ν0 .nil T Fin.elim0)) (den E M H ν0 .nil b Fin.elim0)
      (erS Ep pf Ctx.nil b) := by
  have hu' := (uses_agree_all h.wf hpf (canonPf_ok h.wf) A Ctx.nil b .nil hb).1 hu
  have R := (((real_fundamentalX h.wf (h.sound ν0) (canonPf_ok h.wf) h.closed (h.openCasesX A hA)
    hb) .nil).1 hu') Fin.elim0 List.nil rfl
  rw [erS_agree_all h.wf hpf (canonPf_ok h.wf) Ep Ctx.nil b .nil hb]
  exact R

/-- **The meta-theorem** for every typed term, at every correct oracle: the run of the erasure
determines the denotation. No condition on `let` or quotients. -/
theorem vdecide (h : Certd S Q Ind E H Ep C) {A : Allow ζ}
    (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB)
    (hu : Uses pf A Ctx.nil t) {vtrue : LBTerm}
    (hfo : ∀ o, S.RelO (M.decode (den E M H ν0 Ctx.nil tB Fin.elim0)) o vtrue →
      o = den E M H ν0 Ctx.nil ttrue Fin.elim0)
    (hev : Ev ρ (erS Ep pf Ctx.nil t) vtrue) :
    den E M H ν0 Ctx.nil t Fin.elim0 = den E M H ν0 Ctx.nil ttrue Fin.elim0 :=
  hfo _ ((h.real hA hpf hty hu).2 _ hev).2

/-- A smaller class. -/
theorem mono (h : Certd S Q Ind E H Ep C) {C' : HeadClass ζ} (hC : ∀ sig θ, C' sig θ → C sig θ) :
    Certd S Q Ind E H Ep C' :=
  ⟨h.wf, h.model, h.closed, fun θ hθ => h.cert θ (hC _ θ hθ)⟩

/-! ### Extension by one entry -/

section snoc

variable {sig₀ : Sig} {entry : Entry ζ sig₀} {v : SigSem M sig₀} {Ep' : ErParams (ζ.snoc sig₀)}

/-- **An entry whose head has a certificate**, when `p` holds. -/
theorem snocCert (h : Certd S Q Ind E H Ep C) (hE' : EnvWF (E.snoc entry))
    (hM' : Models Q Ind (E.snoc entry) (H.snoc v))
    (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep') (hc : Ep'.Closed) {p : Prop}
    (hOC : p → HeadOCc S (E.snoc entry) (H.snoc v) Ep' Head.here) :
    Certd S Q Ind (E.snoc entry) (H.snoc v) Ep' (C.snoc p) := by
  refine ⟨hE', hM', hc, fun θ hθ => ?_⟩
  cases θ with
  | here => exact hOC hθ
  | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) hext (h.cert θ hθ)

/-- **Any entry, its head outside the class.** -/
theorem snocBlocked (h : Certd S Q Ind E H Ep C) (hE' : EnvWF (E.snoc entry))
    (hM' : Models Q Ind (E.snoc entry) (H.snoc v))
    (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep') (hc : Ep'.Closed) :
    Certd S Q Ind (E.snoc entry) (H.snoc v) Ep' (C.snoc False) :=
  h.snocCert hE' hM' hext hc False.elim

end snoc

/-- **Quotients.** -/
theorem snocQuot (h : Certd S Q Ind E H Ep C) (hQ : QuotRel S Q)
    {ηeq : Head ζ (.inductive Eq.sig)} (heq : (E.get ηeq).block = Eq.block) :
    Certd S Q Ind (E.snoc (.quot ηeq)) (H.snoc Q.quotSem) (EpSnoc Ep .box) (C.snoc True) :=
  have hE' : EnvWF (E.snoc (.quot ηeq)) := .snoc h.wf (.quot heq)
  h.snocCert hE' h.model.quot (erExtendsP_EpSnoc _ _ _)
    (EpSnoc_closed h.closed rfl fun _ _ _ _ _ _ => rfl)
    fun _ => headOCc_of_headOC (headOC_quot_of_models S hQ hE' h.model.quot _)

section const

variable {nl : Nat}

/-- **A constant with a realizer** of its head value. -/
theorem snocConst (h : Certd S Q Ind E H Ep C) {kind : ConstKind}
    {entry : Entry ζ (.const kind nl)} {v : SigSem M (.const kind nl)}
    (hE' : EnvWF (E.snoc entry)) (hM' : Models Q Ind (E.snoc entry) (H.snoc v)) {t : LBTerm}
    (ht : closedn 0 t = true)
    (hD : ConstRealC S (E.snoc entry) (H.snoc v) (EpSnoc Ep t) .here) :
    Certd S Q Ind (E.snoc entry) (H.snoc v) (EpSnoc Ep t) (C.snoc True) :=
  h.snocCert hE' hM' (erExtendsP_EpSnoc _ _ _)
    (EpSnoc_closed h.closed ht fun _ _ _ _ _ _ => rfl)
    fun _ => headOCc_of_headOC (headOC_constC S hE' ht hD)

/-- **A constant of any kind whose type is a proposition** (axioms, opaque proofs, theorems): it is
erased to `□`. Its body, if any, is not restricted. -/
theorem snocProp (h : Certd S Q Ind E H Ep C) {kind : ConstKind}
    {entry : Entry ζ (.const kind nl)} {v : SigSem M (.const kind nl)}
    (hE' : EnvWF (E.snoc entry)) (hM' : Models Q Ind (E.snoc entry) (H.snoc v))
    (hprop : ∀ ls : Fin nl → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧
      E[.nil] ⊢ entry.constType{ls} : .sort l) :
    Certd S Q Ind (E.snoc entry) (H.snoc v) (EpSnoc Ep .box) (C.snoc True) := by
  refine h.snocConst hE' hM' rfl (constRealC_snoc S hE' v fun ls u hT hu => ?_)
  obtain ⟨l, hl, h0⟩ := hprop ls
  exact absurd (TypeEq.sort_inj h.wf .nil (Defeq.uniqTy h.wf .nil hT h0) ▸ hl) hu

/-- **`Quot.sound`.** -/
theorem snocQuotSound (h : Certd S Q Ind E H Ep C) {ηeq : Head ζ (.inductive Eq.sig)}
    {ηquot : Head ζ .quot} (heq : (E.get ηeq).block = Eq.block) :
    Certd S Q Ind (E.snoc (.axiom (quotSoundType ηeq ηquot)))
      (H.snoc (sig := .const .axiom 1) fun _ => none) (EpSnoc Ep .box) (C.snoc True) :=
  h.snocProp (.snoc h.wf (.axiom (quotSoundType_isType heq)))
    (models_snoc_quotSound h.model h.wf heq) (quotSoundType_prop heq)

/-- **A type former of any kind** (an opaque type, a parameter of a program that is a type), its
type convertible to an arity: it is erased to `□`. -/
theorem snocArity (h : Certd S Q Ind E H Ep C) {kind : ConstKind}
    {entry : Entry ζ (.const kind nl)} {v : SigSem M (.const kind nl)}
    (hE' : EnvWF (E.snoc entry)) (hM' : Models Q Ind (E.snoc entry) (H.snoc v))
    (har : ∀ ls : Fin nl → Level 0, ∃ (T : Expr (ζ.snoc (.const kind nl)) 0 0) (l : Level 0),
      Arity T ∧ (E.snoc entry)[.nil] ⊢
        ((E.snoc entry).get (Head.here : Head (ζ.snoc (.const kind nl)) _)).constType{ls} ≡ T :
          .sort l) :
    Certd S Q Ind (E.snoc entry) (H.snoc v) (EpSnoc Ep .box) (C.snoc True) :=
  h.snocConst hE' hM' rfl
    (constRealC_of_arity S hE' (headSound_of_ok hE' (hM'.ok hE') ν0) rfl har)

/-- A constant with body `b` that uses allowed heads and erases to `t` at every universe argument
where its type is no proposition: `t` realises the value of `b`. -/
theorem constRealC_body (h : Certd S Q Ind E H Ep C) {kind : ConstKind}
    {entry : Entry ζ (.const kind nl)} (hE' : EnvWF (E.snoc entry)) {b : Expr ζ nl 0}
    (hb : E[.nil] ⊢ b : entry.constType) {A : Allow ζ}
    (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) {t : LBTerm}
    (ht : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ entry.constType{ls} : .sort u →
      u.eval ν0 ≠ 0 → Uses pf A Ctx.nil (b{ls}) ∧ erS Ep pf Ctx.nil (b{ls}) = t) :
    ConstRealC S (E.snoc entry) (H.snoc (sig := .const kind nl) (defSem E M H b))
      (EpSnoc Ep t) .here := by
  refine constRealC_snoc S hE' _ fun ls u hT hu => ?_
  obtain ⟨hU, her⟩ := ht ls u hT hu
  have R := h.real hA hpf (hb.instLevel ls) hU
  have e : den E M H ν0 .nil (b{ls}) Fin.elim0 = defSem E M H b fun i => (ls i).eval ν0 :=
    den_instLevel M H ls ν0 h.wf (Γ := .nil) .nil hb Fin.elim0
  rw [her, e] at R
  exact R

/-- **An opaque constant** realised by the erasure `t` of its body `b`: `let`, quotients and every
head of the class may occur in `b`. -/
theorem snocOpaque (h : Certd S Q Ind E H Ep C) {T b : Expr ζ nl 0} (hb : E[.nil] ⊢ b : T)
    {A : Allow ζ} (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) {t : LBTerm} (hcl : closedn 0 t = true)
    (ht : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ T{ls} : .sort u →
      u.eval ν0 ≠ 0 → Uses pf A Ctx.nil (b{ls}) ∧ erS Ep pf Ctx.nil (b{ls}) = t) :
    Certd S Q Ind (E.snoc (.opaque T)) (H.snoc (sig := .const .opaque nl) (defSem E M H b))
      (EpSnoc Ep t) (C.snoc True) :=
  have hE' : EnvWF (E.snoc (.opaque T)) := .snoc h.wf (.opaque hb hb.regular)
  h.snocConst hE' (models_snoc_opaque h.model h.wf hb) hcl
    (h.constRealC_body (entry := .opaque T) hE' hb hA hpf ht)

/-- **A definition** realised by the erasure `t` of its body `b`. `let` and quotients may occur in
`b`; the erasure has to be the same `t` at all universe arguments where the type is no proposition
(`ht`). `fun (α : Sort u) (x : α) (γ : Type) (f : α → γ) => f x` has no such `t`: `x` is erased at
`u = 0` only. -/
theorem snocDef (h : Certd S Q Ind E H Ep C) {T b : Expr ζ nl 0}
    (hE' : EnvWF (E.snoc (.def T b))) {A : Allow ζ}
    (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) {t : LBTerm} (hcl : closedn 0 t = true)
    (ht : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ T{ls} : .sort u →
      u.eval ν0 ≠ 0 → Uses pf A Ctx.nil (b{ls}) ∧ erS Ep pf Ctx.nil (b{ls}) = t) :
    Certd S Q Ind (E.snoc (.def T b)) (H.snoc (sig := .const .def nl) (defSem E M H b))
      (EpSnoc Ep t) (C.snoc True) :=
  h.snocConst hE' h.model.defn hcl
    (h.constRealC_body (entry := .def T b) hE' (entryWF_of_snoc hE').value hA hpf ht)

end const

end Certd

end NaturalModel.Struct3
