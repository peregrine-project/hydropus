import NaturalModel.Struct3.MultiBlock
import NaturalModel.Struct3.Certified

set_option autoImplicit false

/-!
# Quotients, `let`, opaque constants in the assembly

`Asm` (`MultiBlock.lean`) is an environment declared entry by entry. `Asm.certd`: every assembled
environment is a certified environment (`Certd`) with all heads in the class. `Asm.ofCertd`: every
one-entry extension of an assembled environment that is certified at its new head is assembled. With them:

* `Asm.snocQuot`, `Asm.snocQuotSound`, `Asm.snocProp`, `Asm.snocArity`, `Asm.snocOpaque`,
  `Asm.snocDefAll`: the assembly rules for quotients, `Quot.sound`, constants whose type is a
  proposition, opaque types and type formers, opaque constants with a body, and definitions with
  no `InFrag` for the body (it needs one erasure at all universe arguments);
* `vdecide_asm_all`: `vdecide_asm` without `InFrag`: the program may contain `let` and quotients.
-/

namespace NaturalModel.Struct3.Multi

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Ev)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.PropAx

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ρ : RParams} {L : List (GBlk ρ)}

/-- Every head. -/
abbrev allHeads (ζ : Sigs) : HeadClass ζ := fun _ _ => True

/-- The certified environments over the interpretation of blocks of `Asm`. -/
abbrev CertdL (L : List (GBlk ρ)) {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρ))
    (Ep : ErParams ζ) (C : HeadClass ζ) : Prop :=
  Certd (SR hm hi ρ) (QL hm hi ρ) (IndL hm hi L) E H Ep C

section

variable {hm hi} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ}

/-- **An assembled environment is certified at every head.** -/
theorem Asm.certd (hL : LOK L) (hB : BEnv ρ) (hA : Asm hm hi L E H Ep) :
    CertdL hm hi L E H Ep (allHeads ζ) :=
  have h := hA.inv hm hi hL hB
  ⟨h.1, h.2.1, h.2.2.1, fun θ _ => h.2.2.2 θ⟩

/-- **A certified extension of an assembled environment by one entry is assembled.** -/
theorem Asm.ofCertd (hA : Asm hm hi L E H Ep) {sig : Sig} {entry : Entry ζ sig}
    {v : SigSem (MR hm hi ρ) sig} {Ep' : ErParams (ζ.snoc sig)}
    (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep')
    (h : CertdL hm hi L (E.snoc entry) (H.snoc v) Ep' ((allHeads ζ).snoc True)) :
    Asm hm hi L (E.snoc entry) (H.snoc v) Ep' :=
  .cert hA h.wf h.model hext h.closed (h.cert Head.here trivial)

variable (hL : LOK L) (hB : BEnv ρ) (hA : Asm hm hi L E H Ep)
include hL hB hA

/-- **Quotients** in the assembly. -/
theorem Asm.snocQuot {ηeq : Head ζ (.inductive Eq.sig)} (heq : (E.get ηeq).block = Eq.block) :
    Asm hm hi L (E.snoc (.quot ηeq)) (H.snoc (QL hm hi ρ).quotSem) (EpSnoc Ep .box) :=
  hA.ofCertd (erExtendsP_EpSnoc _ _ _) ((hA.certd hL hB).snocQuot (quotRel_tower hm hi _) heq)

/-- **`Quot.sound`** in the assembly. -/
theorem Asm.snocQuotSound {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .quot}
    (heq : (E.get ηeq).block = Eq.block) :
    Asm hm hi L (E.snoc (.axiom (quotSoundType ηeq ηquot)))
      (H.snoc (sig := .const .axiom 1) fun _ => none) (EpSnoc Ep .box) :=
  hA.ofCertd (erExtendsP_EpSnoc _ _ _) ((hA.certd hL hB).snocQuotSound heq)

section const

variable {nl : Nat}

/-- **A constant whose type is a proposition**: an axiom, an opaque proof, a theorem. -/
theorem Asm.snocProp {kind : ConstKind} {entry : Entry ζ (.const kind nl)}
    {v : SigSem (MR hm hi ρ) (.const kind nl)} (hE' : EnvWF (E.snoc entry))
    (hM' : Models (QL hm hi ρ) (IndL hm hi L) (E.snoc entry) (H.snoc v))
    (hprop : ∀ ls : Fin nl → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧
      E[.nil] ⊢ entry.constType{ls} : .sort l) :
    Asm hm hi L (E.snoc entry) (H.snoc v) (EpSnoc Ep .box) :=
  hA.ofCertd (erExtendsP_EpSnoc _ _ _) ((hA.certd hL hB).snocProp hE' hM' hprop)

/-- **An opaque type or type former**, used as a type argument. -/
theorem Asm.snocArity {kind : ConstKind} {entry : Entry ζ (.const kind nl)}
    {v : SigSem (MR hm hi ρ) (.const kind nl)} (hE' : EnvWF (E.snoc entry))
    (hM' : Models (QL hm hi ρ) (IndL hm hi L) (E.snoc entry) (H.snoc v))
    (har : ∀ ls : Fin nl → Level 0, ∃ (T : Expr (ζ.snoc (.const kind nl)) 0 0) (l : Level 0),
      Arity T ∧ (E.snoc entry)[.nil] ⊢
        ((E.snoc entry).get (Head.here : Head (ζ.snoc (.const kind nl)) _)).constType{ls} ≡ T :
          .sort l) :
    Asm hm hi L (E.snoc entry) (H.snoc v) (EpSnoc Ep .box) :=
  hA.ofCertd (erExtendsP_EpSnoc _ _ _) ((hA.certd hL hB).snocArity hE' hM' har)

/-- **An opaque constant** erased to the erasure `t` of its body. -/
theorem Asm.snocOpaque {T b : Expr ζ nl 0} (hb : E[.nil] ⊢ b : T) (A : Allow ζ)
    {pf : ProofOracle ζ} (hpf : OracleOK E pf) {t : LBTerm} (hcl : closedn 0 t = true)
    (ht : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ T{ls} : .sort u →
      u.eval ν0 ≠ 0 → Uses pf A Ctx.nil (b{ls}) ∧ erS Ep pf Ctx.nil (b{ls}) = t) :
    Asm hm hi L (E.snoc (.opaque T))
      (H.snoc (sig := .const .opaque nl) (defSem E (MR hm hi ρ) H b)) (EpSnoc Ep t) :=
  hA.ofCertd (erExtendsP_EpSnoc _ _ _)
    ((hA.certd hL hB).snocOpaque hb (A := A) (fun _ _ _ => trivial) hpf hcl ht)

/-- **A definition**: `Asm.defnP` without `InFrag`. As there, the body has to have one erasure `t` at
all universe arguments where its type is no proposition (`ht`). -/
theorem Asm.snocDefAll {T b : Expr ζ nl 0} (hE' : EnvWF (E.snoc (.def T b))) (A : Allow ζ)
    {pf : ProofOracle ζ} (hpf : OracleOK E pf) {t : LBTerm} (hcl : closedn 0 t = true)
    (ht : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ T{ls} : .sort u →
      u.eval ν0 ≠ 0 → Uses pf A Ctx.nil (b{ls}) ∧ erS Ep pf Ctx.nil (b{ls}) = t) :
    Asm hm hi L (E.snoc (.def T b))
      (H.snoc (sig := .const .def nl) (defSem E (MR hm hi ρ) H b)) (EpSnoc Ep t) :=
  hA.ofCertd (erExtendsP_EpSnoc _ _ _)
    ((hA.certd hL hB).snocDef hE' (A := A) (fun _ _ _ => trivial) hpf hcl ht)

end const

/-- **`vdecide_asm` without `InFrag`**: the program may contain `let`, `Quot.mk`, `Quot.lift`. -/
theorem vdecide_asm_all (A : Allow ζ) {pf : ProofOracle ζ} (hpf : OracleOK E pf)
    {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hu : Uses pf A Ctx.nil t)
    {vtrue : LBTerm}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o vtrue → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    (hev : Ev ρ (erS Ep pf Ctx.nil t) vtrue) :
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 :=
  (hA.certd hL hB).vdecide (A := A) (fun _ _ _ => trivial) hpf hty hu hfo hev

end

end NaturalModel.Struct3.Multi
