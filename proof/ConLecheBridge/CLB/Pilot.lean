import CLB.Rules.Struct

open Metalean.OldSet

/-!
# The pilot derivations and the fundamental lemma

`PDer E Γ e₁ e₂ t` is the pilot's fragment of Metalean's `Defeq` (`Metalean/Typing/Defs.lean`):
the same rules with the same premises, the rules of the pilot only, and a side condition where the
pilot's relation needs one (a small domain, a small result type; `Small`). `PDer.toDefeq` embeds
it in `Defeq`, rule by rule. `fundamental` is the fundamental lemma, by induction on the
derivation, one rule lemma per case (`Rules/*`).

The inductive-type rules of the fragment are those of `Nat` and of a structure (`natInd`,
`natCtor`, `natRec`, `structInd`, `structCtor`, `structRec`, `etaStruct`). Their lemmas use the
two models' interpretations of those types, given by the hypothesis `IndHeads`
(`Rules/Nat.lean`, `Rules/Struct.lean`). The hypothesis `SigRel` relates the constants
(`hconst`) and the definitions' values (`hdefm` for Metalean's model, `hdefc` for con-leche's).
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u v

variable {V : Type v} [ConLeche.SetTheory V] {ζ : Sigs}

/-- **The pilot derivations**: a fragment of Metalean's `Defeq`. -/
inductive PDer (E : Env ζ) (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop) :
    {n : Nat} → Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop
  | var {n} {Γ : Ctx ζ 0 0 n} {v : Var n} {l} :
      PDer E si Γ (Γ.get v) (Γ.get v) (.sort l) → PDer E si Γ (.var v) (.var v) (Γ.get v)
  | symm {n} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t} : (Small si e₂ → Small si e₁) →
      PDer E si Γ e₁ e₂ t → PDer E si Γ e₂ e₁ t
  | trans {n} {Γ : Ctx ζ 0 0 n} {e₁ e₂ e₃ t} :
      PDer E si Γ e₁ e₂ t → PDer E si Γ e₂ e₃ t → PDer E si Γ e₁ e₃ t
  | sortDF {n} {Γ : Ctx ζ 0 0 n} {l} : PDer E si Γ (.sort l) (.sort l) (.sort (.succ l))
  | constDF {n nlevels kind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nlevels)} {ls l} :
      Small si ((E.get η).constType{ls}) →
      PDer E si Γ ((E.get η).constType{ls}.wkClosed) ((E.get η).constType{ls}.wkClosed) (.sort l) →
      PDer E si Γ (.const η ls) (.const η ls) ((E.get η).constType{ls}.wkClosed)
  | appDF {n} {Γ : Ctx ζ 0 0 n} {l₁ l₂ f₁ f₂ a₁ a₂ t t'} :
      NotLam f₁ ∧ NotLam f₂ ∧ NotLam a₁ →
      (Small si t ∨ ((∃ l, t = .sort l) ∧ Small si a₁)) →
      PDer E si Γ t t (.sort l₁) → PDer E si (Γ.snoc t) t' t' (.sort l₂) →
      PDer E si Γ f₁ f₂ (.forallE t t') → PDer E si Γ a₁ a₂ t →
      PDer E si Γ (t'.inst a₁) (t'.inst a₂) (.sort l₂) →
      PDer E si Γ (.app f₁ a₁) (.app f₂ a₂) (t'.inst a₁)
  | lamDF {n} {Γ : Ctx ζ 0 0 n} {l₁ l₂ t₁ t₂ e₁' e₂' t'} : Small si t₁ →
      PDer E si Γ t₁ t₂ (.sort l₁) → PDer E si (Γ.snoc t₁) t' t' (.sort l₂) →
      PDer E si (Γ.snoc t₂) t' t' (.sort l₂) → PDer E si (Γ.snoc t₁) e₁' e₂' t' →
      PDer E si (Γ.snoc t₂) e₁' e₂' t' →
      PDer E si Γ (.lam t₁ e₁') (.lam t₂ e₂') (.forallE t₁ t')
  | forallEDF {n} {Γ : Ctx ζ 0 0 n} {l₁ l₂ t₁ t₂ t₁' t₂'} : Small si t₁ →
      PDer E si Γ t₁ t₂ (.sort l₁) → PDer E si (Γ.snoc t₁) t₁' t₂' (.sort l₂) →
      PDer E si (Γ.snoc t₂) t₁' t₂' (.sort l₂) →
      PDer E si Γ (.forallE t₁ t₁') (.forallE t₂ t₂') (.sort (.imax l₁ l₂))
  | defeqDF {n} {Γ : Ctx ζ 0 0 n} {l e₁ e₂ t₁ t₂} :
      PDer E si Γ t₁ t₂ (.sort l) → PDer E si Γ e₁ e₂ t₁ → PDer E si Γ e₁ e₂ t₂
  | beta {n} {Γ : Ctx ζ 0 0 n} {l₁ l₂ e t e' t'} : Small si (t'.inst e) →
      PDer E si Γ t t (.sort l₁) → PDer E si (Γ.snoc t) t' t' (.sort l₂) →
      PDer E si (Γ.snoc t) e' e' t' → PDer E si Γ e e t →
      PDer E si Γ (t'.inst e) (t'.inst e) (.sort l₂) →
      PDer E si Γ (e'.inst e) (e'.inst e) (t'.inst e) →
      PDer E si Γ (.app (.lam t e') e) (e'.inst e) (t'.inst e)
  | eta {n} {Γ : Ctx ζ 0 0 n} {l₁ l₂ e t t'} : Small si (.forallE t t') →
      PDer E si Γ t t (.sort l₁) → PDer E si (Γ.snoc t) t' t' (.sort l₂) →
      PDer E si (Γ.snoc t) t.wk t.wk (.sort l₁) →
      PDer E si (Γ.snoc t) e.wk e.wk (.forallE t.wk (t'.wkFrom n)) →
      PDer E si Γ e e (.forallE t t') →
      PDer E si Γ (.lam t (.app e.wk (.var (Fin.last n)))) e (.forallE t t')
  | proofIrrel {n} {Γ : Ctx ζ 0 0 n} {p h₁ h₂} : Small si p →
      PDer E si Γ p p (.sort .zero) → PDer E si Γ h₁ h₁ p → PDer E si Γ h₂ h₂ p →
      PDer E si Γ h₁ h₂ p
  | delta {n nlevels : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const .def nlevels)} {ls u} :
      Small si ((E.get η).constType{ls}.wkClosed (n := n)) →
      PDer E si Γ ((E.get η).constType{ls}.wkClosed) ((E.get η).constType{ls}.wkClosed) (.sort u) →
      PDer E si Γ ((E.get η).defValue{ls}.wkClosed) ((E.get η).defValue{ls}.wkClosed)
        ((E.get η).constType{ls}.wkClosed) →
      PDer E si Γ (.const η ls) ((E.get η).defValue{ls}.wkClosed) ((E.get η).constType{ls}.wkClosed)
  /-- `indDF` at a `Nat` head (no parameter, no index). -/
  | natInd {n} {Γ : Ctx ζ 0 0 n} {ηN : Head ζ (.inductive EraseProof.natSig)} {ls ps₁ ps₂ is₁ is₂} :
      si ηN →
      PDer E si Γ (.ind ηN 0 ls ps₁ is₁) (.ind ηN 0 ls ps₂ is₂) (.sort (E.get ηN).block.level{ls})
  /-- `ctorDF` at a `Nat` head, with Metalean's premises. -/
  | natCtor {n} {Γ : Ctx ζ 0 0 n} {ηN : Head ζ (.inductive EraseProof.natSig)} {c : Fin 2}
      {ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂}
      {fieldLevels : Fin (EraseProof.natSig.ctors 0 c).nfields → Level 0}
      {recFieldLevels : Fin (EraseProof.natSig.ctors 0 c).nrecFields → Level 0} :
      si ηN →
      (∀ p, PDer E si Γ (ps₁ p) (ps₂ p) ((E.get ηN).block.paramType ls ps₁ p)) →
      (∀ f, PDer E si Γ (fds₁ f) (fds₂ f)
        ((((E.get ηN).block.ctors 0 c).ordinary f).type{ls}.subst
          (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
      (∀ f, PDer E si Γ (recFds₁ f) (recFds₂ f)
        ((((E.get ηN).block.ctors 0 c).recursive f).instantiatedType ηN ls ps₁
          (Fin.append ps₁ fds₁))) →
      (∀ f, PDer E si Γ (((E.get ηN).block.ctors 0 c).ordinaryFieldExpr ls ps₁ fds₁ f)
        (((E.get ηN).block.ctors 0 c).ordinaryFieldExpr ls ps₂ fds₂ f) (.sort (fieldLevels f))) →
      (∀ f, PDer E si Γ (((E.get ηN).block.ctors 0 c).recursiveFieldExpr ηN ls ps₁ fds₁ f)
        (((E.get ηN).block.ctors 0 c).recursiveFieldExpr ηN ls ps₂ fds₂ f)
          (.sort (recFieldLevels f))) →
      PDer E si Γ (.ind ηN 0 ls ps₁ (((E.get ηN).block.ctors 0 c).targetIndex ls ps₁ fds₁))
        (.ind ηN 0 ls ps₂ (((E.get ηN).block.ctors 0 c).targetIndex ls ps₂ fds₂))
        (.sort (E.get ηN).block.level{ls}) →
      PDer E si Γ (.ctor ηN 0 c ls ps₁ fds₁ recFds₁) (.ctor ηN 0 c ls ps₂ fds₂ recFds₂)
        (.ind ηN 0 ls ps₁ (((E.get ηN).block.ctors 0 c).targetIndex ls ps₁ fds₁))
  /-- `recrDF` at a `Nat` head and a constant motive `fun _ : Nat => C` (`C` small, typed), with
  Metalean's premises. -/
  | natRec {n} {Γ : Ctx ζ 0 0 n} {ηN : Head ζ (.inductive EraseProof.natSig)} {ls l ps₁ ps₂
      mins₁ mins₂ is₁ is₂ maj₁ maj₂} {C : Expr ζ 0 n} :
      si ηN → Small si C → PDer E si Γ C C (.sort l) →
      (E.get ηN).block.RecAllowed l →
      (∀ p, PDer E si Γ (ps₁ p) (ps₂ p) ((E.get ηN).block.paramType ls ps₁ p)) →
      (∀ s, PDer E si Γ ((fun _ => motC (natTyN ηN) C) s) ((fun _ => motC (natTyN ηN) C) s)
        ((E.get ηN).block.motiveType ηN ls ps₁ l s)) →
      (∀ s c, PDer E si Γ (mins₁ s c) (mins₂ s c)
        ((E.get ηN).block.caseFnType ηN ls ps₁ (fun _ => motC (natTyN ηN) C) s c)) →
      (∀ i, PDer E si Γ (is₁ i) (is₂ i) ((E.get ηN).block.indexType ls 0 ps₁ is₁ i)) →
      PDer E si Γ maj₁ maj₂ (.ind ηN 0 ls ps₁ is₁) →
      PDer E si Γ (Inductive.motiveResult (motC (natTyN ηN) C) is₁ maj₁)
        (Inductive.motiveResult (motC (natTyN ηN) C) is₂ maj₂) (.sort l) →
      PDer E si Γ (.recr ηN 0 ls l ps₁ (fun _ => motC (natTyN ηN) C) mins₁ is₁ maj₁)
        (.recr ηN 0 ls l ps₂ (fun _ => motC (natTyN ηN) C) mins₂ is₂ maj₂)
        (Inductive.motiveResult (motC (natTyN ηN) C) is₁ maj₁)
  /-- `indDF` at a two-field structure head. -/
  | structInd {n} {Γ : Ctx ζ 0 0 n} {ηS : Head ζ (.inductive pairSig)} {ls ps₁ ps₂ is₁ is₂} :
      si ηS →
      PDer E si Γ (.ind ηS 0 ls ps₁ is₁) (.ind ηS 0 ls ps₂ is₂) (.sort (E.get ηS).block.level{ls})
  /-- `ctorDF` at a two-field structure head, with Metalean's premises. -/
  | structCtor {n} {Γ : Ctx ζ 0 0 n} {ηS : Head ζ (.inductive pairSig)}
      {ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂}
      {fieldLevels : Fin 2 → Level 0} {recFieldLevels : Fin 0 → Level 0} :
      si ηS →
      (∀ p, PDer E si Γ (ps₁ p) (ps₂ p) ((E.get ηS).block.paramType ls ps₁ p)) →
      (∀ f, PDer E si Γ (fds₁ f) (fds₂ f)
        ((((E.get ηS).block.ctors 0 0).ordinary f).type{ls}.subst
          (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
      (∀ f, PDer E si Γ (recFds₁ f) (recFds₂ f)
        ((((E.get ηS).block.ctors 0 0).recursive f).instantiatedType ηS ls ps₁
          (Fin.append ps₁ fds₁))) →
      (∀ f, PDer E si Γ (((E.get ηS).block.ctors 0 0).ordinaryFieldExpr ls ps₁ fds₁ f)
        (((E.get ηS).block.ctors 0 0).ordinaryFieldExpr ls ps₂ fds₂ f) (.sort (fieldLevels f))) →
      (∀ f, PDer E si Γ (((E.get ηS).block.ctors 0 0).recursiveFieldExpr ηS ls ps₁ fds₁ f)
        (((E.get ηS).block.ctors 0 0).recursiveFieldExpr ηS ls ps₂ fds₂ f)
          (.sort (recFieldLevels f))) →
      PDer E si Γ (.ind ηS 0 ls ps₁ (((E.get ηS).block.ctors 0 0).targetIndex ls ps₁ fds₁))
        (.ind ηS 0 ls ps₂ (((E.get ηS).block.ctors 0 0).targetIndex ls ps₂ fds₂))
        (.sort (E.get ηS).block.level{ls}) →
      PDer E si Γ (.ctor ηS 0 0 ls ps₁ fds₁ recFds₁) (.ctor ηS 0 0 ls ps₂ fds₂ recFds₂)
        (.ind ηS 0 ls ps₁ (((E.get ηS).block.ctors 0 0).targetIndex ls ps₁ fds₁))
  /-- `recrDF` at a two-field structure head and a constant motive, with Metalean's premises. -/
  | structRec {n} {Γ : Ctx ζ 0 0 n} {ηS : Head ζ (.inductive pairSig)} {ls l ps₁ ps₂
      mins₁ mins₂ is₁ is₂ maj₁ maj₂} {C : Expr ζ 0 n} :
      si ηS → (E.get ηS).block.RecAllowed l →
      (∀ p, PDer E si Γ (ps₁ p) (ps₂ p) ((E.get ηS).block.paramType ls ps₁ p)) →
      (∀ s, PDer E si Γ ((fun _ => motC (pairTy ηS) C) s) ((fun _ => motC (pairTy ηS) C) s)
        ((E.get ηS).block.motiveType ηS ls ps₁ l s)) →
      (∀ s c, PDer E si Γ (mins₁ s c) (mins₂ s c)
        ((E.get ηS).block.caseFnType ηS ls ps₁ (fun _ => motC (pairTy ηS) C) s c)) →
      (∀ i, PDer E si Γ (is₁ i) (is₂ i) ((E.get ηS).block.indexType ls 0 ps₁ is₁ i)) →
      PDer E si Γ maj₁ maj₂ (.ind ηS 0 ls ps₁ is₁) →
      PDer E si Γ (Inductive.motiveResult (motC (pairTy ηS) C) is₁ maj₁)
        (Inductive.motiveResult (motC (pairTy ηS) C) is₂ maj₂) (.sort l) →
      PDer E si Γ (.recr ηS 0 ls l ps₁ (fun _ => motC (pairTy ηS) C) mins₁ is₁ maj₁)
        (.recr ηS 0 ls l ps₂ (fun _ => motC (pairTy ηS) C) mins₂ is₂ maj₂)
        (Inductive.motiveResult (motC (pairTy ηS) C) is₁ maj₁)
  /-- `etaStruct` at a two-field structure head, with Metalean's premises. -/
  | etaStruct {n} {Γ : Ctx ζ 0 0 n} {ηS : Head ζ (.inductive pairSig)} {ls ps is maj}
      (h : (E.get ηS).block.IsStructure 0 0) :
      si ηS →
      (∀ p, PDer E si Γ (ps p) (ps p) ((E.get ηS).block.paramType ls ps p)) →
      PDer E si Γ maj maj (.ind ηS 0 ls ps is) →
      PDer E si Γ (h.rebuildTerm ηS ls ps maj) (h.rebuildTerm ηS ls ps maj) (.ind ηS 0 ls ps is) →
      PDer E si Γ (h.rebuildTerm ηS ls ps maj) maj (.ind ηS 0 ls ps is)

/-- **The pilot derivations are Metalean derivations.** -/
theorem PDer.toDefeq {E : Env ζ} {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop} {n : Nat}
    {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n} (h : PDer E si Γ e₁ e₂ t) : E[Γ] ⊢ e₁ ≡ e₂ : t := by
  induction h with
  | var _ ih => exact .var ih
  | symm _ _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | constDF _ _ ih => exact .constDF ih
  | appDF _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ => exact .appDF ih₁ ih₂ ih₃ ih₄ ih₅
  | lamDF _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ => exact .lamDF ih₁ ih₂ ih₃ ih₄ ih₅
  | forallEDF _ _ _ _ ih₁ ih₂ ih₃ => exact .forallEDF ih₁ ih₂ ih₃
  | defeqDF _ _ ih₁ ih₂ => exact .defeqDF ih₁ ih₂
  | beta _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ => exact .beta ih₁ ih₂ ih₃ ih₄ ih₅ ih₆
  | eta _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ => exact .eta ih₁ ih₂ ih₃ ih₄ ih₅
  | proofIrrel _ _ _ _ ih₁ ih₂ ih₃ => exact .proofIrrel ih₁ ih₂ ih₃
  | delta _ _ _ ih₁ ih₂ => exact .delta ih₁ ih₂
  | natInd _ => exact .indDF (fun p => p.elim0) (fun i => i.elim0)
  | natCtor _ _ _ _ _ _ _ ihps ihfds ihrec ihof ihrf ihind =>
    exact .ctorDF ihps ihfds ihrec ihof ihrf ihind
  | natRec _ _ _ hra _ _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj ihres =>
    exact .recrDF hra ihps ihms ihmins ihis ihmaj ihres
  | structRec _ hra _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj ihres =>
    exact .recrDF hra ihps ihms ihmins ihis ihmaj ihres
  | etaStruct h _ _ _ _ ihps ihmaj ihreb => exact .etaStruct h ihps ihmaj ihreb
  | structInd _ => exact .indDF (fun p => p.elim0) (fun i => i.elim0)
  | structCtor _ _ _ _ _ _ _ ihps ihfds ihrec ihof ihrf ihind =>
    exact .ctorDF ihps ihfds ihrec ihof ihrf ihind

/-- **The displayed model's interpretation of the signature**: the constants' two values are
related at their types when these are small (a constant at a type whose relation is not one-to-one,
such as a choice operator `∀ α : Sort u, Nonempty α → α`, need not have a related value), and a
definition's values are its body's. -/
structure SigRel (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u}) (A : CAtoms V ζ) (D : DAtoms.{u} V ζ)
    (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop) : Prop where
  hconst : ∀ {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels))
    (ls : Fin nlevels → Level 0), Small si ((E.get η).constType{ls}) →
    rel ε A D (Fin.elim0 : Fin 0 → Slot.{u} V) ((E.get η).constType{ls})
      (ε (.const η ls)) (A.const η fun i => lev (ls i))
  hdefm : ∀ {nlevels : Nat} (η : Head ζ (.const .def nlevels)) (ls : Fin nlevels → Level 0),
    ε (.const η ls) = Expr.denote ε ν₀ ![] ((E.get η).defValue{ls})
  hdefc : ∀ {nlevels : Nat} (η : Head ζ (.const .def nlevels)) (ls : Fin nlevels → Level 0),
    A.const η (fun i => lev (ls i)) = cden A ![] ((E.get η).defValue{ls})

/-- **The fundamental lemma** on the pilot derivations. -/
theorem fundamental {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} {A : CAtoms V ζ} {D : DAtoms.{u} V ζ}
    {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop} (hsig : SigRel E ε A D si)
    (hnat : IndHeads ε A D E si) {n : Nat}
    {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n} (h : PDer E si Γ e₁ e₂ t) :
    Valid ε A D si Γ e₁ e₂ t := by
  induction h with
  | var _ _ => exact valid_var ε A D _ _
  | symm hs _ ih => exact valid_symm ε A D _ hs ih
  | trans _ _ ih₁ ih₂ => exact valid_trans ε A D _ ih₁ ih₂
  | sortDF => exact valid_sort ε A D _ _
  | constDF hs _ _ => exact valid_const ε A D _ _ _ (hsig.hconst _ _ hs)
  | appDF hl hs _ _ _ _ _ iht _ ihf iha _ => exact valid_app ε A D _ hl hs iht ihf iha
  | lamDF hs _ _ _ _ _ iht iht' _ ihe _ => exact valid_lam ε A D _ hs iht iht' ihe
  | forallEDF hs _ _ _ iht ihb _ => exact valid_forallE ε A D _ hs iht ihb
  | defeqDF _ _ iht ihe => exact valid_defeq ε A D _ iht ihe
  | beta hs _ _ _ _ _ _ _ _ _ ihe ihti ihei => exact valid_beta ε A D _ hs ihe ihti ihei
  | eta hs _ _ _ _ _ iht iht' _ _ ihe =>
    exact valid_eta ε A D _ hs iht iht' (valid_forallE ε A D _ hs.1 iht iht') ihe
  | proofIrrel hs _ _ _ ihp ih₁ ih₂ => exact valid_proofIrrel ε A D _ hs ihp ih₁ ih₂
  | delta hs _ _ ihT ihv =>
    exact valid_delta ε A D _ _ _ hs (hsig.hdefm _ _) (hsig.hdefc _ _) ihv ihT
  | natInd hs => exact valid_natInd ε A D _ (hnat.nat _ hs)
  | natCtor hs _ _ _ _ _ _ _ _ ihrec _ _ _ => exact valid_natCtor ε A D _ (hnat.nat _ hs) ihrec
  | natRec hs hsC _ _ _ _ _ _ _ _ ihC _ ihms ihmins _ ihmaj _ =>
    exact valid_natRec ε A D _ (hnat.nat _ hs) (hnat.recr _ hs) hsC ihC (ihms 0) ihmaj ihmins
  | structRec hs _ _ _ _ _ _ _ _ ihms ihmins _ ihmaj _ =>
    obtain ⟨T, ⟨h⟩, hR, -⟩ := hnat.struct _ hs
    exact valid_structRec ε A D _ h hR (ihms 0) ihmaj ihmins
  | etaStruct hst hs _ _ _ _ ihmaj _ =>
    obtain ⟨T, ⟨h⟩, -, hP⟩ := hnat.struct _ hs
    exact valid_etaStruct _ h hP hst ihmaj
  | structInd hs =>
    obtain ⟨T, ⟨h⟩, -, -⟩ := hnat.struct _ hs
    exact valid_structInd ε A D _ h
  | structCtor hs _ _ _ _ _ _ _ ihfds _ _ _ _ =>
    obtain ⟨T, ⟨h⟩, -, -⟩ := hnat.struct _ hs
    exact valid_structCtor ε A D _ h ihfds

end CLB
