import Asm.Nat.ZR
import NaturalModel.AsmRecr

open Metalean.OldSet

/-!
# Constructors and recursors over `LBEvalD R`

the laws of a block, `ACtor` (`NaturalModel/AsmCtor.lean`) and `ARecr`
(`NaturalModel/AsmRecr.lean`), and the constructor and recursor cases derived from them
(`ar_ctor`, `ar_recr`), over `asmZR ρ R` (`ACtorD`, `ARecrD`, `arR_ctor`, `arR_recr`), copied with
`Ev`/`Final`/`CompF`/`RJ` replaced by `EvR`/`FinalR`/`CompFR`/`RJR`. `asm_fundamentalRK` is
`asm_fundamental_r` over `asmZR ρ R` for environments without quotients (`NoQuot`): the open
cases left are the constants (`AOpenKD`).
-/

namespace AsmNat

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem NaturalModel.Asm
open NaturalModel.SetModel.Real
open LcnfProof.Sim (Realizer)

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

section Laws

variable {ρ : RParams} {R : Realizer} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}

variable (ρ R ε Ep E) in
/-- The constructor laws: strictness of the erased constructor in λ□, and the value relation of
inductive types in the assembly model. -/
structure ACtorD : Prop where
  subst : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s c : Nat) (args σ : List LBTerm),
    substl σ (Ep.ctor η s c args) = Ep.ctor η s c (args.map (substl σ))
  eval : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (args : List LBTerm) (r : LBTerm),
    args.length = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields →
    (EvR ρ R (Ep.ctor η s.val c.val args) r ↔
      ∃ vs, List.Forall₂ (EvR ρ R) args vs ∧ EvR ρ R (Ep.ctor η s.val c.val vs) r)
  value : ∀ {n : Nat} (γ : Fin n → ZFSet.{u}) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n}
    (ws : Fin (ι.ctors s c).nfields → LBTerm) (ws' : Fin (ι.ctors s c).nrecFields → LBTerm),
    (∀ p, ZDefeq (asmZR ρ R) ε ![] γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    (∀ f, ZDefeq (asmZR ρ R) ε ![] γ (fds f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, ZDefeq (asmZR ρ R) ε ![] γ (recFds f) (recFds f) ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    (∀ f, FinalR ρ R (ws f) ∧ closedn 0 (ws f) = true ∧
      RelZ (adenR ρ R ε γ ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) (adenR ρ R ε γ (fds f)) (ws f)) →
    (∀ f, FinalR ρ R (ws' f) ∧ closedn 0 (ws' f) = true ∧
      RelZ (adenR ρ R ε γ ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) (adenR ρ R ε γ (recFds f)) (ws' f)) →
    CompFR ρ R (adenR ρ R ε γ (.ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fds)))
      (adenR ρ R ε γ (.ctor η s c ls ps fds recFds)) (Ep.ctor η s.val c.val (List.ofFn ws ++ List.ofFn ws'))

variable (ρ R ε Ep E) in
/-- The recursor laws. -/
structure ARecrD : Prop where
  subst : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Nat) (ms : List LBTerm) (m : LBTerm)
    (σ : List LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
      substl σ (Ep.recr η s ms m) = Ep.recr η s (ms.map (substl σ)) (substl σ m)
  eval : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Nat) (ms : List LBTerm) (m r : LBTerm),
    (∀ e ∈ ms, closedn 0 e = true) → closedn 0 m = true →
    (EvR ρ R (Ep.recr η s ms m) r ↔
      ∃ vms vm, List.Forall₂ (EvR ρ R) ms vms ∧ EvR ρ R m vm ∧ EvR ρ R (Ep.recr η s vms vm) r)
  value : ∀ {n : Nat} (γ : Fin n → ZFSet.{u}) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (wm : (s : Fin ι.nsorts) → Fin (ι.nctors s) → LBTerm) (v : LBTerm),
    (E.get η).block.RecAllowed l →
    (∀ p, ZDefeq (asmZR ρ R) ε ![] γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    (∀ s, ZDefeq (asmZR ρ R) ε ![] γ (ms s) (ms s) ((E.get η).block.motiveType η ls ps l s)) →
    (∀ s c, ZDefeq (asmZR ρ R) ε ![] γ (mins s c) (mins s c) ((E.get η).block.caseFnType η ls ps ms s c)) →
    (∀ i, ZDefeq (asmZR ρ R) ε ![] γ (is i) (is i) ((E.get η).block.indexType ls s ps is i)) →
    ZDefeq (asmZR ρ R) ε ![] γ maj maj (.ind η s ls ps is) →
    (∀ s c, FinalR ρ R (wm s c) ∧ closedn 0 (wm s c) = true ∧
      RelZ (adenR ρ R ε γ ((E.get η).block.caseFnType η ls ps ms s c)) (adenR ρ R ε γ (mins s c)) (wm s c)) →
    (FinalR ρ R v ∧ closedn 0 v = true ∧ RelZ (adenR ρ R ε γ (.ind η s ls ps is)) (adenR ρ R ε γ maj) v) →
    CompFR ρ R (adenR ρ R ε γ (Inductive.motiveResult (ms s) is maj))
      (adenR ρ R ε γ (.recr η s ls l ps ms mins is maj))
      (Ep.recr η s.val (List.ofFn fun s => List.ofFn fun c => wm s c).flatten v)

variable (ρ R ε Ep E) in
/-- The open cases: the constants. -/
structure AOpenKD : Prop where
  const : ∀ {n nlevels kind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nlevels)} {ls l},
    MotR ρ R ε Ep Γ (E.get η).constType{ls}.wkClosed (E.get η).constType{ls}.wkClosed (.sort l) →
    MotR ρ R ε Ep Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed

end Laws

/-- The environment declares no quotient. -/
def NoQuot {ζ : Sigs} (_E : Env ζ) : Prop := ∀ _ : Head ζ .quot, False

section Sound

variable {ρ : RParams} {R : Realizer} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}
variable (hrule : ZRules (asmZR ρ R) E ε ![]) (hE : EnvWF E)
include hrule hE

omit hrule hE in
/-- **Constructors**, from `ACtor`. `X` is a term with the denotation of the constructor term and
whose erasure is the erased constructor applied to the erasures of `gs`, `gs'`, which denote the
fields. -/
theorem arR_ctor (C : ACtorD ρ R ε Ep E) {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {fds gs : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds gs' : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} {X : Expr ζ 0 n}
    (hX : er Ep X = Ep.ctor η s.val c.val
      (List.ofFn (fun f => er Ep (gs f)) ++ List.ofFn (fun f => er Ep (gs' f))))
    (hXd : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → adenR ρ R ε γ X = adenR ρ R ε γ (.ctor η s c ls ps fds recFds))
    (hg : ∀ f, RJR ρ R ε Ep Γ (gs f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
    (hgd : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → ∀ f, adenR ρ R ε γ (gs f) = adenR ρ R ε γ (fds f))
    (hg' : ∀ f, RJR ρ R ε Ep Γ (gs' f) ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds)))
    (hgd' : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → ∀ f, adenR ρ R ε γ (gs' f) = adenR ρ R ε γ (recFds f))
    (hps : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → ∀ p, ZDefeq (asmZR ρ R) ε ![] γ (ps p) (ps p) ((E.get η).block.paramType ls ps p))
    (hfd : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → ∀ f, ZDefeq (asmZR ρ R) ε ![] γ (fds f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
    (hrf : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → ∀ f, ZDefeq (asmZR ρ R) ε ![] γ (recFds f) (recFds f) ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) :
    RJR ρ R ε Ep Γ X (.ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fds)) := by
  intro γ hγ σ hσ
  rw [hXd γ hγ]
  show CompFR ρ R _ _ (substl σ (er Ep X))
  rw [hX, C.subst, List.map_append, List.map_ofFn, List.map_ofFn]
  have CG := fun f => hg f γ hγ σ hσ
  have CG' := fun f => hg' f γ hγ σ hσ
  have real : ∀ h : Fin (ι.ctors s c).nfields → LBTerm,
      (∀ f, EvR ρ R (substl σ (er Ep (gs f))) (h f)) → ∀ f, FinalR ρ R (h f) ∧ closedn 0 (h f) = true ∧
        RelZ (adenR ρ R ε γ ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) (adenR ρ R ε γ (fds f)) (h f) := by
    intro h hh f
    obtain ⟨a1, a2, a3⟩ := (CG f).2 (h f) (hh f)
    exact ⟨a1, a2, hgd γ hγ f ▸ a3⟩
  have real' : ∀ h : Fin (ι.ctors s c).nrecFields → LBTerm,
      (∀ f, EvR ρ R (substl σ (er Ep (gs' f))) (h f)) → ∀ f, FinalR ρ R (h f) ∧ closedn 0 (h f) = true ∧
        RelZ (adenR ρ R ε γ ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) (adenR ρ R ε γ (recFds f)) (h f) := by
    intro h hh f
    obtain ⟨a1, a2, a3⟩ := (CG' f).2 (h f) (hh f)
    exact ⟨a1, a2, hgd' γ hγ f ▸ a3⟩
  have V := fun h h' hh hh' => C.value γ (ls := ls) h h' (hps γ hγ) (hfd γ hγ) (hrf γ hγ)
    (real h hh) (real' h' hh')
  refine ⟨?_, fun r hr => ?_⟩
  · let w := fun f => (CG f).1.choose
    let w' := fun f => (CG' f).1.choose
    have hw : ∀ f, EvR ρ R (substl σ (er Ep (gs f))) (w f) := fun f => (CG f).1.choose_spec
    have hw' : ∀ f, EvR ρ R (substl σ (er Ep (gs' f))) (w' f) := fun f => (CG' f).1.choose_spec
    obtain ⟨r, hr⟩ := (V w w' hw hw').1
    exact ⟨r, (C.eval _ _ _ _ _ (by simp)).mpr ⟨_, List.rel_append (forall₂_ofFn hw) (forall₂_ofFn hw'), hr⟩⟩
  · obtain ⟨vs, hvs, hr'⟩ := (C.eval _ _ _ _ _ (by simp)).mp hr
    obtain ⟨v₁, v₂, rfl, h1, h2⟩ := forall₂_append_split hvs
    obtain ⟨h, rfl, hh⟩ := ofFn_forall₂ h1
    obtain ⟨h', rfl, hh'⟩ := ofFn_forall₂ h2
    exact (V h h' hh hh').2 r hr'

omit hrule hE in
/-- **Recursors**, from `ARecr`. -/
theorem arR_recr (RR : ARecrD ρ R ε Ep E) (hcl : ErClosed Ep) {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n}
    {mins gs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj g : Expr ζ 0 n} {X : Expr ζ 0 n}
    (hall : (E.get η).block.RecAllowed l)
    (hX : er Ep X = Ep.recr η s.val
      (List.ofFn fun s => List.ofFn fun c => er Ep (gs s c)).flatten (er Ep g))
    (hXd : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ →
      adenR ρ R ε γ X = adenR ρ R ε γ (.recr η s ls l ps ms mins is maj))
    (hg : ∀ s c, RJR ρ R ε Ep Γ (gs s c) ((E.get η).block.caseFnType η ls ps ms s c))
    (hgd : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → ∀ s c, adenR ρ R ε γ (gs s c) = adenR ρ R ε γ (mins s c))
    (hm : RJR ρ R ε Ep Γ g (.ind η s ls ps is))
    (hmd : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → adenR ρ R ε γ g = adenR ρ R ε γ maj)
    (hps : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → ∀ p, ZDefeq (asmZR ρ R) ε ![] γ (ps p) (ps p) ((E.get η).block.paramType ls ps p))
    (hms : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → ∀ s, ZDefeq (asmZR ρ R) ε ![] γ (ms s) (ms s) ((E.get η).block.motiveType η ls ps l s))
    (hmins : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → ∀ s c, ZDefeq (asmZR ρ R) ε ![] γ (mins s c) (mins s c) ((E.get η).block.caseFnType η ls ps ms s c))
    (his : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → ∀ i, ZDefeq (asmZR ρ R) ε ![] γ (is i) (is i) ((E.get η).block.indexType ls s ps is i))
    (hmaj : ∀ γ, ZCtx (asmZR ρ R) ε ![] γ Γ → ZDefeq (asmZR ρ R) ε ![] γ maj maj (.ind η s ls ps is)) :
    RJR ρ R ε Ep Γ X (Inductive.motiveResult (ms s) is maj) := by
  intro γ hγ σ hσ
  rw [hXd γ hγ]
  show CompFR ρ R _ _ (substl σ (er Ep X))
  have hσc : ∀ t ∈ σ, closedn 0 t = true := fun t ht => (hσ.2.1 t ht).2
  have hsc : ∀ x : Expr ζ 0 n, closedn 0 (substl σ (er Ep x)) = true := fun x =>
    TargetLift.closedn_substl σ _ 0 hσc (by rw [Nat.zero_add, hσ.1]; exact hcl x)
  rw [hX, RR.subst _ _ _ _ _ hσc, List.map_flatten, List.map_ofFn]
  have CG := fun s c => hg s c γ hγ σ hσ
  have CM := hm γ hγ σ hσ
  have real : ∀ h : (s : Fin ι.nsorts) → Fin (ι.nctors s) → LBTerm,
      (∀ s c, EvR ρ R (substl σ (er Ep (gs s c))) (h s c)) → ∀ s c, FinalR ρ R (h s c) ∧
        closedn 0 (h s c) = true ∧
        RelZ (adenR ρ R ε γ ((E.get η).block.caseFnType η ls ps ms s c)) (adenR ρ R ε γ (mins s c)) (h s c) := by
    intro h hh s c
    obtain ⟨a1, a2, a3⟩ := (CG s c).2 (h s c) (hh s c)
    exact ⟨a1, a2, hgd γ hγ s c ▸ a3⟩
  have realm : ∀ v, EvR ρ R (substl σ (er Ep g)) v → FinalR ρ R v ∧ closedn 0 v = true ∧
      RelZ (adenR ρ R ε γ (.ind η s ls ps is)) (adenR ρ R ε γ maj) v := by
    intro v hv
    obtain ⟨a1, a2, a3⟩ := CM.2 v hv
    exact ⟨a1, a2, hmd γ hγ ▸ a3⟩
  have V := fun h v hh hv => RR.value γ (s := s) (ls := ls) h v hall (hps γ hγ) (hms γ hγ)
    (hmins γ hγ) (his γ hγ) (hmaj γ hγ) (real h hh) (realm v hv)
  have hmap : List.ofFn (List.map (substl σ) ∘ fun s => List.ofFn fun c => er Ep (gs s c)) =
      List.ofFn fun s => List.ofFn fun c => substl σ (er Ep (gs s c)) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hmap]
  have hlc : ∀ e ∈ (List.ofFn fun s => List.ofFn fun c => substl σ (er Ep (gs s c))).flatten,
      closedn 0 e = true := by
    intro e he
    simp only [List.mem_flatten, List.mem_ofFn] at he
    obtain ⟨_, ⟨s, rfl⟩, he⟩ := he
    simp only [List.mem_ofFn] at he
    obtain ⟨c, rfl⟩ := he
    exact hsc _
  refine ⟨?_, fun r hr => ?_⟩
  · let w := fun s c => (CG s c).1.choose
    have hw : ∀ s c, EvR ρ R (substl σ (er Ep (gs s c))) (w s c) := fun s c => (CG s c).1.choose_spec
    obtain ⟨v, hv⟩ := CM.1
    obtain ⟨r, hr⟩ := (V w v hw hv).1
    exact ⟨r, (RR.eval _ _ _ _ _ hlc (hsc g)).mpr ⟨_, v, forall₂_flatten_ofFn fun s => forall₂_ofFn (hw s), hv, hr⟩⟩
  · obtain ⟨vms, vm, hvms, hvm, hr'⟩ := (RR.eval _ _ _ _ _ hlc (hsc g)).mp hr
    obtain ⟨G, rfl, hG⟩ := forall₂_flatten_ofFn_split hvms
    have key : ∀ s, ∃ h : Fin (ι.nctors s) → LBTerm, G s = List.ofFn h ∧
        ∀ c, EvR ρ R (substl σ (er Ep (gs s c))) (h c) := fun s => ofFn_forall₂ (hG s)
    choose h hGh hh using key
    have hG' : G = fun s => List.ofFn (h s) := funext hGh
    subst hG'
    exact (V (fun s c => h s c) vm hh hvm).2 r hr'

/-- **The fundamental lemma with constructors and recursors, over `LBEvalD R`**, for an
environment without quotients: the constructor cases from `ACtorD`, the recursor cases from
`ARecrD`; the open cases left are the constants (`AOpenKD`). -/
theorem asm_fundamentalRK (hR : RGood R ρ.fl ρ.lenv) (hc : Ep.Closed) (O : AOpenKD ρ R ε Ep E) (hq : NoQuot E)
    (C : ACtorD ρ R ε Ep E) (RR : ARecrD ρ R ε Ep E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {e₁ e₂ T : Expr ζ 0 n} (h : E[Γ] ⊢ e₁ ≡ e₂ : T) : MotR ρ R ε Ep Γ e₁ e₂ T := by
  have hcl : ErClosed Ep := erClosed hc
  induction h with
  | @var n Γ v l _ _ => exact ⟨arR_var Γ v, arR_var Γ v⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | sortDF =>
    exact ⟨arR_box rfl (tmemR hrule hE .sortDF), arR_box rfl (tmemR hrule hE .sortDF)⟩
  | indDF p q _ _ =>
    exact ⟨arR_box rfl (tmemR hrule hE (Defeq.indDF p q).left),
      arR_box rfl (tmemR hrule hE (Defeq.indDF p q).right)⟩
  | forallEDF p q r _ _ _ =>
    exact ⟨arR_box rfl (tmemR hrule hE (Defeq.forallEDF p q r).left),
      arR_box rfl (tmemR hrule hE (Defeq.forallEDF p q r).right)⟩
  | quotDF p q _ _ =>
    exact ⟨arR_box rfl (tmemR hrule hE (Defeq.quotDF p q).left),
      arR_box rfl (tmemR hrule hE (Defeq.quotDF p q).right)⟩
  | appDF ht ht' hf ha hi _ _ ihf iha _ =>
    exact ⟨arR_app hR ihf.1 iha.1 (tmemR hrule hE ha.left),
      arR_conv (fun γ hγ => (teqR hrule hE hi γ hγ).symm)
        (arR_app hR ihf.2 iha.2 (tmemR hrule hE ha.right))⟩
  | @lamDF n Γ l₁ l₂ t₁ t₂ e₁ e₂ t' ht ht'₁ ht'₂ he₁ he₂ _ _ _ ihe₁ ihe₂ =>
    exact ⟨arR_lam hcl ihe₁.1 (tmemR hrule hE (Defeq.lamDF ht ht'₁ ht'₂ he₁ he₂).left),
      arR_conv (teqR hrule hE (Defeq.forallEDF ht.symm ht'₂ ht'₁))
        (arR_lam hcl ihe₂.2 (tmemR hrule hE
          (Defeq.lamDF ht.right ht'₂ ht'₂ he₂.right he₂.right).left))⟩
  | defeqDF hT _ _ ihe => exact ⟨arR_conv (teqR hrule hE hT) ihe.1, arR_conv (teqR hrule hE hT) ihe.2⟩
  | @beta n Γ l₁ l₂ e t e' t' ht ht' he' he _ _ _ _ ihe' ihe _ ihres =>
    exact ⟨arR_app hR (arR_lam hcl ihe'.1 (tmemR hrule hE (Defeq.lamDF ht ht' ht' he' he').left))
      ihe.1 (tmemR hrule hE he), ihres.1⟩
  | zeta _ _ _ _ _ _ _ i3 => exact ⟨arR_zeta i3.1, i3.1⟩
  | @eta n Γ l₁ l₂ e t t' p0 p1 p2 p3 p4 _ _ _ i3 i4 =>
    have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have h := Defeq.var (Γ := Γ.snoc t) (v := Fin.last n) (l := l₁) (by rw [Ctx.get_last]; exact p2)
      rwa [Ctx.get_last] at h
    have rvar : RJR ρ R ε Ep (Γ.snoc t) (.var (Fin.last n)) t.wk := by
      have h := arR_var (ρ := ρ) (R := R) (ε := ε) (Ep := Ep) (Γ.snoc t) (Fin.last n)
      rwa [Ctx.get_last] at h
    have happ := arR_app hR i3.1 rvar (tmemR hrule hE hvar)
    rw [Expr.inst_wkFrom_last] at happ
    exact ⟨arR_lam hcl happ (tmemR hrule hE (Defeq.eta p0 p1 p2 p3 p4).left), i4.1⟩
  | etaStruct _ _ _ _ _ i1 i2 => exact ⟨i2.1, i1.1⟩
  | proofIrrel _ _ _ _ i1 i2 => exact ⟨i1.1, i2.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i7 i8 => exact ⟨i7.1, i8.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ i6 i7 => exact ⟨i6.1, i7.1⟩
  | delta _ _ i0 i1 => exact ⟨(O.const i0).1, i1.1⟩
  | constDF _ i0 => exact O.const i0
  | ctorDF p0 p1 p2 p3 p4 p5 _ i1 i2 _ _ _ =>
    have d := Defeq.ctorDF p0 p1 p2 p3 p4 p5
    have hps := fun γ hγ p => zsoundness (asmZR ρ R) hrule hE (p0 p).left γ hγ
    have hfd := fun γ hγ f => zsoundness (asmZR ρ R) hrule hE (p1 f).left γ hγ
    have hrf := fun γ hγ f => zsoundness (asmZR ρ R) hrule hE (p2 f).left γ hγ
    exact ⟨arR_ctor C rfl (fun _ _ => rfl) (fun f => (i1 f).1) (fun _ _ _ => rfl)
        (fun f => (i2 f).1) (fun _ _ _ => rfl) hps hfd hrf,
      arR_ctor C rfl (fun γ hγ => (teqR hrule hE d γ hγ).symm) (fun f => (i1 f).2)
        (fun γ hγ f => (teqR hrule hE (p1 f) γ hγ).symm) (fun f => (i2 f).2)
        (fun γ hγ f => (teqR hrule hE (p2 f) γ hγ).symm) hps hfd hrf⟩
  | recrDF p0 p1 p2 p3 p4 p5 p6 _ _ i3 _ i5 _ =>
    have d := Defeq.recrDF p0 p1 p2 p3 p4 p5 p6
    have hps := fun γ hγ p => zsoundness (asmZR ρ R) hrule hE (p1 p).left γ hγ
    have hms := fun γ hγ s => zsoundness (asmZR ρ R) hrule hE (p2 s).left γ hγ
    have hmins := fun γ hγ s c => zsoundness (asmZR ρ R) hrule hE (p3 s c).left γ hγ
    have his := fun γ hγ i => zsoundness (asmZR ρ R) hrule hE (p4 i).left γ hγ
    have hmaj := fun γ hγ => zsoundness (asmZR ρ R) hrule hE p5.left γ hγ
    exact ⟨arR_recr RR hcl p0 rfl (fun _ _ => rfl) (fun s c => (i3 s c).1) (fun _ _ _ _ => rfl)
        i5.1 (fun _ _ => rfl) hps hms hmins his hmaj,
      arR_recr RR hcl p0 rfl (fun γ hγ => (teqR hrule hE d γ hγ).symm) (fun s c => (i3 s c).2)
        (fun γ hγ s c => (teqR hrule hE (p3 s c) γ hγ).symm) i5.2
        (fun γ hγ => (teqR hrule hE p5 γ hγ).symm) hps hms hmins his hmaj⟩
  | @quotMkDF _ _ η => exact (hq η).elim
  | @quotLiftDF _ _ η => exact (hq η).elim
  | @quotIndDF _ _ η => exact (hq η).elim

end Sound

end AsmNat
