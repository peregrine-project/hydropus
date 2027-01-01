import Hydropus.Univ.PartialCore
import Hydropus.Univ.PartialSource
import MetaleanExt.StructSemantics.Constants

/-!
# Soundness for derivations at the good levels

In a model with universes at the levels `Good` only, a derivation is sound if its judgements are at good levels (`soundness_env`). A bound on
the levels alone does not suffice: a derivation can use a constant at levels below the bound, and the definition of the constant can have
higher levels there. So the condition is about sorts and about instances:

* `Insts ζ`: the admissible instances of the constants and of the blocks;
* `TopOK`: if the term is a sort, its level is good; if it is a constant or the type, a constructor or the recursor of a block, its instance is
  admissible. The condition is on the root of a term only, since each subterm has its own judgement in a derivation;
* `DefeqP E P`: the rules of `Defeq`, with `P` for the three terms of each conclusion;
* `HeadSoundP`: `HeadSound`, with `P` for the three terms of the conclusion of each rule.

The rules `sound_sort` and `sound_forallE` are the only ones without a head that need a good level.
-/

set_option autoImplicit false
set_option Elab.async false

universe w

open Metalean

partial_module MetaleanExt.StructSemantics.Interpretation

namespace Pm.Metalean.StructSemantics

variable {ζ : Sigs} {ℓ : ℕ} {M : StructModel.{w}} {ν : Param ℓ → ℕ}

/-- **A member of a sort is the value of a type**, at each level. -/
theorem mem_sortVal_iff.mp {o : M.Obj} {l : Level ℓ} (h : M.Mem o (M.decode (sortVal M ν l))) : ∃ c, o = M.tyVal ⟨l.eval ν, c⟩ :=
  ModelCore.mem_univ_iff.mp M (by rwa [sortVal, M.decode_tyVal] at h)

/-- **The value of a type is a member of its sort, at a good level.** -/
theorem tyVal_mem_sortVal (T : M.Ty) {l : Level ℓ} (hg : M.Good (l.eval ν)) (h : T.1 = l.eval ν) :
    M.Mem (M.tyVal T) (M.decode (sortVal M ν l)) := by
  obtain ⟨k, c⟩ := T
  dsimp only at h
  subst h
  rw [sortVal, M.decode_tyVal]
  exact M.tyVal_mem_univ hg c

end Pm.Metalean.StructSemantics

partial_module MetaleanExt.StructSemantics.Substitution MetaleanExt.StructSemantics.LevelInst MetaleanExt.StructSemantics.Soundness
  MetaleanExt.StructSemantics.EnvExt MetaleanExt.StructSemantics.Constants

partial_source MetaleanExt.StructSemantics.Soundness
  skip mem_sortVal_iff headSound_nil sound_aux soundness_env soundness with
  "sound_sort (l : Level ℓ) :" => "sound_sort (l : Level ℓ) (hg : M.Good (l.succ.eval ν)) :"
  "tyVal_mem_sortVal _ (by simp)" => "tyVal_mem_sortVal _ hg (by simp)"
  "    (ih₁ : Sound E M H ν (Γ.snoc t₁) t₁' t₂' (.sort l₂)) :" =>
    "    (ih₁ : Sound E M H ν (Γ.snoc t₁) t₁' t₂' (.sort l₂)) (hg : M.Good ((l₁.imax l₂).eval ν)) :"
  "    apply tyVal_mem_sortVal\n" => "    refine tyVal_mem_sortVal _ hg ?_\n"

/-! ## The judgement -/

namespace Pm.Metalean.StructSemantics

/-- The admissible instances of the constants and of the blocks. -/
structure Insts (ζ : Sigs) where
  const : {kind : ConstKind} → {nl : ℕ} → Head ζ (.const kind nl) → (Fin nl → ℕ) → Prop
  ind : {ι : IndSig} → Head ζ (.inductive ι) → (Fin ι.nlevels → ℕ) → Prop
  /-- The levels of the results of `Quot.lift`: the equality of the quotient is used there. -/
  quot : Head ζ .quot → ℕ → Prop

/-- The level of a sort is good, the instance of a head is admissible. -/
def TopOK {ζ : Sigs} {ℓ : ℕ} (G : ℕ → Prop) (W : Insts ζ) (ν : Param ℓ → ℕ) {n : ℕ} : Expr ζ ℓ n → Prop
  | .sort l => G (l.eval ν)
  | .const η ls => W.const η fun i => (ls i).eval ν
  | .ind η _ ls _ _ => W.ind η fun i => (ls i).eval ν
  | .ctor η _ _ ls _ _ _ => W.ind η fun i => (ls i).eval ν
  | .recr η _ ls _ _ _ _ _ _ => W.ind η fun i => (ls i).eval ν
  | .quotLift η _ l _ _ _ _ _ _ => W.quot η (l.eval ν)
  | _ => True

/-- The three terms of a judgement satisfy `P`. -/
def JP {ζ : Sigs} {ℓ : ℕ} (P : {n : ℕ} → Expr ζ ℓ n → Prop) {n : ℕ} (a b t : Expr ζ ℓ n) : Prop := P a ∧ P b ∧ P t

end Pm.Metalean.StructSemantics

section commands

open Lean Meta

/-- Adds the parameter `P`, after the first `k` parameters of the type `ty`. The first and the third are the signature and the number of levels. -/
def withP (k : ℕ) (bi : BinderInfo) (ty : Lean.Expr) (f : Array Lean.Expr → Lean.Expr → Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr :=
  forallBoundedTelescope ty (some k) fun ps body => do
    let pt ← withLocalDecl `n .implicit (mkConst ``Nat) fun n => do
      mkForallFVars #[n] (← mkArrow (mkAppN (mkConst ``Metalean.Expr) #[ps[0]!, ps[2]!, n]) (mkSort 0))
    withLocalDecl `P bi pt fun p => do mkForallFVars (ps.push p) (← f ps p body)

/-- The premise `JP P` for the last four arguments, a context and three terms (`Defeq`), or a context, a valuation and three terms. -/
def jpOf (z l p : Lean.Expr) (n a b t : Lean.Expr) : Lean.Expr := mkAppN (mkConst ``Pm.Metalean.StructSemantics.JP) #[z, l, p, n, a, b, t]

/-- Declares `DefeqP`: the constructors of `Defeq` with the premise `JP P` for the conclusion. -/
elab "defeqP_copy" : command => Elab.Command.liftTermElabM do
  let old := ``Metalean.Defeq
  let new := `Pm.Metalean.StructSemantics.DefeqP
  let iv ← getConstInfoInduct old
  let us := iv.levelParams.map mkLevelParam
  let type ← withP 3 .default iv.type fun _ _ body => return body
  let ctors ← iv.ctors.mapM fun c => do
    let ty ← withP 3 .implicit (← getConstInfo c).type fun ps p body => forallTelescope body fun ys concl => do
      let as := concl.getAppArgs
      unless concl.getAppFn.isConstOf old && as.size == 8 do throwError "other conclusion {concl}"
      return (← mkForallFVars ys (← mkArrow (jpOf ps[0]! ps[2]! p as[3]! as[5]! as[6]! as[7]!) concl)).replace fun e =>
        if e == mkAppN (mkConst old us) ps then some (mkAppN (mkConst new us) (ps.push p)) else none
    return { name := new ++ c.componentsRev.head!, type := ty : Constructor }
  addDecl (.inductDecl iv.levelParams 4 ({ name := new, type := type, ctors := ctors } :: .nil) false)
  mkCasesOn new

/-- Declares `HeadSoundP`: the fields of `HeadSound` with the premise `JP P` for the three terms of the conclusion. -/
elab "headSoundP_copy" : command => Elab.Command.liftTermElabM do
  let old := ``Pm.Metalean.StructSemantics.HeadSound
  let new := `Pm.Metalean.StructSemantics.HeadSoundP
  let iv ← getConstInfoInduct old
  let us := iv.levelParams.map mkLevelParam
  let type ← withP iv.numParams .default iv.type fun _ _ body => return body
  let [c] := iv.ctors | throwError "not a structure"
  let ty ← withP iv.numParams .implicit (← getConstInfo c).type fun ps p body => forallTelescope body fun fs _ => do
    let ds ← fs.mapM fun f => do
      let t ← forallTelescope (← inferType f) fun ys concl => do
        let as := concl.getAppArgs
        unless concl.getAppFn.isConstOf ``Pm.Metalean.StructSemantics.Sound && as.size == 11 do throwError "other conclusion {concl}"
        mkForallFVars ys (← mkArrow (jpOf ps[0]! ps[2]! p as[6]! as[8]! as[9]! as[10]!) concl)
      return (← f.fvarId!.getUserName, t)
    return ds.foldr (fun (n, t) b => .forallE n t b .default) (mkAppN (mkConst new us) (ps.push p))
  addDecl (.inductDecl iv.levelParams (iv.numParams + 1) ({ name := new, type := type, ctors := [{ name := new ++ `mk, type := ty }] } :: .nil) false)
  mkCasesOn new

defeqP_copy
headSoundP_copy

end commands

/-! ## The induction -/

namespace Pm.Metalean.StructSemantics

variable {ζ : Sigs} {E : Env ζ} {ℓ : ℕ} {M : StructModel.{w}} {H : HeadSem ζ M} {ν : Param ℓ → ℕ} {P : {n : ℕ} → Expr ζ ℓ n → Prop}

/-- A derivation with a condition is a derivation. -/
theorem DefeqP.defeq {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n} (h : DefeqP E P Γ a b t) : E[Γ] ⊢ a ≡ b : t := by
  induction h with
  | var _ _ i1 => exact .var i1
  | symm _ _ i1 => exact .symm i1
  | trans _ _ _ i1 i2 => exact .trans i1 i2
  | sortDF _ => exact .sortDF
  | constDF _ _ i1 => exact .constDF i1
  | indDF _ _ _ i1 i2 => exact .indDF i1 i2
  | ctorDF _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .ctorDF i1 i2 i3 i4 i5 i6
  | recrDF h _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .recrDF h i1 i2 i3 i4 i5 i6
  | appDF _ _ _ _ _ _ i1 i2 i3 i4 i5 => exact .appDF i1 i2 i3 i4 i5
  | lamDF _ _ _ _ _ _ i1 i2 i3 i4 i5 => exact .lamDF i1 i2 i3 i4 i5
  | forallEDF _ _ _ _ i1 i2 i3 => exact .forallEDF i1 i2 i3
  | defeqDF _ _ _ i1 i2 => exact .defeqDF i1 i2
  | beta _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .beta i1 i2 i3 i4 i5 i6
  | zeta _ _ _ _ _ i1 i2 i3 i4 => exact .zeta i1 i2 i3 i4
  | eta _ _ _ _ _ _ i1 i2 i3 i4 i5 => exact .eta i1 i2 i3 i4 i5
  | etaStruct h _ _ _ _ i1 i2 i3 => exact .etaStruct h i1 i2 i3
  | proofIrrel _ _ _ _ i1 i2 i3 => exact .proofIrrel i1 i2 i3
  | iota h _ _ _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 i7 i8 => exact .iota h i1 i2 i3 i4 i5 i6 i7 i8
  | quotDF _ _ _ i1 i2 => exact .quotDF i1 i2
  | quotMkDF _ _ _ _ i1 i2 i3 => exact .quotMkDF i1 i2 i3
  | quotLiftDF _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .quotLiftDF i1 i2 i3 i4 i5 i6
  | quotIndDF _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact .quotIndDF i1 i2 i3 i4 i5 i6
  | quotIota _ _ _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 i7 i8 => exact .quotIota i1 i2 i3 i4 i5 i6 i7 i8
  | delta _ _ _ i1 i2 => exact .delta i1 i2

/-- **Soundness of the derivations whose judgements satisfy `P`**, if the sorts that satisfy `P` are at good levels and the head rules are
sound for conclusions with `P`. -/
theorem sound_of_defeqP (hE : EnvWF E) (hP : ∀ {n : ℕ} (l : Level ℓ), P (.sort l : Expr ζ ℓ n) → M.Good (l.eval ν))
    (HS : HeadSoundP E M H ν P) {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n} (h : DefeqP E P Γ e₁ e₂ t) :
    E[Γ] ⊢ ok → Sound E M H ν Γ e₁ e₂ t := by
  have F : SubstFacts E M H ν := substFacts hE
  obtain ⟨hconst, hind, hctor, hrecr, heta, hiota, hquot, hquotMk, hquotLift, hquotInd, hquotIota, hdelta⟩ := HS
  induction h with
  | @var n Γ v l _ _ _ => exact fun hΓ => sound_var F hΓ v
  | symm _ _ ih => exact fun hΓ => sound_symm (ih hΓ)
  | trans _ _ _ ih₁ ih₂ => exact fun hΓ => sound_trans (ih₁ hΓ) (ih₂ hΓ)
  | sortDF j => exact fun _ => sound_sort _ (hP _ j.2.2)
  | constDF ht j iht => exact fun hΓ => hconst hΓ ht.defeq (iht hΓ) j
  | indDF hps his j ihps ihis => exact fun hΓ => hind hΓ (fun p => (hps p).defeq) (fun i => (his i).defeq) (ihps · hΓ) (ihis · hΓ) j
  | ctorDF hps hfds hrec hfl hrl htg j ihps ihfds ihrec _ _ ihtg =>
    exact fun hΓ => hctor hΓ (fun p => (hps p).defeq) (fun p => (hfds p).defeq) (fun p => (hrec p).defeq) (fun p => (hfl p).defeq)
      (fun p => (hrl p).defeq) (ihps · hΓ) (ihfds · hΓ) (ihrec · hΓ) (ihtg hΓ) j
  | recrDF hra hps hms hmins his hmaj hmr j ihps ihms ihmins ihis ihmaj ihmr =>
    exact fun hΓ => hrecr hΓ hra (fun p => (hps p).defeq) (fun p => (hms p).defeq) (fun t c => (hmins t c).defeq) (fun i => (his i).defeq)
      hmaj.defeq hmr.defeq (ihps · hΓ) (ihms · hΓ) (fun t c => ihmins t c hΓ) (ihis · hΓ) (ihmaj hΓ) (ihmr hΓ) j
  | appDF ht ht' _ ha _ _ _ iht' ihf iha _ =>
    exact fun hΓ => sound_app hE F hΓ ht.defeq ht'.defeq ha.defeq (iht' (hΓ.snoc ⟨_, ht.defeq⟩)) (ihf hΓ) (iha hΓ)
  | lamDF ht ht₁ ht₂ he₁ he₂ _ iht iht₁ _ ihe₁ _ =>
    intro hΓ
    have hΓ₁ := hΓ.snoc ⟨_, ht.defeq.left⟩
    exact sound_lam hE F hΓ ht.defeq ht₁.defeq ht₂.defeq he₁.defeq he₂.defeq (iht hΓ) (iht₁ hΓ₁) (ihe₁ hΓ₁)
  | forallEDF ht h₁ h₂ j iht ih₁ _ =>
    exact fun hΓ => sound_forallE hE F hΓ ht.defeq h₁.defeq h₂.defeq (iht hΓ) (ih₁ (hΓ.snoc ⟨_, ht.defeq.left⟩)) (hP _ j.2.2)
  | defeqDF _ _ _ iht ihe => exact fun hΓ => sound_defeq (iht hΓ) (ihe hΓ)
  | beta ht ht' he' he _ _ _ _ iht' ihe' ihe _ ihb =>
    intro hΓ
    have hΓt := hΓ.snoc ⟨_, ht.defeq⟩
    exact sound_beta hE F hΓ ht.defeq ht'.defeq he'.defeq he.defeq (iht' hΓt) (ihe' hΓt) (ihe hΓ) (ihb hΓ)
  | zeta _ _ _ _ _ _ _ _ ihb => exact fun hΓ => sound_zeta (ihb hΓ)
  | eta ht ht' htw hew he _ _ _ _ _ ihe =>
    exact fun hΓ => sound_eta hE F hΓ ht.defeq ht'.defeq htw.defeq hew.defeq he.defeq (ihe hΓ)
  | etaStruct hs hps hmaj hr j ihps ihmaj ihr =>
    exact fun hΓ => heta hs hΓ (fun p => (hps p).defeq) hmaj.defeq hr.defeq (ihps · hΓ) (ihmaj hΓ) (ihr hΓ) j
  | proofIrrel _ _ _ _ ihp ih₁ ih₂ => exact fun hΓ => sound_proofIrrel (ihp hΓ) (ih₁ hΓ) (ih₂ hΓ)
  | iota hra hps hms hmins hfds hrec hty hl hr j ihps ihms ihmins ihfds ihrec _ ihl ihr =>
    exact fun hΓ => hiota hΓ hra (fun p => (hps p).defeq) (fun p => (hms p).defeq) (fun t c => (hmins t c).defeq) (fun p => (hfds p).defeq)
      (fun p => (hrec p).defeq) hty.defeq hl.defeq hr.defeq (ihps · hΓ) (ihms · hΓ) (fun t c => ihmins t c hΓ) (ihfds · hΓ) (ihrec · hΓ)
      (ihl hΓ) (ihr hΓ) j
  | quotDF hα hr j ihα ihr => exact fun hΓ => hquot hΓ hα.defeq hr.defeq (ihα hΓ) (ihr hΓ) j
  | quotMkDF hα hr ha j ihα ihr iha => exact fun hΓ => hquotMk hΓ hα.defeq hr.defeq ha.defeq (ihα hΓ) (ihr hΓ) (iha hΓ) j
  | quotLiftDF hα hr hβ hf hh ha j ihα ihr ihβ ihf ihh iha =>
    exact fun hΓ => hquotLift hΓ hα.defeq hr.defeq hβ.defeq hf.defeq hh.defeq ha.defeq (ihα hΓ) (ihr hΓ) (ihβ hΓ) (ihf hΓ) (ihh hΓ) (iha hΓ) j
  | quotIndDF hα hr hβ hf ha hβa j ihα ihr ihβ ihf iha ihβa =>
    exact fun hΓ => hquotInd hΓ hα.defeq hr.defeq hβ.defeq hf.defeq ha.defeq hβa.defeq (ihα hΓ) (ihr hΓ) (ihβ hΓ) (ihf hΓ) (iha hΓ)
      (ihβa hΓ) j
  | quotIota hα hr hβ hf hh ha _ _ j ihα ihr ihβ ihf ihh iha ihl ihr' =>
    exact fun hΓ => hquotIota hΓ hα.defeq hr.defeq hβ.defeq hf.defeq hh.defeq ha.defeq (ihα hΓ) (ihr hΓ) (ihβ hΓ) (ihf hΓ) (ihh hΓ) (iha hΓ)
      (ihl hΓ) (ihr' hΓ) j
  | delta ht hv j iht ihv => exact fun hΓ => hdelta hΓ ht.defeq hv.defeq (iht hΓ) (ihv hΓ) j

end Pm.Metalean.StructSemantics
