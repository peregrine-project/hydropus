import NaturalModel.AsmDefs
import NaturalModel.AsmEq
import NaturalModel.AsmRecrLB
import NaturalModel.AsmCor

open Metalean.OldSet

/-!
# Environments of definitions, `Eq` blocks and quotients

The induction of `AsmDefs.lean` extended to environments whose declarations are definitions,
inductive declarations of Metalean's builtin block `Eq.block`, and quotients (`DEQ`). The atoms
are: the denotation of the body for a definition, the atoms of `AsmEq.lean` for an `Eq` block, the
atoms of `AsmQuotSem.lean` for a quotient. Erasure: a definition erases to the erasure of its body
(as before); `Eq.refl`, a proof, erases to `□` (as in #erase); the recursor `Eq.rec` erases to the
closed head `λ m h. m` applied to the minor premise and the major premise (`ARecr.ofEnc`).

The environment's rules `ZRules`, the constants `AOpenK`, the laws `ACtor`, `ARecr`, `AQuot` hold for
such a model (`deq_zrules`, `deq_aopenK`, `deq_actor`, `deq_arecr`, `deq_aquot`), and the induction
over the environment (`deq_good`) gives the unconditional closed-term theorem (`deq_closed'`).
-/

namespace NaturalModel.Asm

open CategoryTheory Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Environments of definitions, `Eq` blocks and quotients. -/
inductive DEQ : {ζ : Sigs} → Env ζ → Prop
  | nil : DEQ .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : DEQ E → DEQ (E.snoc (.def t e))
  | eq {ζ : Sigs} {E : Env ζ} : DEQ E → DEQ (E.snoc (.inductive Eq.block))
  | quot {ζ : Sigs} {E : Env ζ} (η : Head ζ (.inductive Eq.sig)) : DEQ E → DEQ (E.snoc (.quot η))

theorem DEQ.kind {ζ : Sigs} {E : Env ζ} (h : DEQ E) {kind : ConstKind} {nl : Nat}
    (η : Head ζ (.const kind nl)) : kind = .def := by
  induction h with
  | nil => nomatch η
  | «def» _ ih => cases η with
    | here => rfl
    | there η => exact ih η
  | eq _ ih => cases η with
    | there η => exact ih η
  | quot _ _ ih => cases η with
    | there η => exact ih η

theorem DEQ.sig {ζ : Sigs} {E : Env ζ} (h : DEQ E) {ι : IndSig} (η : Head ζ (.inductive ι)) :
    ι = Eq.sig := by
  induction h with
  | nil => nomatch η
  | «def» _ ih => cases η with
    | there η => exact ih η
  | eq _ ih => cases η with
    | here => rfl
    | there η => exact ih η
  | quot _ _ ih => cases η with
    | there η => exact ih η

theorem DEQ.block {ζ : Sigs} {E : Env ζ} (h : DEQ E) (η : Head ζ (.inductive Eq.sig)) :
    (E.get η).block = Eq.block := by
  induction h with
  | nil => nomatch η
  | «def» _ ih => cases η with
    | there η => show ((_ : Entry _ _).map _).block = _; rw [Entry.block_map, ih η]; simp
  | eq _ ih => cases η with
    | here => show ((Entry.inductive _).map _).block = _; rw [Entry.block_map]; simp [Entry.block]
    | there η => show ((_ : Entry _ _).map _).block = _; rw [Entry.block_map, ih η]; simp
  | quot _ _ ih => cases η with
    | there η => show ((_ : Entry _ _).map _).block = _; rw [Entry.block_map, ih η]; simp

/-- The closed head of the erasure of `Eq.rec`: `λ m h. m`. -/
def eqRecHead : LBTerm := .lambda .anon (.lambda .anon (.bvar 1))

variable (ρ : RParams)

theorem ev_eqRec {a v w : LBTerm} (ha : Final ρ a) (hca : closedn 0 a = true) (hv : Final ρ v) :
    Ev ρ (.app (.app eqRecHead a) v) w ↔ w = a := by
  have h1 : ∀ r, Ev ρ (.app eqRecHead a) r ↔ r = .lambda .anon a := fun r => by
    rw [eqRecHead, ev_app_lambda ρ ha]
    show Ev ρ (.lambda .anon (csubst a 1 (.bvar 1))) r ↔ _
    simp only [csubst, ite_true]
    exact ⟨(final_lambda ρ _ _).2 r, fun h => h ▸ (final_lambda ρ _ _).1⟩
  have h2 : ∀ r, Ev ρ (.app (.lambda .anon a) v) r ↔ r = a := fun r => by
    rw [ev_app_lambda ρ hv, TargetSubst.csubst_closedn v a 0 0 hca le_rfl]
    exact ⟨ha.2 r, fun h => h ▸ ha.1⟩
  rw [ev_app_iff]
  constructor
  · rintro ⟨vf, va, hf, hva, h⟩
    rw [(h1 vf).mp hf, hv.2 va hva] at h
    exact (h2 w).mp h
  · rintro rfl
    exact ⟨_, v, (h1 _).mpr rfl, hv.1, (h2 w).mpr rfl⟩

/-- The model of an environment of definitions, `Eq` blocks and quotients. -/
structure AEQModel {ζ : Sigs} (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ) :
    Prop where
  defs : ADefModel ρ E ε Ep
  eqAtoms : ∀ η : Head ζ (.inductive Eq.sig), AsmEqAtoms ε η
  quotAtoms : ∀ η : Head ζ .quot, AsmQuotAtoms ε η (E.get η).eqHead
  ctorBox : ∀ (η : Head ζ (.inductive Eq.sig)) (s c : Nat) (args : List LBTerm),
    Ep.ctor η s c args = .box
  recrEnc : ∀ (η : Head ζ (.inductive Eq.sig)) (s : Nat) (ms : List LBTerm) (m : LBTerm),
    Ep.recr η s ms m = mkApps eqRecHead (ms ++ [m])

variable {ρ}

section Rules

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ}

theorem deq_zrules (hD : DEQ E) (hM : AEQModel ρ E ε Ep) (G : DefsGood ρ E ε Ep) :
    ZRules (asmZ ρ) E ε ![] where
  decls η ls := G.decls η ls
  inductiveRules _ := fun {ι} η ls => by
    obtain rfl := hD.sig η
    rw [hD.block η]
    exact zindRules_eq (hM.eqAtoms η) ls
  quotientRules _ := fun η => zquotRules_asm (hM.quotAtoms η)
  delta := fun {n γ nl η ls} _ => by
    refine ⟨?_, ?_⟩
    · show ε (.const η ls) = _
      rw [hM.defs.unfolds, zden_wkClosed]
    · show ε (.const η ls) ∈ fst (zden (asmZ ρ) ε ![] γ (E.get η).constType{ls}.wkClosed)
      rw [zden_wkClosed]
      exact G.decls η ls

theorem deq_aopenK (hD : DEQ E) (hM : AEQModel ρ E ε Ep) (G : DefsGood ρ E ε Ep) (hE : EnvWF E)
    (hc : Ep.Closed) : AOpenK ρ ε Ep E where
  const := fun {n nl kind Γ η ls l} _ => by
    have hk := hD.kind η
    subst hk
    have h := ar_const_def (deq_zrules hD hM G) hE hc (hM.defs.erases η ls) (G.bodies η ls) Γ
    exact ⟨h, h⟩

theorem deq_actor (hD : DEQ E) (hM : AEQModel ρ E ε Ep) : ACtor ρ ε Ep E where
  subst η s c args σ := by
    obtain rfl := hD.sig η
    rw [hM.ctorBox, hM.ctorBox, substl_box]
  eval η s c args r hlen := by
    obtain rfl := hD.sig η
    have : args = [] := List.eq_nil_of_length_eq_zero hlen
    subst this
    simp only [hM.ctorBox]
    exact ⟨fun h => ⟨[], .nil, h⟩, fun ⟨vs, hvs, h⟩ => by cases hvs; exact h⟩
  value γ ι η s c ls ps fds recFds ws ws' hps hfds hrec hws hws' := by
    obtain rfl := hD.sig η
    rw [hM.ctorBox]
    refine ⟨⟨.box, (final_box ρ).1⟩, fun w hw => ?_⟩
    rw [(final_box ρ).2 w hw]
    refine ⟨final_box ρ, rfl, ?_⟩
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    simp only [aden, zden, (hM.eqAtoms η).ind, (hM.eqAtoms η).ctor, eqCode, relZ_mkCode,
      mem_eqCar, hD.block η]
    simp! [Ctor.targetIndex, Eq.ctorDecl]

theorem deq_arecr (hD : DEQ E) (hM : AEQModel ρ E ε Ep) : ARecr ρ ε Ep E := by
  refine ARecr.ofEnc ρ (fun _ _ => eqRecHead) (fun _ _ => rfl)
    (fun η s ms m => by obtain rfl := hD.sig η; exact hM.recrEnc η s ms m) ?_
  intro n γ ι η s ls l ps ms mins is maj wm v hall hps hms hmins his hmaj hwm hv
  obtain rfl := hD.sig η
  obtain rfl := Fin.eq_zero s
  rw [hM.recrEnc]
  have hl : (List.ofFn fun s : Fin 1 => List.ofFn fun c : Fin 1 => wm s c).flatten ++ [v] =
      [wm 0 0, v] := by simp
  rw [hl]
  obtain ⟨hf, hcl, hrel⟩ := hwm 0 0
  obtain ⟨hvf, _, _⟩ := hv
  refine ⟨⟨wm 0 0, (ev_eqRec ρ hf hcl hvf).mpr rfl⟩, fun w hw => ?_⟩
  rw [(ev_eqRec ρ hf hcl hvf).mp hw]
  refine ⟨hf, hcl, ?_⟩
  have hj := hmaj.mem
  simp only [asmZ_car, zden, (hM.eqAtoms η).ind, eqCode, fst_mkCode, mem_eqCar] at hj
  obtain ⟨hxy, hpf⟩ := hj
  rw [hD.block η] at hrel
  unfold aden at hrel ⊢
  simp! [ Inductive.caseFnType, Inductive.caseTele, Inductive.caseType,
    Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
    Ctor.targetIndex, Eq.ctorDecl, Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele,
    Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last,
    CtorSig.fieldParams, (hM.eqAtoms η).ctor] at hrel
  simp! [Inductive.motiveResult, Expr.apps_last, (hM.eqAtoms η).recr]
  rw [← hxy, hpf]
  exact hrel

theorem deq_aquot (hM : AEQModel ρ E ε Ep) : AQuot ρ ε E := aquot_of_atoms hM.quotAtoms

end Rules

/-! ## The induction over the environment -/

theorem eqHead_map {ζ₁ ζ₂ : Sigs} (entry : Entry ζ₁ .quot) (pre : ζ₁ ⟶ ζ₂) :
    (entry.map pre).eqHead = entry.eqHead.map pre := by
  cases entry; rfl

/-- Restriction of the model to the prefix. -/
theorem AEQModel.restrict {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig}
    {ε : Atom (ζ.snoc sig) 0 → ZFSet.{u}} {Ep : ErParams (ζ.snoc sig)}
    (h : AEQModel ρ (E.snoc entry) ε Ep) :
    AEQModel ρ E (ε ∘ Atom.map (stepS ζ sig)) (Ep.comap (stepS ζ sig)) where
  defs := h.defs.restrict
  eqAtoms η :=
    ⟨fun s ls vps vis => (h.eqAtoms (η.map _)).ind s ls vps vis,
      fun s c ls vps vfds vrec => (h.eqAtoms (η.map _)).ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => (h.eqAtoms (η.map _)).recr s ls l vps vms vmins vis vmaj⟩
  quotAtoms η := by
    have Q := h.quotAtoms (η.map (stepS ζ sig))
    have he : ((E.snoc entry).get (η.map (stepS ζ sig))).eqHead =
        (E.get η).eqHead.map (stepS ζ sig) := eqHead_map _ _
    rw [he] at Q
    exact ⟨Q.quot, Q.quotMk, Q.quotLift, Q.quotInd, Q.eqSep⟩
  ctorBox η s c args := h.ctorBox (η.map _) s c args
  recrEnc η s ms m := h.recrEnc (η.map _) s ms m

theorem deq_good {ζ : Sigs} {E : Env ζ} (hD : DEQ E) (hE : EnvWF E) :
    ∀ (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ), AEQModel ρ E ε Ep → Ep.Closed →
      DefsGood ρ E ε Ep := by
  induction hD with
  | nil => exact fun _ _ _ _ => ⟨fun η => (nomatch η), fun η => (nomatch η)⟩
  | @«def» ζ' E' ℓ t e hD' ih =>
    intro ε Ep hM hc
    obtain _ | ⟨hE', hentry⟩ := hE
    have he : E'[.nil] ⊢ e : t := by cases hentry with | «def» _ h => exact h
    have hM' := hM.restrict
    have hc' := hc.restrict (stepS _ _)
    have G' := ih hE' _ _ hM' hc'
    have hrule' := deq_zrules hD' hM' G'
    have hnew : ∀ ls : Fin ℓ → Level 0,
        RJ ρ ε Ep .nil (e.map (stepS _ _)){ls} (t.map (stepS _ _)){ls} := by
      intro ls
      have he' : E'[.nil] ⊢ e{ls} : t{ls} := Defeq.instLevel ls he
      have r := (asm_fundamental_r hrule' hE' hc' (deq_aopenK hD' hM' G' hE' hc')
        (deq_aquot hM') (deq_actor hD' hM') (deq_arecr hD' hM') he').1
      have r' := rj_closed_map (stepS _ _) r
      rwa [Expr.map_instL, Expr.map_instL] at r'
    have hmem : ∀ ls : Fin ℓ → Level 0,
        zden (asmZ ρ) ε ![] ![] (e.map (stepS _ _)){ls} ∈
          fst (zden (asmZ ρ) ε ![] ![] (t.map (stepS _ _)){ls}) := by
      intro ls
      have he' : E'[.nil] ⊢ e{ls} : t{ls} := Defeq.instLevel ls he
      have m := (zsoundness (asmZ ρ) hrule' hE' he' ![] zctx_nil).mem
      rw [← Expr.map_instL, ← Expr.map_instL, zden_map _ (atomsMap_comp _ ε),
        zden_map _ (atomsMap_comp _ ε)]
      exact m
    refine ⟨fun η ls => ?_, fun η ls => ?_⟩
    · cases η with
      | here =>
        show ε (.const .here ls) ∈ fst (zden (asmZ ρ) ε ![] ![] (t.map (stepS _ _)){ls})
        rw [hM.defs.unfolds]
        exact hmem ls
      | there η =>
        show (ε ∘ Atom.map (stepS _ _)) (.const η ls) ∈
          fst (zden (asmZ ρ) ε ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ (atomsMap_comp _ ε)]
        exact G'.decls η ls
    · cases η with
      | here => exact hnew ls
      | there η =>
        show RJ ρ ε Ep .nil ((E'.get η).map (stepS _ _)).defValue{ls}
          ((E'.get η).map (stepS _ _)).constType{ls}
        rw [defValue_map, constType_map, ← Expr.map_instL, ← Expr.map_instL]
        exact rj_closed_map (stepS _ _) (G'.bodies η ls)
  | @eq ζ' E' hD' ih =>
    intro ε Ep hM hc
    obtain _ | ⟨hE', _⟩ := hE
    have G' := ih hE' _ _ hM.restrict (hc.restrict (stepS _ _))
    refine ⟨fun η ls => ?_, fun η ls => ?_⟩
    · cases η with
      | there η =>
        show (ε ∘ Atom.map (stepS _ _)) (.const η ls) ∈ fst (zden (asmZ ρ) ε ![] ![]
          ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ (atomsMap_comp _ ε)]
        exact G'.decls η ls
    · cases η with
      | there η =>
        show RJ ρ ε Ep .nil ((E'.get η).map (stepS _ _)).defValue{ls}
          ((E'.get η).map (stepS _ _)).constType{ls}
        rw [defValue_map, constType_map, ← Expr.map_instL, ← Expr.map_instL]
        exact rj_closed_map (stepS _ _) (G'.bodies η ls)
  | @quot ζ' E' η₀ hD' ih =>
    intro ε Ep hM hc
    obtain _ | ⟨hE', _⟩ := hE
    have G' := ih hE' _ _ hM.restrict (hc.restrict (stepS _ _))
    refine ⟨fun η ls => ?_, fun η ls => ?_⟩
    · cases η with
      | there η =>
        show (ε ∘ Atom.map (stepS _ _)) (.const η ls) ∈ fst (zden (asmZ ρ) ε ![] ![]
          ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ (atomsMap_comp _ ε)]
        exact G'.decls η ls
    · cases η with
      | there η =>
        show RJ ρ ε Ep .nil ((E'.get η).map (stepS _ _)).defValue{ls}
          ((E'.get η).map (stepS _ _)).constType{ls}
        rw [defValue_map, constType_map, ← Expr.map_instL, ← Expr.map_instL]
        exact rj_closed_map (stepS _ _) (G'.bodies η ls)

/-- **Closed terms over an environment of definitions, `Eq` blocks and quotients are realised
by their erasure**, given the model of the environment. -/
theorem deq_closed {ζ : Sigs} {E : Env ζ} (hD : DEQ E) (hE : EnvWF E)
    {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} (hM : AEQModel ρ E ε Ep) (hc : Ep.Closed)
    {t A : Expr ζ 0 0} (ht : E[.nil] ⊢ t : A) :
    CompF ρ (aden ρ ε ![] A) (aden ρ ε ![] t) (er Ep t) := by
  have G := deq_good hD hE ε Ep hM hc
  exact (asm_fundamental_r (deq_zrules hD hM G) hE hc (deq_aopenK hD hM G hE hc) (deq_aquot hM)
    (deq_actor hD hM) (deq_arecr hD hM) ht).1 ![] zctx_nil List.nil ctxR_nil

/-! ## The model of such an environment exists -/

theorem closedn_mkApps' {k : Nat} : ∀ (f : LBTerm) (as : List LBTerm), closedn k f = true →
    (∀ a ∈ as, closedn k a = true) → closedn k (mkApps f as) = true
  | _, [], hf, _ => hf
  | f, a :: as, hf, ha => closedn_mkApps' (.app f a) as
      (by simp [closedn, hf, ha a (List.mem_cons_self ..)]) (fun b hb => ha b (List.mem_cons_of_mem _ hb))

theorem closedn_eqRecHead (k : Nat) : closedn k eqRecHead = true := by
  simp [eqRecHead, closedn]

/-- The fresh atoms of an `Eq` block. -/
noncomputable def freshEq {ζ : Sigs} : Atom (ζ.snoc (.inductive Eq.sig)) 0 → ZFSet.{u}
  | .ind .here _ _ vps vis => eqCode (vps 1) (vis 0)
  | .ctor .here _ _ _ _ _ _ => proof
  | .recr .here s _ _ _ _ vmins _ _ => vmins s 0
  | _ => ∅

/-- The fresh atoms of a quotient. -/
noncomputable def freshQuot {ζ : Sigs} : Atom (ζ.snoc .quot) 0 → ZFSet.{u}
  | .quot .here l A R => qcode (l.eval ![]) A R
  | .quotMk .here l A R x => qmk (l.eval ![]) A R x
  | .quotLift .here l₁ l₂ _ _ _ f _ q => quotientLiftResult (l₁.eval ![]) (l₂.eval ![]) f q
  | .quotInd .here _ _ _ _ _ _ => proof
  | _ => ∅

/-- The erasure parameters of an environment extended by an `Eq` block. -/
def _root_.NaturalModel.SetModel.Real.ErParams.snocEq {ζ : Sigs} (Ep : ErParams ζ) :
    ErParams (ζ.snoc (.inductive Eq.sig)) where
  cst η := match η with
    | .there η => Ep.cst η
  ctor η := match η with
    | .here => fun _ _ _ => .box
    | .there η => Ep.ctor η
  recr η := match η with
    | .here => fun _ ms m => mkApps eqRecHead (ms ++ [m])
    | .there η => Ep.recr η

/-- The erasure parameters of an environment extended by a quotient. -/
def _root_.NaturalModel.SetModel.Real.ErParams.snocQuot {ζ : Sigs} (Ep : ErParams ζ) :
    ErParams (ζ.snoc .quot) where
  cst η := match η with
    | .there η => Ep.cst η
  ctor η := match η with
    | .there η => Ep.ctor η
  recr η := match η with
    | .there η => Ep.recr η

theorem comap_snocEq {ζ : Sigs} (Ep : ErParams ζ) : Ep.snocEq.comap (stepS _ _) = Ep := rfl
theorem comap_snocQuot {ζ : Sigs} (Ep : ErParams ζ) : Ep.snocQuot.comap (stepS _ _) = Ep := rfl

theorem old_eqAtoms {ζ : Sigs} {sig : Sig} {ε' : Atom ζ 0 → ZFSet.{u}}
    {fresh : Atom (ζ.snoc sig) 0 → ZFSet.{u}} {η : Head ζ (.inductive Eq.sig)}
    (A : AsmEqAtoms ε' η) : AsmEqAtoms (atomBelow ε' fresh) (η.map (stepS ζ sig)) where
  ind s ls vps vis := (congrFun (atomBelow.map ε' fresh) (.ind η s ls vps vis)).trans (A.ind s ls vps vis)
  ctor s c ls vps vfds vrec :=
    (congrFun (atomBelow.map ε' fresh) (.ctor η s c ls vps vfds vrec)).trans
      (A.ctor s c ls vps vfds vrec)
  recr s ls l vps vms vmins vis vmaj :=
    (congrFun (atomBelow.map ε' fresh) (.recr η s ls l vps vms vmins vis vmaj)).trans
      (A.recr s ls l vps vms vmins vis vmaj)

theorem old_quotAtoms {ζ : Sigs} {sig : Sig} {ε' : Atom ζ 0 → ZFSet.{u}}
    {fresh : Atom (ζ.snoc sig) 0 → ZFSet.{u}} {η : Head ζ .quot}
    {eqHead : Head ζ (.inductive Eq.sig)}
    (Q : AsmQuotAtoms ε' η eqHead) :
    AsmQuotAtoms (atomBelow ε' fresh) (η.map (stepS ζ sig)) (eqHead.map (stepS ζ sig)) where
  quot l A R := (congrFun (atomBelow.map ε' fresh) (.quot η l A R)).trans (Q.quot l A R)
  quotMk l A R x := (congrFun (atomBelow.map ε' fresh) (.quotMk η l A R x)).trans (Q.quotMk l A R x)
  quotLift l₁ l₂ A R B f h q :=
    (congrFun (atomBelow.map ε' fresh) (.quotLift η l₁ l₂ A R B f h q)).trans
      (Q.quotLift l₁ l₂ A R B f h q)
  quotInd l A R M f q :=
    (congrFun (atomBelow.map ε' fresh) (.quotInd η l A R M f q)).trans (Q.quotInd l A R M f q)
  eqSep l B x y w hB hx hy hw := by
    rw [show atomBelow ε' fresh (.ind (eqHead.map (stepS ζ sig)) 0 ![l] ![B, x] ![y]) =
      ε' (.ind eqHead 0 ![l] ![B, x] ![y]) from
        congrFun (atomBelow.map ε' fresh) (.ind eqHead 0 ![l] ![B, x] ![y])] at hw
    exact Q.eqSep l B x y w hB hx hy hw

/-- **The model of an environment of definitions, `Eq` blocks and quotients exists.** -/
theorem deq_model {ζ : Sigs} {E : Env ζ} (hD : DEQ E) :
    ∃ (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ), AEQModel ρ E ε Ep ∧ Ep.Closed := by
  induction hD with
  | nil =>
    exact ⟨fun _ => ∅, erParamsNil, ⟨⟨fun η => (nomatch η), fun η => (nomatch η)⟩,
      fun η => (nomatch η), fun η => (nomatch η), fun η => (nomatch η), fun η => (nomatch η)⟩,
      erClosed_nil _⟩
  | @«def» ζ' E' ℓ t e _ ih =>
    obtain ⟨ε', Ep', hM', hc'⟩ := ih
    let F : (Fin ℓ → Level 0) → ZFSet.{u} := fun ls => zden (asmZ ρ) ε' ![] ![] e{ls}
    let ε : Atom (ζ'.snoc (.const .def ℓ)) 0 → ZFSet.{u} := atomBelow ε' (freshDef F)
    have hmap : AtomsMap (stepS _ _) ε' ε := atomBelow.map ε' (freshDef F)
    let Ep : ErParams (ζ'.snoc (.const .def ℓ)) := Ep'.snocDef (erCoreG Ep' (znG e))
    refine ⟨ε, Ep, ⟨⟨fun η ls => ?_, fun η ls => ?_⟩, fun η => ?_, fun η => ?_, fun η => ?_,
      fun η => ?_⟩, ⟨fun η => ?_, fun η => ?_, fun η => ?_⟩⟩
    · cases η with
      | here =>
        show F ls = zden (asmZ ρ) ε ![] ![] (e.map (stepS _ _)){ls}
        rw [← Expr.map_instL, zden_map _ hmap]
      | there η =>
        show ε' (.const η ls) = zden (asmZ ρ) ε ![] ![] ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.defs.unfolds, defValue_map, ← Expr.map_instL, zden_map _ hmap]
    · cases η with
      | here =>
        show erCoreG Ep' (znG e) = er Ep (e.map (stepS _ _)){ls}
        rw [← Expr.map_instL, er_map, comap_snocDef, er_instL]
      | there η =>
        show Ep'.cst η = er Ep ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.defs.erases, defValue_map, ← Expr.map_instL, er_map, comap_snocDef]
    · cases η with
      | there η => exact old_eqAtoms (hM'.eqAtoms η)
    · cases η with
      | there η =>
        have := old_quotAtoms (fresh := freshDef F) (hM'.quotAtoms η)
        rwa [← eqHead_map] at this
    · cases η with
      | there η => exact hM'.ctorBox η
    · cases η with
      | there η => exact hM'.recrEnc η
    · cases η with
      | here =>
        show closedn 0 (erCoreG Ep' (znG e)) = true
        rw [← er_instL Ep' (fun _ => Level.zero)]
        exact erClosed hc' _
      | there η => exact hc'.cst η
    · cases η with
      | there η => exact hc'.ctor η
    · cases η with
      | there η => exact hc'.recr η
  | @eq ζ' E' _ ih =>
    obtain ⟨ε', Ep', hM', hc'⟩ := ih
    let ε : Atom (ζ'.snoc (.inductive Eq.sig)) 0 → ZFSet.{u} := atomBelow ε' freshEq
    have hmap : AtomsMap (stepS _ _) ε' ε := atomBelow.map ε' freshEq
    let Ep : ErParams (ζ'.snoc (.inductive Eq.sig)) := Ep'.snocEq
    refine ⟨ε, Ep, ⟨⟨fun η ls => ?_, fun η ls => ?_⟩, fun η => ?_, fun η => ?_, fun η => ?_,
      fun η => ?_⟩, ⟨fun η => ?_, fun η => ?_, fun η => ?_⟩⟩
    · cases η with
      | there η =>
        show ε' (.const η ls) = zden (asmZ ρ) ε ![] ![] ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.defs.unfolds, defValue_map, ← Expr.map_instL, zden_map _ hmap]
    · cases η with
      | there η =>
        show Ep'.cst η = er Ep ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.defs.erases, defValue_map, ← Expr.map_instL, er_map, comap_snocEq]
    · cases η with
      | here => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
      | there η => exact old_eqAtoms (hM'.eqAtoms η)
    · cases η with
      | there η =>
        have := old_quotAtoms (fresh := freshEq) (hM'.quotAtoms η)
        rwa [← eqHead_map] at this
    · cases η with
      | here => exact fun _ _ _ => rfl
      | there η => exact hM'.ctorBox η
    · cases η with
      | here => exact fun _ _ _ => rfl
      | there η => exact hM'.recrEnc η
    · cases η with
      | there η => exact hc'.cst η
    · cases η with
      | here => exact fun _ _ _ _ _ => rfl
      | there η => exact hc'.ctor η
    · cases η with
      | here =>
        intro s k ms m hms hm
        exact closedn_mkApps' _ _ (closedn_eqRecHead k) (fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact hms a h
          · rw [List.mem_singleton.mp h]; exact hm)
      | there η => exact hc'.recr η
  | @quot ζ' E' η₀ _ ih =>
    obtain ⟨ε', Ep', hM', hc'⟩ := ih
    let ε : Atom (ζ'.snoc .quot) 0 → ZFSet.{u} := atomBelow ε' freshQuot
    have hmap : AtomsMap (stepS _ _) ε' ε := atomBelow.map ε' freshQuot
    let Ep : ErParams (ζ'.snoc .quot) := Ep'.snocQuot
    have hEq : ∀ η : Head (ζ'.snoc .quot) (.inductive Eq.sig), AsmEqAtoms ε η := fun η => by
      cases η with
      | there η => exact old_eqAtoms (hM'.eqAtoms η)
    refine ⟨ε, Ep, ⟨⟨fun η ls => ?_, fun η ls => ?_⟩, hEq, fun η => ?_, fun η => ?_,
      fun η => ?_⟩, ⟨fun η => ?_, fun η => ?_, fun η => ?_⟩⟩
    · cases η with
      | there η =>
        show ε' (.const η ls) = zden (asmZ ρ) ε ![] ![] ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.defs.unfolds, defValue_map, ← Expr.map_instL, zden_map _ hmap]
    · cases η with
      | there η =>
        show Ep'.cst η = er Ep ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.defs.erases, defValue_map, ← Expr.map_instL, er_map, comap_snocQuot]
    · cases η with
      | here =>
        exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
          fun _ _ _ _ _ _ => rfl, (hEq (η₀.map (stepS _ _))).sep⟩
      | there η =>
        have := old_quotAtoms (fresh := freshQuot) (hM'.quotAtoms η)
        rwa [← eqHead_map] at this
    · cases η with
      | there η => exact hM'.ctorBox η
    · cases η with
      | there η => exact hM'.recrEnc η
    · cases η with
      | there η => exact hc'.cst η
    · cases η with
      | there η => exact hc'.ctor η
    · cases η with
      | there η => exact hc'.recr η

/-- **Closed terms over a well-formed environment of definitions, `Eq` blocks and quotients are
realised by their erasure**, with no further hypothesis. -/
theorem deq_closed' {ζ : Sigs} {E : Env ζ} (hD : DEQ E) (hE : EnvWF E) :
    ∃ (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ), AEQModel ρ E ε Ep ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A →
        CompF ρ (aden ρ ε ![] A) (aden ρ ε ![] t) (er Ep t) := by
  obtain ⟨ε, Ep, hM, hc⟩ := deq_model (ρ := ρ) hD
  exact ⟨ε, Ep, hM, fun ht => deq_closed hD hE hM hc ht⟩

/-- **The first-order corollary without hypotheses on the environment** (`asm_closed_foErase`
for environments of definitions, `Eq` blocks and quotients): there is a model of the environment
such that, whenever the realizers of the closed type `A` are related by the #erase value relation
`AFoValRel`, the erasure of every `t : A` evaluates and each value is the structural erasure of a
first-order source value denoting `⟦t⟧`. -/
theorem deq_closed_foErase {ζ : Sigs} {E : Env ζ} (hD : DEQ E) (hE : EnvWF E) :
    ∃ (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ), AEQModel ρ E ε Ep ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → ∀ (σ : EvalEnv) (B : Binds ζ),
        (∀ z w, RelZ (aden ρ ε ![] A) z w → AFoValRel ρ σ E B ε z w) →
        (∃ w, Ev ρ (er Ep t) w) ∧ ∀ w, Ev ρ (er Ep t) w →
          ∃ (v : Lean.Expr) (tv : Expr ζ 0 0), FirstOrderValue σ v ∧ TrM0 E B v tv ∧
            aden ρ ε ![] tv = aden ρ ε ![] t ∧ w = foErase σ v List.nil := by
  obtain ⟨ε, Ep, hM, hc⟩ := deq_model (ρ := ρ) hD
  refine ⟨ε, Ep, hM, fun ht σ B hrel => ?_⟩
  obtain ⟨h1, h2⟩ := deq_closed hD hE hM hc ht
  exact ⟨h1, fun w hw => hrel _ _ (h2 w hw).2.2⟩

end NaturalModel.Asm
