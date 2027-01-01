import NaturalModel.Struct3.TupleBlock
import NaturalModel.Struct3.AsmExt
import NaturalModel.Struct3.EmitRec
import NaturalModel.Struct3.SK.GenRecXEncE
import NaturalModel.Struct3.SK.GenPropCycEnc

set_option autoImplicit false

/-!
# A certificate for every inductive block

An `Inductive ζ ι` of Metalean is a block without nested occurrences: any number of sorts,
parameters, indices, constructors, dependent ordinary fields, recursive fields of any arity and
target, any level. `Certd.snocBlock`: every well-formed block can be added to a certified
environment, with a certificate of its head for every motive (`HeadOCc` speaks of every node). The
only condition is on the λ□ environment: it declares the constructors of the block when the block
has values that are data (`NeedsDecl`).

The certificate holds for every erasure of the block with the right runs (`ErasesBlk`), by the kind
of the block:

* a syntactic subsingleton that is always a proposition: the recursor has the values of the minor
  premise applied to boxes (`ErSub`, `headOC_C_eq_enc`), whatever the constructors are erased to;
* `TupErased I`: a syntactic subsingleton whose level is `0` at some assignments only. Its recursor
  may eliminate into every sort while its values are proofs or data, so one erasure for all
  assignments cannot inspect the major premise with a `case`. Constructors are tuples of their
  fields, the recursor applies the minor premise to the components (`headOC_tup`);
* another block with data values: constructors of λ□ and a recursor with the values of `recGPI`
  (`ErData`, `headOCc_dataZ`); where the level is `0`, its nodes are proofs;
* no condition on a block without constructors (`headOC_emptyZ`) or on a proposition that is no
  subsingleton (`headOC_prop`).

`EpBlk` is the erasure with the reference recursors `RSv` and `recGPI`; `BlockEraser.lean` has the
terms of the eraser at some kinds of block. "Every motive" means every motive that the typing rule
allows (`Inductive.RecAllowed`): `Prop` only for a proposition that is no syntactic subsingleton,
such as `Acc`.
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics EraseProof Classical
open NaturalModel.SetModel.Real (RParams ErParams Ev substl_closed substl_app)
open NaturalModel.Struct3 (propSigN)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.Multi (EpSnocC EpSnocG EpSnocS erExtendsP_EpSnocC EpSnocC_closed
  EpSnocG_closed EpSnocS_closed QL)
open NaturalModel.Struct3.PropAx (erExtendsP_EpSnoc)

universe u

/-! ## Blocks without constructors, at every level -/

section empty

variable {M : StructModel.{u}}

/-- A member of the type of a sort of a block gives a tree, at every level. -/
theorem nonempty_tree_of_mem {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig}
    {I : Inductive ζ ι} {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.Obj} {Sm : SmallModelK M}
    (hs : ∀ k, I.level.eval us = k + 1 → ∀ x, Sm.Small k (Block.Tree E M H I us pv x))
    {s : Fin ι.nsorts} {iv : Fin (ι.nindices s) → M.Obj} {o : M.Obj}
    (hmem : M.Mem o (M.decode (Block.indVal E M H I us pv Sm s iv))) :
    Nonempty (Block.Tree E M H I us pv ⟨s, iv⟩) := by
  unfold Block.indVal at hmem
  cases hl : I.level.eval us with
  | zero =>
    simp only [hl] at hmem
    rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
    exact hmem.2
  | succ k =>
    simp only [hl] at hmem
    rw [dite_eq_left (hs k hl _), M.decode_tyVal] at hmem
    obtain ⟨y, -⟩ := hmem
    exact ⟨Sm.codeKEquiv _ y⟩

/-- **The certificate of a block without constructors, at every level** (`False`, `PEmpty`), for
every erasure and every relation of its trees: no valuation makes a major premise exist. -/
theorem headOC_emptyZ {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M} {ι : IndSig} (I : Inductive ζ₀ ι)
    (hc : ∀ s, ι.nctors s = 0)
    (hs : ∀ us k, I.level.eval us = k + 1 → ∀ pv x, Sm.Small k (Block.Tree E₀ M H₀ I us pv x))
    {Ep : ErParams (ζ₀.snoc (.inductive ι))} :
    NaturalModel.Struct3.HeadOC S (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive ι) (blockSem Sm (recrVal Sm) E₀ H₀ I)) Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp' hE' HS'
  refine ⟨?_, ?_⟩
  · intro n Γ s c
    exact Fin.elim0 (Fin.cast (hc s) c)
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ _ _ _ hΓ
    have key : ∀ e T, Real E' H' S Ep' (canonPf E') Γ e T := by
      intro e T γ σ hσ
      exfalso
      have hmem := (snd hE' HS' hΓ hmaj.left (rctx_ctxVal hσ)).2
      rw [den_ind, hX.ind Head.here] at hmem
      obtain ⟨t⟩ := nonempty_tree_of_mem (fun k hk => hs _ k hk _) hmem
      cases t with
      | sup x a ch => exact Fin.elim0 (Fin.cast (hc _) a.1)
    exact ⟨fun _ => key _ _, fun _ => key _ _⟩

end empty

/-! ## The two kinds of block -/

section kinds

variable {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι)

/-- **The blocks erased to tuples**: syntactic subsingletons with a constructor that are propositions
at some assignment of the universe levels and data at another (`PUnit.{u}` in `Sort u`). -/
def TupErased : Prop :=
  I.Subsingleton ∧ (∃ s, ι.nctors s ≠ 0) ∧ (∃ us, I.level.eval us = 0) ∧ ∃ us, I.level.eval us ≠ 0

/-- **The blocks whose constructors λ□ has to declare**: they have a constructor, their values are
data at some assignment and they are not erased to tuples. -/
def NeedsDecl : Prop := (∃ s, ι.nctors s ≠ 0) ∧ (∃ us, I.level.eval us ≠ 0) ∧ ¬ TupErased I

/-- The number of fields of the constructor of the sort `s` of a block erased to tuples. -/
def nf1 (ι : IndSig) (s : Nat) : Nat :=
  if h : s < ι.nsorts then
    if h' : 0 < ι.nctors ⟨s, h⟩ then (ι.ctors ⟨s, h⟩ ⟨0, h'⟩).nfields else 0
  else 0

/-- The erasure of an appended block to tuples. -/
abbrev EpSnocT (Ep : ErParams ζ) (ι : IndSig) : ErParams (ζ.snoc (.inductive ι)) :=
  EpSnocC Ep (fun s _ args => mkApps (tupF (nf1 ι s)) args)
    (fun s xs t => mkApps (xs.getD s .box) (List.ofFn fun f : Fin (nf1 ι s) => .app t (projT (nf1 ι s) f)))

/-- **The erasure of an appended block** by the reference recursors: to tuples; to boxes and `RSv`
for a subsingleton that is always a proposition; to the λ□ constructors of `iid` and the recursor
`recGPI` for every other block. -/
noncomputable def EpBlk (Ep : ErParams ζ) (iid : InductiveId) : ErParams (ζ.snoc (.inductive ι)) :=
  if TupErased I then EpSnocT Ep ι
  else if I.Subsingleton ∧ ∀ us, I.level.eval us = 0 then EpSnocS Ep ι
  else EpSnocG Ep iid (NT ι.nsorts ι.nctors) (fun i => (ctorT ι i).nfields)
    (fun i => (ctorT ι i).nrecFields) (fun i => (ctorT ι i).recursiveArity) (flNT ι.nsorts ι.nctors)

/-! ## The erasures a block may have

The certificate holds for every erasure with the right runs: the reference recursors, and the terms
of the eraser for which `BlockEraser.lean` proves these runs. -/

/-- The recursor of a syntactic subsingleton that is always a proposition may be erased to `r`: `r`
commutes with closing substitutions and has the values of `RSv` (the minor premise applied to
boxes) at closed minor premises and the major premise `□`. -/
structure ErSub (ρ : RParams) (ι : IndSig) (r : Nat → List LBTerm → LBTerm → LBTerm) : Prop where
  subst : ∀ (s : Nat) xs t (σ : List LBTerm), (∀ u ∈ σ, closedn 0 u = true) →
    substl σ (r s xs t) = r s (xs.map (substl σ)) (substl σ t)
  runs : ∀ (s : Fin ι.nsorts) (xs : List LBTerm), xs.length = NT ι.nsorts ι.nctors →
    (∀ x ∈ xs, closedn 0 x = true) → ∀ v,
    Ev ρ (RSv ι.nctors (flT ι.nctors) (fun i => (ctorT ι i).nfields)
      (fun i => (ctorT ι i).nrecFields) (fun i => (ctorT ι i).recursiveArity)
      (fun i => (ctorT ι i).recursiveTarget) (ι.nsorts + 1) s xs) v → Ev ρ (r s xs .box) v

/-- The λ□ values of the trees of a block: a constructor applied to values; a recursive field of
arity `0` is again such a value. -/
inductive TVal (ρ : RParams) (iid : InductiveId) {N : Nat} (k j : Fin N → Nat)
    (ar : (c : Fin N) → Fin (j c) → Nat) : LBTerm → Prop
  | mk (c : Fin N) (ws : Fin (k c) → LBTerm) (rs : Fin (j c) → LBTerm) (hws : ∀ i, Val ρ (ws i))
      (hrs : ∀ i, Val ρ (rs i)) (ht : ∀ i, ar c i = 0 → TVal ρ iid k j ar (rs i)) :
      TVal ρ iid k j ar (mkApps (.construct iid c.val List.nil) (List.ofFn ws ++ List.ofFn rs))

/-- The recursor of a block of data with constructors of `k c` ordinary and `j c` recursive fields
may be erased to `r`: `r` has the values of `recGPI` at closed minor premises with values and a
closed major premise whose value is that of a tree, also before a closing substitution. -/
structure ErData (ρ : RParams) (iid : InductiveId) {N : Nat} (k j : Fin N → Nat)
    (ar : (c : Fin N) → Fin (j c) → Nat) (r : Nat → List LBTerm → LBTerm → LBTerm) : Prop where
  subst : ∀ (s : Nat) xs m (σ : List LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
    (∀ x ∈ xs, closedn σ.length x = true) → closedn σ.length m = true →
    (∀ x ∈ xs, ∃ v, Ev ρ (substl σ x) v ∧ Val ρ v) →
    (∃ w, Ev ρ (substl σ m) w ∧ TVal ρ iid k j ar w) →
    (∃ v, Ev ρ (mkApps (.app (recGPI iid N k j ar) (substl σ m)) (xs.map (substl σ))) v) →
    ∀ v, Ev ρ (r s (xs.map (substl σ)) (substl σ m)) v → Ev ρ (substl σ (r s xs m)) v
  runs : ∀ (s : Nat) (xs vs : Fin N → LBTerm) (m w : LBTerm), (∀ i, closedn 0 (xs i) = true) →
    closedn 0 m = true → (∀ i, Ev ρ (xs i) (vs i)) → (∀ i, Val ρ (vs i)) → Ev ρ m w →
    TVal ρ iid k j ar w → ∀ v,
    Ev ρ (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) v → Ev ρ (r s (List.ofFn xs) m) v

/-- **`Ep'` erases the head of the block `I` correctly**, by the kind of the block. Nothing is asked
of a block without constructors, nor of a proposition that is no syntactic subsingleton. -/
structure ErasesBlk (ρ : RParams) (iid : InductiveId) (Ep' : ErParams (ζ.snoc (.inductive ι))) :
    Prop where
  sub : I.Subsingleton → (∀ us, I.level.eval us = 0) → (∃ s, ι.nctors s ≠ 0) →
    ErSub ρ ι (Ep'.recr Head.here)
  tup : TupErased I →
    (∀ s c args, Ep'.ctor Head.here s c args = mkApps (tupF (nf1 ι s)) args) ∧
    ∀ s xs t, Ep'.recr Head.here s xs t =
      mkApps (xs.getD s .box) (List.ofFn fun f : Fin (nf1 ι s) => .app t (projT (nf1 ι s) f))
  data : NeedsDecl I →
    (∀ s c args, Ep'.ctor Head.here s c args =
      mkApps (.construct iid (flNT ι.nsorts ι.nctors s c) List.nil) args) ∧
    ErData ρ iid (fun i => (ctorT ι i).nfields) (fun i => (ctorT ι i).nrecFields)
      (fun i => (ctorT ι i).recursiveArity) (Ep'.recr Head.here)

theorem erData_recGPI (ρ : RParams) (iid : InductiveId) {N : Nat} (k j : Fin N → Nat)
    (ar : (c : Fin N) → Fin (j c) → Nat) :
    ErData ρ iid k j ar (fun _ xs m => mkApps (.app (recGPI iid N k j ar) m) xs) where
  subst _ xs m σ _ _ _ _ _ _ v hv := by
    rw [NaturalModel.EraseSim2.substl_mkApps, substl_app, substl_closed σ _ closedn_recGP]
    exact hv
  runs _ _ _ _ _ _ _ _ _ _ _ _ hv := hv

theorem recSub_eq (ι : IndSig) (s : Fin ι.nsorts) (xs : List LBTerm) (t : LBTerm) :
    NaturalModel.Struct3.PropAxRun.recSub ι s xs t =
      RSv ι.nctors (flT ι.nctors) (fun i => (ctorT ι i).nfields)
        (fun i => (ctorT ι i).nrecFields) (fun i => (ctorT ι i).recursiveArity)
        (fun i => (ctorT ι i).recursiveTarget) (ι.nsorts + 1) s xs := by
  show (if h : s.val < ι.nsorts then _ else _) = _
  rw [dite_eq_left s.isLt]

theorem erSub_recSub (ρ : RParams) (ι : IndSig) :
    ErSub ρ ι (NaturalModel.Struct3.PropAxRun.recSub ι) where
  subst s xs t σ hσ := by
    by_cases h : s < ι.nsorts
    · rw [recSub_eq ι ⟨s, h⟩, recSub_eq ι ⟨s, h⟩, substl_RSv _ _ _ _ _ _ hσ]
    · have hb : ∀ xs t, NaturalModel.Struct3.PropAxRun.recSub ι s xs t = .box := fun xs t => by
        show (if h : s < ι.nsorts then _ else _) = _
        rw [dite_eq_right h]
      rw [hb, hb, substl_closed σ _ rfl]
  runs s xs _ _ v hv := by
    rw [recSub_eq]
    exact hv

/-- **The reference erasure is one of them.** -/
theorem erasesBlk_EpBlk (ρ : RParams) (Ep : ErParams ζ) (iid : InductiveId) :
    ErasesBlk I ρ iid (EpBlk I Ep iid) where
  sub hs h0 _ := by
    have hT : ¬ TupErased I := fun h => h.2.2.2.elim fun us h => h (h0 us)
    rw [EpBlk, ite_eq_right hT, ite_eq_left ⟨hs, h0⟩]
    exact erSub_recSub ρ ι
  tup hT := by
    rw [EpBlk, ite_eq_left hT]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  data hd := by
    rw [EpBlk, ite_eq_right hd.2.2, ite_eq_right fun h => hd.2.1.elim fun us h' => h' (h.2 us)]
    exact ⟨fun _ _ _ => rfl, erData_recGPI _ _ _ _ _⟩

theorem EpSnocT_closed {Ep : ErParams ζ} (h₀ : Ep.Closed) (ι : IndSig) : (EpSnocT Ep ι).Closed :=
  EpSnocC_closed h₀
    (fun _ _ _ _ h => NatI.closedn_mkApps' (TargetLift.closedn_mono _ _ _ (closedn_tupF _) (Nat.zero_le _)) h)
    (fun s _ xs t hxs ht => by
      refine NatI.closedn_mkApps' ?_ fun a ha => ?_
      · rw [List.getD_eq_getElem?_getD]
        cases h : xs[s]? with
        | none => rfl
        | some x => exact hxs x (List.mem_of_getElem? h)
      · obtain ⟨f, rfl⟩ := List.mem_ofFn.1 ha
        simp only [closedn, Bool.and_eq_true]
        exact ⟨ht, TargetLift.closedn_mono _ _ _ (closedn_projT f) (Nat.zero_le _)⟩)

theorem EpBlk_closed {Ep : ErParams ζ} (h₀ : Ep.Closed) (iid : InductiveId) :
    (EpBlk I Ep iid).Closed := by
  unfold EpBlk
  split
  · exact EpSnocT_closed h₀ ι
  · split
    · exact EpSnocS_closed h₀ ι
    · exact EpSnocG_closed h₀ _ _ _ _ _ _

theorem erExtendsP_EpBlk (Ep : ErParams ζ) (iid : InductiveId) :
    ErExtendsP (Sigs.Prefix.step .refl) Ep (EpBlk I Ep iid) := by
  unfold EpBlk
  split
  · exact erExtendsP_EpSnocC _ _ _
  · split
    · exact erExtendsP_EpSnoc _ _ _
    · exact erExtendsP_EpSnocC _ _ _

/-- The shape of a constructor without recursive fields. -/
theorem ctorSig_of_no_recursive {n : Nat} : ∀ (D : CtorSig n), D.nrecFields = 0 →
    D = { nfields := D.nfields, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }
  | ⟨nf, nr, ar, tg⟩, h => by
    obtain rfl : nr = 0 := h
    simp only [CtorSig.mk.injEq, heq_eq_eq, true_and]
    exact ⟨funext fun i => i.elim0, funext fun i => i.elim0⟩

/-- The fields of a subsingleton are proofs where its level is `0`. -/
theorem field_level_zero {I : Inductive ζ ι} (hsub : I.Subsingleton) {us : Fin ι.nlevels → Nat}
    (h0 : I.level.eval us = 0) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nfields) : ((I.ctors s c).ordinary f).level.eval us = 0 :=
  Nat.le_zero.1 (h0 ▸ hsub.ordinary s c f us)

end kinds

/-! ## The relation family for all blocks -/

section fam

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}

/-- **`RGtX` at any signature**, the constructors numbered by `flT` under the λ□ name `iid`. -/
def RGtI (iid : InductiveId) {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {ι : IndSig}
    {I : Inductive ζ ι} {us : Fin ι.nlevels → ℕ} {pv : Fin ι.nparams → (MR hm hi ρ).Obj}
    {x : IdxSet (MR hm hi ρ) ι} (t : Block.Tree E (MR hm hi ρ) H I us pv x) : LBTerm → Prop :=
  IW.rec (motive := fun _ _ => LBTerm → Prop)
    (fun x a _ ih v => Val ρ v ∧
      ∃ (ws : Fin (ι.ctors x.1 a.1).nfields → LBTerm) (rs : Fin (ι.ctors x.1 a.1).nrecFields → LBTerm),
        v = mkApps (.construct iid (flT ι.nctors x.1 a.1).val List.nil) (List.ofFn ws ++ List.ofFn rs) ∧
        (∀ f, Val ρ (ws f) ∧
          (SR hm hi ρ).RelO
            ((MR hm hi ρ).decode
              (den E (MR hm hi ρ) H us
                (I.params ++ (I.ctors x.1 a.1).ordinaryTeleAux f.val f.isLt.le)
                ((I.ctors x.1 a.1).ordinary f).type
                (Fin.append pv (fun i : Fin f.val => a.2.1 (i.castLE f.isLt.le))))) (a.2.1 f) (ws f)) ∧
        ∀ f, Val ρ (rs f) ∧
          PiRelL E (MR hm hi ρ) H us ρ
            (SR hm hi ρ) (Block.fieldCtx I x.1 a.1)
            (Fin.append pv a.2.1) ((ι.ctors x.1 a.1).recursiveArity f) ((I.ctors x.1 a.1).recursive f).tele
            (fun tv w => ∀ h, ih ⟨f, tv, h⟩ w) (rs f))
    t

/-- **One relation family for all blocks**: `RTup` on the trees of the blocks erased to tuples,
`RGtI` at the λ□ name `nm E I` on the trees of every other block. -/
def WU (nm : ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Inductive ζ ι → InductiveId) :
    TreeRelK (MR hm hi ρ) LBTerm :=
  fun {_} E _ {_} I _ _ _ t v => (TupErased I ∧ RTup hm hi t v) ∨ (¬ TupErased I ∧ RGtI hm hi (nm E I) t v)

/-- The interpretation of all blocks. -/
noncomputable abbrev IndU (nm : ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Inductive ζ ι → InductiveId) :
    IndInterp (MR hm hi ρ) := structInterpK (SKX hm hi (WU hm hi nm))

variable (W : TreeRelK (MR hm hi ρ) LBTerm)

/-- **The certificate of every block erased to tuples.** -/
theorem headOC_tupErased {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {ι : IndSig}
    (I : Inductive ζ ι) (hT : TupErased I)
    (hW : ∀ us pv x t v, W E H I us pv x t v ↔ RTup hm hi t v)
    (hsm : ∀ us k, I.level.eval us = k + 1 → ∀ pv x, (SKX hm hi W).Small k
      (Block.Tree E (MR hm hi ρ) H I us pv x))
    (hE : EnvWF (E.snoc (.inductive I)))
    (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E (MR hm hi ρ) H ν)
    {Ep' : ErParams (ζ.snoc (.inductive ι))}
    (hc : ∀ s c args, Ep'.ctor Head.here s c args = mkApps (tupF (nf1 ι s)) args)
    (hr : ∀ s xs t, Ep'.recr Head.here s xs t =
      mkApps (xs.getD s .box) (List.ofFn fun f : Fin (nf1 ι s) => .app t (projT (nf1 ι s) f))) :
    HeadOC (SR hm hi ρ) (E.snoc (.inductive I))
      (H.snoc (sig := .inductive ι) (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E H I))
      Ep' Head.here := by
  have hsub := hT.1
  have hle := nctors_le_one hsub
  have h0 : ¬ ∀ s, ι.nctors s = 0 := fun h => hT.2.1.elim fun s hs => hs (h s)
  cases ι with
  | mk nl np ns ni Ns C =>
  obtain rfl : ns = 1 := hsub.single
  obtain rfl : Ns = fun _ => 1 := by
    funext s
    have h1 : Ns s ≤ 1 := hle s
    have h2 : ¬ Ns s = 0 := fun h => h0 fun s' => by
      rw [Subsingleton.elim s' s]; exact h
    omega
  obtain ⟨k, rfl⟩ : ∃ k : Fin 1 → Nat, C = fun s _ =>
      { nfields := k s, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] } := by
    refine ⟨fun s => (C s 0).nfields, ?_⟩
    funext s c
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact ctorSig_of_no_recursive _ (hsub.no_recursive s 0)
  have hk : ∀ s : Fin 1, nf1 (propSigN nl np 1 k ni) s.val = k s := fun s => by
    obtain rfl : s = 0 := Subsingleton.elim _ _
    simp [nf1]
  refine fun {_} => headOC_tup hm hi W I (fun us => I.level.eval us - 1)
    (fun us h => (Nat.succ_pred_eq_of_ne_zero h).symm) hW
    (fun us h => hsm us _ (Nat.succ_pred_eq_of_ne_zero h).symm)
    (fun us h s f => field_level_zero hsub h s 0 f) hE HS (fun s c args => ?_) (fun s xs t => ?_)
  · exact (hc s.val c args).trans (by rw [hk])
  · exact (hr s.val xs t).trans (by rw [hk])

/-- The realizers of the trees of a block are values `TVal`. -/
theorem rgtX_tval {nl np N ns : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
    {iid : InductiveId} [GEnvC ρ iid N (fun c => k c + j c)] {Ns ni : Fin ns → Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
    {I : Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg)} {us : Fin nl → ℕ}
    {pv : Fin np → (MR hm hi ρ).Obj}
    {x : IdxSet (MR hm hi ρ) (genSigX nl np ns Ns ni N fl k j ar tg)}
    (t : Block.Tree E (MR hm hi ρ) H I us pv x) : ∀ v, RGtX hm hi t v → TVal ρ iid k j ar v := by
  induction t with
  | sup x a ch ih =>
    intro v hv
    obtain ⟨-, ws, rs, rfl, hws, hrs⟩ := hv
    refine TVal.mk (fl x.1 a.1) ws rs (fun f => (hws f).1) (fun f => (hrs f).1) (fun f ha => ?_)
    have hp := EmitRec.piRelL_zero ha (hrs f).2
    let tv : Fin (ar (fl x.1 a.1) f) → (MR hm hi ρ).Obj := fun i => absurd i.isLt (by omega)
    have hh := EmitRec.ctxVal_append_zero ha (((I.ctors x.1 a.1).recursive f).tele) tv a.2.2.1
    exact ih ⟨f, ⟨tv, hh⟩⟩ (rs f) (hp tv hh)

/-- **The certificate of a block of `genSigX` that is no syntactic subsingleton where its level is
`0`**, for every erasure with the runs `ErData`. -/
theorem headOCc_dataZ {nl np N ns : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
    {iid : InductiveId} [GEnvC ρ iid N (fun c => k c + j c)] {Ns ni : Fin ns → Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)}
    (I : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg)) (lev : (Fin nl → ℕ) → ℕ)
    (hW : ∀ us pv xi t v, W E₀ H₀ I us pv xi t v ↔ RGtX hm hi t v)
    (hlev : ∀ us, I.level.eval us ≠ 0 → I.level.eval us = lev us + 1)
    (hsm : ∀ us, I.level.eval us ≠ 0 → ∀ pv x, (SKX hm hi W).Small (lev us)
      (Block.Tree E₀ (MR hm hi ρ) H₀ I us pv x))
    (hz : ∀ us, I.level.eval us = 0 → ¬ I.Subsingleton) (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi ρ) H₀ ν)
    (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    {Ep : ErParams (ζ₀.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))}
    (hEpc : ∀ s c args, Ep.ctor Head.here s c args = mkApps (.construct iid (flN s c) List.nil) args)
    (hEpr : ErData ρ iid k j ar (Ep.recr Head.here)) :
    HeadOCc (SR hm hi ρ) (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg))
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)) Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp hc' hE' HS'
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds ihrec _ _ hpsd hfdsd _
    exact oc_ctor_genX hm hi W I lev hlev hW hsm hE' HS' pre hX hE₀ HS₀ flN hflN
      (fun s c args => (hEp.ctor _ s c args).trans (hEpc s c args)) hd ihfds ihrec hpsd hfdsd
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ ihmaj
    exact oc_recr_genX_encE hm hi W I lev hlev hW hsm hE' HS' pre hX hE₀ HS₀ hz law hc'
      (TVal ρ iid k j ar) (fun us pv x t v hv => rgtX_tval hm hi t v hv)
      (fun s xs m σ hσ hx hm h1 h2 h0 r hr => by
        rw [hEp.recr] at hr ⊢; exact hEpr.subst s xs m σ hσ hx hm h1 h2 h0 r hr)
      (fun s xs vs m w h1 h2 h3 h4 h5 h6 r hr => by
        rw [hEp.recr]; exact hEpr.runs s xs vs m w h1 h2 h3 h4 h5 h6 r hr)
      hal hps hms hmins his hmaj hres ihmins ihmaj

/-- **The certificate of every block that is not erased to tuples.** -/
theorem headOC_notTup {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {ι : IndSig}
    (I : Inductive ζ ι) (hT : ¬ TupErased I) (iid : InductiveId)
    (hdecl : NeedsDecl I → GEnv ρ iid (NT ι.nsorts ι.nctors)
      (fun i => (ctorT ι i).nfields + (ctorT ι i).nrecFields))
    (hW : ∀ us pv x t v, W E H I us pv x t v ↔ RGtI hm hi iid t v)
    (hsm : ∀ us k, I.level.eval us = k + 1 → ∀ pv x, (SKX hm hi W).Small k
      (Block.Tree E (MR hm hi ρ) H I us pv x))
    (hE : EnvWF (E.snoc (.inductive I)))
    (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E (MR hm hi ρ) H ν)
    {Ep' : ErParams (ζ.snoc (.inductive ι))} (hEp : ErasesBlk I ρ iid Ep') :
    HeadOCc (SR hm hi ρ) (E.snoc (.inductive I))
      (H.snoc (sig := .inductive ι) (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E H I))
      Ep' Head.here := by
  rcases Classical.em (∀ s, ι.nctors s = 0) with h0 | h0
  · exact fun {_} => headOCc_of_headOC (fun {_} => headOC_emptyZ _ _ I h0 hsm)
  replace h0 := not_forall.1 h0
  rcases Classical.em (∀ us, I.level.eval us = 0) with hp | hp
  · rcases Classical.em I.Subsingleton with hs | hs
    · have hl : I.level = .zero := Level.ext fun us => hp us
      have hr := hEp.sub hs hp h0
      exact fun {_} => headOC_C_eq_enc _ _ (genSigX_complete ι) (lawT _ _) (nctors_le_one hs) (ι.nsorts + 1)
        (Nat.lt_succ_self _) I hl
        (fun s c f => Level.ext fun us => field_level_zero hs (hp us) s c f) hE HS
        (fun s xs t σ hσ => hr.subst s xs t σ hσ) (fun s xs hl hx v hv => hr.runs s xs hl hx v hv)
    · exact fun {_} => headOCc_of_headOC (fun {_} => headOC_prop _ I hp hs)
  have hN : NeedsDecl I := ⟨h0, not_forall.1 hp, hT⟩
  replace hdecl := hdecl hN
  replace hEp := hEp.data hN
  have hz : ∀ us, I.level.eval us = 0 → ¬ I.Subsingleton :=
    fun us h hs => hT ⟨hs, h0, ⟨us, h⟩, not_forall.1 hp⟩
  clear hN h0 hp hT
  cases ι with
  | mk nl np ns ni Ns C =>
  obtain ⟨D, hD⟩ : ∃ D : Fin (NT ns Ns) → CtorSig ns, D = ctorT ⟨nl, np, ns, ni, Ns, C⟩ := ⟨_, rfl⟩
  have hC : C = fun s c =>
      { nfields := (D (flT Ns s c)).nfields
        nrecFields := (D (flT Ns s c)).nrecFields
        recursiveArity := (D (flT Ns s c)).recursiveArity
        recursiveTarget := (D (flT Ns s c)).recursiveTarget } := by
    subst hD
    funext s c
    exact (ctorT_flT ⟨nl, np, ns, ni, Ns, C⟩ s c).symm
  rw [← hD] at hdecl hEp
  subst hC
  clear hD
  have : GEnvC ρ iid (NT ns Ns) (fun i => (D i).nfields + (D i).nrecFields) := ⟨hdecl⟩
  exact fun {_} => headOCc_dataZ hm hi (k := fun i => (D i).nfields) (j := fun i => (D i).nrecFields)
    (ar := fun i => (D i).recursiveArity) (tg := fun i => (D i).recursiveTarget) (iid := iid)
    W I (fun us => I.level.eval us - 1) hW
    (fun us h => (Nat.succ_pred_eq_of_ne_zero h).symm)
    (fun us h => hsm us _ (Nat.succ_pred_eq_of_ne_zero h).symm)
    hz hE HS (lawT ns Ns) (flNT ns Ns) (flNT_spec ns Ns) hEp.1 hEp.2

/-- **The certificate of every well-formed block**, in the interpretation `IndU nm`, for every
erasure of the block with the right runs (`ErasesBlk`): at every motive, parameters, indices and
fields. -/
theorem headOC_block (nm : ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Inductive ζ ι → InductiveId)
    {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {ι : IndSig}
    (I : Inductive ζ ι) (hE : EnvWF E) (hI : InductiveWF E I)
    (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E (MR hm hi ρ) H ν)
    (hdecl : NeedsDecl I → GEnv ρ (nm E I) (NT ι.nsorts ι.nctors)
      (fun i => (ctorT ι i).nfields + (ctorT ι i).nrecFields))
    {Ep' : ErParams (ζ.snoc (.inductive ι))} (hEp : ErasesBlk I ρ (nm E I) Ep') :
    HeadOCc (SR hm hi ρ) (E.snoc (.inductive I)) (H.snoc ((IndU hm hi nm).sem E H I))
      Ep' Head.here := by
  have hE' : EnvWF (E.snoc (.inductive I)) := .snoc hE (.inductive hI)
  have hsm : ∀ us k, I.level.eval us = k + 1 → ∀ pv x, (SKX hm hi (WU hm hi nm)).Small k
      (Block.Tree E (MR hm hi ρ) H I us pv x) :=
    fun us k hk pv x => small_tree_of_wf _ hE hI (HS us) hk pv x
  rcases Classical.em (TupErased I) with hT | hT
  · exact fun {_} => headOCc_of_headOC (fun {_} => headOC_tupErased hm hi (WU hm hi nm) I hT
      (fun us pv x t v => by simp only [WU, hT, true_and, not_true_eq_false, false_and, or_false])
      hsm hE' HS (hEp.tup hT).1 (hEp.tup hT).2)
  · exact fun {_} => headOC_notTup hm hi (WU hm hi nm) I hT (nm E I) hdecl
      (fun us pv x t v => by simp only [WU, hT, false_and, not_false_eq_true, true_and, false_or])
      hsm hE' HS hEp

end fam

end NaturalModel.Struct3.SK

namespace NaturalModel.Struct3.Certd

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.Multi (QL)

universe u

variable {κ : ℕ → Cardinal.{u}} {hm : StrictMono κ} {hi : ∀ n, (κ n).IsInaccessible} {ρ : RParams}

/-- **Every well-formed block can be added to a certified environment**, its constructors and its
recursors allowed, erased in any way with the right runs (`ErasesBlk`). The λ□ environment has to
declare the constructors of a block that has data values (`NeedsDecl`). -/
theorem snocErased {nm : ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Inductive ζ ι → InductiveId}
    {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} {C : HeadClass ζ}
    (h : Certd (SR hm hi ρ) (QL hm hi ρ) (IndU hm hi nm) E H Ep C) {ι : IndSig} (I : Inductive ζ ι)
    (hI : InductiveWF E I)
    (hdecl : NeedsDecl I → GEnv ρ (nm E I) (NT ι.nsorts ι.nctors)
      (fun i => (ctorT ι i).nfields + (ctorT ι i).nrecFields))
    {Ep' : ErParams (ζ.snoc (.inductive ι))} (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep')
    (hc : Ep'.Closed) (hEp : ErasesBlk I ρ (nm E I) Ep') :
    Certd (SR hm hi ρ) (QL hm hi ρ) (IndU hm hi nm) (E.snoc (.inductive I))
      (H.snoc ((IndU hm hi nm).sem E H I)) Ep' (C.snoc True) :=
  h.snocCert (.snoc h.wf (.inductive hI)) h.model.ind hext hc
    fun _ => headOC_block hm hi nm I h.wf hI h.sound hdecl hEp

/-- `snocErased` for the reference erasure `EpBlk`. -/
theorem snocBlock {nm : ∀ {ζ : Sigs}, Env ζ → ∀ {ι : IndSig}, Inductive ζ ι → InductiveId}
    {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} {C : HeadClass ζ}
    (h : Certd (SR hm hi ρ) (QL hm hi ρ) (IndU hm hi nm) E H Ep C) {ι : IndSig} (I : Inductive ζ ι)
    (hI : InductiveWF E I)
    (hdecl : NeedsDecl I → GEnv ρ (nm E I) (NT ι.nsorts ι.nctors)
      (fun i => (ctorT ι i).nfields + (ctorT ι i).nrecFields)) :
    Certd (SR hm hi ρ) (QL hm hi ρ) (IndU hm hi nm) (E.snoc (.inductive I))
      (H.snoc ((IndU hm hi nm).sem E H I)) (EpBlk I Ep (nm E I)) (C.snoc True) :=
  h.snocErased I hI hdecl (erExtendsP_EpBlk I Ep _) (EpBlk_closed I h.closed _)
    (erasesBlk_EpBlk I ρ Ep _)

end NaturalModel.Struct3.Certd
