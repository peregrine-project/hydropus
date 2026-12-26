import NaturalModel.Struct3.RecEncCert
import NaturalModel.EraseSim4.EtaRec

set_option autoImplicit false

/-!
# The shipped eraser's recursor encoding as the erasure of the recursor

`recEncE`: the term the eraser emits for the recursor of a one-sort block without parameters
and indices whose recursive fields have arity `0`: the minor premises let-bound (each lifted over
the previous binders), then `recFix`'s fixpoint applied to the major premise lifted over the
`let`s. As an erasure of the recursor (`ErParams.recr`):

* `substl_recEncE`: it commutes with closing substitutions;
* `recEncE_runs`: at closed minor premises with values and a closed major premise whose value is a
  constructor tree, every value of `recGPI`'s application is a value of `recEncE`'s
  (`RecEncCert.recFix_iff`);
* `rgtX_tv`: the realizers of the trees of such a block are constructor trees.

These are the hypotheses of `Asm.genR`: the meta-theorem holds with the
recursor erased by the eraser's own encoding.
-/

namespace NaturalModel.Struct3.EmitRec

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK (PiRelL)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.RecEncGen
open NaturalModel.Struct3.RecEncCert

universe u

/-! ## Trees of blocks with recursive fields of arity `0` -/

section tv

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {nl np N : Nat} {k j : Fin N → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {ni : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}

theorem piRelL_zero {ζ : Sigs} {ℓ : Nat} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M}
    {ν : Param ℓ → Nat} {S : AsmStruct M (NaturalModel.Struct3.kleene.{u} ρ)} {n a : Nat}
    {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → M.Obj} {Δ : Ctx ζ ℓ n (n + a)}
    {P : (Fin a → M.Obj) → LBTerm → Prop} {L : LBTerm} (ha : a = 0)
    (h : PiRelL E M H ν ρ S Γ γ a Δ P L) : ∀ tv, P tv L := by
  subst ha
  cases h
  intro tv
  have e : tv = Fin.elim0 := funext fun i => i.elim0
  subst e
  assumption

theorem tele_le {T : Nat → Type} : ∀ {a b : Nat}, Tele T a b → a ≤ b := by
  intro a b Δ
  induction Δ with
  | nil => exact Nat.le_refl _
  | snoc _ _ ih => omega

theorem ctxVal_append_zero {ζ : Sigs} {ℓ : Nat} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M}
    {ν : Param ℓ → Nat} {n a : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → M.Obj} (ha : a = 0)
    (Δ : Ctx ζ ℓ n (n + a))
    (tv : Fin a → M.Obj) (h : CtxVal E M H ν Γ γ) : CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv) := by
  subst ha
  cases Δ with
  | nil =>
    have e : Fin.append γ tv = γ := by funext i; simp
    rw [e]
    exact h
  | snoc Δ' _ =>
    have := tele_le Δ'
    exact absurd this (by change ¬ (_ + 0 + 1 ≤ _ + 0); omega)

/-- **The realizers of the trees of a block with recursive fields of arity `0` are constructor
trees** (`TV`). -/
theorem rgtX_tv {ar : (c : Fin N) → Fin (j c) → Nat} (har : ∀ c i, ar c i = 0)
    {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
    {I : Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg)} {us : Fin nl → ℕ}
    {pv : Fin np → (MR hm hi ρ).Obj}
    {x : IdxSet (MR hm hi ρ) (genSigX nl np ns Ns ni N fl k j ar tg)}
    (t : Block.Tree E (MR hm hi ρ) H I us pv x) : ∀ v, RGtX hm hi t v → TV ρ iid k j v := by
  induction t with
  | sup x a ch ih =>
    intro v hv
    obtain ⟨hvv, ws, rs, rfl, hws, hrs⟩ := hv
    refine TV.mk (fl x.1 a.1) ws rs (fun f => ⟨(hws f).1.2, (hws f).1.1⟩) (fun f => ?_)
    have ha : ar (fl x.1 a.1) f = 0 := har _ _
    have hp := piRelL_zero ha (hrs f).2
    let tv : Fin (ar (fl x.1 a.1) f) → (MR hm hi ρ).Obj := fun i => absurd i.isLt (by omega)
    have hh := ctxVal_append_zero ha (((I.ctors x.1 a.1).recursive f).tele) tv a.2.2.1
    exact ih ⟨f, ⟨tv, hh⟩⟩ (rs f) (hp tv hh)

end tv

/-! ## The encoding -/

section enc

open Erasure (RecMinor recFix binderNameOf fixDefName)
open NaturalModel.EraseSim3 (substlK substlK_app substlK_closed substlK_lift closedn_recLets)
open NaturalModel.EraseSim4 (fieldVars)

theorem substl_eq_substlK : ∀ (σ : List LBTerm) (t : LBTerm), substl σ t = substlK 0 σ t
  | [], _ => rfl
  | _ :: σ, _ => substl_eq_substlK σ _

variable (iid : InductiveId) {N : Nat} (k j : Fin N → Nat)

theorem closedn_fixGG {nm tn : BinderName} {names : Fin N → List BinderName}
    (hnames : ∀ c, (names c).length = k c + j c) : closedn N (fixGG iid k j nm tn names) = true := by
  simp only [fixGG, closedn, closednD, List.length_cons, List.length_nil, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, trivial⟩
  rw [RecEncGen.closednB_iff]
  intro x hx
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx
  simp only [hnames]
  refine NaturalModel.Struct3.NatI.closedn_mkApps' ?_ ?_
  · simp only [closedn, decide_eq_true_eq]; omega
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact TargetLift.closedn_mono _ _ _ (RecEncGen.closedn_fieldVars _ a h) (by omega)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    simp only [closedn, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- **The shipped eraser's recursor encoding** for a one-sort block (`recFix` at `memG`, the minor
premises let-bound by `recLets` with the binder names of `mis`, the major premise lifted over the
`let`s). -/
def recEncE (nm t : Lean.Name) (cn : Fin N → Lean.Name) (fnames : Fin N → List Lean.Name)
    (mis : Fin N → RecMinor) (xs : List LBTerm) (m : LBTerm) : LBTerm :=
  if xs.length = N then
    recLets 0 (xs.zip (List.ofFn mis))
      (.app (recFix N 0 false (RecEncGen.memG nm t iid k j cn fnames :: List.nil) 0) (lbLift N 0 m))
  else .box

variable {iid k j} (nm t : Lean.Name) (cn : Fin N → Lean.Name) (fnames : Fin N → List Lean.Name)
  (hfn : ∀ c, (fnames c).length = k c + j c) (mis : Fin N → RecMinor)
include hfn

theorem closedn_recFixG : closedn N (recFix N 0 false (RecEncGen.memG nm t iid k j cn fnames :: List.nil) 0)
    = true := by
  rw [RecEncGen.recFix_memG nm t iid k j cn fnames hfn]
  exact closedn_fixGG iid k j (fun c => by simp [hfn])

theorem recEncE_closed (K : Nat) (xs : List LBTerm) (m : LBTerm) (hxs : ∀ a ∈ xs, closedn K a = true)
    (hm : closedn K m = true) : closedn K (recEncE iid k j nm t cn fnames mis xs m) = true := by
  unfold recEncE
  split
  · rename_i hlen
    have h := closedn_recLets K (xs.zip (List.ofFn mis)) 0
      (.app (recFix N 0 false (RecEncGen.memG nm t iid k j cn fnames :: List.nil) 0) (lbLift N 0 m))
      (fun p hp => hxs _ (List.of_mem_zip hp).1) ?_
    · simpa using h
    have hl : (xs.zip (List.ofFn mis)).length = N := by simp [hlen]
    rw [hl]
    simp only [closedn, Bool.and_eq_true, Nat.add_zero]
    refine ⟨TargetLift.closedn_mono _ _ _ (closedn_recFixG (iid := iid) nm t cn fnames hfn) (by omega), ?_⟩
    exact TargetLift.closedn_lbLift N m K 0 hm (Nat.zero_le _)
  · rfl

/-- **The encoding commutes with closing substitutions.** -/
theorem substl_recEncE (xs : List LBTerm) (m : LBTerm) (σ : List LBTerm)
    (hσ : ∀ u ∈ σ, closedn 0 u = true) :
    substl σ (recEncE iid k j nm t cn fnames mis xs m) =
      recEncE iid k j nm t cn fnames mis (xs.map (substl σ)) (substl σ m) := by
  unfold recEncE
  rw [List.length_map]
  split
  · rename_i hlen
    rw [substl_eq_substlK, NaturalModel.EraseSim4.substlK_recLets_open 0 σ _ _ hσ]
    have hl : (xs.zip (List.ofFn mis)).length = N := by simp [hlen]
    rw [hl, Nat.zero_add, substlK_app, substlK_closed _ _ _ (closedn_recFixG (iid := iid) nm t cn fnames hfn),
      substlK_lift N σ m hσ, List.zip_map_left]
    congr 1
  · rw [substl_eq_substlK]
    exact substlK_closed _ _ _ rfl

omit hfn in
theorem recLets_closed_eq : ∀ (L : List (LBTerm × RecMinor)) (d : Nat) (b : LBTerm),
    (∀ p ∈ L, closedn 0 p.1 = true) →
    recLets d L b = RecEncGen.letsN (L.map fun p => (binderNameOf p.2.name, p.1)) b
  | [], _, _, _ => rfl
  | (a, mi) :: L, d, b, h => by
    simp only [recLets, List.map_cons, RecEncGen.letsN]
    rw [TargetLift.lbLift_closedn d a 0 (h _ List.mem_cons_self),
      recLets_closed_eq L (d + 1) b (fun p hp => h p (List.mem_cons_of_mem _ hp))]

omit hfn in
theorem zip_ofFn {α β : Type} : ∀ {n : Nat} (f : Fin n → α) (g : Fin n → β),
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun c => (f c, g c)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [List.ofFn_succ, List.zip_cons_cons]
    rw [zip_ofFn]

variable {ρ : RParams} [hρ : GEnvC ρ iid N (fun c => k c + j c)]

/-- **The runs of the encoding**: at closed minor premises with closed final values and a closed
major premise whose value is a constructor tree, every value of `recGPI`'s application is a value of
`recEncE`'s. -/
theorem recEncE_runs (xs vs : Fin N → LBTerm) (m w : LBTerm) (hxs : ∀ i, closedn 0 (xs i) = true)
    (hm : closedn 0 m = true) (hxv : ∀ i, Ev ρ (xs i) (vs i))
    (hvs : ∀ i, NaturalModel.Struct3.Val ρ (vs i)) (hmw : Ev ρ m w) (htv : TV ρ iid k j w) (r : LBTerm)
    (h : Ev ρ (mkApps (.app (recGPI iid N k j (fun _ _ => 0)) m) (List.ofFn xs)) r) :
    Ev ρ (recEncE iid k j nm t cn fnames mis (List.ofFn xs) m) r := by
  unfold recEncE
  simp only [List.length_ofFn, ↓reduceIte]
  rw [zip_ofFn, recLets_closed_eq _ 0 _ (fun p hp => by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hp; exact hxs c),
    TargetLift.lbLift_closedn N m 0 hm, List.map_ofFn]
  have hg : ρ.fl.with_guarded_fix = true := by rw [hρ.h.fl]; rfl
  exact (recFix_iff nm t cn fnames hfn (fun c => binderNameOf (mis c).name) hxs hxv
    (fun c => (hvs c).2) (fun c => (hvs c).1.1) hg hmw hm htv r).mpr h

end enc

/-! ## Assembly with the eraser's recursor encoding -/

section asm

open NaturalModel.Struct3.Multi
open Erasure (RecMinor)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ρ : RParams} {L : List (GBlk ρ)}

/-- The erasure of `E.snoc` of a block with the eraser's recursor encoding: constructor `c` of
sort `s` to `construct iid (flN s c)`, the recursor to `recEncE`. -/
def EpSnocE {ζ : Sigs} {sig : Sig} (Ep : ErParams ζ) (iid : InductiveId) {N : Nat}
    (k j : Fin N → Nat) (flN : Nat → Nat → Nat) (nm t : Lean.Name) (cn : Fin N → Lean.Name)
    (fnames : Fin N → List Lean.Name) (mis : Fin N → RecMinor) : ErParams (ζ.snoc sig) :=
  EpSnocC Ep (fun s c args => mkApps (.construct iid (flN s c) List.nil) args)
    (fun _ xs m => recEncE iid k j nm t cn fnames mis xs m)

/-- **A block of `L` with recursive fields of arity `0`, its recursor erased by the eraser's
encoding** (`Asm.genR` with `recEncE`): for a block with one sort and no indices, `recEncE` is the
term the eraser emits. -/
theorem Asm.snocE (b : GBlk ρ) (hb : b ∈ L) (har : ∀ c i, b.ar c i = 0) {E : Env b.ζ}
    {H : HeadSem b.ζ (MR hm hi ρ)} {Ep : ErParams b.ζ} (h : Asm hm hi L E H Ep) (hc : Ep.Closed)
    {ι : IndSig} (e : ι = b.sig) (I : Inductive b.ζ ι) (hIb : castI e I = b.I)
    (hI : InductiveWF E I) (lev : (Fin b.nl → ℕ) → ℕ) (hlev : ∀ us, b.I.level.eval us = lev us + 1)
    (law : FlatLaw b.ns b.Ns b.N b.fl) (flN : Nat → Nat → Nat)
    (hflN : ∀ s c, flN s.val c.val = (b.fl s c).val)
    (nm t : Lean.Name) (cn : Fin b.N → Lean.Name) (fnames : Fin b.N → List Lean.Name)
    (hfn : ∀ c, (fnames c).length = b.k c + b.j c) (mis : Fin b.N → RecMinor) :
    Asm hm hi L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I))
      (EpSnocE Ep b.iid b.k b.j flN nm t cn fnames mis) := by
  have := b.genv
  have har' : b.ar = fun _ _ => 0 := funext fun c => funext fun i => har c i
  refine .genR b hb h e I hIb hI lev hlev law flN hflN (erExtendsP_EpSnocC _ _ _)
    (EpSnocC_closed hc (fun _ _ _ _ h => NaturalModel.Struct3.NatI.closedn_mkApps' rfl h)
      (fun _ K xs m hxs hm => recEncE_closed nm t cn fnames hfn mis K xs m hxs hm))
    (fun _ _ _ => rfl) (TV ρ b.iid b.k b.j)
    (fun us pv x t v hv => rgtX_tv hm hi har t v hv)
    (fun _ xs m σ hσ => substl_recEncE nm t cn fnames hfn mis xs m σ hσ)
    (fun _ xs vs m w hxs hmc hxv hvs hmw htv r hr => ?_)
  rw [har'] at hr
  exact recEncE_runs nm t cn fnames hfn mis xs vs m w hxs hmc hxv hvs hmw htv r hr

end asm

end NaturalModel.Struct3.EmitRec
