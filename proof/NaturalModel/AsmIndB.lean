import NaturalModel.AsmIndW
import NaturalModel.ZInd
import NaturalModel.AsmReal

open Metalean.OldSet

/-!
# The interpretation of a block without indices in the assembly model

For a block `I` whose sorts have no indices and whose recursive fields have arity `0`, at universe
levels `ls` with `I.level{ls}.eval ![] = k + 1` (not propositional):

* `fdom`: the domain of an ordinary field, the carrier of the assembly denotation of its type,
  guarded by membership in `U_ k` (Metalean's `DomsIn`);
* `acodes`: the constructor codes (`FCode`) of the block over these domains, with the keys
  `akey s` of the sorts; `aFR`: the realizer relation of an ordinary field (the relation of the
  assembly denotation of its type);
* `AsmIndAtoms`: the conditions on the atoms of the block;
* `asm_indForm`, `asm_indCtor`: the formation rule and the introduction rule under them;
* `actor_value`: the value relation of constructors.
-/

namespace NaturalModel.Asm.IndB

open ZFSet NaturalModel.SetModel EraseProof Metalean NaturalModel.ZSem NaturalModel.Asm.IndW
open NaturalModel.SetModel.Real (RParams Ev Final)

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-! ## Telescopes of dependent domains -/

section Tele

variable {n nf : Nat}

/-- The telescope of the domains `doms 0, …, doms (k-1)`. -/
noncomputable def teleAux (doms : (f : Fin nf) → Dom.{u} (n + f.val)) :
    (k : Nat) → k ≤ nf → SemTele.{u} n (n + k)
  | 0, _ => .nil
  | k + 1, h => .snoc (teleAux doms k (by omega)) (doms ⟨k, h⟩)

/-- The telescope of all the domains. -/
noncomputable def teleOf (doms : (f : Fin nf) → Dom.{u} (n + f.val)) : SemTele.{u} n (n + nf) :=
  teleAux doms nf le_rfl

theorem reach_teleAux (doms : (f : Fin nf) → Dom.{u} (n + f.val)) (γ : Slots.{u} n)
    (v : Fin nf → ZFSet.{u})
    (hv : ∀ f : Fin nf, v f ∈ doms f (Fin.append γ fun j : Fin f.val => v (j.castLE f.isLt.le))) :
    ∀ (k : Nat) (h : k ≤ nf),
      Reachable (· = γ) (teleAux doms k h) (Fin.append γ (fun j : Fin k => v (j.castLE h)))
  | 0, _ => .nil (Set.mem_singleton_iff.mpr (funext fun i => Fin.append_left γ _ i))
  | k + 1, h => by
    refine .snoc ?_ ?_
    · have e : Fin.init (Fin.append (m := n) (n := k + 1) γ fun j : Fin (k + 1) => v (j.castLE h)) =
          Fin.append (m := n) (n := k) γ (fun j : Fin k => v (j.castLE (by omega))) := by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp only [Fin.init]
          have : (Fin.castAdd k i).castSucc = Fin.castAdd (k + 1) i := Fin.ext rfl
          rw [this, Fin.append_left, Fin.append_left]
        · simp only [Fin.init]
          have : (Fin.natAdd n i).castSucc = Fin.natAdd n i.castSucc := Fin.ext rfl
          rw [this, Fin.append_right, Fin.append_right]
          rfl
      rw [e]
      exact reach_teleAux doms γ v hv k (by omega)
    · have e1 : Fin.init (Fin.append (m := n) (n := k + 1) γ fun j : Fin (k + 1) => v (j.castLE h)) =
          Fin.append (m := n) (n := k) γ (fun j : Fin (⟨k, h⟩ : Fin nf).val => v (j.castLE (⟨k, h⟩ : Fin nf).isLt.le)) := by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp only [Fin.init]
          have : (Fin.castAdd k i).castSucc = Fin.castAdd (k + 1) i := Fin.ext rfl
          rw [this, Fin.append_left, Fin.append_left]
        · simp only [Fin.init]
          have : (Fin.natAdd n i).castSucc = Fin.natAdd n i.castSucc := Fin.ext rfl
          rw [this, Fin.append_right, Fin.append_right]
          rfl
      have e2 : (Fin.append (m := n) (n := k + 1) γ fun j : Fin (k + 1) => v (j.castLE h)) (Fin.last (n + k)) =
          v ⟨k, h⟩ := by
        have : Fin.last (n + k) = Fin.natAdd n (Fin.last k) := Fin.ext rfl
        rw [this, Fin.append_right]
        rfl
      show _ ∈ doms ⟨k, h⟩ _
      rw [e1]
      convert hv ⟨k, h⟩ using 1

/-- **Field values in their domains are reachable.** -/
theorem reach_teleOf (doms : (f : Fin nf) → Dom.{u} (n + f.val)) (γ : Slots.{u} n)
    (v : Fin nf → ZFSet.{u})
    (hv : ∀ f : Fin nf, v f ∈ doms f (Fin.append γ fun j : Fin f.val => v (j.castLE f.isLt.le))) :
    Reachable (· = γ) (teleOf doms) (Fin.append γ v) := by
  have h := reach_teleAux doms γ v hv nf le_rfl
  have e : (fun j : Fin nf => v (j.castLE le_rfl)) = v := funext fun j => congrArg v (Fin.ext rfl)
  rwa [e] at h

theorem domsIn_teleAux {k : Nat} (doms : (f : Fin nf) → Dom.{u} (n + f.val))
    (hd : ∀ f δ, doms f δ ∈ U_ k) : ∀ (j : Nat) (h : j ≤ nf), (teleAux doms j h).DomsIn k
  | 0, _ => .nil
  | j + 1, h => .snoc (domsIn_teleAux doms hd j (by omega)) (hd ⟨j, h⟩)

theorem domsIn_teleOf {k : Nat} (doms : (f : Fin nf) → Dom.{u} (n + f.val))
    (hd : ∀ f δ, doms f δ ∈ U_ k) : (teleOf doms).DomsIn k :=
  domsIn_teleAux doms hd nf le_rfl

end Tele


theorem append_castLE_prefix {a b : Nat} (xs : Fin a → ZFSet.{u}) (ys : Fin b → ZFSet.{u})
    (f : Fin b) :
    (fun j : Fin (a + f.val) => Fin.append xs ys (j.castLE (by omega))) =
      Fin.append xs fun j : Fin f.val => ys (j.castLE f.isLt.le) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have : (Fin.castAdd f.val i).castLE (by omega : a + f.val ≤ a + b) = Fin.castAdd b i := Fin.ext rfl
    rw [this, Fin.append_left, Fin.append_left]
  · have : (Fin.natAdd a i).castLE (by omega : a + f.val ≤ a + b) =
        Fin.natAdd a (i.castLE f.isLt.le) := Fin.ext rfl
    rw [this, Fin.append_right, Fin.append_right]

theorem mem_of_reach_teleAux {n nf : Nat} (doms : (f : Fin nf) → Dom.{u} (n + f.val)) (γ : Slots.{u} n) :
    ∀ (k : Nat) (h : k ≤ nf) (δ : Slots.{u} (n + k)), Reachable (· = γ) (teleAux doms k h) δ →
      ∀ f : Fin k, δ (Fin.natAdd n f) ∈
        doms (f.castLE h) (fun j : Fin (n + f.val) => δ (j.castLE (by omega)))
  | 0, _, _, _, f => f.elim0
  | k + 1, h, δ, hδ, f => by
    have hi := Reachable.init hδ
    have hl := Reachable.last hδ
    induction f using Fin.lastCases with
    | last =>
      convert hl using 2
      all_goals first | exact Fin.ext rfl | rfl
    | cast f =>
      have := mem_of_reach_teleAux doms γ k (by omega) (Fin.init δ) hi f
      convert this using 2
      all_goals first | exact Fin.ext rfl | rfl | skip

theorem mem_of_reach_teleOf {n nf : Nat} (doms : (f : Fin nf) → Dom.{u} (n + f.val)) (γ : Slots.{u} n)
    (v : Fin nf → ZFSet.{u}) (h : Reachable (· = γ) (teleOf doms) (Fin.append γ v)) (f : Fin nf) :
    v f ∈ doms f (Fin.append γ fun j : Fin f.val => v (j.castLE f.isLt.le)) := by
  have := mem_of_reach_teleAux doms γ nf le_rfl _ h f
  rw [Fin.append_right] at this
  convert this using 2
  all_goals first | exact Fin.ext rfl | exact (append_castLE_prefix γ v f).symm

/-! ## The codes of a block without indices -/

section Codes

variable (ρ : RParams) {ζ : Sigs} (ε : Atom ζ 0 → ZFSet.{u}) {ι : IndSig} (I : Inductive ζ ι)
  (ls : Fin ι.nlevels → Level 0) (k : Nat)

/-- The type of an ordinary field, at the levels `ls`. -/
abbrev ftype (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields) :
    Expr ζ 0 (ι.nparams + f.val) :=
  ((I.ctors s c).ordinary f).type{ls}

open Classical in
/-- The domain of an ordinary field: the carrier of its assembly denotation, if in `U_ k`. -/
noncomputable def fdom (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields) :
    Dom.{u} (ι.nparams + f.val) := fun δ =>
  if fst (aden ρ ε δ (ftype I ls s c f)) ∈ U_ k then fst (aden ρ ε δ (ftype I ls s c f)) else ∅

/-- The key of a sort (no indices). -/
noncomputable def akey (s : Fin ι.nsorts) : ZFSet.{u} := sortKey s.val ∅

/-- The constructor codes of the block. -/
noncomputable def acodes (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : FCode.{u} ι.nparams where
  nfields := (ι.ctors s c).nfields
  nrecFields := (ι.ctors s c).nrecFields
  ordinary := teleOf (fdom ρ ε I ls k s c)
  recIndex f := fun _ => akey ((ι.ctors s c).recursiveTarget f)
  target := fun _ => akey s

/-- The realizer relation of an ordinary field: closed final values related by the assembly
denotation of its type. -/
def aFR (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (final : Slots.{u} (ι.nparams + (ι.ctors s c).nfields))
    (f : Fin (ι.ctors s c).nfields) (w : LBTerm) : Prop :=
  Final ρ w ∧ closedn 0 w = true ∧
  RelZ (aden ρ ε (fun j : Fin (ι.nparams + f.val) => final (j.castLE (by omega))) (ftype I ls s c f))
    (final (Fin.natAdd ι.nparams f)) w

theorem fdom_mem (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields) (δ) :
    fdom ρ ε I ls k s c f δ ∈ U_ k := by
  unfold fdom
  split_ifs with h
  · exact h
  · exact empty_mem_type

theorem akey_mem (s : Fin ι.nsorts) : (akey s : ZFSet.{u}) ∈ U_ k := sortKey_mem_type empty_mem_type

theorem acodes_domsIn : CodesDomsIn k (codesOf (acodes ρ ε I ls k)) := fun s c =>
  ⟨domsIn_teleOf _ (fdom_mem ρ ε I ls k s c), fun _ => .nil⟩

theorem acodes_mapsTo (γ : Slots.{u} ι.nparams) :
    Set.MapsTo (indOp (codesOf (acodes ρ ε I ls k)) γ) (Set.Iic (U_ k)) (Set.Iic (U_ k)) :=
  indOp_mapsTo (acodes_domsIn ρ ε I ls k) (fun s _ _ _ => akey_mem k s) γ

end Codes

/-! ## Denotations at the generic context -/

section Generic

variable {Z : ZModel.{u}} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig}

/-- A recursive field of arity `0` denotes an inductive type at the parameters. -/
theorem zden_instantiatedType_arity0 {nf arity : Nat} {t : Fin ι.nsorts}
    (fd : RecField ζ ι nf arity t) (h : arity = 0) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) {n : Nat} (ps : Fin ι.nparams → Expr ζ 0 n)
    (σ : Subst ζ 0 (ι.nparams + nf) n) (γ : Fin n → ZFSet.{u}) :
    ∃ vis, zden Z ε ![] γ (fd.instantiatedType η ls ps σ) =
      ε (.ind η t ls (fun p => zden Z ε ![] γ (ps p)) vis) := by
  subst h
  exact ⟨_, rfl⟩

variable (I : Inductive ζ ι) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

/-- The type of an ordinary field at the generic context denotes the type at the parameters and
the previous fields. -/
theorem zden_fieldType_generic (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (f : Fin (ι.ctors s c).nfields) :
    zden Z ε ![] (Fin.append (Fin.append vps vfds) vrec)
        (((I.ctors s c).ordinary f).type{ls}.subst
          (Fin.append (cp _ _ _) fun previous : Fin f.val => cf _ _ _ (previous.castLE f.isLt.le))) =
      zden Z ε ![] (Fin.append vps fun j : Fin f.val => vfds (j.castLE f.isLt.le))
        (((I.ctors s c).ordinary f).type{ls}) := by
  rw [zden_subst]
  congr 1
  funext v
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v
  · simp [cp, zden]
  · simp [cf, zden]

/-- The type of a parameter at the generic context. -/
theorem zden_paramType_generic (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (p : Fin ι.nparams) :
    zden Z ε ![] (Fin.append (Fin.append vps vfds) vrec) (I.paramType ls (cp _ _ _) p) =
      zden Z ε ![] (fun j : Fin p.val => vps (j.castLE (by omega)))
        ((I.params.entry (Nat.zero_le p.val) p.isLt){ls}) := by
  unfold Inductive.paramType
  rw [zden_subst]
  congr 1
  funext v
  simp [cp, zden]

end Generic

/-! ## The atoms of the block and the rules at the level of values -/

section Atoms

variable (ρ : RParams) {ζ : Sigs} (ε : Atom ζ 0 → ZFSet.{u}) {ι : IndSig}
  (η : Head ζ (.inductive ι)) (I : Inductive ζ ι)
  (ctorV : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List LBTerm → LBTerm)
  (lvl : (Fin ι.nlevels → Level 0) → Nat)

/-- **The atoms of a block without indices whose recursive fields have arity `0`**, at a level
`lvl ls + 1` (not propositional): the sorts are the codes `indCode` of the W-set of the codes
`acodes` (over the assembly carriers), the constructors are the constructor values. -/
structure AsmIndAtoms : Prop where
  level : ∀ ls, I.level{ls}.eval ![] = lvl ls + 1
  noIdx : ∀ s, ι.nindices s = 0
  arity0 : ∀ s c f, (ι.ctors s c).recursiveArity f = 0
  ind : ∀ s ls vps vis, ε (.ind η s ls vps vis) =
    indCode (acodes ρ ε I ls (lvl ls)) (fun s c => aFR ρ ε I ls s c) ctorV (U_ (lvl ls)) vps (akey s)
  ctor : ∀ s c ls vps vfds vrec, ε (.ctor η s c ls vps vfds vrec) =
    ctorVal (acodes ρ ε I ls (lvl ls)) (U_ (lvl ls)) (lvl ls + 1) vps s c vfds vrec

variable {ρ ε η I ctorV lvl}

/-- **Formation at the level of values.** -/
theorem asm_indForm (A : AsmIndAtoms ρ ε η I ctorV lvl) (ls : Fin ι.nlevels → Level 0) :
    ZIndFormVal (asmZ ρ) ε ![] I η ls := by
  intro s vps vis _ _
  show ε _ ∈ fst (zsort _)
  rw [A.ind, A.level, zsort, fst_mkCode]
  refine mkCode_mem ?_ _
  exact fibreOp_indSet_mem_type (acodes_domsIn ρ ε I ls (lvl ls)) (acodes_mapsTo ρ ε I ls (lvl ls) vps) _

variable (ρ ε I) in
/-- The parameter values lie in the carriers of the parameter types. -/
def ParamsIn (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) : Prop :=
  ∀ p : Fin ι.nparams, vps p ∈ fst (aden ρ ε (fun j : Fin p.val => vps (j.castLE (by omega)))
    ((I.params.entry (Nat.zero_le p.val) p.isLt){ls}))

theorem paramsIn_of {ls : Fin ι.nlevels → Level 0} {n : Nat} {γ : Fin n → ZFSet.{u}}
    {ps : Fin ι.nparams → Expr ζ 0 n}
    (hps : ∀ p, ZDefeq (asmZ ρ) ε ![] γ (ps p) (ps p) (I.paramType ls ps p)) :
    ParamsIn ρ ε I ls fun p => aden ρ ε γ (ps p) := by
  intro p
  have h := (hps p).mem
  unfold Inductive.paramType at h
  change _ ∈ fst (zden _ _ _ _ _) at h
  rw [zden_subst] at h
  exact h

variable (ρ ε I lvl) in
/-- The ordinary field types of the constructors are small at typed parameters and fields: the
open hypothesis of the introduction rule (it follows from the typing of the block in a sound
environment, where every field type lies in a sort `≤` the level of the block). -/
def FieldsSmall (ls : Fin ι.nlevels → Level 0) : Prop :=
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}), ParamsIn ρ ε I ls vps →
    (∀ f, vfds f ∈ fst (aden ρ ε (Fin.append vps fun j : Fin f.val => vfds (j.castLE f.isLt.le))
      (ftype I ls s c f))) →
    ∀ f, fst (aden ρ ε (Fin.append vps fun j : Fin f.val => vfds (j.castLE f.isLt.le))
      (ftype I ls s c f)) ∈ U_ (lvl ls)

/-- The fields of a constructor at the generic context are reachable in its telescope. -/
theorem reach_fields (ls : Fin ι.nlevels → Level 0) (hsmall : FieldsSmall ρ ε I lvl ls)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (hps : ParamsIn ρ ε I ls vps)
    (hfds : ∀ f, vfds f ∈ fst (aden ρ ε (Fin.append vps fun j : Fin f.val => vfds (j.castLE f.isLt.le))
      (ftype I ls s c f))) :
    Reachable (· = vps) (acodes ρ ε I ls (lvl ls) s c).ordinary (Fin.append vps vfds) := by
  refine reach_teleOf _ vps vfds fun f => ?_
  unfold fdom
  rw [if_pos (hsmall s c vps vfds hps hfds f)]
  exact hfds f

/-- **Introduction at the level of values.** -/
theorem asm_indCtor (A : AsmIndAtoms ρ ε η I ctorV lvl) (ls : Fin ι.nlevels → Level 0)
    (hsmall : FieldsSmall ρ ε I lvl ls) :
    ZIndCtorVal (asmZ ρ) ε ![] I η ls := by
  intro s c vps vfds vrec hps hfds hrec
  have hps' : ParamsIn ρ ε I ls vps := fun p => by
    have := hps p
    rwa [zden_paramType_generic] at this
  have hfds' : ∀ f, vfds f ∈ fst (aden ρ ε (Fin.append vps fun j : Fin f.val => vfds (j.castLE f.isLt.le))
      (ftype I ls s c f)) := fun f => by
    have := hfds f
    rwa [zden_fieldType_generic] at this
  have hreach := reach_fields ls hsmall s c vps vfds hps' hfds'
  have hrec' : ∀ f, vrec f ∈ fibreOp (block (acodes ρ ε I ls (lvl ls)) (U_ (lvl ls)) vps)
      ((acodes ρ ε I ls (lvl ls) s c).recIndex f (Fin.append vps vfds)) := fun f => by
    have h := hrec f
    obtain ⟨vis, e⟩ := zden_instantiatedType_arity0 (Z := asmZ ρ) (ε := ε)
      ((I.ctors s c).recursive f) (A.arity0 s c f) η ls (cp _ _ _) (Fin.append (cp _ _ _) (cf _ _ _))
      (Fin.append (Fin.append vps vfds) vrec)
    rw [e, A.ind] at h
    have ev : (fun p => zden (asmZ ρ) ε ![] (Fin.append (Fin.append vps vfds) vrec) (cp _ _ _ p)) = vps := by
      funext p; simp [cp, zden]
    rw [ev] at h
    exact (fst_indCode _ _ _ _ _ _) ▸ h
  obtain ⟨hargs, hvals, _⟩ := ctorArgs_mem (Nat.succ_ne_zero (lvl ls)) s c hreach hrec'
  show ε _ ∈ fst (ε _)
  rw [A.ctor, A.ind]
  erw [fst_indCode (acodes ρ ε I ls (lvl ls)) (fun s c => aFR ρ ε I ls s c) ctorV (U_ (lvl ls)) vps (akey s)]
  have h := entry_mem_indSet (acodes_mapsTo ρ ε I ls (lvl ls) vps)
    (codes := codesOf (acodes ρ ε I ls (lvl ls))) (s := s) (c := c) hargs
  exact entryValue_mem_fibre h

end Atoms

/-! ## The value relation of constructors -/

section CtorValue

variable {ρ : RParams} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig}
  {η : Head ζ (.inductive ι)} {I : Inductive ζ ι}
  {ctorV : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List LBTerm → LBTerm}
  {lvl : (Fin ι.nlevels → Level 0) → Nat}

/-- The encoding of constructors is strict on closed final values: applied to closed final values
(as many as the fields) it is a closed final value, its only result. -/
def CtorVFinal (ρ : RParams) (ctorV : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List LBTerm → LBTerm) :
    Prop :=
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ws : List LBTerm),
    ws.length = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields →
    (∀ w ∈ ws, Final ρ w ∧ closedn 0 w = true) →
    Final ρ (ctorV s c ws) ∧ closedn 0 (ctorV s c ws) = true

/-- **The value relation of the constructors of the block** (the field `value` of `ACtor` at
the head `η`). -/
theorem actor_value (A : AsmIndAtoms ρ ε η I ctorV lvl) (hV : CtorVFinal ρ ctorV)
    {n : Nat} (γ : Fin n → ZFSet.{u}) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} (hsmall : FieldsSmall ρ ε I lvl ls)
    {ps : Fin ι.nparams → Expr ζ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n}
    (ws : Fin (ι.ctors s c).nfields → LBTerm) (ws' : Fin (ι.ctors s c).nrecFields → LBTerm)
    (hps : ∀ p, ZDefeq (asmZ ρ) ε ![] γ (ps p) (ps p) (I.paramType ls ps p))
    (hfds : ∀ f, ZDefeq (asmZ ρ) ε ![] γ (fds f) (fds f) (((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
    (hws : ∀ f, Final ρ (ws f) ∧ closedn 0 (ws f) = true ∧
      RelZ (aden ρ ε γ (((I.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) (aden ρ ε γ (fds f)) (ws f))
    (hws' : ∀ f, Final ρ (ws' f) ∧ closedn 0 (ws' f) = true ∧
      RelZ (aden ρ ε γ (((I.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds)))
        (aden ρ ε γ (recFds f)) (ws' f)) :
    CompF ρ (aden ρ ε γ (.ind η s ls ps ((I.ctors s c).targetIndex ls ps fds)))
      (aden ρ ε γ (.ctor η s c ls ps fds recFds)) (ctorV s c (List.ofFn ws ++ List.ofFn ws')) := by
  let vps : Fin ι.nparams → ZFSet.{u} := fun p => aden ρ ε γ (ps p)
  let vfds : Fin (ι.ctors s c).nfields → ZFSet.{u} := fun f => aden ρ ε γ (fds f)
  let vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u} := fun f => aden ρ ε γ (recFds f)
  have hT : ∀ f, aden ρ ε γ (((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) =
      aden ρ ε (Fin.append vps fun j : Fin f.val => vfds (j.castLE f.isLt.le)) (ftype I ls s c f) := by
    intro f
    show zden _ _ _ _ _ = zden _ _ _ _ _
    rw [zden_transfer]
  have hmem : ∀ f, vfds f ∈ fst (aden ρ ε (Fin.append vps fun j : Fin f.val => vfds (j.castLE f.isLt.le))
      (ftype I ls s c f)) := fun f => by
    rw [← hT f]; exact (hfds f).mem
  have hreach := reach_fields ls hsmall s c vps vfds (paramsIn_of hps) hmem
  have hR : ∀ f, RelZ (indCode (acodes ρ ε I ls (lvl ls)) (fun s c => aFR ρ ε I ls s c) ctorV
      (U_ (lvl ls)) vps (akey ((ι.ctors s c).recursiveTarget f))) (vrec f) (ws' f) := fun f => by
    have h := (hws' f).2.2
    obtain ⟨vis, e⟩ := zden_instantiatedType_arity0 (Z := asmZ ρ) (ε := ε)
      ((I.ctors s c).recursive f) (A.arity0 s c f) η ls ps (Fin.append ps fds) γ
    have e' : aden ρ ε γ (((I.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds)) =
        ε (.ind η _ ls vps vis) := e
    rw [e', A.ind] at h
    exact h
  have hws0 : ∀ f, aFR ρ ε I ls s c (Fin.append vps vfds) f (ws f) := fun f => by
    unfold aFR
    rw [append_castLE_prefix, Fin.append_right, ← hT f]
    exact hws f
  have hrel := relZ_ctorVal (codes := acodes ρ ε I ls (lvl ls)) (bound := U_ (lvl ls))
    (lv := lvl ls + 1) (γ := vps) (FR := fun s c => aFR ρ ε I ls s c) (ctorV := ctorV)
    (Nat.succ_ne_zero (lvl ls)) (acodes_mapsTo ρ ε I ls (lvl ls) vps) s c hreach ws ws' hws0 hR
  have eT : aden ρ ε γ (.ind η s ls ps ((I.ctors s c).targetIndex ls ps fds)) =
      indCode (acodes ρ ε I ls (lvl ls)) (fun s c => aFR ρ ε I ls s c) ctorV (U_ (lvl ls)) vps
        ((acodes ρ ε I ls (lvl ls) s c).target (Fin.append vps vfds)) := by
    show ε _ = _
    rw [A.ind]; rfl
  have eC : aden ρ ε γ (.ctor η s c ls ps fds recFds) =
      ctorVal (acodes ρ ε I ls (lvl ls)) (U_ (lvl ls)) (lvl ls + 1) vps s c vfds vrec := by
    show ε _ = _
    rw [A.ctor]
  rw [eT, eC]
  have hlen : (List.ofFn ws ++ List.ofFn ws').length =
      (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := by simp
  have hfin : ∀ w ∈ List.ofFn ws ++ List.ofFn ws', Final ρ w ∧ closedn 0 w = true := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨f, rfl⟩ := List.mem_ofFn.mp hw; exact ⟨(hws f).1, (hws f).2.1⟩
    · obtain ⟨f, rfl⟩ := List.mem_ofFn.mp hw; exact ⟨(hws' f).1, (hws' f).2.1⟩
  obtain ⟨hF, hc⟩ := hV s c _ hlen hfin
  refine ⟨⟨_, hF.1⟩, fun w hw => ?_⟩
  rw [hF.2 w hw]
  exact ⟨hF, hc, hrel⟩

/-- Realizers of the W-set are closed final values. -/
theorem irel_final (hV : CtorVFinal ρ ctorV) (ls : Fin ι.nlevels → Level 0) (k : Nat)
    (vps : Slots.{u} ι.nparams) (blk : ZFSet.{u}) {z : ZFSet.{u}} {v : LBTerm}
    (h : IRel (acodes ρ ε I ls k) (fun s c => aFR ρ ε I ls s c) ctorV vps blk z v) :
    Final ρ v ∧ closedn 0 v = true := by
  induction h with
  | mk s c vargs _ ws ws' hws _ ih =>
    refine hV s c _ (by simp; rfl) fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨f, rfl⟩ := List.mem_ofFn.mp hw; exact ⟨(hws f).1, (hws f).2.1⟩
    · obtain ⟨f, rfl⟩ := List.mem_ofFn.mp hw; exact ih f

end CtorValue

end NaturalModel.Asm.IndB
