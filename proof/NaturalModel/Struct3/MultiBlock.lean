import NaturalModel.Struct3.PropAxEnv
import NaturalModel.Struct3.SK.GenRecXEnc
import NaturalModel.Struct3.SK.GenRecXEncE
import NaturalModel.Struct3.SK.GenPropCycEnc
import NaturalModel.Struct3.DefPoly


set_option autoImplicit false

/-!
# One relation family for an environment of several blocks

The certificates of a `genSigX` block (`headOC_genX_eq`) and of `B` (`headOC_BX`) are
stated for a relation family `W` that is `RGtX` on the trees of that block and the enumeration
relation on the trees of `B`; `WB1` and `WNV` are such families, one per environment.
This file builds such a family once for a list of blocks and assembles the model, the certificates
and `OpenCasesX` for every environment declared from `B`, blocks of the list, syntactic
subsingletons of level `0`, `propext` and monomorphic definitions.

* `GBlk ρ`: a block of a `genSigX` signature, declared after the prefix `ζ`, whose inductive the
  λ□ environment of `ρ` declares under the name `iid` (`GEnvC`).
* `WL L`: closed values; `RGtX` (at the block's `iid`) on the trees of every block of `L`; the
  enumeration relation on the trees of `B`. On every other block (subsingletons, whose
  certificates do not read `W`) it is the set of closed values.
* `wL_iff`, `wL_B`: the two conditions of the certificates, for lists whose prefixes are pairwise
  distinct and whose signatures differ from `bSig`.
* `Asm`: an environment declared entry by entry, with its head values (the interpretation
  `structInterpK (SKX (WL L))` of every block) and its erasure.
* `Asm.inv`: well-formedness, a model (`Models`), closedness of the erasure and a certificate of
  every head; `openCasesX_asm`: `OpenCasesX`; `vdecide_asm`: the meta-theorem
  (`vdecide_structX_oracle`) for every assembled environment.
-/

namespace NaturalModel.Struct3.Multi

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof EraseProof.Test.NV1
open CategoryTheory
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (HeadOC ErExtendsP headOC_there InFrag Uses ProofOracle OracleOK erS
  pfL pfL_ok canonPf canonPf_ok uses_agree erS_agree erS_closed real_fundamentalX Real
  defRealC_snoc_of_real headOC_defC)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.VDecideB (brs0)
open NaturalModel.Struct3.SK
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.PropAx

universe u

/-! ## Blocks of `genSigX` with their λ□ names -/

/-- A block of a `genSigX` signature declared after the prefix `ζ`, with the λ□ name `iid` under
which `ρ` declares its inductive. -/
structure GBlk (ρ : RParams) where
  ζ : Sigs
  nl : Nat
  np : Nat
  ns : Nat
  Ns : Fin ns → Nat
  ni : Fin ns → Nat
  N : Nat
  fl : (s : Fin ns) → Fin (Ns s) → Fin N
  k : Fin N → Nat
  j : Fin N → Nat
  ar : (c : Fin N) → Fin (j c) → Nat
  tg : (c : Fin N) → Fin (j c) → Fin ns
  iid : InductiveId
  genv : GEnvC ρ iid N (fun c => k c + j c)
  I : Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg)

/-- The signature of a block of `GBlk`. -/
abbrev GBlk.sig {ρ : RParams} (b : GBlk ρ) : IndSig :=
  genSigX b.nl b.np b.ns b.Ns b.ni b.N b.fl b.k b.j b.ar b.tg

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ρ : RParams}

/-- `RGtX` of a block of `GBlk`, at its λ□ name. -/
noncomputable def RGb (b : GBlk ρ) {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
    {I : Inductive ζ b.sig} {us : Fin b.nl → ℕ} {pv : Fin b.np → (MR hm hi ρ).Obj}
    {x : IdxSet (MR hm hi ρ) b.sig} (t : Block.Tree E (MR hm hi ρ) H I us pv x) (v : LBTerm) : Prop :=
  haveI := b.genv
  RGtX hm hi (iid := b.iid) t v

/-! ## The relation family -/

/-- **The relation family of a list of blocks**: closed values; `RGtX` on the trees of every block
of `L` (at its λ□ name); the enumeration relation on the trees of `B`. -/
def WL (L : List (GBlk ρ)) : TreeRelK (MR hm hi ρ) LBTerm :=
  fun {ζ} E H {ι} I us pv x t v => Val ρ v ∧
    (∀ b ∈ L, ∀ (J : Inductive ζ b.sig)
      (_ : ∃ h : ζ = b.ζ, cast (congrArg (fun ζ => Inductive ζ b.sig) h) J = b.I)
      (us' : Fin b.nl → ℕ) (pv' : Fin b.np → (MR hm hi ρ).Obj) (x' : IdxSet (MR hm hi ρ) b.sig)
      (t' : Block.Tree E (MR hm hi ρ) H J us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackX hm hi E H) = ⟨b.sig, J, us', pv', x', t'⟩ →
        RGb hm hi b t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρ).Obj) (x' : IdxSet (MR hm hi ρ) bSig)
      (t' : Block.Tree E (MR hm hi ρ) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackX hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

/-- The conditions on the list: pairwise distinct prefixes, signatures other than `bSig`. -/
structure LOK (L : List (GBlk ρ)) : Prop where
  pw : L.Pairwise (fun a b => a.ζ ≠ b.ζ)
  neB : ∀ b ∈ L, b.sig ≠ bSig

theorem LOK.eq_of_ζ {L : List (GBlk ρ)} (hL : LOK L) {a b : GBlk ρ} (ha : a ∈ L) (hb : b ∈ L)
    (h : a.ζ = b.ζ) : a = b := by
  have : Std.Symm (fun a b : GBlk ρ => a.ζ ≠ b.ζ) := ⟨fun _ _ h => Ne.symm h⟩
  by_contra hne
  exact hL.pw.forall ha hb hne h

theorem rgb_val (b : GBlk ρ) {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
    {I : Inductive ζ b.sig} {us : Fin b.nl → ℕ} {pv : Fin b.np → (MR hm hi ρ).Obj}
    {x : IdxSet (MR hm hi ρ) b.sig} (t : Block.Tree E (MR hm hi ρ) H I us pv x) {v : LBTerm}
    (h : RGb hm hi b t v) : Val ρ v :=
  haveI := b.genv
  rgtX_val hm hi (iid := b.iid) t h

/-- **The relation family at the trees of a block of the list is `RGtX`.** -/
theorem wL_iff {L : List (GBlk ρ)} (hL : LOK L) {b : GBlk ρ} (hb : b ∈ L) {E : Env b.ζ}
    {H : HeadSem b.ζ (MR hm hi ρ)} {us : Fin b.nl → ℕ} {pv : Fin b.np → (MR hm hi ρ).Obj}
    {x : IdxSet (MR hm hi ρ) b.sig} (t : Block.Tree E (MR hm hi ρ) H b.I us pv x) (v : LBTerm) :
    WL hm hi L E H b.I us pv x t v ↔ RGb hm hi b t v := by
  constructor
  · intro h; exact h.2.1 b hb b.I ⟨rfl, rfl⟩ us pv x t rfl
  · intro h
    refine ⟨rgb_val hm hi b t h, fun b' hb' J ⟨hζ, hJ⟩ us' pv' x' t' e => ?_,
      fun _ _ _ _ e => ?_⟩
    · obtain rfl := hL.eq_of_ζ hb' hb hζ.symm
      obtain rfl : J = b'.I := hJ
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      repeat (first | (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)) |
        (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e) | (obtain rfl := eq_of_heq e) | (obtain rfl := e))
      exact h
    · exact absurd (congrArg (fun p : PackX hm hi E H => p.1) e) (hL.neB b hb)

/-- **The relation family at the trees of `B` is the enumeration relation**, at every prefix. -/
theorem wL_B {L : List (GBlk ρ)} (hL : LOK L) {ζ₀ : Sigs} (E₀ : Env ζ₀)
    (H₀ : HeadSem ζ₀ (MR hm hi ρ)) :
    ∀ us pv xi t v, WL hm hi L E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρ iidB (DB hm hi ρ E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun b hb _ _ _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · exact absurd (congrArg (fun p : PackX hm hi E₀ H₀ => p.1) e).symm (hL.neB b hb)
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      repeat (first | (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)) |
        (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e) | (obtain rfl := eq_of_heq e) | (obtain rfl := e))
      exact h.2

/-! ## The model and the assembly -/

variable (ρ) in
/-- The quotient model of the tower over `ρ`. -/
noncomputable abbrev QL := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ)

/-- The small types of the list. -/
noncomputable abbrev SmL (L : List (GBlk ρ)) := SKX hm hi (WL hm hi L)

/-- The interpretation of blocks. -/
noncomputable abbrev IndL (L : List (GBlk ρ)) : IndInterp (MR hm hi ρ) := structInterpK (SmL hm hi L)

/-- **An environment declared entry by entry**, with its head values and its erasure: `B`, a block
of the list (by an equation of its signature with a `genSigX`), a syntactic subsingleton of level
`0` with propositional ordinary fields, a proposition that is no syntactic subsingleton
(`headOC_prop`: its constructors and recursor are proofs), `propext`, a monomorphic definition whose body is in the
fragment and uses allowed heads (erased to the erasure of its body), and any entry with a
certificate of its head (`cert`; the other constructors are cases of it, `AsmExt.lean`). Every
constructor names the erasure of the new head by its equations or its runs and keeps the erasure
of the old heads (`ErExtendsP`). -/
inductive Asm (L : List (GBlk ρ)) :
    {ζ : Sigs} → Env ζ → HeadSem ζ (MR hm hi ρ) → ErParams ζ → Prop
  | nil (Ep : ErParams Sigs.nil) : Asm L .nil (HeadSem.trivial .nil _) Ep
  | B {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (h : Asm L E H Ep)
      {Ep' : ErParams (ζ.snoc (.inductive bSig))}
      (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep') (hc : Ep'.Closed)
      (hEpc : ∀ s c : Nat, Ep'.ctor Head.here s c List.nil = .construct iidB c List.nil)
      (hEpr : ∀ s ms m, Ep'.recr Head.here s ms m = .case (iidB, 0) m (brs0 ms)) :
      Asm L (E.snoc (.inductive bBlock)) (H.snoc ((IndL hm hi L).sem E H bBlock)) Ep'
  | gen (b : GBlk ρ) (hb : b ∈ L) {E : Env b.ζ} {H : HeadSem b.ζ (MR hm hi ρ)}
      {Ep : ErParams b.ζ} (h : Asm L E H Ep) {ι : IndSig} (e : ι = b.sig) (I : Inductive b.ζ ι)
      (hIb : castI e I = b.I) (hI : InductiveWF E I) (lev : (Fin b.nl → ℕ) → ℕ)
      (hlev : ∀ us, b.I.level.eval us = lev us + 1)
      (law : FlatLaw b.ns b.Ns b.N b.fl) (flN : Nat → Nat → Nat)
      (hflN : ∀ s c, flN s.val c.val = (b.fl s c).val)
      {Ep' : ErParams (b.ζ.snoc (.inductive ι))}
      (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep') (hc : Ep'.Closed)
      (hEpc : ∀ s c args, Ep'.ctor Head.here s c args =
        mkApps (.construct b.iid (flN s c) List.nil) args)
      (hEpr : ∀ s xs m, Ep'.recr Head.here s xs m =
        mkApps (.app (recGPI b.iid b.N b.k b.j b.ar) m) xs) :
      Asm L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I)) Ep'
  /-- A block of `L` whose recursor is erased to any term that commutes with closing
  substitutions and has every value of `recGPI`'s application at closed minor premises with values
  and a closed major premise whose value satisfies `P`, a property of the realizers of the block's
  trees (`headOCc_genX_enc_eq`). -/
  | genR (b : GBlk ρ) (hb : b ∈ L) {E : Env b.ζ} {H : HeadSem b.ζ (MR hm hi ρ)}
      {Ep : ErParams b.ζ} (h : Asm L E H Ep) {ι : IndSig} (e : ι = b.sig) (I : Inductive b.ζ ι)
      (hIb : castI e I = b.I) (hI : InductiveWF E I) (lev : (Fin b.nl → ℕ) → ℕ)
      (hlev : ∀ us, b.I.level.eval us = lev us + 1)
      (law : FlatLaw b.ns b.Ns b.N b.fl) (flN : Nat → Nat → Nat)
      (hflN : ∀ s c, flN s.val c.val = (b.fl s c).val)
      {Ep' : ErParams (b.ζ.snoc (.inductive ι))}
      (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep') (hc : Ep'.Closed)
      (hEpc : ∀ s c args, Ep'.ctor Head.here s c args =
        mkApps (.construct b.iid (flN s c) List.nil) args)
      (P : LBTerm → Prop)
      (hP : ∀ (us : Fin b.nl → ℕ) (pv : Fin b.np → (MR hm hi ρ).Obj) (x : IdxSet (MR hm hi ρ) b.sig)
        (t : Block.Tree E (MR hm hi ρ) H b.I us pv x) (v : LBTerm),
        RGb hm hi b t v → P v)
      (hsub : ∀ s xs m (σ : List LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
        substl σ (Ep'.recr Head.here s xs m) = Ep'.recr Head.here s (xs.map (substl σ)) (substl σ m))
      (hev : ∀ s (xs vs : Fin b.N → LBTerm) (m w : LBTerm), (∀ i, closedn 0 (xs i) = true) →
        closedn 0 m = true → (∀ i, Ev ρ (xs i) (vs i)) → (∀ i, Val ρ (vs i)) → Ev ρ m w → P w →
        ∀ r, Ev ρ (mkApps (.app (recGPI b.iid b.N b.k b.j b.ar) m) (List.ofFn xs)) r →
          Ev ρ (Ep'.recr Head.here s (List.ofFn xs) m) r) :
      Asm L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I)) Ep'
  /-- As `genR`, with the substitution condition on runs (`hsubE`, `GenRecXEncE.lean`). -/
  | genRE (b : GBlk ρ) (hb : b ∈ L) {E : Env b.ζ} {H : HeadSem b.ζ (MR hm hi ρ)}
      {Ep : ErParams b.ζ} (h : Asm L E H Ep) {ι : IndSig} (e : ι = b.sig) (I : Inductive b.ζ ι)
      (hIb : castI e I = b.I) (hI : InductiveWF E I) (lev : (Fin b.nl → ℕ) → ℕ)
      (hlev : ∀ us, b.I.level.eval us = lev us + 1)
      (law : FlatLaw b.ns b.Ns b.N b.fl) (flN : Nat → Nat → Nat)
      (hflN : ∀ s c, flN s.val c.val = (b.fl s c).val)
      {Ep' : ErParams (b.ζ.snoc (.inductive ι))}
      (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep') (hc : Ep'.Closed)
      (hEpc : ∀ s c args, Ep'.ctor Head.here s c args =
        mkApps (.construct b.iid (flN s c) List.nil) args)
      (P : LBTerm → Prop)
      (hP : ∀ (us : Fin b.nl → ℕ) (pv : Fin b.np → (MR hm hi ρ).Obj) (x : IdxSet (MR hm hi ρ) b.sig)
        (t : Block.Tree E (MR hm hi ρ) H b.I us pv x) (v : LBTerm),
        RGb hm hi b t v → P v)
      (hsub : ∀ s xs m (σ : List LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
        (∀ x ∈ xs, closedn σ.length x = true) → closedn σ.length m = true →
        (∀ x ∈ xs, ∃ v, Ev ρ (substl σ x) v ∧ Val ρ v) → (∃ w, Ev ρ (substl σ m) w ∧ P w) →
        (∃ r₀, Ev ρ (mkApps (.app (recGPI b.iid b.N b.k b.j b.ar) (substl σ m)) (xs.map (substl σ))) r₀) →
        ∀ r, Ev ρ (Ep'.recr Head.here s (xs.map (substl σ)) (substl σ m)) r →
          Ev ρ (substl σ (Ep'.recr Head.here s xs m)) r)
      (hev : ∀ s (xs vs : Fin b.N → LBTerm) (m w : LBTerm), (∀ i, closedn 0 (xs i) = true) →
        closedn 0 m = true → (∀ i, Ev ρ (xs i) (vs i)) → (∀ i, Val ρ (vs i)) → Ev ρ m w → P w →
        ∀ r, Ev ρ (mkApps (.app (recGPI b.iid b.N b.k b.j b.ar) m) (List.ofFn xs)) r →
          Ev ρ (Ep'.recr Head.here s (List.ofFn xs) m) r) :
      Asm L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I)) Ep'
  | sub {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (h : Asm L E H Ep)
      {ι : IndSig} (I : Inductive ζ ι) (hsub : I.Subsingleton) (hlev : I.level = .zero)
      (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero) (hI : InductiveWF E I)
      {Ep' : ErParams (ζ.snoc (.inductive ι))}
      (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep') (hc : Ep'.Closed)
      (hEp : ∀ (s : Fin ι.nsorts) (xs : List LBTerm) (t : LBTerm),
        Ep'.recr Head.here s xs t = RSv ι.nctors (flT ι.nctors) (fun i => (ctorT ι i).nfields)
          (fun i => (ctorT ι i).nrecFields) (fun i => (ctorT ι i).recursiveArity)
          (fun i => (ctorT ι i).recursiveTarget) (ι.nsorts + 1) s xs) :
      Asm L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I)) Ep'
  /-- A syntactic subsingleton as `sub`, its recursor erased to any term that commutes with
  closing substitutions and has every value of `RSv` among its values at closed minor premises
  and the major premise `□` (`headOC_C_eq_enc`). -/
  | subR {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (h : Asm L E H Ep)
      {ι : IndSig} (I : Inductive ζ ι) (hsub : I.Subsingleton) (hlev : I.level = .zero)
      (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero) (hI : InductiveWF E I)
      {Ep' : ErParams (ζ.snoc (.inductive ι))}
      (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep') (hc : Ep'.Closed)
      (hsubE : ∀ s xs t (σ : List LBTerm), (∀ u ∈ σ, closedn 0 u = true) →
        substl σ (Ep'.recr Head.here s xs t) = Ep'.recr Head.here s (xs.map (substl σ)) (substl σ t))
      (hevE : ∀ (s : Fin ι.nsorts) (xs : List LBTerm), xs.length = NT ι.nsorts ι.nctors →
        (∀ x ∈ xs, closedn 0 x = true) → ∀ r,
        Ev ρ (RSv ι.nctors (flT ι.nctors) (fun i => (ctorT ι i).nfields)
          (fun i => (ctorT ι i).nrecFields) (fun i => (ctorT ι i).recursiveArity)
          (fun i => (ctorT ι i).recursiveTarget) (ι.nsorts + 1) s xs) r →
        Ev ρ (Ep'.recr Head.here s xs .box) r) :
      Asm L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I)) Ep'
  | propext {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ}
      (h : Asm L E H Ep) {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}
      (heq : (E.get ηeq).block = Eq.block) (hiff : (E.get ηiff).block = Iff.block) :
      Asm L (E.snoc (.axiom (propextType ηeq ηiff))) (H.snoc (sig := .const .axiom 0) fun _ => none)
        (EpSnoc Ep .box)
  | prop {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (h : Asm L E H Ep)
      {ι : IndSig} (I : Inductive ζ ι) (hprop : ∀ us, I.level.eval us = 0) (hns : ¬ I.Subsingleton)
      (hI : InductiveWF E I) {Ep' : ErParams (ζ.snoc (.inductive ι))}
      (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep') (hc : Ep'.Closed) :
      Asm L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I)) Ep'
  | defn {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ}
      (h : Asm L E H Ep) {T b : Expr ζ 0 0} (hE₂ : EnvWF (E.snoc (.def T b))) (hfr : InFrag b)
      (A : Allow ζ) (hu : Uses (pfL E) A Ctx.nil b) :
      Asm L (E.snoc (.def T b)) (H.snoc (defSem E (MR hm hi ρ) H b))
        (EpSnoc Ep (erS Ep (pfL E) Ctx.nil b))

  /-- A monomorphic definition erased to a λ□ constant `kn` that `ρ`'s declarations define as the
  erasure of its body (the shipped eraser's form: a `ConstantDecl` and `tConst`); by δ, as `defn`. -/
  | defnK {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ}
      (h : Asm L E H Ep) {T b : Expr ζ 0 0} (hE₂ : EnvWF (E.snoc (.def T b))) (hfr : InFrag b)
      (A : Allow ζ) (hu : Uses (pfL E) A Ctx.nil b) (kn : Kername)
      (hlk : lookupConst ρ.lenv kn = some ⟨some (erS Ep (pfL E) Ctx.nil b)⟩) :
      Asm L (E.snoc (.def T b)) (H.snoc (defSem E (MR hm hi ρ) H b))
        (EpSnoc (sig := .const .def 0) Ep (.const kn))
  /-- A universe-polymorphic definition erased to one closed term `t`: at every universe argument
  at which its type is not a proposition, the body is in the fragment, uses allowed heads and
  erases to `t` (`defRealC_snoc_poly`). -/
  | defnP {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ}
      (h : Asm L E H Ep) {nl : Nat} {T b : Expr ζ nl 0} (hE₂ : EnvWF (E.snoc (.def T b)))
      (A : Allow ζ) (t : LBTerm) (hcl : closedn 0 t = true)
      (hfr : ∀ ls : Fin nl → Level 0, InFrag (b{ls}))
      (hu : ∀ ls : Fin nl → Level 0, Uses (pfL E) A Ctx.nil (b{ls}))
      (ht : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ T{ls} : .sort u → u.eval ν0 ≠ 0 →
        erS Ep (pfL E) Ctx.nil (b{ls}) = t) :
      Asm L (E.snoc (.def T b)) (H.snoc (defSem E (MR hm hi ρ) H b)) (EpSnoc (sig := .const .def nl) Ep t)
  /-- A universe-polymorphic definition erased to a λ□ constant `kn` whose declaration in `ρ` has
  body `t`, the common erasure at every non-propositional universe argument (`defnP`); by δ. -/
  | defnPK {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ}
      (h : Asm L E H Ep) {nl : Nat} {T b : Expr ζ nl 0} (hE₂ : EnvWF (E.snoc (.def T b)))
      (A : Allow ζ) (t : LBTerm)
      (hfr : ∀ ls : Fin nl → Level 0, InFrag (b{ls}))
      (hu : ∀ ls : Fin nl → Level 0, Uses (pfL E) A Ctx.nil (b{ls}))
      (ht : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ T{ls} : .sort u → u.eval ν0 ≠ 0 →
        erS Ep (pfL E) Ctx.nil (b{ls}) = t) (kn : Kername)
      (hlk : lookupConst ρ.lenv kn = some ⟨some t⟩) :
      Asm L (E.snoc (.def T b)) (H.snoc (defSem E (MR hm hi ρ) H b))
        (EpSnoc (sig := .const .def nl) Ep (.const kn))
  /-- An entry of any kind whose head has a certificate and that extends the model. The quotient
  entry, `Quot.sound`, opaque constants and definitions with `let` or quotients in the body are
  instances (`AsmExt.lean`). -/
  | cert {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (h : Asm L E H Ep)
      {sig : Sig} {entry : Entry ζ sig} {v : SigSem (MR hm hi ρ) sig}
      {Ep' : ErParams (ζ.snoc sig)} (hE' : EnvWF (E.snoc entry))
      (hM' : Models (QL hm hi ρ) (IndL hm hi L) (E.snoc entry) (H.snoc v))
      (hext : ErExtendsP (Sigs.Prefix.step .refl) Ep Ep') (hc : Ep'.Closed)
      (hOC : HeadOCc (SR hm hi ρ) (E.snoc entry) (H.snoc v) Ep' Head.here) :
      Asm L (E.snoc entry) (H.snoc v) Ep'

theorem closed_nil (Ep : ErParams Sigs.nil) : Ep.Closed where
  cst η := nomatch η
  ctor η := nomatch η
  recr η := nomatch η

/-- **The invariant of an assembled environment**: well-formed, a model, a closed erasure, a
certificate of every head. -/
theorem Asm.inv {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep) :
    EnvWF E ∧ Models (QL hm hi ρ) (IndL hm hi L) E H ∧ Ep.Closed ∧
      ∀ {sig : Sig} (θ : Head ζ sig), HeadOCc (SR hm hi ρ) E H Ep θ := by
  induction hA with
  | nil Ep => exact ⟨.nil, .nil, closed_nil Ep, fun θ => nomatch θ⟩
  | @B ζ E H Ep _ Ep' hext hc hEpc hEpr ih =>
    obtain ⟨hE, hM, -, hOC⟩ := ih
    refine ⟨.snoc hE (.inductive (bBlock_wf _)), hM.ind, hc, fun θ => ?_⟩
    cases θ with
    | here =>
      exact headOCc_of_headOC (headOC_BX hm hi hB (WL hm hi L) (wL_B hm hi hL E H) hEpc hEpr)
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) hext (hOC θ)
  | @gen b hb E H Ep _ ι e I hIb hI lev hlev law flN hflN Ep' hext hc hEpc hEpr ih =>
    obtain ⟨hE, hM, -, hOC⟩ := ih
    have hE' : EnvWF (E.snoc (.inductive I)) := .snoc hE (.inductive hI)
    have HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E (MR hm hi ρ) H ν :=
      fun ν => headSound_of_ok hE (hM.ok hE) ν
    refine ⟨hE', hM.ind, hc, fun θ => ?_⟩
    cases θ with
    | here =>
      have := b.genv
      have hW : ∀ us pv xi t v, WL hm hi L E H (castI e I) us pv xi t v ↔ RGtX hm hi t v := by
        intro us pv xi t v
        revert t; rw [hIb]; intro t; exact wL_iff hm hi hL hb t v
      have hsm : ∀ us pv x, (SKX hm hi (WL hm hi L)).Small (lev us)
          (Block.Tree E (MR hm hi ρ) H (castI e I) us pv x) := fun us pv x =>
        SK.small_tree_of_wf (SmL hm hi L) hE (castI_wf e hI) (HS us) (hIb ▸ hlev us) pv x
      have h1 : HeadOC (SR hm hi ρ) (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I)) Ep'
          Head.here := headOC_genX_eq hm hi (WL hm hi L) e I lev (fun us => hIb ▸ hlev us) hW hsm hE'
        HS law flN hflN hEpc hEpr
      intro ζ' E' H' Ep'' A' pre hX hEp _ hE'' HS'
      exact h1 E' H' Ep'' A' pre hX hEp hE'' HS'
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) hext (hOC θ)
  | @genR b hb E H Ep _ ι e I hIb hI lev hlev law flN hflN Ep' hext hc hEpc P hP hsub hev ih =>
    obtain ⟨hE, hM, -, hOC⟩ := ih
    have hE' : EnvWF (E.snoc (.inductive I)) := .snoc hE (.inductive hI)
    have HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E (MR hm hi ρ) H ν :=
      fun ν => headSound_of_ok hE (hM.ok hE) ν
    refine ⟨hE', hM.ind, hc, fun θ => ?_⟩
    cases θ with
    | here =>
      have := b.genv
      have hW : ∀ us pv xi t v, WL hm hi L E H (castI e I) us pv xi t v ↔ RGtX hm hi t v := by
        intro us pv xi t v
        revert t; rw [hIb]; intro t; exact wL_iff hm hi hL hb t v
      have hsm : ∀ us pv x, (SKX hm hi (WL hm hi L)).Small (lev us)
          (Block.Tree E (MR hm hi ρ) H (castI e I) us pv x) := fun us pv x =>
        SK.small_tree_of_wf (SmL hm hi L) hE (castI_wf e hI) (HS us) (hIb ▸ hlev us) pv x
      have hP' : ∀ (us : Fin b.nl → ℕ) (pv : Fin b.np → (MR hm hi ρ).Obj)
          (x : IdxSet (MR hm hi ρ) b.sig) (t : Block.Tree E (MR hm hi ρ) H (castI e I) us pv x)
          (v : LBTerm), RGtX hm hi t v → P v := by
        intro us pv x t v
        revert t; rw [hIb]; intro t; exact hP us pv x t v
      have h1 : HeadOCc (SR hm hi ρ) (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I))
          Ep' Head.here := headOCc_genX_enc_eq hm hi (WL hm hi L) e I lev (fun us => hIb ▸ hlev us)
        hW hsm hE' HS law flN hflN hEpc P hP' hsub hev
      intro ζ' E' H' Ep'' A' pre hX hEp hc' hE'' HS'
      exact h1 E' H' Ep'' A' pre hX hEp hc' hE'' HS'
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) hext (hOC θ)
  | @genRE b hb E H Ep _ ι e I hIb hI lev hlev law flN hflN Ep' hext hc hEpc P hP hsub hev ih =>
    obtain ⟨hE, hM, -, hOC⟩ := ih
    have hE' : EnvWF (E.snoc (.inductive I)) := .snoc hE (.inductive hI)
    have HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E (MR hm hi ρ) H ν :=
      fun ν => headSound_of_ok hE (hM.ok hE) ν
    refine ⟨hE', hM.ind, hc, fun θ => ?_⟩
    cases θ with
    | here =>
      have := b.genv
      have hW : ∀ us pv xi t v, WL hm hi L E H (castI e I) us pv xi t v ↔ RGtX hm hi t v := by
        intro us pv xi t v
        revert t; rw [hIb]; intro t; exact wL_iff hm hi hL hb t v
      have hsm : ∀ us pv x, (SKX hm hi (WL hm hi L)).Small (lev us)
          (Block.Tree E (MR hm hi ρ) H (castI e I) us pv x) := fun us pv x =>
        SK.small_tree_of_wf (SmL hm hi L) hE (castI_wf e hI) (HS us) (hIb ▸ hlev us) pv x
      have hP' : ∀ (us : Fin b.nl → ℕ) (pv : Fin b.np → (MR hm hi ρ).Obj)
          (x : IdxSet (MR hm hi ρ) b.sig) (t : Block.Tree E (MR hm hi ρ) H (castI e I) us pv x)
          (v : LBTerm), RGtX hm hi t v → P v := by
        intro us pv x t v
        revert t; rw [hIb]; intro t; exact hP us pv x t v
      have h1 : HeadOCc (SR hm hi ρ) (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I))
          Ep' Head.here := headOCc_genX_encE_eq hm hi (WL hm hi L) e I lev (fun us => hIb ▸ hlev us)
        hW hsm hE' HS law flN hflN hEpc P hP' hsub hev
      intro ζ' E' H' Ep'' A' pre hX hEp hc' hE'' HS'
      exact h1 E' H' Ep'' A' pre hX hEp hc' hE'' HS'
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) hext (hOC θ)
  | @sub ζ E H Ep _ ι I hsub hlev hfl hI Ep' hext hc hEp ih =>
    obtain ⟨hE, hM, -, hOC⟩ := ih
    have hE' : EnvWF (E.snoc (.inductive I)) := .snoc hE (.inductive hI)
    refine ⟨hE', hM.ind, hc, fun θ => ?_⟩
    cases θ with
    | here =>
      exact headOC_sub (SR hm hi ρ) (SmL hm hi L) I hsub hlev hfl hE'
        (fun ν => headSound_of_ok hE (hM.ok hE) ν) hEp
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) hext (hOC θ)
  | @subR ζ E H Ep _ ι I hsub hlev hfl hI Ep' hext hc hsubE hevE ih =>
    obtain ⟨hE, hM, -, hOC⟩ := ih
    have hE' : EnvWF (E.snoc (.inductive I)) := .snoc hE (.inductive hI)
    refine ⟨hE', hM.ind, hc, fun θ => ?_⟩
    cases θ with
    | here =>
      exact headOC_C_eq_enc (SR hm hi ρ) (SmL hm hi L) (genSigX_complete ι) (lawT _ _)
        (nctors_le_one hsub) (ι.nsorts + 1) (Nat.lt_succ_self _) I hlev hfl hE'
        (fun ν => headSound_of_ok hE (hM.ok hE) ν) hsubE hevE
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) hext (hOC θ)
  | @prop ζ E H Ep _ ι I hprop hns hI Ep' hext hc ih =>
    obtain ⟨hE, hM, -, hOC⟩ := ih
    refine ⟨.snoc hE (.inductive hI), hM.ind, hc, fun θ => ?_⟩
    cases θ with
    | here =>
      have h1 : HeadOC (SR hm hi ρ) (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I)) Ep'
          Head.here := headOC_prop (SR hm hi ρ) I hprop hns
      intro ζ' E' H' Ep'' A' pre hX hEp _ hE'' HS'
      exact h1 E' H' Ep'' A' pre hX hEp hE'' HS'
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) hext (hOC θ)
  | @defnK ζ E H Ep _ T b hE₂ hfr A hu kn hlk ih =>
    obtain ⟨hE, hM, hc, hOC⟩ := ih
    have HS : HeadSound E (MR hm hi ρ) H ν0 := headSound_of_ok hE (hM.ok hE) ν0
    have hEW := entryWF_of_snoc hE₂
    have hbT : E[.nil] ⊢ b : T := hEW.value
    have hcl : closedn 0 (erS Ep (pfL E) Ctx.nil b) = true := erS_closed hc Ctx.nil b
    have OC := openCasesX_of_headOCc hE HS hc hOC A
    have hu' : Uses (canonPf E) A Ctx.nil b :=
      (uses_agree hE (pfL_ok hE) (canonPf_ok hE) A b .nil hbT hfr).1 hu
    have hR : Real E H (SR hm hi ρ) Ep (pfL E) Ctx.nil b T := by
      have R := (((real_fundamentalX hE HS (canonPf_ok hE) hc OC hbT) .nil).1 hu')
      intro γ σ hσ
      rw [erS_agree hE (pfL_ok hE) (canonPf_ok hE) Ep b .nil hbT hfr]
      exact R γ σ hσ
    have hD0 := defRealC_snoc_of_real (S := SR hm hi ρ) (Ep₂ := EpSnoc (sig := .const .def 0) Ep
      (erS Ep (pfL E) Ctx.nil b)) hE₂ rfl hcl hR
    have hD : DefRealC (E.snoc (.def T b)) (H.snoc (defSem E (MR hm hi ρ) H b)) (SR hm hi ρ)
        (EpSnoc (sig := .const .def 0) Ep (.const kn)) Head.here := by
      intro ls u hT hu0
      exact NaturalModel.Struct3.compR_fwd (fun r hr => NaturalModel.SetModel.Real.Ev.delta hlk rfl hr) (hD0 ls u hT hu0)
    have hc' : (EpSnoc (sig := .const .def 0) Ep (.const kn)).Closed :=
      EpSnoc_closed hc rfl (fun _ _ _ _ _ _ => rfl)
    refine ⟨hE₂, hM.defn, hc', fun θ => ?_⟩
    cases θ with
    | here =>
      have h1 : HeadOC (SR hm hi ρ) (E.snoc (.def T b)) (H.snoc (defSem E (MR hm hi ρ) H b))
          (EpSnoc (sig := .const .def 0) Ep (.const kn)) Head.here :=
        headOC_defC (S := SR hm hi ρ) hE₂ rfl hD
      intro ζ' E' H' Ep'' A' pre hX hEp _ hE'' HS'
      exact h1 E' H' Ep'' A' pre hX hEp hE'' HS'
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) (erExtendsP_EpSnoc _ _ _) (hOC θ)
  | @defnP ζ E H Ep _ nl T b hE₂ A t hcl hfr hu ht ih =>
    obtain ⟨hE, hM, hc, hOC⟩ := ih
    have HS : HeadSound E (MR hm hi ρ) H ν0 := headSound_of_ok hE (hM.ok hE) ν0
    have hEW := entryWF_of_snoc hE₂
    have hV0 : E[.nil] ⊢ b : T := hEW.value
    have OC := openCasesX_of_headOCc hE HS hc hOC A
    have hD := defRealC_snoc_poly (SR hm hi ρ) (Ep₂ := EpSnoc (sig := .const .def nl) Ep t) hE₂ rfl
      (fun ls u hTls hu0 => by
        have hbT : E[.nil] ⊢ b{ls} : T{ls} := hV0.instLevel ls
        have hu' := (uses_agree hE (pfL_ok hE) (canonPf_ok hE) A (b{ls}) .nil hbT (hfr ls)).1 (hu ls)
        have R := (((real_fundamentalX hE HS (canonPf_ok hE) hc OC hbT) .nil).1 hu') Fin.elim0
          List.nil rfl
        rw [← erS_agree hE (pfL_ok hE) (canonPf_ok hE) Ep (b{ls}) .nil hbT (hfr ls),
          ht ls u hTls hu0] at R
        exact R)
    have hc' : (EpSnoc (sig := .const .def nl) Ep t).Closed :=
      EpSnoc_closed hc hcl (fun _ _ _ _ _ _ => rfl)
    refine ⟨hE₂, hM.defn, hc', fun θ => ?_⟩
    cases θ with
    | here =>
      have h1 : HeadOC (SR hm hi ρ) (E.snoc (.def T b)) (H.snoc (defSem E (MR hm hi ρ) H b))
          (EpSnoc (sig := .const .def nl) Ep t) Head.here :=
        headOC_defC (S := SR hm hi ρ) hE₂ hcl hD
      intro ζ' E' H' Ep'' A' pre hX hEp _ hE'' HS'
      exact h1 E' H' Ep'' A' pre hX hEp hE'' HS'
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) (erExtendsP_EpSnoc _ _ _) (hOC θ)
  | @defnPK ζ E H Ep _ nl T b hE₂ A t hfr hu ht kn hlk ih =>
    obtain ⟨hE, hM, hc, hOC⟩ := ih
    have HS : HeadSound E (MR hm hi ρ) H ν0 := headSound_of_ok hE (hM.ok hE) ν0
    have hEW := entryWF_of_snoc hE₂
    have hV0 : E[.nil] ⊢ b : T := hEW.value
    have OC := openCasesX_of_headOCc hE HS hc hOC A
    have hD0 := defRealC_snoc_poly (SR hm hi ρ) (Ep₂ := EpSnoc (sig := .const .def nl) Ep t) hE₂ rfl
      (fun ls u hTls hu0 => by
        have hbT : E[.nil] ⊢ b{ls} : T{ls} := hV0.instLevel ls
        have hu' := (uses_agree hE (pfL_ok hE) (canonPf_ok hE) A (b{ls}) .nil hbT (hfr ls)).1 (hu ls)
        have R := (((real_fundamentalX hE HS (canonPf_ok hE) hc OC hbT) .nil).1 hu') Fin.elim0
          List.nil rfl
        rw [← erS_agree hE (pfL_ok hE) (canonPf_ok hE) Ep (b{ls}) .nil hbT (hfr ls),
          ht ls u hTls hu0] at R
        exact R)
    have hD : DefRealC (E.snoc (.def T b)) (H.snoc (defSem E (MR hm hi ρ) H b)) (SR hm hi ρ)
        (EpSnoc (sig := .const .def nl) Ep (.const kn)) Head.here := by
      intro ls u hT hu0
      exact NaturalModel.Struct3.compR_fwd (fun r hr => NaturalModel.SetModel.Real.Ev.delta hlk rfl hr) (hD0 ls u hT hu0)
    have hc' : (EpSnoc (sig := .const .def nl) Ep (.const kn)).Closed :=
      EpSnoc_closed hc rfl (fun _ _ _ _ _ _ => rfl)
    refine ⟨hE₂, hM.defn, hc', fun θ => ?_⟩
    cases θ with
    | here =>
      have h1 : HeadOC (SR hm hi ρ) (E.snoc (.def T b)) (H.snoc (defSem E (MR hm hi ρ) H b))
          (EpSnoc (sig := .const .def nl) Ep (.const kn)) Head.here :=
        headOC_defC (S := SR hm hi ρ) hE₂ rfl hD
      intro ζ' E' H' Ep'' A' pre hX hEp _ hE'' HS'
      exact h1 E' H' Ep'' A' pre hX hEp hE'' HS'
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) (erExtendsP_EpSnoc _ _ _) (hOC θ)
  | @defn ζ E H Ep _ T b hE₂ hfr A hu ih =>
    obtain ⟨hE, hM, hc, hOC⟩ := ih
    have HS : HeadSound E (MR hm hi ρ) H ν0 := headSound_of_ok hE (hM.ok hE) ν0
    have hEW := entryWF_of_snoc hE₂
    have hbT : E[.nil] ⊢ b : T := hEW.value
    have hcl : closedn 0 (erS Ep (pfL E) Ctx.nil b) = true := erS_closed hc Ctx.nil b
    have OC := openCasesX_of_headOCc hE HS hc hOC A
    have hu' : Uses (canonPf E) A Ctx.nil b :=
      (uses_agree hE (pfL_ok hE) (canonPf_ok hE) A b .nil hbT hfr).1 hu
    have hR : Real E H (SR hm hi ρ) Ep (pfL E) Ctx.nil b T := by
      have R := (((real_fundamentalX hE HS (canonPf_ok hE) hc OC hbT) .nil).1 hu')
      intro γ σ hσ
      rw [erS_agree hE (pfL_ok hE) (canonPf_ok hE) Ep b .nil hbT hfr]
      exact R γ σ hσ
    have hD := defRealC_snoc_of_real (S := SR hm hi ρ) (Ep₂ := EpSnoc (sig := .const .def 0) Ep
      (erS Ep (pfL E) Ctx.nil b)) hE₂ rfl hcl hR
    have hc' : (EpSnoc (sig := .const .def 0) Ep (erS Ep (pfL E) Ctx.nil b)).Closed :=
      EpSnoc_closed hc hcl (fun _ _ _ _ _ _ => rfl)
    refine ⟨hE₂, hM.defn, hc', fun θ => ?_⟩
    cases θ with
    | here =>
      have h1 : HeadOC (SR hm hi ρ) (E.snoc (.def T b)) (H.snoc (defSem E (MR hm hi ρ) H b))
          (EpSnoc (sig := .const .def 0) Ep (erS Ep (pfL E) Ctx.nil b)) Head.here :=
        headOC_defC (S := SR hm hi ρ) hE₂ hcl hD
      intro ζ' E' H' Ep'' A' pre hX hEp _ hE'' HS'
      exact h1 E' H' Ep'' A' pre hX hEp hE'' HS'
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) (erExtendsP_EpSnoc _ _ _) (hOC θ)
  | @propext ζ E H Ep _ ηeq ηiff heq hiff ih =>
    obtain ⟨hE, hM, hc, hOC⟩ := ih
    refine ⟨.snoc hE (.axiom (propextType_isType heq hiff)),
      models_snoc_propext (structInterpK_classical (SmL hm hi L)) hM hE heq hiff,
      EpSnoc_closed hc rfl (fun _ _ _ _ _ _ => rfl), ?_⟩
    exact headOCc_snoc_propAx (SR hm hi ρ) (fun _ => none) .box
      (hprop_snoc (propextType_prop heq hiff)) hOC
  | @cert ζ E H Ep _ sig entry v Ep' hE' hM' hext hc hOC' ih =>
    refine ⟨hE', hM', hc, fun θ => ?_⟩
    cases θ with
    | here => exact hOC'
    | there θ => exact headOCc_there (HeadSem.extends_snoc _ _) hext (ih.2.2.2 θ)

/-- **`OpenCasesX` of every assembled environment.** -/
theorem openCasesX_asm {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep) (A : Allow ζ) :
    OpenCasesX E H (SR hm hi ρ) Ep (canonPf E) A :=
  have h := hA.inv hm hi hL hB
  openCasesX_of_headOCc h.1 (headSound_of_ok h.1 (h.2.1.ok h.1) ν0) h.2.2.1 h.2.2.2 A

/-- **The meta-theorem for every assembled environment**: the run of the erasure at a
correct oracle determines the denotation in the model `IndL L` of the environment. -/
theorem vdecide_asm {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep) (A : Allow ζ)
    {pf : ProofOracle ζ} (hpf : OracleOK E pf)
    {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t) (hu : Uses pf A Ctx.nil t)
    {vtrue : LBTerm}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o vtrue → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    (hev : Ev ρ (erS Ep pf Ctx.nil t) vtrue) :
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 :=
  have h := hA.inv hm hi hL hB
  vdecide_structX_oracle h.1 (headSound_of_ok h.1 (h.2.1.ok h.1) ν0) hpf h.2.2.1
    (openCasesX_asm hm hi hL hB hA A) hty hfr hu hfo hev

/-! ## Canonical erasures of the appended heads -/

/-- The erasure of `E.snoc entry`: `Ep` on the heads of `E`; for a new block, the constructors by
`cs` and the recursor by `r`; a new constant to `□`. -/
def EpSnocC {ζ : Sigs} {sig : Sig} (Ep : ErParams ζ) (cs : Nat → Nat → List LBTerm → LBTerm)
    (r : Nat → List LBTerm → LBTerm → LBTerm) : ErParams (ζ.snoc sig) where
  cst η := match η.unstep with
    | some η' => Ep.cst η'
    | none => .box
  ctor η s c args := match η.unstep with
    | some η' => Ep.ctor η' s c args
    | none => cs s c args
  recr η s xs m := match η.unstep with
    | some η' => Ep.recr η' s xs m
    | none => r s xs m

theorem erExtendsP_EpSnocC {ζ : Sigs} {sig : Sig} (Ep : ErParams ζ)
    (cs : Nat → Nat → List LBTerm → LBTerm) (r : Nat → List LBTerm → LBTerm → LBTerm) :
    ErExtendsP (Sigs.Prefix.step .refl) Ep (EpSnocC (sig := sig) Ep cs r) :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem EpSnocC_closed {ζ : Sigs} {sig : Sig} {Ep : ErParams ζ} (h₀ : Ep.Closed)
    {cs : Nat → Nat → List LBTerm → LBTerm} {r : Nat → List LBTerm → LBTerm → LBTerm}
    (hcs : ∀ s c k args, (∀ a ∈ args, closedn k a = true) → closedn k (cs s c args) = true)
    (hr : ∀ s k ms m, (∀ a ∈ ms, closedn k a = true) → closedn k m = true →
      closedn k (r s ms m) = true) : (EpSnocC (sig := sig) Ep cs r).Closed where
  cst η := by
    cases η with
    | here => rfl
    | there η => exact h₀.cst η
  ctor η s c args n h := by
    cases η with
    | here => exact hcs s c args n h
    | there η => exact h₀.ctor η s c args n h
  recr η s k ms m h₁ h₂ := by
    cases η with
    | here => exact hr s k ms m h₁ h₂
    | there η => exact h₀.recr η s k ms m h₁ h₂

/-- The erasure of an appended `B`: the block `B` of the `NV0` test. -/
abbrev EpSnocB {ζ : Sigs} (Ep : ErParams ζ) : ErParams (ζ.snoc (.inductive bSig)) :=
  EpSnocC Ep (fun _ c args => mkApps (.construct iidB c List.nil) args)
    (fun _ ms m => .case (iidB, 0) m (brs0 ms))

/-- The erasure of an appended block of `GBlk`: its constructors to `construct iid (flN s c)`,
its recursor to `recGPI iid`. -/
abbrev EpSnocG {ζ : Sigs} {sig : Sig} (Ep : ErParams ζ) (iid : InductiveId) (N : Nat)
    (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (flN : Nat → Nat → Nat) :
    ErParams (ζ.snoc sig) :=
  EpSnocC Ep (fun s c args => mkApps (.construct iid (flN s c) List.nil) args)
    (fun _ xs m => mkApps (.app (recGPI iid N k j ar) m) xs)

/-- The erasure of an appended subsingleton: constructors to `□`, the recursor to `RSv`. -/
abbrev EpSnocS {ζ : Sigs} (Ep : ErParams ζ) (ι : IndSig) : ErParams (ζ.snoc (.inductive ι)) :=
  EpSnoc Ep .box (NaturalModel.Struct3.PropAxRun.recSub ι)

open NaturalModel.Struct3.VDecideB (closednB_brs0) in
theorem EpSnocB_closed {ζ : Sigs} {Ep : ErParams ζ} (h₀ : Ep.Closed) : (EpSnocB Ep).Closed :=
  EpSnocC_closed h₀ (fun _ _ _ _ h => NatI.closedn_mkApps' rfl h)
    (fun _ _ ms _ hms hm => by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩)

theorem EpSnocG_closed {ζ : Sigs} {sig : Sig} {Ep : ErParams ζ} (h₀ : Ep.Closed)
    (iid : InductiveId) (N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat)
    (flN : Nat → Nat → Nat) : (EpSnocG (sig := sig) Ep iid N k j ar flN).Closed :=
  EpSnocC_closed h₀ (fun _ _ _ _ h => NatI.closedn_mkApps' rfl h)
    (fun _ _ _ _ hms hm => by
      refine NatI.closedn_mkApps' ?_ hms
      simp only [closedn, Bool.and_eq_true]
      exact ⟨TargetLift.closedn_mono _ _ _ closedn_recGP (Nat.zero_le _), hm⟩)

theorem EpSnocS_closed {ζ : Sigs} {Ep : ErParams ζ} (h₀ : Ep.Closed) (ι : IndSig) :
    (EpSnocS Ep ι).Closed :=
  EpSnoc_closed h₀ rfl (NaturalModel.Struct3.PropAxRun.recSub_closed ι)

/-! ## Assembly with the canonical erasures -/

section canon

variable {L : List (GBlk ρ)}

theorem Asm.snocB {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ}
    (h : Asm hm hi L E H Ep) (hc : Ep.Closed) :
    Asm hm hi L (E.snoc (.inductive bBlock)) (H.snoc ((IndL hm hi L).sem E H bBlock))
      (EpSnocB Ep) :=
  .B h (erExtendsP_EpSnocC _ _ _) (EpSnocB_closed hc) (fun _ _ => rfl) (fun _ _ _ => rfl)

theorem Asm.snocG (b : GBlk ρ) (hb : b ∈ L) {E : Env b.ζ} {H : HeadSem b.ζ (MR hm hi ρ)}
    {Ep : ErParams b.ζ} (h : Asm hm hi L E H Ep) (hc : Ep.Closed) {ι : IndSig} (e : ι = b.sig)
    (I : Inductive b.ζ ι) (hIb : castI e I = b.I) (hI : InductiveWF E I)
    (lev : (Fin b.nl → ℕ) → ℕ) (hlev : ∀ us, b.I.level.eval us = lev us + 1)
    (law : FlatLaw b.ns b.Ns b.N b.fl) (flN : Nat → Nat → Nat)
    (hflN : ∀ s c, flN s.val c.val = (b.fl s c).val) :
    Asm hm hi L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I))
      (EpSnocG Ep b.iid b.N b.k b.j b.ar flN) :=
  .gen b hb h e I hIb hI lev hlev law flN hflN (erExtendsP_EpSnocC _ _ _)
    (EpSnocG_closed hc _ _ _ _ _ _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem Asm.snocS {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ}
    (h : Asm hm hi L E H Ep) (hc : Ep.Closed) {ι : IndSig} (I : Inductive ζ ι)
    (hsub : I.Subsingleton) (hlev : I.level = .zero)
    (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero) (hI : InductiveWF E I) :
    Asm hm hi L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I)) (EpSnocS Ep ι) :=
  .sub h I hsub hlev hfl hI (erExtendsP_EpSnoc _ _ _) (EpSnocS_closed hc ι)
    (NaturalModel.Struct3.PropAxRun.hEpSub ι)

end canon

end NaturalModel.Struct3.Multi
