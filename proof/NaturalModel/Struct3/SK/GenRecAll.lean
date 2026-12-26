import NaturalModel.Struct3.SK.GenRecXEnv
import NaturalModel.Struct3.HeadOC

/-!
# Every block of positive level

Every signature `ι` is a `genSigX` (`genSigX_complete`): the constructors of all sorts are numbered
in the order of the minor premises (`flT`, `lawT`), and the shapes of the constructors are read
through that numbering. `OC_all`: for every valid block `I` declared first whose level is
positive at every assignment of the universe levels, `OpenCasesX` holds for its environment, with
the λ□ environment `ρG` of the presentation, the heads `HRX`, the erasure `EpX`. `adequacy_all`:
a closed term of a sort of `I` whose kept nodes are constructors and recursors of `I` has an
erasure that evaluates, and every result is a λ□ value related to a tree whose value is the
term's value.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

/-! ## The flat numbering -/

/-- The number of constructors of all sorts. -/
def NT : (ns : Nat) → (Fin ns → Nat) → Nat
  | 0, _ => 0
  | n + 1, Ns => Ns 0 + NT n (fun s => Ns s.succ)

/-- The flat number of the constructor `c` of sort `s`. -/
def flT : {ns : Nat} → (Ns : Fin ns → Nat) → (s : Fin ns) → Fin (Ns s) → Fin (NT ns Ns)
  | 0, _, s, _ => s.elim0
  | _ + 1, Ns, s, c => Fin.cases (motive := fun s => Fin (Ns s) → Fin (NT _ Ns))
      (fun c => Fin.castAdd _ c) (fun s' c => Fin.natAdd (Ns 0) (flT (fun s => Ns s.succ) s' c)) s c

/-- The sort and the constructor of a flat number. -/
def unflT : {ns : Nat} → (Ns : Fin ns → Nat) → Fin (NT ns Ns) → (s : Fin ns) × Fin (Ns s)
  | 0, _, i => i.elim0
  | _ + 1, Ns, i => Fin.addCases (fun c => ⟨0, c⟩)
      (fun i' => ⟨(unflT (fun s => Ns s.succ) i').1.succ, (unflT (fun s => Ns s.succ) i').2⟩) i

theorem unflT_castAdd {n : Nat} (Ns : Fin (n + 1) → Nat) (c : Fin (Ns 0)) :
    unflT Ns (Fin.castAdd (NT n fun s => Ns s.succ) c) = ⟨0, c⟩ :=
  Fin.addCases_left (motive := fun _ => (s : Fin (n + 1)) × Fin (Ns s)) c

theorem unflT_natAdd {n : Nat} (Ns : Fin (n + 1) → Nat) (i : Fin (NT n fun s => Ns s.succ)) :
    unflT Ns (Fin.natAdd (Ns 0) i) =
      ⟨(unflT (fun s => Ns s.succ) i).1.succ, (unflT (fun s => Ns s.succ) i).2⟩ :=
  Fin.addCases_right (motive := fun _ => (s : Fin (n + 1)) × Fin (Ns s)) i

theorem flT_zero {n : Nat} (Ns : Fin (n + 1) → Nat) (c : Fin (Ns 0)) :
    flT Ns 0 c = Fin.castAdd (NT n fun s => Ns s.succ) c := rfl

theorem flT_succ {n : Nat} (Ns : Fin (n + 1) → Nat) (s : Fin n) (c : Fin (Ns s.succ)) :
    flT Ns s.succ c = Fin.natAdd (Ns 0) (flT (fun s => Ns s.succ) s c) := rfl

theorem flT_unflT : ∀ {ns : Nat} (Ns : Fin ns → Nat) (i : Fin (NT ns Ns)),
    flT Ns (unflT Ns i).1 (unflT Ns i).2 = i
  | 0, _, i => i.elim0
  | n + 1, Ns, i => by
    refine Fin.addCases (m := Ns 0) (n := NT n fun s => Ns s.succ) (fun c => ?_) (fun i' => ?_) i
    · rw [unflT_castAdd]; rfl
    · rw [unflT_natAdd]
      dsimp only
      rw [flT_succ, flT_unflT]

theorem unflT_flT : ∀ {ns : Nat} (Ns : Fin ns → Nat) (s : Fin ns) (c : Fin (Ns s)),
    unflT Ns (flT Ns s c) = ⟨s, c⟩
  | 0, _, s, _ => s.elim0
  | n + 1, Ns, s, c => by
    induction s using Fin.cases with
    | zero => rw [flT_zero, unflT_castAdd]
    | succ s' =>
      rw [flT_succ, unflT_natAdd, unflT_flT]

theorem flatten_unflT : ∀ {ns : Nat} (Ns : Fin ns → Nat) {α : Type} (x : (s : Fin ns) → Fin (Ns s) → α),
    List.flatten (List.ofFn fun s => List.ofFn (x s)) =
      List.ofFn fun i => x (unflT Ns i).1 (unflT Ns i).2
  | 0, _, _, _ => rfl
  | n + 1, Ns, α, x => by
    rw [List.ofFn_succ, List.flatten_cons, flatten_unflT (fun s => Ns s.succ) (fun s => x s.succ)]
    refine Eq.trans ?_ (List.ofFn_add (n := Ns 0) (m := NT n fun s => Ns s.succ)
      (f := fun i => x (unflT Ns i).1 (unflT Ns i).2)).symm
    refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun c => ?_))
      (congrArg List.ofFn (funext fun i => ?_))
    · rw [show Fin.castLE _ c = Fin.castAdd (NT n fun s => Ns s.succ) c from rfl, unflT_castAdd]
    · rw [unflT_natAdd]

/-- **The flat numbering `flT` is the order of the minor premises.** -/
def lawT (ns : Nat) (Ns : Fin ns → Nat) : FlatLaw ns Ns (NT ns Ns) (flT Ns) where
  unfl := unflT Ns
  left := flT_unflT Ns
  right := unflT_flT Ns
  flatten := flatten_unflT Ns

/-- The flat number on natural numbers. -/
def flNT (ns : Nat) (Ns : Fin ns → Nat) (s c : Nat) : Nat :=
  if h : s < ns then (if h' : c < Ns ⟨s, h⟩ then (flT Ns ⟨s, h⟩ ⟨c, h'⟩).val else 0) else 0

theorem flNT_spec (ns : Nat) (Ns : Fin ns → Nat) (s : Fin ns) (c : Fin (Ns s)) :
    flNT ns Ns s.val c.val = (flT Ns s c).val := by
  simp [flNT, s.isLt, c.isLt]

/-! ## Every signature is a `genSigX` -/

/-- The shape of the constructor with a flat number. -/
def ctorT (ι : IndSig) (i : Fin (NT ι.nsorts ι.nctors)) : CtorSig ι.nsorts :=
  ι.ctors (unflT ι.nctors i).1 (unflT ι.nctors i).2

theorem ctorT_flT (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ctorT ι (flT ι.nctors s c) = ι.ctors s c := by
  unfold ctorT
  rw [unflT_flT]

/-- **Every signature is a `genSigX`**, with the flat numbering `flT`. -/
theorem genSigX_complete (ι : IndSig) :
    ι = genSigX ι.nlevels ι.nparams ι.nsorts ι.nctors ι.nindices (NT ι.nsorts ι.nctors)
      (flT ι.nctors) (fun i => (ctorT ι i).nfields) (fun i => (ctorT ι i).nrecFields)
      (fun i => (ctorT ι i).recursiveArity) (fun i => (ctorT ι i).recursiveTarget) := by
  cases ι with
  | mk nl np ns ni Ns C =>
    simp only [genSigX, IndSig.mk.injEq, true_and]
    refine ⟨HEq.rfl, HEq.rfl, heq_of_eq ?_⟩
    funext s c
    exact (ctorT_flT ⟨nl, np, ns, ni, Ns, C⟩ s c).symm

/-! ## `OpenCasesX` for every block of positive level -/

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- `OC_all` at a block of `genSigX` with a flat numbering. -/
theorem OC_gen {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
    {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    (I : ∀ {ζ : Sigs}, Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg))
    (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
    (hpos : ∀ us, (I (ζ := Sigs.nil)).level.eval us ≠ 0) :
    ∃ (N' : Nat) (r : Fin N' → Nat)
      (H : HeadSem (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))
        (MR hm hi (ρG N' r)))
      (Ep : ErParams (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))),
      HeadSound (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N' r)) H ν0 ∧ Ep.Closed ∧
      OpenCasesX (Env.nil.snoc (.inductive I)) H (SR hm hi (ρG N' r)) Ep
        (canonPf (Env.nil.snoc (.inductive I)))
        ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩ :=
  ⟨N, fun c => k c + j c, HRX hm hi I, EpX iidG flN, HSRX hm hi I hI, hcRX _,
    OCX hm hi I hI (fun us => (I (ζ := Sigs.nil)).level.eval us - 1)
      (fun us => (Nat.succ_pred_eq_of_ne_zero (hpos us)).symm) law flN hflN⟩

/-- **`OpenCasesX` for every valid block declared first whose level is positive at every
assignment of its universe levels**, with constructors and recursors kept (`A`): with the λ□
environment of one inductive with all the constructors of the block (`ρG N r`), sound head
values `H` and a closed erasure `Ep` (`HRX`, `EpX` of the presentation `genSigX_complete`). -/
theorem OC_all (ι : IndSig) (I : ∀ {ζ : Sigs}, Inductive ζ ι)
    (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
    (hpos : ∀ us, (I (ζ := Sigs.nil)).level.eval us ≠ 0) :
    ∃ (N : Nat) (r : Fin N → Nat) (H : HeadSem (Sigs.nil.snoc (.inductive ι)) (MR hm hi (ρG N r)))
      (Ep : ErParams (Sigs.nil.snoc (.inductive ι))),
      HeadSound (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N r)) H ν0 ∧ Ep.Closed ∧
      OpenCasesX (Env.nil.snoc (.inductive I)) H (SR hm hi (ρG N r)) Ep
        (canonPf (Env.nil.snoc (.inductive I)))
        ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩ := by
  cases ι with
  | mk nl np ns ni Ns C =>
    obtain ⟨D, hD⟩ : ∃ D : Fin (NT ns Ns) → CtorSig ns, D = ctorT ⟨nl, np, ns, ni, Ns, C⟩ :=
      ⟨_, rfl⟩
    have hC : C = fun s c =>
        { nfields := (D (flT Ns s c)).nfields
          nrecFields := (D (flT Ns s c)).nrecFields
          recursiveArity := (D (flT Ns s c)).recursiveArity
          recursiveTarget := (D (flT Ns s c)).recursiveTarget } := by
      subst hD
      funext s c
      exact (ctorT_flT ⟨nl, np, ns, ni, Ns, C⟩ s c).symm
    subst hC
    clear hD
    exact OC_gen hm hi (k := fun i => (D i).nfields) (j := fun i => (D i).nrecFields)
      (ar := fun i => (D i).recursiveArity) (tg := fun i => (D i).recursiveTarget)
      (lawT ns Ns) (flNT ns Ns) (flNT_spec ns Ns) I hI hpos

/-- `adequacy_all` at a block of `genSigX` with a flat numbering. -/
theorem adequacy_gen {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
    {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    (I : ∀ {ζ : Sigs}, Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg))
    (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
    (hpos : ∀ us, (I (ζ := Sigs.nil)).level.eval us ≠ 0) :
    ∃ (N' : Nat) (r : Fin N' → Nat)
      (H : HeadSem (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))) (MR hm hi (ρG N' r)))
      (Ep : ErParams (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))))
      (S : SmallModelK (MR hm hi (ρG N' r))),
      HeadSound (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N' r)) H ν0 ∧ Ep.Closed ∧
      OpenCasesX (Env.nil.snoc (.inductive I)) H (SR hm hi (ρG N' r)) Ep
        (canonPf (Env.nil.snoc (.inductive I)))
        ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩ ∧
      ∀ {s : Fin (genSigX nl np ns Ns ni N fl k j ar tg).nsorts} {ls : Fin (genSigX nl np ns Ns ni N fl k j ar tg).nlevels → Level 0}
        {ps : Fin (genSigX nl np ns Ns ni N fl k j ar tg).nparams → Expr (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))) 0 0}
        {is : Fin ((genSigX nl np ns Ns ni N fl k j ar tg).nindices s) → Expr (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))) 0 0}
        {t : Expr (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))) 0 0},
        (Env.nil.snoc (.inductive I))[.nil] ⊢ t : .ind Head.here s ls ps is →
        Uses (canonPf (Env.nil.snoc (.inductive I)))
          ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩ Ctx.nil t →
        (∃ w, Ev (ρG N' r) (erS Ep (canonPf (Env.nil.snoc (.inductive I))) Ctx.nil t) w) ∧
        ∀ w, Ev (ρG N' r) (erS Ep (canonPf (Env.nil.snoc (.inductive I))) Ctx.nil t) w →
          Val (ρG N' r) w ∧
          ∃ tr : Block.Tree Env.nil (MR hm hi (ρG N' r)) (HeadSem.trivial .nil (MR hm hi (ρG N' r)))
              I (fun i => (ls i).eval ν0)
              (fun p => den (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N' r)) H ν0 Ctx.nil (ps p)
                Fin.elim0)
              ⟨s, fun i => den (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N' r)) H ν0 Ctx.nil (is i)
                Fin.elim0⟩,
            den (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N' r)) H ν0 Ctx.nil t Fin.elim0 =
              Block.treeVal Env.nil (MR hm hi (ρG N' r)) (HeadSem.trivial .nil (MR hm hi (ρG N' r)))
                I _ _ S _ tr := by
  have hlev : ∀ us, (I (ζ := Sigs.nil)).level.eval us = ((I (ζ := Sigs.nil)).level.eval us - 1) + 1 :=
    fun us => (Nat.succ_pred_eq_of_ne_zero (hpos us)).symm
  refine ⟨N, fun c => k c + j c, HRX hm hi I, EpX iidG flN, SKG hm hi (WGX hm hi (ρ := ρG N (fun c => k c + j c)) I), HSRX hm hi I hI, hcRX _,
    OCX hm hi I hI _ hlev law flN hflN, fun hty hu => ?_⟩
  obtain ⟨h1, h2⟩ := adequacy_X hm hi (ρ := ρG N (fun c => k c + j c)) I hI _ hlev law flN hflN hty hu
  refine ⟨h1, fun w hw => ?_⟩
  obtain ⟨tr, hr, he⟩ := h2 w hw
  exact ⟨rgtX_val hm hi tr hr, tr, he⟩

/-- **Adequacy for every valid block declared first whose level is positive at every assignment of
its universe levels**: with the data of `OC_all`, a closed term of a sort of the block at any
parameters and indices, whose kept nodes are constructors and recursors, has an erasure that
evaluates, and every result is a λ□ value; the term's value is the value of a tree of the block. -/
theorem adequacy_all (ι : IndSig) (I : ∀ {ζ : Sigs}, Inductive ζ ι)
    (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
    (hpos : ∀ us, (I (ζ := Sigs.nil)).level.eval us ≠ 0) :
    ∃ (N : Nat) (r : Fin N → Nat) (H : HeadSem (Sigs.nil.snoc (.inductive ι)) (MR hm hi (ρG N r)))
      (Ep : ErParams (Sigs.nil.snoc (.inductive ι))) (S : SmallModelK (MR hm hi (ρG N r))),
      HeadSound (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N r)) H ν0 ∧ Ep.Closed ∧
      OpenCasesX (Env.nil.snoc (.inductive I)) H (SR hm hi (ρG N r)) Ep
        (canonPf (Env.nil.snoc (.inductive I)))
        ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩ ∧
      ∀ {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
        {ps : Fin ι.nparams → Expr (Sigs.nil.snoc (.inductive ι)) 0 0}
        {is : Fin (ι.nindices s) → Expr (Sigs.nil.snoc (.inductive ι)) 0 0}
        {t : Expr (Sigs.nil.snoc (.inductive ι)) 0 0},
        (Env.nil.snoc (.inductive I))[.nil] ⊢ t : .ind Head.here s ls ps is →
        Uses (canonPf (Env.nil.snoc (.inductive I)))
          ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩ Ctx.nil t →
        (∃ w, Ev (ρG N r) (erS Ep (canonPf (Env.nil.snoc (.inductive I))) Ctx.nil t) w) ∧
        ∀ w, Ev (ρG N r) (erS Ep (canonPf (Env.nil.snoc (.inductive I))) Ctx.nil t) w →
          Val (ρG N r) w ∧
          ∃ tr : Block.Tree Env.nil (MR hm hi (ρG N r)) (HeadSem.trivial .nil (MR hm hi (ρG N r)))
              I (fun i => (ls i).eval ν0)
              (fun p => den (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N r)) H ν0 Ctx.nil (ps p)
                Fin.elim0)
              ⟨s, fun i => den (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N r)) H ν0 Ctx.nil (is i)
                Fin.elim0⟩,
            den (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N r)) H ν0 Ctx.nil t Fin.elim0 =
              Block.treeVal Env.nil (MR hm hi (ρG N r)) (HeadSem.trivial .nil (MR hm hi (ρG N r)))
                I _ _ S _ tr := by
  cases ι with
  | mk nl np ns ni Ns C =>
    obtain ⟨D, hD⟩ : ∃ D : Fin (NT ns Ns) → CtorSig ns, D = ctorT ⟨nl, np, ns, ni, Ns, C⟩ :=
      ⟨_, rfl⟩
    have hC : C = fun s c =>
        { nfields := (D (flT Ns s c)).nfields
          nrecFields := (D (flT Ns s c)).nrecFields
          recursiveArity := (D (flT Ns s c)).recursiveArity
          recursiveTarget := (D (flT Ns s c)).recursiveTarget } := by
      subst hD
      funext s c
      exact (ctorT_flT ⟨nl, np, ns, ni, Ns, C⟩ s c).symm
    subst hC
    clear hD
    exact adequacy_gen hm hi (k := fun i => (D i).nfields) (j := fun i => (D i).nrecFields)
      (ar := fun i => (D i).recursiveArity) (tg := fun i => (D i).recursiveTarget)
      (lawT ns Ns) (flNT ns Ns) (flNT_spec ns Ns) I hI hpos

/-! ## Propositions without large elimination -/

section prop

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ))

/-- **The certificate of the head of a block of propositions without large elimination**: its
level is `0` at every assignment and it is no syntactic subsingleton, so every constructor node
and, by `RecAllowed`, every recursor node is a proof (`real_proof`). -/
theorem headOC_prop {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} (I : Inductive ζ₀ ι)
    {H : HeadSem (ζ₀.snoc (.inductive ι)) M} {Ep : ErParams (ζ₀.snoc (.inductive ι))}
    (hprop : ∀ us, I.level.eval us = 0) (hns : ¬ I.Subsingleton) :
    NaturalModel.Struct3.HeadOC S (E₀.snoc (.inductive I)) H Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp hE' HS'
  have hlev0 : ∀ ls : Fin ι.nlevels → Level 0,
      ((E'.get (Head.here.map pre.sigs)).block.level{ls}).eval ν0 = 0 := fun ls => by
    rw [block_of_pre pre, show ((I.map stepP).map pre.sigs).level = I.level from rfl,
      Level.eval_inst, hprop]
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _ _ _ hΓ
    obtain ⟨l, hT⟩ := Defeq.regular hd
    obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
    have hl : l.eval ν0 = 0 := by rw [TypeEq.sort_inj hE' hΓ hTs]; exact hlev0 ls
    exact ⟨fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.left hT hl,
      fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.right hT hl⟩
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ _ _ _ hΓ
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    have hl : l.eval ν0 = 0 := by
      by_contra hl
      have h : (E'.get (Head.map (Env.Prefix.sigs pre) Head.here)).block.Subsingleton := by
        rcases hal with hLE | rfl
        · exact hLE.subsingleton (hlev0 ls)
        · exact absurd rfl hl
      rw [block_of_pre pre, Inductive.subsingleton_map, Inductive.subsingleton_map] at h
      exact hns h
    exact ⟨fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.left hres.left hl,
      fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.right hres.left hl⟩

/-- **`OpenCasesX` for every valid block of propositions without large elimination declared
first**, for every sound head values, erasure and `A`. -/
theorem OC_prop {ι : IndSig} (I : Inductive Sigs.nil ι) (hprop : ∀ us, I.level.eval us = 0)
    (hns : ¬ I.Subsingleton) {H : HeadSem (Sigs.nil.snoc (.inductive ι)) M}
    (hE : EnvWF (Env.nil.snoc (.inductive I))) (HS : HeadSound (Env.nil.snoc (.inductive I)) M H ν0)
    (Ep : ErParams (Sigs.nil.snoc (.inductive ι))) (A : Allow (Sigs.nil.snoc (.inductive ι))) :
    OpenCasesX (Env.nil.snoc (.inductive I)) H S Ep (canonPf (Env.nil.snoc (.inductive I))) A :=
  NaturalModel.Struct3.openCasesX_of_headOC S hE HS (fun θ => by
    cases θ with
    | here => exact headOC_prop S I hprop hns
    | there θ => exact nomatch θ) A

end prop

end NaturalModel.Struct3.SK.GP
