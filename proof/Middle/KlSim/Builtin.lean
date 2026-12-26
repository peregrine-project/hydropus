import LcnfProof.KlSim.Builtin
import LcnfProof.KlSim.Spec
import LcnfProof.KlSim.TyMap
import LcnfProof.KlSim.CsimpRep
import LcnfProof.KlSim.FunPlan
import Middle.Feat.Int.NatTab
import Middle.Feat.Int.DivTab
import Middle.Feat.Int.ModTab
import Middle.AllProg.Statement

/-!
# The runs of the unary builtins (the hypothesis `PrimRun` of the builtin rule)

The builtin rule of the simulation (`LcnfProof.KlSim.callOK_prim`) relates an LCNF call of
`Nat.add`, `Nat.sub`, `Nat.mul` or `Nat.pow` to the kernel front's λ□ constant of the same name,
given that the constant computes the operation on unary numerals (`PrimRun`). At the
configuration `nat := .peano`, `extern := .preferLogical`, `structural := .unsafeRec` the
constants keep the erased Lean definitions, fixpoints of one definition with principal argument
`0`. `runOK` decides their shape, and the lemmas `add_runU`, `sub_runU`, `mul_runU`, `pow_runU`
evaluate the unfolded body on numerals.

* `runOK_run`: `implR_of_runOK` with the operation of each builtin named (the field `implR` of
  `EnvRB` states it through `RNatS`, whose binary decoding wraps at `2 ^ 63`).
* `primRunB`, `primRunB_sound`: the Boolean `pk` of `klCheckN` and its soundness (`PrimRun` at
  the unary inductive `natIndP'`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N
open Middle.FrontProg Middle.FrontProg.Closed Middle.Feat.Int.NatRun Middle.Feat.Int.NatRunM
open Middle.Feat.Int.NatTab
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)
open NaturalModel.Struct3.ParBox (kername_eq_of_beq)

namespace Middle.KlSim

/-- The unfolded body of a builtin computes `op` on numerals. -/
def BodyRun (LP : GlobalDeclarations) (nf na nb : BinderName) (M : LBTerm) (op : Nat → Nat → Nat) :
    Prop :=
  ∀ x y, LBEval defaultFlags LP (csubst (numP y) 0 (csubst (numP x) 1 (recBody nf na nb M)))
    (numP (op x y))

/-- **The runs of `runOK`, by builtin** (`implR_of_runOK` with the operations named). -/
theorem runOK_run {fuel : Nat} {LP : GlobalDeclarations} {c : Kername} (H : NatCtors LP)
    (h : runOK fuel LP c = true) {nf na nb : BinderName} {M : LBTerm}
    (hl : lookupConst LP c = some ⟨some (recFix nf na nb M)⟩) :
    (c = mulK ∧ BodyRun LP nf na nb M (· * ·)) ∨ (c = powK ∧ BodyRun LP nf na nb M (· ^ ·)) ∨
      (c = addK ∧ BodyRun LP nf na nb M (· + ·)) ∨ (c = subK ∧ BodyRun LP nf na nb M (· - ·)) := by
  unfold runOK at h
  rw [hl] at h
  simp only [recEntry?, recFix] at h
  split at h
  · rename_i hc
    have := kername_eq_of_beq _ _ hc
    subst this
    obtain ⟨k, ma, Z, ma', mb, rfl, hm, hz, hz0, hadd⟩ := mulOK_sound h
    obtain ⟨nm, xa, xb, h1, h2, nn, hmk⟩ := matchOK_sound hm
    obtain ⟨af, ax, ay, k', aa, aa', ab, hal, hm'⟩ := addOK_sound hadd
    obtain ⟨qm, qa, qb, q1, q2, qn, hmk'⟩ := matchOK_sound hm'
    exact .inl ⟨rfl, fun x y => mul_runU H hmk hmk' hal hz hz0 x y⟩
  split at h
  · rename_i hc
    have := kername_eq_of_beq _ _ hc
    subst this
    obtain ⟨k, nu, Z1, nn1, rfl, hz1, hv1, hmd⟩ := powOK_sound h
    obtain ⟨pm, pa, p1, p2, pn, unit, hk, hz10⟩ := match1V_sound hv1
    obtain ⟨mf, mx, my, km, na, Z, na', nb, hmul, hm, hz, hz0, hadd⟩ := mulDeclOK_sound hmd
    obtain ⟨nm, xa, xb, h1, h2, nn, hmk⟩ := matchOK_sound hm
    obtain ⟨af, ax, ay, k', aa, aa', ab, hal, hm'⟩ := addOK_sound hadd
    obtain ⟨qm, qa, qb, q1, q2, qn, hmk'⟩ := matchOK_sound hm'
    exact .inr (.inl ⟨rfl, fun x y => pow_runU H hk hmk hmk' hal hz hz0 hmul hz1 hz10 x y⟩)
  obtain ⟨k, ma, ma', mb, G, rfl, hP⟩ := stepOK_sound h
  simp only [Bool.and_eq_true] at hP
  obtain ⟨⟨hm, -⟩, hG⟩ := hP
  obtain ⟨nm, xa, xb, h1, h2, nn, hmk⟩ := matchOK_sound hm
  unfold stepGOK at hG
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hG
  rcases hG with ⟨hc, hg⟩ | ⟨hc, hg⟩
  · have := kername_eq_of_beq _ _ hc
    subst this
    rw [lbEqB_sound hg]
    exact .inr (.inr (.inl ⟨rfl, fun x y => add_runU H hmk x y⟩))
  · have := kername_eq_of_beq _ _ hc
    subst this
    split at hg
    · rename_i pk
      obtain ⟨px, pu, pa, pm, z, hp, hz, h1m⟩ := predOK_sound hg
      obtain ⟨qm, qa, q1, q2, qn, unit, hpm, hz0⟩ := match1OK_sound h1m
      exact .inr (.inr (.inr ⟨rfl, fun x y => sub_runU H hmk hp hpm hz hz0 x y⟩))
    · cases hg

theorem natCtors_of_B {LP : GlobalDeclarations} (h : natCtorsB LP = true) : NatCtors LP := by
  unfold natCtorsB at h
  split at h
  · rename_i mb ob cb mb' ob' cb' h0 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact ⟨⟨mb, ob, cb, h0, h2, h3, h4⟩, ⟨mb', ob', cb', h1, h5, h6, h7⟩⟩
  · cases h

theorem numL_natIndP' : ∀ n, LM.Init.numL Middle.AllProg.natIndP' n = numP n
  | 0 => rfl
  | n + 1 => by
    show LBTerm.app _ (LM.Init.numL Middle.AllProg.natIndP' n) = LBTerm.app _ (numP n)
    rw [numL_natIndP' n]
    rfl

/-- The builtin `g` and its λ□ constant `kn`. -/
def pairB (kn : Kername) (g : Name) : Bool :=
  (g == ``Nat.add && kn == addK) || (g == ``Nat.sub && kn == subK) ||
    (g == ``Nat.mul && kn == mulK) || (g == ``Nat.pow && kn == powK)

/-- The fixpoint body of a builtin, if the constant has one. -/
def recOf (LP : GlobalDeclarations) (kn : Kername) :
    Option (BinderName × BinderName × BinderName × LBTerm) :=
  match lookupConst LP kn with
  | some ⟨some t⟩ => if closedn 0 t then recEntry? t else none
  | _ => none

/-- **The check of a builtin's λ□ constant**: the constant is the kernel front's constant of `g`,
`LP` declares the unary constructors, the body is a closed fixpoint that passes `runOK`. -/
def primRunB (fuel : Nat) (LP : GlobalDeclarations) (kn : Kername) (g : Name) : Bool :=
  pairB kn g && natCtorsB LP && (recOf LP kn).isSome && runOK fuel LP kn

/-- **Soundness of `primRunB`**: the constant computes the builtin's operation on unary numerals. -/
theorem primRunB_sound {fuel : Nat} {LP : GlobalDeclarations} {kn : Kername} {g : Name}
    {op : Nat → Nat → Nat} (h : primRunB fuel LP kn g = true)
    (hop : LcnfProof.KlSim.binOp g = some op) :
    LcnfProof.KlSim.PrimRun LP Middle.AllProg.natIndP' kn op := by
  unfold primRunB at h
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨hp, hn⟩, ⟨⟨nf, na, nb, M⟩, hr⟩⟩, hk⟩ := h
  have H := natCtors_of_B hn
  unfold recOf at hr
  split at hr
  · rename_i t hl
    split at hr
    · rename_i hcl
      have ht := recEntry?_some hr
      subst ht
      have hu : UVal (recFix nf na nb M) na nb (recBody nf na nb M) :=
        .inr ⟨nf, M, rfl, hcl, rfl⟩
      have hrun : ∀ op' : Nat → Nat → Nat, BodyRun LP nf na nb M op' → op' = op →
          LcnfProof.KlSim.PrimRun LP Middle.AllProg.natIndP' kn op := by
        intro op' hb he x y
        subst he
        rw [numL_natIndP', numL_natIndP', numL_natIndP']
        have hf : LBEval defaultFlags LP (.const kn) (recFix nf na nb M) :=
          .delta hl rfl (.atom hu.atom)
        exact .beta (hu.app_eval hf (numP_ev H x)) (numP_ev H y) (hb x y)
      have hR := runOK_run H hk hl
      unfold pairB at hp
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hp
      rcases hp with ((⟨hg, hc⟩ | ⟨hg, hc⟩) | ⟨hg, hc⟩) | ⟨hg, hc⟩ <;>
        · have hg' := (beq_iff_eq).mp hg
          have hc' := kername_eq_of_beq _ _ hc
          subst hg' hc'
          simp only [LcnfProof.KlSim.binOp] at hop
          rcases hR with ⟨he, hb⟩ | ⟨he, hb⟩ | ⟨he, hb⟩ | ⟨he, hb⟩ <;>
            first
            | exact absurd he (by decide)
            | exact hrun _ hb (by simpa using hop)
    · cases hr
  · cases hr

/-! ## `Nat.div` and `Nat.mod` -/

/-- **The check of `Nat.div`'s and `Nat.mod`'s λ□ constants**: `divDeclB` and
`modDeclB` (the unary bodies `λ x y. b` of `Nat.div` and `Nat.mod` with the declarations they
use). -/
def divModRunB (fuel : Nat) (LP : GlobalDeclarations) (kn : Kername) (g : Name) : Bool :=
  natCtorsB LP && ((g == ``Nat.div && kn == Middle.Feat.Int.DivTab.divK &&
    Middle.Feat.Int.DivTab.divDeclB fuel LP) ||
    (g == ``Nat.mod && kn == Middle.Feat.Int.ModTab.modK && Middle.Feat.Int.ModTab.modDeclB fuel LP))

/-- A constant `λ x y. b` whose body computes `op` on numerals computes it applied to them. -/
theorem primRun_lam {LP : GlobalDeclarations} {kn : Kername} {lx ly : BinderName} {b : LBTerm}
    {op : Nat → Nat → Nat} (H : NatCtors LP)
    (hl : lookupConst LP kn = some ⟨some (.lambda lx (.lambda ly b))⟩)
    (hb : ∀ x y, LBEval defaultFlags LP (csubst (numP y) 0 (csubst (numP x) 1 b)) (numP (op x y))) :
    LcnfProof.KlSim.PrimRun LP Middle.AllProg.natIndP' kn op := by
  intro x y
  rw [numL_natIndP', numL_natIndP', numL_natIndP']
  have hu : UVal (.lambda lx (.lambda ly b)) lx ly b := .inl rfl
  have hf : LBEval defaultFlags LP (.const kn) (.lambda lx (.lambda ly b)) :=
    .delta hl rfl (.atom hu.atom)
  exact .beta (hu.app_eval hf (numP_ev H x)) (numP_ev H y) (hb x y)

theorem divModRunB_sound {fuel : Nat} {LP : GlobalDeclarations} {kn : Kername} {g : Name}
    {op : Nat → Nat → Nat} (h : divModRunB fuel LP kn g = true)
    (hop : LcnfProof.KlSim.binOp g = some op) :
    LcnfProof.KlSim.PrimRun LP Middle.AllProg.natIndP' kn op := by
  unfold divModRunB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hn, ⟨⟨hg, hk⟩, hd⟩ | ⟨⟨hg, hk⟩, hd⟩⟩ := h
  · have H := natCtors_of_B hn
    have hg' := (beq_iff_eq).mp hg
    have hk' := kername_eq_of_beq _ _ hk
    subst hg' hk'
    simp only [LcnfProof.KlSim.binOp] at hop
    obtain ⟨lx, ly, b, hl, hb⟩ := Middle.Feat.Int.DivTab.divDecl_sound H hd
    exact primRun_lam H hl (by simpa using fun x y => (by cases hop; exact hb x y))
  · have H := natCtors_of_B hn
    have hg' := (beq_iff_eq).mp hg
    have hk' := kername_eq_of_beq _ _ hk
    subst hg' hk'
    simp only [LcnfProof.KlSim.binOp] at hop
    obtain ⟨lx, ly, b, hl, hb⟩ := Middle.Feat.Int.ModTab.modDecl_sound H hd
    exact primRun_lam H hl (by simpa using fun x y => (by cases hop; exact hb x y))

/-! ## `Nat.beq` -/

/-- The check of `Nat.beq`'s λ□ constant: `beqOK` (the fixpoint of `NatRunB.stepB`). -/
def beqRunB (fuel : Nat) (LP : GlobalDeclarations) (kn : Kername) (g : Name) : Bool :=
  g == ``Nat.beq && kn == beqK && natCtorsB LP && beqOK fuel LP

/-- A constructor without fields of an inductive other than `Nat`, with its LCNF name `name`, in
both programs. -/
def ctor0B (T : LcnfProof.KlSim.Tab) (ind : InductiveId) (c : Nat) (name : Name) : Bool :=
  !(decide (ind = T.iid)) && decide (T.cn ind c = some name) && !(name == ``Nat.zero) &&
    !(name == ``Nat.succ) && decide (T.P.ctor? name = some (0, 0)) &&
    match lookupCtor T.lenv ind c with
    | some (m, i, cd) => m.npars == 0 && cd.nargs == 0 && !i.propositional
    | none => false

theorem ctor0B_sound {T : LcnfProof.KlSim.Tab} {ind : InductiveId} {c : Nat} {name : Name}
    (h : ctor0B T ind c name = true) :
    LcnfProof.KlSim.VRelE T (.construct ind c List.nil) (.ctor name List.nil) := by
  unfold ctor0B at h
  split at h
  · rename_i m i cd hl
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hi, hc⟩, hz⟩, hs⟩, hP⟩, ⟨hm1, hm2⟩, hn⟩ := h
    have hz' : name ≠ ``Nat.zero := fun e => by subst e; simp at hz
    have hs' : name ≠ ``Nat.succ := fun e => by subst e; simp at hs
    exact LcnfProof.KlSim.VRelE.ctor (args := List.nil) hi hc hz' hs' hP hl hm1 hm2 hn rfl .nil
      (by simp)
  · simp at h

/-- The `Bool` values of both programs agree (`boolT` and `boolV`). -/
def boolValB (T : LcnfProof.KlSim.Tab) : Bool :=
  ctor0B T boolInd 0 ``Bool.false && ctor0B T boolInd 1 ``Bool.true

theorem boolValB_sound {T : LcnfProof.KlSim.Tab} (h : boolValB T = true) (b : Bool) :
    LcnfProof.KlSim.VRelE T (boolT b) (LcnfProof.boolV b) := by
  unfold boolValB at h
  simp only [Bool.and_eq_true] at h
  cases b
  · exact ctor0B_sound h.1
  · exact ctor0B_sound h.2

/-- **`Nat.beq`'s constant computes `==` on numerals**, with `Bool` values related. -/
theorem beqRunB_sound {fuel : Nat} {T : LcnfProof.KlSim.Tab} {kn : Kername} {g : Name}
    (h : beqRunB fuel T.lenv kn g = true) (hb : boolValB T = true)
    (hi : T.iid = Middle.AllProg.natIndP') :
    LcnfProof.KlSim.PrimRunV T kn fun a b => LcnfProof.boolV (a == b) := by
  unfold beqRunB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hc⟩, hn⟩, hbq⟩ := h
  have hc' := kername_eq_of_beq _ _ hc
  subst hc'
  have H := natCtors_of_B hn
  obtain ⟨nf, nx, ny, k, nu, A, n1, n2, nn, nm, hbl, hA, hm4⟩ := beqOK_sound hbq
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, unit, hk, hA1⟩ := match4V_sound hm4
  have hF0 : LBEval defaultFlags T.lenv (boolT false) (boolT false) := by
    unfold boolValB ctor0B at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨h0, -⟩ := hb
    split at h0
    · rename_i m i cd hl
      exact .atom (by simp [boolT, lbAtom, defaultFlags, hl])
    · simp at h0
  have hB : closedn 0 (boolT false) = true := rfl
  have hu := Middle.Feat.Int.NatRunB.uval_recFixB (nf := nf) (nx := nx) (ny := ny) (k := k) (nu := nu)
    (n1 := n1) (n2 := n2) (nn := nn) (nm := nm) hA hB hB
  intro x y
  refine ⟨boolT (x == y), ?_, boolValB_sound hb _⟩
  rw [hi, numL_natIndP', numL_natIndP']
  have hf : LBEval defaultFlags T.lenv (.const beqK) _ := .delta hbl rfl (.atom hu.atom)
  exact .beta (hu.app_eval hf (numP_ev H x)) (numP_ev H y)
    (Middle.Feat.Int.NatRunB.beq_runU H hk hA hA1 hF0 x y)

/-! ## `Nat.ble`, `Nat.decEq` -/

open Middle.Feat.Int.NatRunD in
/-- The check of `Nat.ble`'s λ□ constant: the fixpoint of `stepL` with the matcher
`match3B` (the shape `leDeclB` checks for the constant `Nat.decLe` calls). -/
def bleRunB (LP : GlobalDeclarations) (kn : Kername) (g : Name) : Bool :=
  g == ``Nat.ble && natCtorsB LP && match Middle.Feat.Int.DivTab.bodyOf LP kn with
  | some t => match recEntry? t with
    | some (_, _, _, M) => match M with
      | .app (.app (.app (.app (.app (.app (.const k) _) _) _) (.lambda na _)) (.lambda nb _))
          (.lambda nn (.lambda nm _)) =>
        lbEqB M (stepL k na nb nn nm) && Middle.Feat.Int.DivTab.match3OK LP k
      | _ => false
    | none => false
  | none => false

theorem boolT_ev {T : LcnfProof.KlSim.Tab} (hb : boolValB T = true) (b : Bool) :
    LBEval defaultFlags T.lenv (boolT b) (boolT b) := by
  unfold boolValB ctor0B at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨h0, h1⟩ := hb
  cases b
  · split at h0
    · rename_i m i cd hl
      exact .atom (by simp [boolT, lbAtom, defaultFlags, hl])
    · simp at h0
  · split at h1
    · rename_i m i cd hl
      exact .atom (by simp [boolT, lbAtom, defaultFlags, hl])
    · simp at h1

open Middle.Feat.Int.NatRunD in
/-- **`Nat.ble`'s constant computes `Nat.ble` on numerals**, with `Bool` values related. -/
theorem bleRunB_sound {T : LcnfProof.KlSim.Tab} {kn : Kername} {g : Name}
    (h : bleRunB T.lenv kn g = true) (hb : boolValB T = true)
    (hi : T.iid = Middle.AllProg.natIndP') :
    LcnfProof.KlSim.PrimRunV T kn fun a b => LcnfProof.boolV (Nat.ble a b) := by
  unfold bleRunB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, hn⟩, h⟩ := h
  have H := natCtors_of_B hn
  split at h
  · rename_i t ht
    split at h
    · rename_i nf nx ny M he
      split at h
      · rename_i k y1 y2 y3 na y4 nb y5 nn nm y6
        simp only [Bool.and_eq_true] at h
        obtain ⟨eM, hm⟩ := h
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, hk⟩ := Middle.Feat.Int.DivTab.match3OK_sound hm
        rw [lbEqB_sound eM] at he
        have hbl := Middle.Feat.Int.DivTab.bodyOf_some ht
        rw [recEntry?_some he] at hbl
        have hv : LBEval defaultFlags T.lenv (.const kn) (recFix nf nx ny (stepL k na nb nn nm)) :=
          .delta hbl rfl (.atom rfl)
        intro x y
        refine ⟨boolT (Nat.ble x y), ?_, boolValB_sound hb _⟩
        rw [hi, numL_natIndP', numL_natIndP']
        exact .beta (uval_recFixL.app_eval hv (numP_ev H x)) (numP_ev H y)
          (ble_runU H hk (boolT_ev hb true) (boolT_ev hb false) x y)
      · cases h
    · cases h
  · cases h

/-- `Decidable.intro` (one parameter, two fields) in both programs: the values `decT b` and
`decV b` agree. -/
def decValB (T : LcnfProof.KlSim.Tab) : Bool :=
  boolValB T && !(decide (decInd = T.iid)) && decide (T.cn decInd 0 = some ``Decidable.intro) &&
    decide (T.P.ctor? ``Decidable.intro = some (1, 2)) &&
    match lookupCtor T.lenv decInd 0 with
    | some (m, i, cd) => m.npars == 1 && cd.nargs == 2 && !i.propositional
    | none => false

theorem decValB_sound {T : LcnfProof.KlSim.Tab} (h : decValB T = true) (b : Bool) :
    LcnfProof.KlSim.VRelE T (decT b) (LcnfProof.decV b) := by
  unfold decValB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hb, hi⟩, hc⟩, hP⟩, h⟩ := h
  split at h
  · rename_i m i cd hl
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      decide_eq_true_eq, beq_iff_eq] at h hi hc hP
    obtain ⟨⟨hm1, hm2⟩, hn⟩ := h
    exact LcnfProof.KlSim.VRelE.ctor (args := [.box, boolT b, .box]) hi hc (by decide) (by decide)
      hP hl hm1 hm2 hn rfl (.cons .box (.cons (boolValB_sound hb b) (.cons .box .nil))) (by simp)
  · simp at h

/-- The check of `Nat.decEq`'s λ□ constant: `decEqOK` (`λ n m. Decidable.intro □
(Nat.beq n m) □` with the unary `Nat.beq`). -/
def decEqRunB (fuel : Nat) (LP : GlobalDeclarations) (kn : Kername) (g : Name) : Bool :=
  g == ``Nat.decEq && kn == decEqK && natCtorsB LP && decEqOK fuel LP LP

/-- **`Nat.decEq`'s constant computes `decide (a = b)` on numerals**, with `Decidable` values
related. -/
theorem decEqRunB_sound {fuel : Nat} {T : LcnfProof.KlSim.Tab} {kn : Kername} {g : Name}
    (h : decEqRunB fuel T.lenv kn g = true) (hd : decValB T = true)
    (hi : T.iid = Middle.AllProg.natIndP') :
    LcnfProof.KlSim.PrimRunV T kn fun a b => LcnfProof.decV (a == b) := by
  unfold decEqRunB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hc⟩, hn⟩, hq⟩ := h
  have hc' := kername_eq_of_beq _ _ hc
  subst hc'
  have H := natCtors_of_B hn
  obtain ⟨na, nb, hl, hrun, -⟩ := decEqOK_sound H hq
  have hu : UVal (.lambda na (.lambda nb (Middle.Feat.Int.NatRunB.decEqB beqK))) na nb
      (Middle.Feat.Int.NatRunB.decEqB beqK) := .inl rfl
  have hf : LBEval defaultFlags T.lenv (.const decEqK) _ := .delta hl rfl (.atom hu.atom)
  intro x y
  refine ⟨decT (x == y), ?_, decValB_sound hd _⟩
  rw [hi, numL_natIndP', numL_natIndP']
  exact .beta (hu.app_eval hf (numP_ev H x)) (numP_ev H y) (hrun x y)

/-! ## The check with builtins -/

/-- The fuel of `runOK`'s evaluations. -/
def primFuel : Nat := 1000

/-- The check of a builtin entry: `primRunB` (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`), or
`beqRunB`, `bleRunB` with the `Bool` values of both programs (`Nat.beq`, `Nat.ble`), or
`decEqRunB` with the `Decidable` values (`Nat.decEq`). -/
def pkN (lenvE : GlobalDeclarations) (Q : LcnfProof.Prog) (kn : Kername) (g : Name) : Bool :=
  primRunB primFuel lenvE kn g || divModRunB primFuel lenvE kn g ||
    (beqRunB primFuel lenvE kn g &&
      boolValB ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩) ||
    (bleRunB lenvE kn g &&
      boolValB ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩) ||
    (decEqRunB primFuel lenvE kn g &&
      decValB ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩)

theorem pairB_beq {kn : Kername} : pairB kn ``Nat.beq = false := by
  unfold pairB; simp

theorem bleRunB_g {LP : GlobalDeclarations} {kn : Kername} {g : Name} (h : bleRunB LP kn g = true) :
    g = ``Nat.ble := by
  unfold bleRunB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem decEqRunB_g {fuel : Nat} {LP : GlobalDeclarations} {kn : Kername} {g : Name}
    (h : decEqRunB fuel LP kn g = true) : g = ``Nat.decEq := by
  unfold decEqRunB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem beqRunB_g {fuel : Nat} {LP : GlobalDeclarations} {kn : Kername} {g : Name}
    (h : beqRunB fuel LP kn g = true) : g = ``Nat.beq := by
  unfold beqRunB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem pkN_bin {lenvE : GlobalDeclarations} {Q : LcnfProof.Prog} {kn : Kername} {g : Name}
    {op : Nat → Nat → Nat} (h : pkN lenvE Q kn g = true) (hop : LcnfProof.KlSim.binOp g = some op) :
    LcnfProof.KlSim.PrimRun lenvE Middle.AllProg.natIndP' kn op := by
  unfold pkN at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((h | h) | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩
  · exact primRunB_sound h hop
  · exact divModRunB_sound h hop
  · rw [beqRunB_g h] at hop; cases hop
  · rw [bleRunB_g h] at hop; cases hop
  · rw [decEqRunB_g h] at hop; cases hop

theorem pkN_bool {lenvE : GlobalDeclarations} {Q : LcnfProof.Prog} {kn : Kername} {g : Name}
    {op : Nat → Nat → Bool} {ty : FVarId → Option LcnfProof.Total.RTy}
    {tyd : Name → FVarId → Option LcnfProof.Total.RTy} (h : pkN lenvE Q kn g = true)
    (hop : LcnfProof.KlSim.boolOp g = some op) :
    LcnfProof.KlSim.PrimRunV ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, ty, tyd⟩ kn
      fun a b => LcnfProof.boolV (op a b) := by
  unfold pkN at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases LcnfProof.KlSim.boolOp_some hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h with (((h | h) | ⟨h, hb⟩) | ⟨h, -⟩) | ⟨h, -⟩
    · unfold primRunB at h
      simp only [pairB_beq, Bool.false_and, Bool.false_eq_true] at h
    · unfold divModRunB at h
      simp at h
    · exact beqRunB_sound h hb rfl
    · exact absurd (bleRunB_g h) (by decide)
    · exact absurd (decEqRunB_g h) (by decide)
  · rcases h with (((h | h) | ⟨h, -⟩) | ⟨h, hb⟩) | ⟨h, -⟩
    · unfold primRunB pairB at h
      simp at h
    · unfold divModRunB at h
      simp at h
    · exact absurd (beqRunB_g h) (by decide)
    · exact bleRunB_sound h hb rfl
    · exact absurd (decEqRunB_g h) (by decide)

theorem pkN_dec {lenvE : GlobalDeclarations} {Q : LcnfProof.Prog} {kn : Kername} {g : Name}
    {op : Nat → Nat → Bool} {ty : FVarId → Option LcnfProof.Total.RTy}
    {tyd : Name → FVarId → Option LcnfProof.Total.RTy} (h : pkN lenvE Q kn g = true)
    (hop : LcnfProof.KlSim.decOp g = some op) :
    LcnfProof.KlSim.PrimRunV ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, ty, tyd⟩ kn
      fun a b => LcnfProof.decV (op a b) := by
  unfold pkN at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨rfl, rfl⟩ := LcnfProof.KlSim.decOp_some hop
  rcases h with (((h | h) | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, hd⟩
  · unfold primRunB pairB at h
    simp at h
  · unfold divModRunB at h
    simp at h
  · exact absurd (beqRunB_g h) (by decide)
  · exact absurd (bleRunB_g h) (by decide)
  · exact decEqRunB_sound h hd rfl

/-- **The check of the LCNF comparison with `Nat` builtins**: the plan with the builtin entries whose λ□
constants pass `primRunB` and the instance heads of the program (`headsOf`), checked by
`klCheckN` over the program with unbounded builtins. -/
def klSimBN (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  let Q := LcnfProof.progOfComps (Erasure.findConst p.pc.decls) p.comps
  let pk := pkN lenvE Q
  let bs := LcnfProof.KlSim.builtinsOf pk Q
  let hs := LcnfProof.KlSim.headsOf
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩ bs
  let pl := LcnfProof.KlSim.mkPlanN lenvE Q Middle.AllProg.natIndP' p.comps bs hs
    LcnfProof.KlSim.klFuel
  LcnfProof.KlSim.klCheckN pk lenvE Q Middle.AllProg.natIndP' pl.cn pl.cinv bs hs pl.es
    LcnfProof.KlSim.klFuel tb p.f

/-- **Soundness of `klSimBN`**: if the check holds and the kernel front's program evaluates to the
numeral of `n`, the typed run of the LCNF root returns `n`. -/
theorem klSimBN_sound {lenvE : GlobalDeclarations} {tb : LBTerm} {p : Front.Lcnf.LcnfProg}
    (hk : Front.Lcnf.lcnfCheck p = true) (h : klSimBN lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL Middle.AllProg.natIndP' n)) :
    LcnfProof.AllProg.rootNat? p = some n :=
  LcnfProof.KlSim.rootNat?_of_klCheckN (fun _ _ _ hk hop => pkN_bin hk hop)
    (fun _ _ _ hk hop => pkN_bool hk hop) (fun _ _ _ hk hop => pkN_dec hk hop) hk h hev

/-- **The check of the LCNF comparison with `Nat` builtins, blocks of mutually recursive declarations and
specialisations**: `klSimBN` with the `@[csimp]` rules of `List.length` and `List.replicate`
(`mkLks`, `mkRks`), the blocks and the specialisations of the program (`mkPlanNBSR`) checked before
the plan's entries; only for a program with a block, a specialisation or a call of a replacement. -/
def klSimBM (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  let Q := LcnfProof.progOfComps (Erasure.findConst p.pc.decls) p.comps
  let pk := pkN lenvE Q
  let bs := LcnfProof.KlSim.builtinsOf pk Q
  let hs := LcnfProof.KlSim.headsOf
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩ bs
  let lks := LcnfProof.KlSim.mkLks
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩
    pk bs hs (LcnfProof.KlSim.cinvOf lenvE) LcnfProof.KlSim.klFuel
  let rks := LcnfProof.KlSim.mkRks
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩
    pk bs hs (LcnfProof.KlSim.cinvOf lenvE) LcnfProof.KlSim.klFuel
  let bp := LcnfProof.KlSim.mkPlanNBSR lenvE Q Middle.AllProg.natIndP' p.comps bs hs lks rks
    LcnfProof.KlSim.klFuel (fun _ _ => none)
  !(bp.1.isEmpty && bp.2.1.isEmpty && lks.isEmpty && rks.isEmpty) &&
    LcnfProof.KlSim.klCheckNBSR pk lenvE Q Middle.AllProg.natIndP' bp.2.2.cn bp.2.2.cinv bs hs lks
      rks bp.1 bp.2.1 bp.2.2.es LcnfProof.KlSim.klFuel tb p.f (fun _ _ => none)

/-- **Soundness of `klSimBM`**, as `klSimBN_sound`. -/
theorem klSimBM_sound {lenvE : GlobalDeclarations} {tb : LBTerm} {p : Front.Lcnf.LcnfProg}
    (hk : Front.Lcnf.lcnfCheck p = true) (h : klSimBM lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL Middle.AllProg.natIndP' n)) :
    LcnfProof.AllProg.rootNat? p = some n := by
  unfold klSimBM at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨k, hk'⟩ := LcnfProof.KlSim.klCheckNBSR_sound (fun _ _ _ hk hop => pkN_bin hk hop)
    (fun _ _ _ hk hop => pkN_bool hk hop) (fun _ _ _ hk hop => pkN_dec hk hop) h.2 hev
  simp only [Front.Lcnf.lcnfCheck, Front.Lcnf.lcnfCheckD, Bool.and_eq_true] at hk
  obtain ⟨v, hv⟩ := Front.Lcnf.typedRunOkD_spec hk.2
  have hv' := LcnfProof.Keq.evalDecl_ext (LcnfProof.Keq.withNat_ext _ _)
    (LcnfProof.Keq.evalDeclT_evalDecl hv)
  have e1 := LcnfProof.evalDecl_mono hv' (Nat.le_max_left p.fuel k)
  have e2 := LcnfProof.evalDecl_mono hk' (Nat.le_max_right p.fuel k)
  rw [e1] at e2
  cases e2
  unfold LcnfProof.AllProg.rootNat?
  rw [hv]

/-- **The check of the LCNF comparison with run-time types**: `klSimBM`'s check (builtins,
blocks, specialisations) with the run-time types of the program's variables
(`LcnfProof.KlSim.tydOf`, from their LCNF types), so that the fields of type `Nat` of a list or a
pair are numbers. -/
def klSimBT (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  let Q := LcnfProof.progOfComps (Erasure.findConst p.pc.decls) p.comps
  let pk := pkN lenvE Q
  let bs := LcnfProof.KlSim.builtinsOf pk Q
  let hs := LcnfProof.KlSim.headsOf
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, fun _ _ => none⟩ bs
  let ty := LcnfProof.KlSim.tydOf p.comps
  let lks := LcnfProof.KlSim.mkLks
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, ty⟩
    pk bs hs (LcnfProof.KlSim.cinvOf lenvE) LcnfProof.KlSim.klFuel
  let rks := LcnfProof.KlSim.mkRks
    ⟨lenvE, Q.withNat, Middle.AllProg.natIndP', LcnfProof.KlSim.cnOf lenvE, fun _ => none, ty⟩
    pk bs hs (LcnfProof.KlSim.cinvOf lenvE) LcnfProof.KlSim.klFuel
  let bp := LcnfProof.KlSim.mkPlanNBSR lenvE Q Middle.AllProg.natIndP' p.comps bs hs lks rks
    LcnfProof.KlSim.klFuel ty
  LcnfProof.KlSim.klCheckNBSR pk lenvE Q Middle.AllProg.natIndP' bp.2.2.cn bp.2.2.cinv bs hs lks rks
    bp.1 bp.2.1 bp.2.2.es LcnfProof.KlSim.klFuel tb p.f ty

/-- **Soundness of `klSimBT`**, as `klSimBN_sound`. -/
theorem klSimBT_sound {lenvE : GlobalDeclarations} {tb : LBTerm} {p : Front.Lcnf.LcnfProg}
    (hk : Front.Lcnf.lcnfCheck p = true) (h : klSimBT lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL Middle.AllProg.natIndP' n)) :
    LcnfProof.AllProg.rootNat? p = some n := by
  unfold klSimBT at h
  obtain ⟨k, hk'⟩ := LcnfProof.KlSim.klCheckNBSR_sound (fun _ _ _ hk hop => pkN_bin hk hop)
    (fun _ _ _ hk hop => pkN_bool hk hop) (fun _ _ _ hk hop => pkN_dec hk hop) h hev
  simp only [Front.Lcnf.lcnfCheck, Front.Lcnf.lcnfCheckD, Bool.and_eq_true] at hk
  obtain ⟨v, hv⟩ := Front.Lcnf.typedRunOkD_spec hk.2
  have hv' := LcnfProof.Keq.evalDecl_ext (LcnfProof.Keq.withNat_ext _ _)
    (LcnfProof.Keq.evalDeclT_evalDecl hv)
  have e1 := LcnfProof.evalDecl_mono hv' (Nat.le_max_left p.fuel k)
  have e2 := LcnfProof.evalDecl_mono hk' (Nat.le_max_right p.fuel k)
  rw [e1] at e2
  cases e2
  unfold LcnfProof.AllProg.rootNat?
  rw [hv]

/-- **The combined simulation check**: `klSimB` (no builtin), else `klSimBN` (with the
builtins), else `klSimBM` (with the builtins and the blocks), else `klSimBT` (with run-time
types), else `klSimBF` (with function values). -/
def klSimBA (lenvE : GlobalDeclarations) (tb : LBTerm) (p : Front.Lcnf.LcnfProg) : Bool :=
  LcnfProof.KlSim.klSimB Middle.AllProg.natIndP' lenvE tb p || klSimBN lenvE tb p ||
    klSimBM lenvE tb p || klSimBT lenvE tb p ||
    LcnfProof.KlSim.klSimBF Middle.AllProg.natIndP' lenvE tb p

theorem klSimBA_sound {lenvE : GlobalDeclarations} {tb : LBTerm} {p : Front.Lcnf.LcnfProg}
    (hk : Front.Lcnf.lcnfCheck p = true) (h : klSimBA lenvE tb p = true) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL Middle.AllProg.natIndP' n)) :
    LcnfProof.AllProg.rootNat? p = some n := by
  unfold klSimBA at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact LcnfProof.KlSim.klSimB_sound hk h hev
  · exact klSimBN_sound hk h hev
  · exact klSimBM_sound hk h hev
  · exact klSimBT_sound hk h hev
  · exact LcnfProof.KlSim.klSimBF_sound hk h hev

end Middle.KlSim
