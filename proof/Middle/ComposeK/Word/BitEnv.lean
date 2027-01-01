import Middle.Feat.PrimEq.BitInst
import EraseProof.MachineEnv.EnvCheckD

/-!
# The check of the environment, for programs with operations on bits

`k1EnvB` checks the equations of `Nat.land`, `Nat.lor` and `Nat.xor` with a checker that unfolds every constant. On the environments of
Lean 4.37 it refuses them, so it refuses each program with `&&&`, `|||`, `^^^`, `~~~` or an equality test on machine words. The checker
of `Feat/PrimEq/Chk.lean` keeps some constants opaque and accepts them in about a second. `kernelOpsW` is `kernelOpsB` with that checker for the
three operations; the other checks are the same.

* `bitsB`: the judgements of `Nat.bitwise f` for a variable `f`, once, and six for each operation that the program declares;
* `machineSrc_of_L`, `machineSrc_of_W`: `MachineSrc` from the checks, for a list `L` of operations whose equations are a premise (`EqsAt`), and
  for all operations;
* `not_declared_of_W`: a program with a linked kernel of `natOpsK`, such as the block step of SHA-256, does not pass `envCheckW`;
* `envCheckW`, `gen_of_envCheckW`: the check of a source and what the theorems use of it. The interface is that of `envCheckD`.

Counterpart: none.
-/

open Lean Erasure EraseProof EraseProof.MachineEnv AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Middle.FrontProg.Closed
open Middle.Prim.Eq
open Metalean (EnvWF)

namespace Middle.Word

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-! ## The operations on bits -/

/-- The fuel of the checker with opaque constants. -/
def bitFuel : Nat := 70

/-- The operation `n` is not declared, or its six judgements hold. -/
def bitOpB (T : PF.Tab ζ) (B : Binds ζ) (n : Name) (f : Bool → Bool → Bool) : Bool :=
  (B n).isNone || (List.range 6).all (PF.opLeafB T B bitFuel n f)

/-- The checks of the operations on bits that the program declares. -/
def bitsB (E : Metalean.Env ζ) (B : Binds ζ) : Bool :=
  let T := PF.Tab.one E
  ((B ``Nat.land).isNone && (B ``Nat.lor).isNone && (B ``Nat.xor).isNone) ||
    ((List.range PF.nLeaf).all (PF.leafB T B bitFuel) && bitOpB T B ``Nat.land and && bitOpB T B ``Nat.lor or &&
      bitOpB T B ``Nat.xor bne)

/-- An operation that is not declared has no equation to check. -/
theorem opEqAt_of_none {n : Name} {op : NatOp} (h : (B n).isNone = true) : OpEqAt E B n op := by
  intro bc hbc
  rw [Option.isNone_iff_eq_none.mp h] at hbc
  cases hbc

/-- The equation of an operation on bits, from the checks. -/
theorem opEqAt_of_bitOpB {n : Name} {op : NatOp} {f : Bool → Bool → Bool} (hE : EnvWF E)
    (h : (List.range PF.nLeaf).all (PF.leafB (PF.Tab.one E) B bitFuel) = true) (ho : bitOpB (PF.Tab.one E) B n f = true)
    (hN : PF.NatOps E B) (har : op.ar = 2) (hop : ∀ a b, op.f [a, b] = .nat (Nat.bitwise f a b)) : OpEqAt E B n op := by
  rw [PF.Tab.one_eq] at h ho
  rcases Bool.or_eq_true_iff.mp ho with ho | ho
  · exact opEqAt_of_none ho
  have h := List.all_eq_true.mp h
  have ho := List.all_eq_true.mp ho
  cases hG : PF.lparts (PF.Tab.std E) B with
  | none =>
    have := h 0 (by decide)
    simp only [PF.leafB, hG] at this
    cases this
  | some G =>
    cases hc : PF.opF (PF.Tab.std E) B n with
    | none =>
      have := ho 0 (by decide)
      simp only [PF.opLeafB, hG, hc] at this
      cases this
    | some p =>
      obtain ⟨fT, c⟩ := p
      refine PF.opEqAt_bit_of_leaves hG hc (fun i hi => ?_) (fun i hi => ?_) hN har hop
      · have := h i (List.mem_range.mpr hi)
        simp only [PF.leafB, hG] at this
        exact PF.JD.sound hE this
      · have := ho i (List.mem_range.mpr hi)
        simp only [PF.opLeafB, hG, hc] at this
        exact PF.JD.sound hE this

/-- The equations of the three operations on bits, from those of the ten operations below them. -/
theorem bits_of_B (hE : EnvWF E) (h : bitsB E B = true) (hN : PF.NatOps E B) :
    OpEqAt E B ``Nat.land opLand ∧ OpEqAt E B ``Nat.lor opLor ∧ OpEqAt E B ``Nat.xor opXor := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [Bool.and_eq_true] at h
    exact ⟨opEqAt_of_none h.1.1, opEqAt_of_none h.1.2, opEqAt_of_none h.2⟩
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h, h₁⟩, h₂⟩, h₃⟩ := h
    exact ⟨opEqAt_of_bitOpB hE h h₁ hN rfl fun _ _ => rfl, opEqAt_of_bitOpB hE h h₂ hN rfl fun _ _ => rfl,
      opEqAt_of_bitOpB hE h h₃ hN rfl fun _ _ => rfl⟩

/-! ## All operations -/

/-- The checks of the equations of `moreOps` other than the operations on bits. -/
def moreEqW (k : Nat) (E : Metalean.Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  subEqB k E hE B && mulEqB k E hE B && shlEqB k E hE B && powEqB k E hE B && DivGo.divEqB k E hE B && shrEqB k E hE B &&
    ModGo.modEqB k E hE B && GcdFix.gcdEqB k E hE B && bitsB E B

/-- **The check of the equations of the operations**: `kernelOpsB` with `bitsB` for the operations on bits. An operation with a name in `L` is
not checked: its equation is a premise of `kernelOps_of_L`. -/
def kernelOpsL (L : List Name) (k : Nat) (E : Metalean.Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (B op.name).isNone || L.contains op.name) &&
    bleEqB k E hE B && addEqB k E hE B && beqEqB k E hE B && moreEqW k E hE B && decOpB k k E hE B

/-- The equations of the operations in `L`, for the names that `B` binds. -/
def EqsAt (L : List Name) (E : Metalean.Env ζ) (B : Binds ζ) : Prop := ∀ op ∈ kernelOps, op.name ∈ L → OpEqAt E B op.name op

theorem eqsAt_nil : EqsAt List.nil E B := fun _ _ h => nomatch h

/-- The check of all operations. -/
abbrev kernelOpsW (k : Nat) (E : Metalean.Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool := kernelOpsL List.nil k E hE B

/-- **No program that declares the block step of SHA-256 passes the check of all operations**: there is no checker for its equation. The same
holds of the other linked kernels of `natOpsK`. So a theorem with `envCheckW` as a premise says nothing about such a program. -/
theorem not_declared_of_W {k : Nat} {hE : EnvWF E} (h : kernelOpsW k E hE B = true) : ∀ op ∈ natOpsK, B op.name = none := by
  simp only [kernelOpsL, Bool.and_eq_true] at h
  have hall := List.all_eq_true.1 h.1.1.1.1.1
  intro op hop
  have hm : op ∈ kernelOps := by
    simp only [kernelOps, List.mem_append]
    exact .inr hop
  have h1 := hall op hm
  have h2 : (op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq || moreOps.contains op.name ||
      (decOp? op.name).isSome) = false := by
    simp only [natOpsK, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl <;> decide
  rw [h2] at h1
  simpa using h1

/-- The equation of each operation with no name in `L`, from the check. -/
theorem kernelOps_or_L {L : List Name} {k : Nat} {hE : EnvWF E} (h : kernelOpsL L k E hE B = true) :
    ∀ c op, kernelOp? c = some op → decOp? c = none → OpEqAt E B c op ∨ op ∈ kernelOps ∧ op.name = c ∧ c ∈ L := by
  intro c op hk hnd
  simp only [kernelOpsL, moreEqW, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hall, hble⟩, hadd⟩, hbeq⟩, ⟨⟨⟨⟨⟨⟨⟨⟨hsub, hmul⟩, hshl⟩, hpow⟩, hdiv⟩, hshr⟩, hmod⟩, hgcd⟩, hbits⟩⟩, -⟩ := h
  have ble := opEqAt_ble_of_B hble
  have add := opEqAt_add_of_B hadd
  have beq := opEqAt_beq_of_B hbeq
  have sub := opEqAt_sub_of_B hsub
  have mul := opEqAt_mul_of_B hmul add
  have div := DivGo.opEqAt_div_of_B hdiv sub ble
  have mod := ModGo.opEqAt_mod_of_B hmod sub ble
  have shl := opEqAt_shl_of_B hshl mul
  have pow := opEqAt_pow_of_B hpow mul
  have shr := opEqAt_shr_of_B hshr div
  obtain ⟨land, lor, xor⟩ := bits_of_B hE hbits ⟨add, beq, ble, sub, mul, shl, pow, div, shr, mod⟩
  obtain ⟨hmem, rfl⟩ := kernelOp?_some hk
  have key : ∀ (n : Name) (o : NatOp), kernelOp? n = some o → OpEqAt E B n o → op.name = n → OpEqAt E B op.name op := by
    intro n o ho he hn
    rw [← hn, hk] at ho
    cases ho
    rw [hn]; exact he
  have hop := List.all_eq_true.1 hall op hmem
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, hnd, Option.isSome_none, Bool.false_eq_true, or_false] at hop
  rcases hop with hop | hn
  swap
  · exact .inr ⟨hmem, rfl, hn⟩
  left
  rcases hop with (((hn | hn) | hn) | hn) | hn
  · exact key _ opBle rfl ble hn
  · exact key _ opAdd rfl add hn
  · exact key _ opBeq rfl beq hn
  · simp only [moreOps, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
    · exact key _ opSub rfl sub hn
    · exact key _ opMul rfl mul hn
    · exact key _ opShiftLeft rfl shl hn
    · exact key _ opPow rfl pow hn
    · exact key _ opDiv rfl div hn
    · exact key _ opShiftRight rfl shr hn
    · exact key _ opMod rfl mod hn
    · exact key _ opGcd rfl (GcdFix.opEqAt_gcd_of_B hgcd mod beq) hn
    · exact key _ opLand rfl land hn
    · exact key _ opLor rfl lor hn
    · exact key _ opXor rfl xor hn
  · exact opEqAt_of_none hn

theorem kernelOps_of_L {L : List Name} {k : Nat} {hE : EnvWF E} (h : kernelOpsL L k E hE B = true) (hL : EqsAt L E B) :
    ∀ c op, kernelOp? c = some op → decOp? c = none → OpEqAt E B c op := fun c op hk hnd => by
  rcases kernelOps_or_L h c op hk hnd with h | ⟨hm, rfl, hn⟩
  · exact h
  · exact hL op hm hn

/-! ## The environment -/

/-- **The checks of `MachineSrc`** on a generated front program: `k1EnvB` with `kernelOpsL`. -/
def k1EnvL (L : List Name) (k : Nat) {s : FrontSrc} (r : FrontOK s) : Bool :=
  machineSigmaB r.1.view r.1.cfg r.1.P && natBindsB r.1.B && boolBindsB r.1.B && boolNPB r.1.E r.1.B &&
    kernelOpsL L k r.1.E r.2.2.2.2.2.2.hwf r.1.B && foChecksB k r.1.E r.2.2.2.2.2.2.hwf r.1.B

/-- The checks with all operations. -/
abbrev k1EnvW (k : Nat) {s : FrontSrc} (r : FrontOK s) : Bool := k1EnvL List.nil k r

/-- **`MachineSrc` from the checks and the equations of the operations in `L`.** The proof is that of `machineSrc_of_checks`, with the equations
by `kernelOps_of_L`. -/
theorem machineSrc_of_L {L : List Name} {k : Nat} {s : FrontSrc} (r : FrontOK s) (h : k1EnvL L k r = true) (hL : EqsAt L r.1.E r.1.B) :
    MachineSrc r.1.E r.1.B r.1.lps r.1.σ := by
  simp only [k1EnvL, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hσ, hN⟩, hBo⟩, hNP⟩, hops⟩, hfo⟩ := h
  have hE := r.2.2.2.2.2.2.hwf
  obtain ⟨htab, hnd, hbd, hkn, hlvl, hrec, hcases⟩ := machineSigma_of_B hσ
  obtain ⟨ηN, hT, hNB, hlN⟩ := foChecks_of_B hfo
  have hdefeq : ∀ {lps : List Name}, KernelOpsDefeq r.1.E r.1.B lps := fun {_} =>
    kernelOpsDefeq_of_natOpEq hE (natBinds_of_B hN) (boolBinds_of_B hBo) (kernelOps_of_L hops hL)
  have hd : decOpB k k r.1.E hE r.1.B = true := by
    simp only [kernelOpsL, Bool.and_eq_true] at hops
    exact hops.2
  have hdec : DecOpsOK r.1.E r.1.B r.1.lps r.1.σ := by
    have hl : r.1.lps = List.nil := r.2.2.2.2.1
    rw [hl]
    refine decOpsOK_of_B r.2.2.2.2.2.2.henv rfl hd (natBinds_of_B hN) hdefeq ?_
    rintro c o ho ⟨c', us', bb, h1, h2, h3⟩
    cases h1
    obtain ⟨op, hk⟩ : ∃ op, kernelOp? c = some op := by
      rcases (decName_cases ho).2 with rfl | rfl | rfl
      · exact ⟨opDecEq, rfl⟩
      · exact ⟨opDecLt, rfl⟩
      · exact ⟨opDecLe, rfl⟩
    obtain ⟨_, _, _, rfl, -⟩ := hT c op bb hk h2
    cases h3
  exact {
    dec := hdec
    table := htab
    natNE := natNE_of hE hT hNB hlN
    spineNE := spineNE_of hE hT hNB hlN
    tableNS := fun c op bb hk hb => by
      obtain ⟨_, _, _, rfl, -⟩ := hT c op bb hk hb
      rfl
    natDecl := hnd
    tableKn := hkn
    tableLvl := hlvl
    natRecKn := hrec
    natCases := hcases
    boolNP := boolNP_of_B hNP
    defeq := hdefeq
    boolDecl := hbd
    natBinds := natBinds_of_B hN }

/-- `MachineSrc` from the checks of all operations. -/
theorem machineSrc_of_W {k : Nat} {s : FrontSrc} (r : FrontOK s) (h : k1EnvW k r = true) :
    MachineSrc r.1.E r.1.B r.1.lps r.1.σ := machineSrc_of_L r h eqsAt_nil

open EraseProof.Machine.Iface2 (opTypesR)

/-- The generated environment of a source, with the two checks passed at some parameter. -/
abbrev EnvPassedL (L : List Name) (s : FrontSrc) : Type _ :=
  {r : FrontOK s // (∃ k, k1EnvL L k r = true) ∧ ∃ k, opTypesR k r = true}

abbrev EnvPassedW (s : FrontSrc) : Type _ := EnvPassedL List.nil s

/-- **One generator run and the two checks of its result**, or what is rejected. The equations of the operations in `L` are not checked. -/
def envL (L : List Name) (fs ks : List Nat) (s : FrontSrc) : Except String (EnvPassedL L s) :=
  match Lazy.frontGenD fs s with
  | .error e => .error e
  | .ok r =>
    if h : ks.any (k1EnvL L · r) = true then
      if ho : ks.any (opTypesR · r) = true then
        .ok ⟨r, (List.any_eq_true.1 h).imp fun _ h => h.2, (List.any_eq_true.1 ho).imp fun _ h => h.2⟩
      else .error "the types of Nat.beq and Nat.sub (opTypesR)"
    else .error "the checks of the kernel operations (k1EnvW)"

/-- The run with the checks of all operations. -/
abbrev envW (fs ks : List Nat) (s : FrontSrc) : Except String (EnvPassedW s) := envL List.nil fs ks s

/-- **The premise of the theorem of the command on the environment.** -/
def envCheckW (fs ks : List Nat) (s : FrontSrc) : Bool :=
  match envW fs ks s with
  | .ok _ => true
  | .error _ => false

/-- **What the check gives.** -/
theorem gen_of_envCheckW {fs ks : List Nat} {s : FrontSrc} (h : envCheckW fs ks s = true) :
    ∃ (r : FrontOK s) (k k' : Nat), k1EnvW k r = true ∧ opTypesR k' r = true := by
  unfold envCheckW at h
  split at h
  · rename_i r _
    obtain ⟨r, ⟨k, hk⟩, k', hk'⟩ := r
    exact ⟨r, k, k', hk, hk'⟩
  · cases h

end Middle.Word
