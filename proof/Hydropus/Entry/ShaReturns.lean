import Hydropus.Entry.ShaCommand
import Hydropus.IO.ReturnsKit

/-!
# The SHA-256 command returns if the memory is large enough

`sha256_command_digest` (`ShaCommand.lean`) has a second case, in which the model of the run fails and nothing is stated. Here that case is excluded by numbers: the run for a message
has a cost, `R` references and `A` bytes, and with room for it, and a block kernel that returns, the driver gets the digest from the module. The theorems are instances of `kit_returns`;
nothing here is about the steps of this program but the bound on the numbers that it passes (`small`).

* **`sha256_model_returns`**: with the kernels as premises (`EvalKernels`, `ArrExt`, `ArrReturns`).
* **`sha256_linked_returns`**: with linked code of the block step that meets its contract, in place of `ArrReturns`.
* `sha256_good_returns`: all premises on the memory and the kernels hold together, in the link `goodArr`, with the numbers `2^40` and `2^64`.
* `sha256_code_returns`: the same for linked code, at `2^48`, with its stack at `2^47`.

For computed costs see `sha256_model_returns`.
-/

set_option autoImplicit false

open Lean Erasure EraseProof
open Hydropus.IO hiding askTrace
open EraseProof.Test.NVL (nSig)
open NaturalModel.E4.Gen.Mach
open PureVeir PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain (progC)
open PureVeir.Proof.RcEval (EvalKernels)
open PureVeir.Proof.Mpn.Cnt (arrKernels)
open Veir (interpretSym MemoryState)
open Middle.Inline.Big (NumLink ArrExt LinkedFn)
open PureVeir.Link (Isa Meets sha256C Word)

namespace Hydropus.Entry.Sha

universe u

/-- The λpure program of the command, on which the cost of a run is defined. -/
abbrev prog (p : Proved { io := .program }) : PureVeir.Impure.IProg := progC (srcOf (({ io := .program } : Config).route.dsBig p.o.pure))

/-- **The run for `m` costs `R` references and `A` bytes** (`DriveCost`, with the price `arrPrimCost` of the primitives). `R` and `A` are functions of `p` and `m`
(`DriveCost.det`), and `driveCostOf` computes them. `A` is the sum of all allocations; no address is used again in the model. -/
abbrev RunCost (p : Proved { io := .program }) (m : List UInt8) (R A : Nat) : Prop :=
  @DriveCost arrPrimCost (prog p) (inputs m) (operations m) (some m.length) R A

/-- **The SHA-256 command returns the digest, without a second case.** Let `p` be the computed certificate, in the class `oneRunB` (`hc`, computed), and `m` a message of fewer than
`2^61` bytes with `RunProved p m`. Then the run has a cost `R`, `A`. If `R < 2^32`, and from the end of the globals there are `A` bytes below the heap limit `l`, below `2^64`, and below
an address `B` under which the kernels return, then the driver gets the operations for the digest from the module, the result is the length, and no object is left.

**For which messages do the premises hold?** `RunProved p m` is computed for the empty message and for `abc` only. The cost is computed for five lengths:
0 bytes (`R` = 3785, `A` = 37120), 3 (4026, 39184), 64 (11199, 96576), 640 (77871, 630960), 1280 (151951, 1224720). It grows by about 116 references and 928 bytes for each byte of the
message, so `R < 2^32` would end at about 37 MB; that is extrapolated from these five, and no theorem states it. The bound `2^61` is that of FIPS 180-4, not a length that fits.

Premises on the linked side: `EvalKernels`, the seven kernels for numbers return, with the right results; `ArrExt`, the block kernel is right where it returns; `ArrReturns`, it returns
one word, for arguments below `B` (`sha256_linked_returns` has linked code in its place). Assumed beside these: what `sha256_command_digest` names. -/
theorem sha256_model_returns {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (p : Proved { io := .program }) (he : p.e₀ = term)
    (hc : oneRunB ({ io := .program } : Config).route.kind (({ io := .program } : Config).route.dsBig p.o.pure) = true) :
    ∃ (C : PureVeir.Compiler.Compiled) (q : Middle.RouteRR.RcM.VBuilt),
      ({ io := .program } : Config).route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
      ∀ m : List UInt8, m.length < 2 ^ 61 → RunProved p m →
        (∃ R A, RunCost p m R A) ∧
        ∀ R A, RunCost p m R A → R < 2 ^ 32 →
          ∀ (l : Nat) (L : NumLink) (B : Nat), EvalKernels (q.M L.rt) B → ArrExt L.ext (arrKernels.map sym) → ArrReturns (q.M L.rt) B →
            (q.m₀ L.rt l).nextBase + A ≤ min B (min (2 ^ 64) l) →
            ∃ mem, drive (interpretSym (q.M L.rt)) (inputs m) (q.m₀ L.rt l) = .ok (mem, operations m, some m.length) ∧
              AllFreed (q.m₀ L.rt l) mem ∧ Kept (q.m₀ L.rt l) mem := by
  obtain ⟨hd, -, C, q, hq, -, -, ht⟩ := emit_big p.emits p.whole
  rw [← hd] at hq
  refine ⟨C, q, hq, ht, fun m hl ⟨η, S, hr⟩ => ?_⟩
  obtain ⟨η', S', hw⟩ := p.std
  have e := S'.nat.symm.trans S.nat
  simp only [Option.some.injEq, MBinding.ind.injEq, heq_eq_eq, true_and, and_true] at e
  subst e
  have shape := shape_ask (Hydropus.IO.Sha.progKit 1) (Hydropus.IO.Sha.progKit 2) (inputs m) (Hydropus.IO.Sha.progKit 0) .start
  have law : Hydropus.IO.askTrace (Hydropus.IO.Sha.progKit 1) (Hydropus.IO.Sha.progKit 2) (Hydropus.IO.Sha.progKit 0) (inputs m) = (operations m, some m.length) :=
    Hydropus.IO.Sha.progKit_trace m _ (by simp)
  rw [law] at shape
  obtain ⟨ops, res, hu, D⟩ := kit_returns.{u} hm hi p.box ⟨p.g, p.j, p.k, p.q, p.cls⟩ p.lpure p.emits p.whole (hd ▸ hc) (inputs m)
  obtain ⟨h1, h2⟩ := hu S p.e₀ _ _ (Known.trace S p.run shape ⟨he ▸ hr, hw⟩)
  subst h1 h2
  obtain ⟨R, A, hC, C', q', hq', -, H⟩ := D (small m (List.replicate 8 0) (Nat.lt_trans hl (by decide)) fun r h => by rw [List.eq_of_mem_replicate h]; decide)
  cases hq.symm.trans hq'
  rw [← hd] at hC
  refine ⟨⟨R, A, hC⟩, fun R' A' hC' hR => ?_⟩
  obtain ⟨-, -, rfl, rfl⟩ := @DriveCost.det arrPrimCost _ _ _ _ _ _ _ _ _ _ hC hC'
  exact H hR

/-- **The SHA-256 command returns the digest with linked code for the block step.** As `sha256_model_returns`; in place of `ArrReturns` there is a machine `I` and its code `k`, which
meets the contract of the block step (`hM`), and the function `g` whose calls are runs of `k` (`hL`), at the symbol of the kernel (`hx`). The stack of a call and the code with its
constants are above `B`, and the heap is below it. For the x86-64 code of VeriHax `hM`, `hL` and `ArrExt` are theorems of that package; the stack is 16384 bytes. -/
theorem sha256_linked_returns {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (p : Proved { io := .program }) (he : p.e₀ = term)
    (hc : oneRunB ({ io := .program } : Config).route.kind (({ io := .program } : Config).route.dsBig p.o.pure) = true)
    {stack : Nat} {F : List Word → List Word → List Word} {I : Isa} {k : I.Code} {sp : MemoryState → Nat} {g : LinkedFn}
    (hM : Meets I k (sha256C stack F)) (hL : Link.Linked I k (sha256C stack F) sp g) :
    ∃ (C : PureVeir.Compiler.Compiled) (q : Middle.RouteRR.RcM.VBuilt),
      ({ io := .program } : Config).route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
      ∀ m : List UInt8, m.length < 2 ^ 61 → RunProved p m →
        (∃ R A, RunCost p m R A) ∧
        ∀ R A, RunCost p m R A → R < 2 ^ 32 →
          ∀ (l : Nat) (L : NumLink) (B : Nat), EvalKernels (q.M L.rt) B → ArrExt L.ext (arrKernels.map sym) → L.ext (sym shaCall.kernel) = some g →
            (∀ m : MemoryState, m.nextBase ≤ B → I.Fits k (sha256C stack F) (sp m) ∧ B + (stack + I.link) ≤ sp m) → (∀ q ∈ I.fixed k, B ≤ q.1) →
            (q.m₀ L.rt l).nextBase + A ≤ min B (min (2 ^ 64) l) →
            ∃ mem, drive (interpretSym (q.M L.rt)) (inputs m) (q.m₀ L.rt l) = .ok (mem, operations m, some m.length) ∧
              AllFreed (q.m₀ L.rt l) mem ∧ Kept (q.m₀ L.rt l) mem := by
  obtain ⟨C, q, hq, ht, H⟩ := sha256_model_returns hm hi p he hc
  refine ⟨C, q, hq, ht, fun m hl hp => ⟨(H m hl hp).1, fun R A hC hR l L B hK hE hx hs hf hA => (H m hl hp).2 R A hC hR l L B hK hE ?_ hA⟩⟩
  exact arrReturns_of_linked hM hL (sym_kernel (linked_of_emit p.emits p.whole hq) hx) (fun m h => (hs m h).1) (fun m h => (hs m h).2) hf

/-- **The premises on the memory and the kernels hold together**, in the link `goodArr`, whose block kernel does what its contract says, at the heap limit `2^64` and with every address
below `2^40`. What is left is computed: `hc`, `RunProved p m`, the cost, and the end of the globals. For `abc` these are `R` = 4026, `A` = 39184. -/
theorem sha256_good_returns {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (p : Proved { io := .program }) (he : p.e₀ = term)
    (hc : oneRunB ({ io := .program } : Config).route.kind (({ io := .program } : Config).route.dsBig p.o.pure) = true) :
    ∃ (C : PureVeir.Compiler.Compiled) (q : Middle.RouteRR.RcM.VBuilt),
      ({ io := .program } : Config).route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
      ∀ m : List UInt8, m.length < 2 ^ 61 → RunProved p m → ∀ R A, RunCost p m R A → R < 2 ^ 32 →
        (q.m₀ goodArr.rt (2 ^ 64)).nextBase + A ≤ 2 ^ 40 →
        ∃ mem, drive (interpretSym (q.M goodArr.rt)) (inputs m) (q.m₀ goodArr.rt (2 ^ 64)) = .ok (mem, operations m, some m.length) ∧
          AllFreed (q.m₀ goodArr.rt (2 ^ 64)) mem ∧ Kept (q.m₀ goodArr.rt (2 ^ 64)) mem := by
  obtain ⟨C, q, hq, ht, H⟩ := sha256_model_returns hm hi p he hc
  have hg := linked_of_emit p.emits p.whole hq
  refine ⟨C, q, hq, ht, fun m hl hp R A hC hR hA => (H m hl hp).2 R A hC hR (2 ^ 64) goodArr (2 ^ 40) (goodArr_eval hg _) (goodArr_ext _) (goodArr_returns hg _) ?_⟩
  exact Nat.le_min.2 ⟨hA, Nat.le_min.2 ⟨Nat.le_trans hA (by decide), Nat.le_trans hA (by decide)⟩⟩

/-- **The same with linked code and numbers**: the code at `2^48`, the stack pointer `2^47` at each call, every address of the heap below `2^40`, and the heap limit `2^64`, for a machine
where a call writes at most 16 bytes below the stack pointer and two arguments are in registers (x86-64). `hM`, `hL`, `hE` are what VeriHax proves of its code. The premises left for a
message are computed. By the extrapolated costs the references are the first bound (about 37 MB), not `2^40`. -/
theorem sha256_code_returns {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (p : Proved { io := .program }) (he : p.e₀ = term)
    (hc : oneRunB ({ io := .program } : Config).route.kind (({ io := .program } : Config).route.dsBig p.o.pure) = true)
    {F : List Word → List Word → List Word} {I : Isa} {k : I.Code} {g : LinkedFn} {n : Nat}
    (hM : Meets I k (sha256C 16384 F)) (hL : Link.Linked I k (sha256C 16384 F) (fun _ => 2 ^ 47) g) (hE : ArrExt (codeLink g).ext (arrKernels.map sym))
    (hok : I.spOk (2 ^ 47)) (hl : I.link ≤ 16) (ho : I.opnds 2 = 0) (hk : I.fixed k = List.cons (2 ^ 48, n) List.nil) (hn : n ≤ 2 ^ 48) :
    ∃ (C : PureVeir.Compiler.Compiled) (q : Middle.RouteRR.RcM.VBuilt),
      ({ io := .program } : Config).route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
      ∀ m : List UInt8, m.length < 2 ^ 61 → RunProved p m → ∀ R A, RunCost p m R A → R < 2 ^ 32 →
        (q.m₀ (codeLink g).rt (2 ^ 64)).nextBase + A ≤ 2 ^ 40 →
        ∃ mem, drive (interpretSym (q.M (codeLink g).rt)) (inputs m) (q.m₀ (codeLink g).rt (2 ^ 64)) = .ok (mem, operations m, some m.length) ∧
          AllFreed (q.m₀ (codeLink g).rt (2 ^ 64)) mem ∧ Kept (q.m₀ (codeLink g).rt (2 ^ 64)) mem := by
  obtain ⟨C, q, hq, ht, H⟩ := sha256_linked_returns hm hi p he hc hM hL
  have hg := linked_of_emit p.emits p.whole hq
  obtain ⟨h1, h2, h3⟩ := places (F := F) hok hl ho hk hn
  refine ⟨C, q, hq, ht, fun m hl' hp R A hC hR hA => (H m hl' hp).2 R A hC hR (2 ^ 64) (codeLink g) (2 ^ 40) (eval_of_kernels hg (fun _ h => codeK_num g h) _)
    hE (codeLink_sym g) (fun _ _ => ⟨h1, h2⟩) h3 ?_⟩
  exact Nat.le_min.2 ⟨hA, Nat.le_min.2 ⟨Nat.le_trans hA (by decide), Nat.le_trans hA (by decide)⟩⟩

end Hydropus.Entry.Sha
