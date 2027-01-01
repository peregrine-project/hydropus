import Hydropus.Entry.RunLaw
import Hydropus.Entry.RunTwo

/-!
# The SHA-256 command: what a linked executable writes

`Output.Correct c o n` is about a program whose entry returns a number. The entry of the SHA-256 command returns a closure, which a driver applies, so that statement has no
instance for it. Here is the theorem for the command:

* `RunProved p m`: the environment that `p` carries proves the equation of the run for the message `m`. `runProved?` computes it.
* **`sha256_command_digest`**: for such a message the driver gets the words of its digest from the module, or the model of the run fails, and then nothing is stated.
* **`sha256_command_returns`**: if the model returns at some bounds, the driver gets the words of the digest. There is no second case.
* `step_eq`, `digest_eq_fold`: the digest `AsmNat.Sha.digest` is the iteration of the block step `Sha256.step` of pure-veir, with which the contract of the linked kernel
  (`shaCall`, `ArrExt`) is stated.
* `writes_operations`: the numbers that the run writes are the eight words of the digest.

One value `p` with `RunProved` for the empty message and for `abc` was computed.
-/

set_option autoImplicit false

open Lean Erasure EraseProof
open Hydropus.IO hiding askTrace
open Metalean (Sigs Env Head)
open EraseProof.Test.NVL (nSig)
open NaturalModel.E4.Gen.Mach
open PureVeir PureVeir.Compiler PureVeir.Proof
open Veir (interpretSym)
open Middle.Inline.Big (NumLink ArrExt)
open AsmNat.Sha (digest padding blockAt H0 hash)

namespace Hydropus.Entry.Sha

universe u

/-! ## The two definitions of the block step -/

/-- A state of the rounds as one of pure-veir. -/
def toPV (s : AsmNat.WordArr.St) : Sha256.St := ⟨s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h⟩

theorem rounds_eq : ∀ (ks w : List UInt32) (s : AsmNat.WordArr.St), toPV (AsmNat.WordArr.rounds ks w s) = Sha256.rounds ks w (toPV s)
  | .nil, _, _ => rfl
  | .cons k ks, w, s => rounds_eq ks (w.drop 1 ++ [AsmNat.WordArr.next w]) (AsmNat.WordArr.round s k (w.getD 0 0))

/-- **The block step of our digest is that of pure-veir**, at all lists of words. -/
theorem step_eq (h w : List UInt32) : AsmNat.WordArr.step h w = Sha256.step h w := by
  have hK : AsmNat.WordArr.K = Sha256.K := rfl
  have key : ∀ (ks ks' : List UInt32) (_ : ks = ks') (s : AsmNat.WordArr.St) (g : Nat → UInt32),
      (let r := AsmNat.WordArr.rounds ks w s;
        #v[g 0 + r.a, g 1 + r.b, g 2 + r.c, g 3 + r.d, g 4 + r.e, g 5 + r.f, g 6 + r.g, g 7 + r.h]) =
      (let r := Sha256.rounds ks' w (toPV s);
        #v[g 0 + r.a, g 1 + r.b, g 2 + r.c, g 3 + r.d, g 4 + r.e, g 5 + r.f, g 6 + r.g, g 7 + r.h]) := by
    intro ks ks' hk s g
    subst hk
    rw [← rounds_eq]
    rfl
  exact key _ _ hK ⟨h.getD 0 0, h.getD 1 0, h.getD 2 0, h.getD 3 0, h.getD 4 0, h.getD 5 0, h.getD 6 0, h.getD 7 0⟩ (fun i => h.getD i 0)

/-- **The digest by pure-veir's block step**: from the start state, one step for each block of the padded message. -/
theorem digest_eq_fold (m : List UInt8) :
    digest m = (List.range ((m.length + 72) / 64)).foldl (fun h i => (Sha256.step h (blockAt (padding m) i)).toList) H0 := by
  rw [AsmNat.Sha.digest_eq]
  generalize (m.length + 72) / 64 = n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ← ih, List.foldl_cons, List.foldl_nil, ← step_eq]; rfl

/-! ## The premise on a message -/

/-- The numbers that the run for `m` writes, in their order, are the words of the digest. -/
theorem writes_operations (m : List UInt8) : ((operations m).filter (·.1 == opPut)).map (·.2) = (digest m).map (·.toNat) := by
  simp [operations, opPut, opGet, List.filter_append, List.filter_map, Function.comp_def]

/-- What the driver passes for the message `m`: the number of its bytes, its bytes, and 0 after each of the eight writes. -/
abbrev inputs (m : List UInt8) : List Nat := responses m (List.replicate 8 0)

/-- **The environment of `p` proves the equation of the run for `m`**: the kit as it was written, run on `inputs m`, asks for `operations m` and returns the length. In Lean the
equation is proved for every message (`Hydropus.IO.Sha.progKit_trace`); no theorem takes a proof of Lean's kernel to one in this environment, so this is computed for each message
(`runProved?`). -/
def RunProved {c : Config} (p : Proved c) (m : List UInt8) : Prop :=
  ∃ ηN : Head p.g.ζ (.inductive nSig), StdEnv p.P p.g.E p.g.B ηN ∧ ProvesRun p.g.E p.g.B ηN term (inputs m) (operations m) (some m.length)

/-- The tree that writes the last `n` words of the array `h` and ends with `l`. -/
def writesE (l n h : Nat) : Lean.Expr :=
  mkAppN (.const ``Hydropus.IO.Sha.putWords .nil) #[.lit (.natVal n), .lit (.natVal h),
    .lam `x (.const ``Unit .nil) (.app (.const ``Hydropus.IO.Tree.ret .nil) (.lit (.natVal l))) .default]

/-- The tree at the start of block `b` of the message `m`, in the state `h`. -/
def blocksE (m : List UInt8) (b : Nat) (h : Lean.Expr) : Lean.Expr :=
  let l := m.length
  mkAppN (.const ``Hydropus.IO.Sha.blocks .nil) #[.lit (.natVal l), .lit (.natVal (Hydropus.IO.Sha.count l - b)), .lit (.natVal (64 * b)), h,
    .lam `h (.const ``Nat .nil) (mkAppN (.const ``Hydropus.IO.Sha.putWords .nil) #[.lit (.natVal 8), .bvar 0,
      .lam `x (.const ``Unit .nil) (.app (.const ``Hydropus.IO.Tree.ret .nil) (.lit (.natVal l))) .default]) .default]

/-- The state after `b` blocks, as a numeral. -/
def stateE (m : List UInt8) (b : Nat) : Lean.Expr := .lit (.natVal (((hash (padding m) b).map (·.toNat)).foldr AsmNat.ShaN.cat 1))

/-- The block step at the block `b` of `m`: its first `w` words as numerals, then `r`. -/
def absorbE (m : List UInt8) (b w : Nat) (r : Lean.Expr) : Lean.Expr :=
  mkApp2 (.const ``Prim.sha256Absorb .nil) (stateE m b)
    ((List.range w).foldr (fun j r => mkApp2 (.const ``AsmNat.ShaN.cat .nil) (.lit (.natVal (AsmNat.Sha.wordAt (padding m) (64 * b + 4 * j)).toNat)) r) r)

/-- The trees after `i` bytes of `m`, for the proof term. After each word its number is a numeral, and after each block the state, in two trees: the block step at numerals, and its
value. Without them a tree holds all bytes that were read, and for 64 bytes the checker is at its limits (`walkMax`, `valueCap`). After the last byte there is only the tree that
writes the digest: two trees that both go on through 64 bytes of padding need more levels of comparison than `convDepth`. -/
def treesE (m : List UInt8) (i : Nat) : List Lean.Expr :=
  let b := i / 64
  let w := i % 64 / 4
  if i = 0 || i % 4 != 0 then .nil
  else if w = 0 then .cons (blocksE m b (absorbE m (b - 1) 16 (.lit (.natVal 1)))) (.cons (blocksE m b (stateE m b)) .nil)
  else .cons (mkAppN (.const ``Hydropus.IO.Sha.block .nil) #[.lit (.natVal m.length), .lit (.natVal (16 - w)), .lit (.natVal i),
    .lam `r (.const ``Nat .nil) (blocksE m (b + 1) (absorbE m b w (.bvar 0))) .default]) .nil

/-- The proof term for the message `m`, by its steps. After the last byte the tree is written with the digest `ws` as a numeral. -/
def proofE (m : List UInt8) (ws : List Nat) : Lean.Expr :=
  let l := m.length
  let H := ws.foldr AsmNat.ShaN.cat 1
  let trees := (List.range l).map (treesE m) ++ (List.range 9).map fun i => .cons (writesE l (8 - i) (H >>> (64 * i))) .nil
  stepsL term l (.app term (.lit (.natVal 0))) ((inputs m).zip ((operations m).zip trees))

/-- What the proof term needs in the declarations, beside the program: the option `laws` of `Entry.prove`. -/
def runLaws : List Name := ``run_step_of :: ``run_end_of :: ``Hydropus.IO.Sha.putWords :: .nil

/-- The check of the operations in the environment of `p`, at the parameters `ks`, with its result as a proof. -/
def opsOf? {c : Config} (p : Proved c) (ks : List Nat) : Option (PLift (Middle.Word.opsTabB Middle.Word.opTable ks p.g.E p.g.hwf p.g.B = true)) :=
  if h : Middle.Word.opsTabB Middle.Word.opTable ks p.g.E p.g.hwf p.g.B = true then some ⟨h⟩ else none

/-- **`RunProved` by computation**, or the part that is refused. `h`: the check of the operations (`opsOf?`), once for all messages; `f`: the fuel of the checker. -/
def runProved? {c : Config} (p : Proved c) {ks : List Nat} (h : Middle.Word.opsTabB Middle.Word.opTable ks p.g.E p.g.hwf p.g.B = true) (f : Nat)
    (m : List UInt8) : Except String (PLift (RunProved p m)) :=
  match provesTwo p.g h f term (proofE m ((digest m).map (·.toNat))) (inputs m) (operations m) (some m.length) with
  | .ok ⟨η, h1, _, h3⟩ => .ok ⟨by
      obtain ⟨η', S, -⟩ := p.std
      have e := S.nat.symm.trans h1
      simp only [Option.some.injEq, MBinding.ind.injEq, heq_eq_eq, true_and, and_true] at e
      subst e
      exact ⟨_, S, h3⟩⟩
  | .error e => .error e

/-! ## The command -/

/-- **The driver of the SHA-256 command on the module `q` of the theorem**, for every linked side with the contracts of the primitives on arrays and every start memory (`RunsArr`): it gets the
operations and the length, and no object of the program is live, or the model fails. `sha256_command_digest` spells this out for VeIR's own start memory; `Hydropus/Entry/ShaLlvm.lean` has it for the
LLVM IR. -/
theorem sha256_command_runs {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (p : Proved { io := .program }) (he : p.e₀ = term) :
    ∃ (C : PureVeir.Compiler.Compiled) (q : Middle.RouteRR.RcM.VBuilt),
      ({ io := .program } : Config).route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
      ∀ m : List UInt8, m.length < 2 ^ 61 → RunProved p m →
        RunsArr ({ io := .program } : Config).route p.o.pure C q (fun call => drive call (inputs m)) (KitFreed (operations m) (some m.length)) := by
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
  obtain ⟨ops, res, -, H, D⟩ := kit_total.{u} hm hi p.box ⟨p.g, p.j, p.k, p.q, p.cls⟩ p.lpure p.emits p.whole (inputs m)
  obtain ⟨h1, h2⟩ := H S p.e₀ _ _ (Known.trace S p.run shape ⟨he ▸ hr, hw⟩)
  subst h1 h2
  have hs := small m (List.replicate 8 0) (Nat.lt_trans hl (by decide)) fun r h => by rw [List.eq_of_mem_replicate h]; decide
  obtain ⟨C', q', hq', -, R⟩ := (D hs).arr p.emits p.whole
  cases hq.symm.trans hq'
  exact R

/-- **One premise is left open for each message: `RunProved p m`.** It was computed for the empty message and for `abc` only.
For 64 bytes the equation of the run was computed in the environment of the program without the other parts of `p`.

**The SHA-256 command.** Let `p` be the computed certificate for the SHA-256 program, compiled with `{ io := .program }`, and `m` a message of fewer than `2^61` bytes (the bound of
FIPS 180-4) with this premise. Then the module `q`, whose text `p.o.text` is what `hydropus mlir` writes, called by the driver of the model (`drive`) with the length and the bytes of
`m`, asks for exactly these reads, writes the eight words of SHA-256 of `m` (`writes_operations`, `digest_eq_fold`), returns the length, and leaves no object. **Or the model of the
run fails at every bound, and then nothing is stated**: not that the executable stops, and not that what it writes is right. This holds for every heap limit `l`, which bounds the sum
of all allocations, and every linked side `L` whose block kernel meets its contract (`ArrExt`). A kernel that always fails meets it too, and then only the second case is left;
`sha256_command_returns` excludes that case.

Assumed beside it: `hm`, `hi`, a tower of inaccessible cardinals; `p` and `RunProved p m` are values that compiled Lean code computes; `NumLink`: the two allocators are those of the
model, which never uses an address again (that the allocators of `runtime/hydropus_rt.c` refine them is an assumption), and the kernels for large numbers meet their contracts. Not
part of the theorem: the way from the text to the executable, and the C code of the driver. That driver prints nine decimal lines, the eight words and the length, one by one, so its
output counts only with the exit code 0. -/
theorem sha256_command_digest {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (p : Proved { io := .program }) (he : p.e₀ = term) :
    ∃ (C : PureVeir.Compiler.Compiled) (q : Middle.RouteRR.RcM.VBuilt),
      ({ io := .program } : Config).route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
      ∀ m : List UInt8, m.length < 2 ^ 61 → RunProved p m →
        ∀ (l : Nat) (L : NumLink) (K : List ByteArray), (∀ A ∈ arrCalls, sym A.kernel ∈ K) → ArrExt L.ext K →
          (∃ mem, drive (interpretSym (q.M L.rt)) (inputs m) (q.m₀ L.rt l) = .ok (mem, operations m, some m.length) ∧
            AllFreed (q.m₀ L.rt l) mem ∧ Kept (q.m₀ L.rt l) mem) ∨
          ∀ F fi fuel lv, ∃ op, drive (modelK ({ io := .program } : Config).route p.o.pure C q L F fi fuel lv) (inputs m) (q.m₀ L.rt l) = .fail op := by
  obtain ⟨C, q, hq, ht, R⟩ := sha256_command_runs hm hi p he
  refine ⟨C, q, hq, ht, fun m hl hp l L K hK hA => ?_⟩
  refine (R m hl hp L (fun A hA' _ => hA A hA' (hK A hA')) _ (.own _ l)).imp_left ?_
  rintro ⟨⟨mem, out⟩, h1, h2, h3, h4⟩
  cases h2
  exact ⟨mem, h1, h3, h4⟩

/-- **One premise is left open for each message, `RunProved p m`, and one for each run: the model returns at some bounds (`hr`).** With them the driver gets the digest from the module;
there is no second case. The assumptions are those of `sha256_command_digest`. `hr` needs a block kernel that answers, room for it, and a heap limit above the sum of all
allocations. It is evaluated for `abc` with a kernel that does what its contract says: an evaluation without the guards of the model, and no proof. `sha256_model_returns` (`ShaReturns.lean`) proves `hr` from the cost of the run. -/
theorem sha256_command_returns {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (p : Proved { io := .program }) (he : p.e₀ = term) :
    ∃ (C : PureVeir.Compiler.Compiled) (q : Middle.RouteRR.RcM.VBuilt),
      ({ io := .program } : Config).route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
      ∀ m : List UInt8, m.length < 2 ^ 61 → RunProved p m →
        ∀ (l : Nat) (L : NumLink) (K : List ByteArray), (∀ A ∈ arrCalls, sym A.kernel ∈ K) → ArrExt L.ext K →
          (∃ F fi fuel lv r, drive (modelK ({ io := .program } : Config).route p.o.pure C q L F fi fuel lv) (inputs m) (q.m₀ L.rt l) = .ok r) →
          ∃ mem, drive (interpretSym (q.M L.rt)) (inputs m) (q.m₀ L.rt l) = .ok (mem, operations m, some m.length) ∧
            AllFreed (q.m₀ L.rt l) mem ∧ Kept (q.m₀ L.rt l) mem := by
  obtain ⟨C, q, hq, ht, H⟩ := sha256_command_digest hm hi p he
  refine ⟨C, q, hq, ht, fun m hl hp l L K hK hA ⟨F, fi, fuel, lv, r, hr⟩ => (H m hl hp l L K hK hA).resolve_right fun h => ?_⟩
  obtain ⟨op, e⟩ := h F fi fuel lv
  rw [hr] at e
  cases e

end Hydropus.Entry.Sha
