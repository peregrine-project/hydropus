import Hydropus.Entry.TotalOne
import Hydropus.IO.ShaCorrect

/-!
# The premise on a run, computed with compact numerals

`provesAt` (`TotalOne.lean`) translates each numeral of the proposition to a tower of constructors, so it takes no word of 32 bits. `provesTwo` checks the same proposition with
compact numerals and with the operations on `Nat` as steps of the checker (`EraseProof/MachineEnv/LitTwo.lean`, `Arith.lean`), and gives `ProvesRun` as it is: about the towers.

* `withSha`: the operations of the checker with the block step of SHA-256, whose equation comes from the check of the operations (`opTable`).
* `provesTwo`: `ProvesRun` for a proof term, or the part that is refused.
* `run_step_of`, `run_end_of`, `stepsL`, `stepsE`: a proof term with one equation for each question. The declarations have to contain the two lemmas.
* `callTwo`, **`tree_correct_env_two`**: the end theorem for one run of a program with input and output, with this premise.

`provesTwo` was computed for SHA-256 of the empty message, of `abc`, and of a message of 64 bytes.
-/

set_option autoImplicit false

open Lean Erasure EraseProof AsmNat
open Hydropus.IO
open Metalean (Sigs Env Head Defeq EnvWF)
open NaturalModel.E4 NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3
open EraseProof.Test.NVL (nSig nBlock mN)
open EraseProof.ProgModel (hidx trGen)
open EraseProof.ProgModel.Gen (GEnv)
open EraseProof.ProgModel.SlowF (checkTypedP ctxWF_nil)
open EraseProof.MachineEnv EraseProof.MachineEnv.Lit EraseProof.MachineEnv.Lazy
open EraseProof.MachineEnv.Arith (Ar constHead?)

namespace Hydropus.Entry

/-! ## A proof of a run by its steps

The proof by one `rfl` computes the whole state again at each question. These two lemmas take one equation for each question and one for the next tree, which may be written with
numerals. Their proofs are short terms, since the environment has to accept them. -/

theorem run_step_of (F : KitFn) (t t' : Tree) (r : Nat) (rs : Resp) (k a : Nat) (o : Out) (h1 : F (nat_lit 1) t (nat_lit 0) = Nat.succ k)
    (h2 : F (nat_lit 1) t (nat_lit 1) = a) (h3 : F (nat_lit 2) t r (nat_lit 0) = t') (h4 : Hydropus.IO.run F t' rs = o) :
    Hydropus.IO.run F t (resp r rs) = outStep (Nat.succ k) a o :=
  (congrArg (fun K => pick K (F (nat_lit 1) t (nat_lit 1)) (outStep K (F (nat_lit 1) t (nat_lit 1)) (Hydropus.IO.run F (F (nat_lit 2) t r (nat_lit 0)) rs))) h1).trans
    ((congrArg (fun A => outStep (Nat.succ k) A (Hydropus.IO.run F (F (nat_lit 2) t r (nat_lit 0)) rs)) h2).trans
      ((congrArg (fun T => outStep (Nat.succ k) a (Hydropus.IO.run F T rs)) h3).trans (congrArg (outStep (Nat.succ k) a) h4)))

theorem run_end_of (F : KitFn) (t : Tree) (n : Nat) (h1 : F (nat_lit 1) t (nat_lit 0) = nat_lit 0) (h2 : F (nat_lit 1) t (nat_lit 1) = n) :
    Hydropus.IO.run F t noResp = outEnd n :=
  (congrArg (fun K => pick K (F (nat_lit 1) t (nat_lit 1)) (outWait K (F (nat_lit 1) t (nat_lit 1)))) h1).trans (congrArg outEnd h2)

/-- `a = c` through the trees of the list, each equal to the next by computation; the last one is `c`. -/
def chainE (a : Lean.Expr) : List Lean.Expr → Lean.Expr
  | .nil => refl a
  | .cons u .nil => refl u
  | .cons u us => mkAppN (.const ``Eq.trans (.cons (.succ .zero) .nil)) #[.const ``Hydropus.IO.Tree .nil, a, u, us.getLastD u, refl u, chainE u us]
where
  refl (t : Lean.Expr) : Lean.Expr := mkApp2 (.const ``Eq.refl (.cons (.succ .zero) .nil)) (.const ``Hydropus.IO.Tree .nil) t

/-- The proof term by the steps: a response, the operation asked before it, and the trees after it (none: the tree as it is computed), then the result. `e₀` is the kit. With
several trees each is compared with the one before: a tree whose numbers are written as numerals is the start of the next steps, and the checker computes them once. -/
def stepsL (e₀ : Lean.Expr) (res : Nat) : Lean.Expr → List (Nat × (Nat × Nat) × List Lean.Expr) → Lean.Expr
  | t, .nil => mkAppN (.const ``run_end_of .nil) #[e₀, t, .lit (.natVal res), refl (.lit (.natVal 0)), refl (.lit (.natVal res))]
  | t, (r, (c, a), us) :: l =>
    let next := mkAppN e₀ #[.lit (.natVal 2), t, .lit (.natVal r), .lit (.natVal 0)]
    let t' := us.getLastD next
    mkAppN (.const ``run_step_of .nil) #[e₀, t, t', .lit (.natVal r), respE (l.map (·.1)), .lit (.natVal c), .lit (.natVal a), outE (l.map (·.2.1)) (some res),
      refl (.lit (.natVal (c + 1))), refl (.lit (.natVal a)), chainE next us, stepsL e₀ res t' l]
where
  refl (n : Lean.Expr) : Lean.Expr := mkApp2 (.const ``Eq.refl (.cons (.succ .zero) .nil)) (.const ``Nat .nil) n

/-- `stepsL` with at most one tree after each response. -/
def stepsE (e₀ : Lean.Expr) (res : Nat) (t : Lean.Expr) (l : List (Nat × (Nat × Nat) × Option Lean.Expr)) : Lean.Expr :=
  stepsL e₀ res t (l.map fun (r, op, t') => (r, op, t'.toList))

/-! ## The check -/

/-- The operations `A` and the block step of SHA-256. -/
def withSha {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (A : Ar E B) (h : OpEqAt E B opSha256Absorb.name opSha256Absorb) : Ar E B :=
  match constHead? B opSha256Absorb.name with
  | some ⟨⟨_, η⟩, hb⟩ =>
    { A with ops := (hidx η, Thunk.pure (some ⟨η, opSha256Absorb, fun _ => true, fun Γ xs hl => h.at hb A.hN Γ xs hl⟩)) :: A.ops }
  | none => A

/-- **`ProvesRun` for the proof term `prf`, with compact numerals**, at the fuel `f`. `hops`: the check of the operations, a part of `callTwo`. -/
def provesTwo {P : List ConstantInfo} (g : GEnv P) {ks : List Nat} (hops : Middle.Word.opsTabB Middle.Word.opTable ks g.E g.hwf g.B = true) (f : Nat)
    (e₀ prf : Lean.Expr) (rs : List Nat) (ops : List (Nat × Nat)) (res : Option Nat) :
    Except String {η : Head g.ζ (.inductive nSig) // g.B ``Nat = some (.ind η 0) ∧ (g.E.get η).block = nBlock ∧ ProvesRun g.E g.B η e₀ rs ops res} :=
  match natHeadE? g.E g.B, natHead? g.B with
  | some ⟨η, h1, h2⟩, some ⟨_, hN⟩ =>
    match Arith.ar? opsPar g.hwf hN.1 with
    | none => .error "the operations"
    | some A₀ =>
      let A := withSha A₀ (Middle.Word.opEqAt_of_tab hops _ _ rfl rfl)
      let F := fastD g.henv g.hwf hN A f
      let tr {n : Nat} (Γ) (hΓ) (Δ) (e : Lean.Expr) := trR (E := g.E) (B := g.B) (lps := List.nil) (n := n) (chkD f) g.hwf f Γ hΓ Δ e
      match tr .nil ctxWF_nil List.nil e₀, tr .nil ctxWF_nil List.nil (.const ``Hydropus.IO.Tree .nil), tr .nil ctxWF_nil List.nil (.const ``KitFn .nil),
        twoLits (natHead_ar hN A) tr (bigLits litSmall prf List.nil) .nil ctxWF_nil List.nil prf with
      | some ⟨t, ht⟩, some ⟨T, hT⟩, some ⟨K, hK⟩, some ⟨(p, _), _⟩ =>
        match twoLits (natHead_ar hN A) tr (bigLits litSmall (runProp rs ops res) List.nil) .nil ctxWF_nil (lets [t]) (runProp rs ops res) with
        | none => .error "the proposition"
        | some ⟨(v, w), hw, h⟩ =>
          match checkTypedP (chkA F f) g.hwf ctxWF_nil T (.sort (.succ .zero)),
            checkTypedP (chkA F f) g.hwf ctxWF_nil (.app t (natLitM η 0)) T,
            checkTypedP (chkA F f) g.hwf ctxWF_nil (.app t (natLitM η 1)) (.forallE T (.forallE (mN η) (mN η))),
            checkTypedP (chkA F f) g.hwf ctxWF_nil (.app t (natLitM η 2)) (.forallE T (.forallE (mN η) (.forallE (mN η) (cl T)))),
            checkTypedP (chkA F f) g.hwf ctxWF_nil t K, (chkA F f).checkIsType g.hwf ctxWF_nil v with
          | .ok ⟨t0⟩, .ok ⟨t1⟩, .ok ⟨t2⟩, .ok ⟨t3⟩, .ok ⟨t4⟩, .ok ⟨l, hv⟩ =>
            match (chkA F f).checkAgainst g.hwf ctxWF_nil p v ⟨l, hv⟩ with
            | .ok ⟨hp⟩ =>
              have e := h.cv g.hwf ctxWF_nil hv
              .ok ⟨η, h1, h2, t, T, K, w, p, ht, ⟨t0, t1, t2, t3⟩, hT, hK, t4, trM_of_two g.henv.metaOrderOK ctxWF_nil hw e.right, Defeq.defeqDF e hp⟩
            | .error e => .error s!"the proof is refused: {repr e}"
          | _, _, _, _, _, .error _ => .error "the proposition is not typed"
          | _, _, _, _, _, _ => .error "the kit is not typed"
      | _, _, _, _ => .error "a term is not translated"
  | _, _ => .error "Nat"

/-! ## The premise of the end theorem -/

/-- **A standard environment of the declarations knows the run** (`Known`), as a computation with compact numerals: `callB` with `provesTwo`. `f`: the fuel of the checker for the
proof term `prf`. -/
def callTwo (k f : Nat) (ns : List Name) (v : EnvView) (s : Middle.FrontProg.Closed.FrontSrc) (e₀ : Lean.Expr) (pf : Option Lean.Expr) (prf : Lean.Expr) (rs : List Nat)
    (ops : List (Nat × Nat)) (res : Option Nat) : Bool :=
  match buildEnvL k (classP v ns).length (classP v ns) with
  | .error _ => false
  | .ok g => (pre? g.E).isSome && eqB g.E g.B && opsChk (opsKB k) g &&
      (if h : Middle.Word.opsTabB Middle.Word.opTable (opsFuels k) g.E g.hwf g.B = true then (provesTwo g h f e₀ prf rs ops res).toOption.isSome else false) &&
      match pf with
      | none => decide (e₀ = s.e)
      | some pf => (replKitAt g k e₀ s.e pf (.const ``Hydropus.IO.Tree .nil)).isSome

theorem callTwo_snd {k f : Nat} {ns : List Name} {v : EnvView} {s : Middle.FrontProg.Closed.FrontSrc} {e₀ : Lean.Expr} {pf : Option Lean.Expr} {prf : Lean.Expr}
    {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} (h : callTwo k f ns v s e₀ pf prf rs ops res = true) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)), StdEnv (classP v ns) E B ηN ∧ Known E B ηN e₀ s.e rs ops res := by
  unfold callTwo at h
  split at h
  · cases h
  rename_i g _
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨p, -⟩ := Option.isSome_iff_exists.1 h1
  split at h4
  case isFalse => cases h4
  obtain ⟨⟨η, q1, q2, q3⟩, -⟩ := Option.isSome_iff_exists.1 h4
  refine ⟨g.ζ, g.E, g.B, η, ⟨g.henv, g.hwf, eqOK_of_B h2, NaturalModel.Tower.Cmp.axOK_classical.of_forall p.1 p.2, q1, q2, opsChk_snd (fun h => opsK_of_B g h) h3⟩, q3, ?_⟩
  split at h5
  · exact .inl (of_decide_eq_true h5)
  · obtain ⟨⟨⟨η', f₀⟩, r1, -, r3⟩, -⟩ := Option.isSome_iff_exists.1 h5
    have e := q1.symm.trans r1
    simp only [Option.some.injEq, MBinding.ind.injEq, heq_eq_eq, true_and, and_true] at e
    exact .inr ⟨f₀, e ▸ r3⟩

/-- **The theorem for the run of a program with input and output, with every premise computed**, for numbers of any size below `2^63`: `tree_correct_env_checked` with `callTwo`. -/
theorem tree_correct_env_two.{u} {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {src : Middle.FrontProg.Closed.FrontSrc}
    {ds : Array (Lean.Compiler.LCNF.Decl .impure)} {o : Output} (hbox : boxB src = true) {k f : Nat} {ns : List Name} {v : EnvView} (hcl : inKit k ns v src = true)
    (hP : runEqB (classP v ns) = true) (hp : kernelPure c.route.box src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (T : Hydropus.IO.Tree) {e₀ prf : Lean.Expr} {pf : Option Lean.Expr} (σ : Type) (e : Hydropus.IO.Env σ) (st : σ)
    (hT : callTwo k f ns v src e₀ pf prf (T.play e st).responses (T.play e st).ops (some (T.play e st).result) = true)
    (hs : SmallTrace (T.play e st).responses (T.play e st).ops (some (T.play e st).result)) :
    o.Runs c (fun call => drive call (T.play e st).responses) (KitFreed (T.play e st).ops (some (T.play e st).result)) := by
  obtain ⟨ζ, E, B, ηN, S, h⟩ := callTwo_snd hT
  exact tree_correct_env_one.{u} hm hi hbox (inKit_in hcl) hP hp ho hb S T σ e st h hs

end Hydropus.Entry
