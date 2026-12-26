import Middle.LBoxNat.Preserve

/-!
# The λ□ part of the route for a realizer with a check

`LBoxHypR R p q` says that every strict value (`LBEvalS R`) of the λ□ program `p` is a value of
`q`. `lboxHypV` proves it for the λ□ passes `m4ProgK K n` from `q` to `pq'`, for a realizer `R`
with a check (`RealizerCheck R`), under these hypotheses: `q` satisfies the check `frontCheckR R`,
`q` evaluates strictly to some argument value `w` (`RArg I w`), and `K` keeps the blocks `I` and
the result and argument blocks of `R` (`KeepsRes R K`).

The proof uses that the strict evaluation is deterministic, `m4ProgK_evalV`, and
`m5CheckR_of_front`, which derives the checks of the stages from `frontCheckR R`.
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS)

namespace Middle.LBoxNat

/-- **What a front must provide for a realizer with a check** (see the module docstring). -/
structure RFront (R : Realizer) [RealizerCheck R] where
  /-- The source programs. -/
  Prog : Type
  /-- The hypothesis of the front's theorem. -/
  Hyp : Prog → Prop
  /-- The errors of the compiler. -/
  Err : Type
  /-- The compiler to λ□ programs. -/
  compile : Prog → Except Err (GlobalDeclarations × LBTerm)
  /-- The source evaluation of a program to a number. -/
  SrcVal : Prog → Nat → Prop
  /-- A decidable check on a program and its output. -/
  chk : Prog → GlobalDeclarations × LBTerm → Bool
  /-- The compiled program evaluates strictly to the encoding of the source value. -/
  eval : ∀ {p : Prog} {q : GlobalDeclarations × LBTerm} {v : Nat}, Hyp p → compile p = .ok q →
    SrcVal p v → LBEvalS R defaultFlags q.1 q.2 (AsmNat.enc v)
  /-- The check gives `frontCheckR R` on the output. -/
  front_check : ∀ {p : Prog} {q : GlobalDeclarations × LBTerm}, Hyp p → compile p = .ok q →
    chk p q = true → frontCheckR R q = true

/-- **What a tail must provide for a realizer** (see the module docstring). -/
structure RTail (R : Realizer) where
  /-- The outputs of the tail. -/
  Out : Type
  /-- The tail's compilation and checks from a λ□ program to an output. -/
  Ok : GlobalDeclarations × LBTerm → Out → Prop
  /-- The conclusion on an output and a number. -/
  Res : Out → Nat → Prop
  /-- A program that evaluates strictly to `enc v` gives `Res` at `v`. -/
  correct : ∀ {pq : GlobalDeclarations × LBTerm} {o : Out} {v : Nat}, Ok pq o →
    LBEvalS R defaultFlags pq.1 pq.2 (AsmNat.enc v) → Res o v

/-- The λ□ passes from `p` to `q` keep every strict value of `p`, for the
realizer `R`. -/
def LBoxHypR (R : Realizer) (p q : GlobalDeclarations × LBTerm) : Prop :=
  ∀ w, LBEvalS R defaultFlags p.1 p.2 w → LBEvalS R defaultFlags q.1 q.2 w

variable {R : Realizer} [RealizerCheck R]

/-- **The λ□ passes for a realizer with a check, on a program with an argument value.** For a
program `q` with `frontCheckR R` that evaluates strictly to an argument value `w` (`RArg I w`,
with `K` keeping the blocks `I` and the result and argument blocks of `R`), and the λ□ passes
`m4ProgK K n` to `pq'`: every strict value of `q` is one of `pq'`. -/
theorem lboxHypV {K : Keep} (hK : KeepsRes R K) {I : InductiveId → Bool}
    (hKI : ∀ i, I i = true → K i.mutualBlockName = true) (n : Nat)
    {q pq' : GlobalDeclarations × LBTerm} {w : LBTerm} (hw : RArg I w)
    (h0 : LBEvalS R defaultFlags q.1 q.2 w) (hm : m4ProgK K n q = some pq')
    (hc : frontCheckR R q = true) : LBoxHypR R q pq' := by
  intro w' hw'
  have e := AsmNat.LBEvalD.deterministic hw'.toD h0.toD
  subst e
  obtain ⟨_, hdp⟩ := m4ProgK_dp hm
  exact m4ProgK_evalV hK hKI hw hm (m5CheckR_of_front hc hdp) h0

/-- **The λ□ passes for a realizer with a check, from the front.** For a program `p` of the front
`F` under its hypothesis, compiled to `q` with the front's check, and the λ□ passes `m4ProgK K n`
with `K` keeping the result and argument blocks of `R`: every strict value of `q` is one of the
passes' output `pq'`. -/
theorem lboxHypR {K : Keep} (hK : KeepsRes R K) (F : RFront R) (n : Nat) {p : F.Prog}
    {q pq' : GlobalDeclarations × LBTerm} {v : Nat} (H : F.Hyp p) (hf : F.compile p = .ok q)
    (hev : F.SrcVal p v) (hm : m4ProgK K n q = some pq') (hc : F.chk p q = true) :
    LBoxHypR R q pq' :=
  lboxHypV hK (I := fun _ => false) (fun _ h => by cases h) n (rarg_enc v) (F.eval H hf hev) hm
    (F.front_check H hf hc)

/-- **The route for a realizer with a check**: front `F`, the λ□ passes `m4ProgK K n`, tail `T`.
For a program `p` under the front's hypothesis whose source value is `v`, compiled to `q` with
the front's check, by the λ□ passes to `pq'`, and by the tail to `o` with `T.Ok`: `T.Res o v`. -/
theorem routeR_correct {K : Keep} (hK : KeepsRes R K) (F : RFront R) (T : RTail R) (n : Nat)
    {p : F.Prog} {q pq' : GlobalDeclarations × LBTerm} {o : T.Out} {v : Nat} (H : F.Hyp p)
    (hf : F.compile p = .ok q) (hm : m4ProgK K n q = some pq') (hc : F.chk p q = true)
    (ho : T.Ok pq' o) (hev : F.SrcVal p v) : T.Res o v :=
  T.correct ho (lboxHypR hK F n H hf hev hm hc _ (F.eval H hf hev))

end Middle.LBoxNat
