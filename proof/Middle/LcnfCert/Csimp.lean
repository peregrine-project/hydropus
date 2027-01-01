import Middle.LcnfCert.Sound
import Middle.LcnfCert.Funext
import Middle.Inline.Hyd.Front
import NaturalModel.Struct3.PropAx
import EraseProof.MachineEnv.EnvBuildD
import LM.Glue.Rel2Prop
import LM.Instances

/-!
# `@[csimp]` replacements by a proof of the equation

Lean's compiler replaces a function `f` by `g` where it has a theorem `f = g` (`@[csimp]`). So its LCNF program belongs to another term `e`
than the user's term `e₀`. Here: the term `e` with the replacements is compared with the LCNF program (`certB`), and a proof of `e₀ = e` in
the typed environment of the program gives: any number that the user's term has is that of `e`. It may have none: Lean's kernel need not reach
a number from `e₀` (a function with `Classical.choice` that `@[csimp]` replaces), and then this says nothing. What holds always is
`ReplOK.eqValue`: the equation between `e₀` and the value of `e` has a typed proof. The proof of `e₀ = e` is any term that the type checker of
the environment accepts, so there is no list of functions.

The core theorems use `funext`, which Lean proves with `Quot`. Lean 4.37's constant `Quot` has no typed form here
(`EraseProof.not_constTyped_quot`), so the environment has `funext` as an axiom with Lean's statement, and its truth in the model is proved
(`funext_valid`). A replacement theorem that uses `Quot` in another way is refused.

* `StdAx E`: the only axioms of `E` are `propext`, `Quot.sound`, `Classical.choice` and `funext`. `models_of_stdAx`: then `E` has a set model.
* `ReplOK p e₀`: the equation, as data of the environment. `ReplOK.same`: if `e₀` and `p.e` both have a number, it is the same.
  `ReplOK.eqValue`: `e₀ = v` has a typed proof, for the value `v` of `p.e`.
* `lcnf_pure_repl`, `lcnfVeirHyd_text_repl`: `LcnfRun.pure` and `lcnfVeirHyd_text` for the user's term `e₀`.
* `stdAx?`, `repl?`: the checks that decide the premises.
-/

open Lean Erasure EraseProof Metalean Metalean.StructSemantics
open EraseProof.ProgModel EraseProof.ProgModel.Gen
open Middle.AllProg NaturalModel.AdeqUni.Eval

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. Environments with the axioms of Lean's library have a model -/

/-- The only axioms are `propext`, `Quot.sound`, `Classical.choice` and the statement of `funext` (a theorem in Lean), up to definitional equality of the statements. -/
inductive StdAx : {ζ : Sigs} → Env ζ → Prop
  | nil : StdAx .nil
  | snoc {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig} : StdAx E → ¬ IsAxiom entry → StdAx (E.snoc entry)
  | propext {ζ : Sigs} {E : Env ζ} {t : Metalean.Expr ζ 0 0} {l : Metalean.Level 0} (ηe : Head ζ (.inductive Metalean.Eq.sig))
      (ηi : Head ζ (.inductive Metalean.Iff.sig)) : StdAx E → (E.get ηe).block = Metalean.Eq.block →
      (E.get ηi).block = Metalean.Iff.block → E[.nil] ⊢ t ≡ ClassicalEnv.propextType ηe ηi : .sort l → StdAx (E.snoc (.axiom t))
  | sound {ζ : Sigs} {E : Env ζ} {t : Metalean.Expr ζ 1 0} {l : Metalean.Level 1} (ηe : Head ζ (.inductive Metalean.Eq.sig))
      (ηq : Head ζ .quot) : StdAx E → (E.get ηe).block = Metalean.Eq.block →
      E[.nil] ⊢ t ≡ ClassicalEnv.quotSoundType ηe ηq : .sort l → StdAx (E.snoc (.axiom t))
  | choice {ζ : Sigs} {E : Env ζ} {t : Metalean.Expr ζ 1 0} {l : Metalean.Level 1} (ηn : Head ζ (.inductive Metalean.Nonempty.sig)) :
      StdAx E → (E.get ηn).block = Metalean.Nonempty.block →
      E[.nil] ⊢ t ≡ ClassicalEnv.classicalChoiceType ηn : .sort l → StdAx (E.snoc (.axiom t))
  | funext {ζ : Sigs} {E : Env ζ} {t : Metalean.Expr ζ 2 0} {l : Metalean.Level 2} (ηe : Head ζ (.inductive Metalean.Eq.sig)) :
      StdAx E → (E.get ηe).block = Metalean.Eq.block → E[.nil] ⊢ t ≡ funextType ηe : .sort l → StdAx (E.snoc (.axiom t))

universe w

/-- **An environment with the axioms of Lean's library has a model in every `LeanModel`** (`LM.models_of_noAxiom` without axioms). -/
theorem models_of_stdAx (M : LM.LeanModel.{w}) : ∀ {ζ : Sigs} {E : Env ζ}, StdAx E → EnvWF E → ∃ H, Models M.taggedQuot M.blocksT E H
  | _, _, .nil, _ => ⟨_, .nil⟩
  | _, _, .snoc (E := E) (entry := entry) h hnot, hE => by
    have hE' := envWF_of_snoc hE
    obtain ⟨H, hH⟩ := models_of_stdAx M h hE'
    cases entry with
    | «axiom» t => exact absurd (.intro t) hnot
    | «opaque» t =>
      obtain ⟨e, he⟩ : ∃ e, E[.nil] ⊢ e : t := by
        cases entryWF_of_snoc hE with | «opaque» he _ => exact ⟨_, he⟩
      exact ⟨_, .val (entry := .opaque t) (fun us => den E M.tagged H us .nil e Fin.elim0)
        (by decide) hH fun us => (hH.soundness hE' us he .nil Fin.elim0 trivial).2⟩
    | «def» t e => exact ⟨_, .defn hH⟩
    | «inductive» I => exact ⟨_, .ind hH⟩
    | quot η => exact ⟨_, .quot hH⟩
  | _, _, .propext (E := E) (t := t) ηe ηi h he hi ht, hE => by
    have hE' := envWF_of_snoc hE
    obtain ⟨H, hH⟩ := models_of_stdAx M h hE'
    refine ⟨_, hH.val (entry := .axiom t) (fun _ => none) (by decide) fun us => ?_⟩
    have e := (hH.soundness hE' us ht .nil Fin.elim0 trivial).1
    show M.tagged.Mem none (M.tagged.decode (den E M.tagged H us .nil t Fin.elim0))
    rw [e]
    exact (propext_valid hE' he hi (M.blocksT.eqValid _ hE' ((hH.ok hE').ind _) he)
      (M.blocksT_classical.iffValid _ hE' ((hH.ok hE').ind _) hi) us).mem_none
  | _, _, .sound (E := E) (t := t) ηe ηq h he ht, hE => by
    have hE' := envWF_of_snoc hE
    obtain ⟨H, hH⟩ := models_of_stdAx M h hE'
    refine ⟨_, hH.val (entry := .axiom t) (fun _ => none) (by decide) fun us => ?_⟩
    have e := (hH.soundness hE' us ht .nil Fin.elim0 trivial).1
    show M.tagged.Mem none (M.tagged.decode (den E M.tagged H us .nil t Fin.elim0))
    rw [e]
    exact (quotSound_valid hE' he ((hH.ok hE').quot _) (M.blocksT.eqValid _ hE' ((hH.ok hE').ind _) he) us).mem_none
  | _, _, .choice (E := E) (t := t) ηn h hn ht, hE => by
    have hE' := envWF_of_snoc hE
    obtain ⟨H, hH⟩ := models_of_stdAx M h hE'
    refine ⟨_, hH.val (entry := .axiom t) (choiceVal E M.tagged H ηn) (by decide) fun us => ?_⟩
    have e := (hH.soundness hE' us ht .nil Fin.elim0 trivial).1
    show M.tagged.Mem _ (M.tagged.decode (den E M.tagged H us .nil t Fin.elim0))
    rw [e]
    exact choice_valid hE' hn (M.blocksT_classical.nonemptyValid _ hE' ((hH.ok hE').ind _) hn) us
  | _, _, .funext (E := E) (t := t) ηe h he ht, hE => by
    have hE' := envWF_of_snoc hE
    obtain ⟨H, hH⟩ := models_of_stdAx M h hE'
    refine ⟨_, hH.val (entry := .axiom t) (fun _ => none) (by decide) fun us => ?_⟩
    have e := (hH.soundness hE' us ht .nil Fin.elim0 trivial).1
    show M.tagged.Mem none (M.tagged.decode (den E M.tagged H us .nil t Fin.elim0))
    rw [e]
    exact (funext_valid hE' he (M.blocksT.eqValid _ hE' ((hH.ok hE').ind _) he) us).mem_none

/-! ## 2. The equation gives the same number -/

/-- `a = b` at `Nat` in Metalean. -/
def eqNatM {ζ : Sigs} (ηE : Head ζ (.inductive Metalean.Eq.sig)) (ηN : Head ζ (.inductive natSig)) (a b : Metalean.Expr ζ 0 0) :
    Metalean.Expr ζ 0 0 :=
  .ind ηE 0 ![.succ .zero] ![LM.Init.natTyM ηN, a] ![b]

/-- A typed proof of `a = b` gives equal denotations, in every `LeanModel`. -/
theorem eqNatM_den (M : LM.LeanModel.{w}) {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ηN : Head ζ (.inductive natSig)}
    {ηE : Head ζ (.inductive Metalean.Eq.sig)} (hb : (E.get ηE).block = Metalean.Eq.block) {a b pr : Metalean.Expr ζ 0 0}
    (ha : E[.nil] ⊢ a : LM.Init.natTyM ηN) (hb' : E[.nil] ⊢ b : LM.Init.natTyM ηN)
    (hN : E[.nil] ⊢ LM.Init.natTyM ηN : .sort (.succ .zero)) (hpr : E[.nil] ⊢ pr : eqNatM ηE ηN a b)
    {H : HeadSem ζ M.tagged} (hM : Models M.taggedQuot M.blocksT E H) : LM.denC M E H a = LM.denC M E H b := by
  have S := fun {a T : Metalean.Expr ζ 0 0} (hh : E[.nil] ⊢ a : T) =>
    (LM.soundness_tagged _ _ hM hE (fun _ => 0) hh .nil Fin.elim0 trivial).2
  have mm := S hpr
  have m0 := S hN
  have m1 := S ha
  have mi := S hb'
  rw [den_sort] at m0
  have m0 := (mem_sortVal_iff).1 m0
  obtain ⟨c, hc, hne⟩ := M.blocksT.eqValid _ hE ((hM.ok hE).ind ηE) hb
    (fun i => ((![.succ .zero] : Fin 1 → Metalean.Level 0) i).eval fun _ => 0)
    (fun q => den E M.tagged H (fun _ => 0) .nil ((![LM.Init.natTyM ηN, a] : Fin 2 → Metalean.Expr ζ 0 0) q) Fin.elim0)
    (fun i => den E M.tagged H (fun _ => 0) .nil ((![b] : Fin 1 → Metalean.Expr ζ 0 0) i) Fin.elim0) m0 m1 mi
  rw [eqNatM, den_ind, hc, StructModel.decode_tyVal, M.tagged.mem_zero] at mm
  exact hne.1 mm.2

/-- **The equation `e₀ = p.e` in the environment of `p`**, with a proof `pr` that has this type. -/
structure ReplOK (p : AdeqProg) (e₀ : Lean.Expr) where
  t₀ : Metalean.Expr p.ζ 0 0
  tr : TrM p.E p.B [] .nil [] e₀ t₀
  ty : p.E[.nil] ⊢ t₀ : LM.Init.natTyM p.ηN
  nat : p.E[.nil] ⊢ LM.Init.natTyM p.ηN : .sort (.succ .zero)
  ηE : Head p.ζ (.inductive Metalean.Eq.sig)
  block : (p.E.get ηE).block = Metalean.Eq.block
  pr : Metalean.Expr p.ζ 0 0
  proof : p.E[.nil] ⊢ pr : eqNatM ηE p.ηN t₀ p.t
  std : StdAx p.E

/-- `t` is the number `n` by definition: it is convertible to a number value (a literal or `succ … zero`). -/
def NumOf (p : AdeqProg) (t : Metalean.Expr p.ζ 0 0) (n : Nat) : Prop :=
  ∃ (v : Lean.Expr) (tv T : Metalean.Expr p.ζ 0 0), IsNatVal v n ∧ TrM p.E p.B [] .nil [] v tv ∧ p.E[.nil] ⊢ t ≡ tv : T

/-- A source value of a term is its number by definition. -/
theorem numOf_eval {p : AdeqProg} (H : AdeqHypB p) {e v : Lean.Expr} {t T : Metalean.Expr p.ζ 0 0} (he : TrM p.E p.B [] .nil [] e t)
    (hty : p.E[.nil] ⊢ t : T) {n : Nat} (hev : SrcEval (evalEnvOf p.view p.cfg p.P) (SrcConv p.E p.B []) e v) (hv : IsNatVal v n) :
    NumOf p t n := by
  obtain ⟨tv, h1, h2⟩ := srcEval_sound H.henv H.hwf H.hview he hty hev
  exact ⟨v, tv, _, hv, h1, h2⟩

/-- **The equation "user's term = value of the replaced program" has a typed proof in the program's environment**, also if the user's term has no
number by evaluation or conversion. -/
theorem ReplOK.eqValue {p : AdeqProg} (H : AdeqHypB p) {e₀ v : Lean.Expr} (R : ReplOK p e₀)
    (hev : SrcEval (evalEnvOf p.view p.cfg p.P) (SrcConv p.E p.B []) p.e v) :
    ∃ tv pr : Metalean.Expr p.ζ 0 0, TrM p.E p.B [] .nil [] v tv ∧ p.E[.nil] ⊢ pr : eqNatM R.ηE p.ηN R.t₀ tv := by
  obtain ⟨tv, h1, h2⟩ := srcEval_sound H.henv H.hwf H.hview H.he H.hty hev
  refine ⟨tv, R.pr, h1, ?_⟩
  have key : p.E[.nil] ⊢ eqNatM R.ηE p.ηN R.t₀ p.t ≡ eqNatM R.ηE p.ηN R.t₀ tv :
      .sort (p.E.get R.ηE).block.level{![Metalean.Level.succ .zero]} := by
    unfold eqNatM
    apply Defeq.indDF
    · intro q
      fin_cases q
      · rw [R.block]; exact R.nat
      · rw [R.block]; exact R.ty
    · intro i
      fin_cases i
      rw [R.block]; exact h2
  exact .defeqDF key R.proof

/-- **Any number that the user's term has is that of the replaced program.** The user's term may have none (`h₀`); see `ReplOK.eqValue`. -/
theorem ReplOK.same {p : AdeqProg} (H : AdeqHypB p) (hN : natDeclB p.P = true) {e₀ : Lean.Expr} (R : ReplOK p e₀) {n m : Nat}
    (h₀ : NumOf p R.t₀ n) (h : NumOf p p.t m) : n = m := by
  obtain ⟨M, -⟩ := LM.exists_leanModel.{0}
  obtain ⟨S, hS⟩ := models_of_stdAx M R.std H.hwf
  have hd := eqNatM_den M H.hwf R.block R.ty H.hty R.nat R.proof hS
  obtain ⟨v, tv, T, a1, a2, a3⟩ := h₀
  obtain ⟨v', tv', T', b1, b2, b3⟩ := h
  have r1 := natReading_of_defeq H.henv H.hwf H.hview (natDeclB_sound hN) H.hB a3 a2 a1 M S hS
  have r2 := natReading_of_defeq H.henv H.hwf H.hview (natDeclB_sound hN) H.hB b3 b2 b1 M S hS
  rw [hd] at r1
  exact LM.Init.natReading_inj r1 r2

/-! ## 3. The theorems of the LCNF front for the user's term -/

section
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E Middle.M4 Middle.EmitWf
open Middle.LcnfSim Middle.HeadlineL Middle.Inline.Hyd
open Front.Lcnf (LcnfProg)

/-- **`LcnfRun.pure` with replacements.** The run `o` has the replaced program `x.s.e` and the LCNF program of the user's term `e₀`; `R` is the
equation of the two. If the replaced program evaluates to `m`, then the λpure program computes `m`, and
any number that `e₀` has is `m`: any number that `e₀` is by definition, so also any value of `e₀`. The term `e₀` may have none. In every case
`e₀ = m` has a typed proof in the program's environment (the last part). -/
theorem lcnf_pure_repl {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool} (hs : RunSound chk) {x : AllInL}
    {bo : Middle.Red.BoxOpts} (o : LcnfRun chk x bo) (hN : natDeclB x.s.P = true) {e₀ : Lean.Expr} (R : ReplOK o.a.1 e₀) :
    ∀ v m, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv o.a.1.E o.a.1.B []) x.s.e v → IsNatVal v m →
      PureN.Eval o.ds m ∧ (∀ n, NumOf o.a.1 R.t₀ n → n = m) ∧
        (∀ v₀ n, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv o.a.1.E o.a.1.B []) e₀ v₀ → IsNatVal v₀ n → n = m) ∧
          ∃ tv pr : Metalean.Expr o.a.1.ζ 0 0, TrM o.a.1.E o.a.1.B [] .nil [] v tv ∧
            o.a.1.E[.nil] ⊢ pr : eqNatM R.ηE o.a.1.ηN R.t₀ tv := by
  intro v m hev hv
  obtain ⟨hP, hvw, hcf, hee, H⟩ := o.a.2
  have hN' : natDeclB o.a.1.P = true := by rw [hP]; exact hN
  have hev' : SrcEval (evalEnvOf o.a.1.view o.a.1.cfg o.a.1.P) (SrcConv o.a.1.E o.a.1.B []) o.a.1.e v := by
    rw [hP, hvw, hcf, hee]; exact hev
  have key : ∀ n, NumOf o.a.1 R.t₀ n → n = m := fun n hn => R.same H hN' hn (numOf_eval H H.he H.hty hev' hv)
  exact ⟨o.pure hs hN v m hev hv, key, fun v₀ n h₀ hn => key n
    (numOf_eval H R.tr R.ty (by rw [hP, hvw, hcf]; exact h₀) hn), R.eqValue H hev'⟩

/-- **`lcnfVeirHyd_text` with replacements**: the text of the driver is the text of a module that returns the number `m` of the
replaced program. Any number that the user's term has is `m`; it may have none. "User's term = m" has a typed
proof in the program's environment. -/
theorem lcnfVeirHyd_text_repl {chk : GlobalDeclarations → LBTerm → LcnfProg → Bool} (hs : RunSound chk) {x : AllInL}
    {bo : Middle.Red.BoxOpts} (o : LcnfRun chk x bo) (hN : natDeclB x.s.P = true) {e₀ : Lean.Expr} (R : ReplOK o.a.1 e₀)
    (hw : wcheck o.ds = true) {txt : String} (ht : Route.text {} o.ds = .ok txt) :
    ∀ v m, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv o.a.1.E o.a.1.B []) x.s.e v → IsNatVal v m →
      (∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ Route.Correct {} o.ds q m) ∧
        (∀ n, NumOf o.a.1 R.t₀ n → n = m) ∧
          ∃ tv pr : Metalean.Expr o.a.1.ζ 0 0, TrM o.a.1.E o.a.1.B [] .nil [] v tv ∧
            o.a.1.E[.nil] ⊢ pr : eqNatM R.ηE o.a.1.ηN R.t₀ tv :=
  fun v m hev hv => ⟨lcnfVeirHyd_text hs o hN hw ht v m hev hv, (lcnf_pure_repl hs o hN R v m hev hv).2.1,
    (lcnf_pure_repl hs o hN R v m hev hv).2.2.2⟩

end

/-! ## 4. The checks

They return the premises, so nothing is to be proved about them. -/

section
open EraseProof.MachineEnv.Lazy EraseProof.ProgModel.SlowF Middle.FrontProg.Closed

/-- All heads of a signature. -/
def headsOf (tgt : Sig) (dec : (sig : Sig) → Option (PLift (sig = tgt))) : (ζ : Sigs) → List (Head ζ tgt)
  | .nil => []
  | .snoc ζ sig =>
    let l := (headsOf tgt dec ζ).map .there
    match dec sig with
    | some ⟨h⟩ => (h ▸ (.here : Head (ζ.snoc sig) sig) : Head (ζ.snoc sig) tgt) :: l
    | none => l

/-- The heads of the inductive blocks with the signature `ι`. -/
def indHeads (ι : IndSig) (ζ : Sigs) : List (Head ζ (.inductive ι)) :=
  headsOf (.inductive ι) (fun
    | .inductive ι' => if h : ι' = ι then some ⟨by rw [h]⟩ else none
    | _ => none) ζ

/-- The heads of the quotient constants. -/
def quotHeads (ζ : Sigs) : List (Head ζ .quot) :=
  headsOf .quot (fun | .quot => some ⟨rfl⟩ | _ => none) ζ

/-- The head of a block that is `I`. -/
def blockHead? {ζ : Sigs} (E : Env ζ) {ι : IndSig} (I : Metalean.Inductive ζ ι) :
    Option {η : Head ζ (.inductive ι) // (E.get η).block = I} :=
  (indHeads ι ζ).findSome? fun η => match Metalean.Inductive.decEq? (E.get η).block I with
    | .ok ⟨h⟩ => some ⟨η, h⟩
    | .error _ => none

/-- Two types that the checker finds equal. -/
def tyEq? {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ : Nat} (f : Nat) (s t : Metalean.Expr ζ ℓ 0) :
    Option {l : Metalean.Level ℓ // E[.nil] ⊢ s ≡ t : .sort l} :=
  match (chkD f).checkIsType hE ctxWF_nil s, (chkD f).checkIsType hE ctxWF_nil t with
  | .ok ⟨l, hs⟩, .ok ⟨_, ht⟩ => match (chkD f).isDefEqTyped hE ctxWF_nil (.sort l) s t hs ⟨_, ht⟩ with
    | .ok ⟨h⟩ => some ⟨l, h⟩
    | .error _ => none
  | _, _ => none

/-- **The check of `StdAx`.** -/
def stdAx? (f : Nat) : {ζ : Sigs} → (E : Env ζ) → EnvWF E → Except String (PLift (StdAx E))
  | _, .nil, _ => .ok ⟨.nil⟩
  | _, .snoc E entry, hE =>
    have hE' := envWF_of_snoc hE
    match stdAx? f E hE' with
    | .error m => .error m
    | .ok ⟨h⟩ => match entry with
      | .«opaque» _ => .ok ⟨.snoc h fun h => nomatch h⟩
      | .«def» _ _ => .ok ⟨.snoc h fun h => nomatch h⟩
      | .«inductive» _ => .ok ⟨.snoc h fun h => nomatch h⟩
      | .quot _ => .ok ⟨.snoc h fun h => nomatch h⟩
      | .«axiom» (ℓ := 0) t => match blockHead? E Metalean.Eq.block, blockHead? E Metalean.Iff.block with
        | some ⟨ηe, he⟩, some ⟨ηi, hi⟩ => match tyEq? hE' f t (ClassicalEnv.propextType ηe ηi) with
          | some ⟨_, ht⟩ => .ok ⟨.propext ηe ηi h he hi ht⟩
          | none => .error "an axiom without level parameters that is not propext"
        -- `propext` needs both, so where one of them is absent the axiom is another one
        | _, _ => .error "an axiom without level parameters that is not propext (Eq or Iff does not occur before it, or not as Lean declares it)"
      | .«axiom» (ℓ := 1) t =>
        let snd := match blockHead? E Metalean.Eq.block with
          | none => none
          | some ⟨ηe, he⟩ => (quotHeads _).findSome? fun ηq => match tyEq? hE' f t (ClassicalEnv.quotSoundType ηe ηq) with
            | some ⟨_, ht⟩ => some (⟨.sound ηe ηq h he ht⟩ : PLift (StdAx (E.snoc (.axiom t))))
            | none => none
        match snd with
        | some r => .ok r
        | none => match blockHead? E Metalean.Nonempty.block with
          | some ⟨ηn, hn⟩ => match tyEq? hE' f t (ClassicalEnv.classicalChoiceType ηn) with
            | some ⟨_, ht⟩ => .ok ⟨.choice ηn h hn ht⟩
            | none => .error "an axiom with one level parameter that is not Quot.sound or Classical.choice"
          | none => .error "an axiom with one level parameter that is not Quot.sound"
      | .«axiom» (ℓ := 2) t => match blockHead? E Metalean.Eq.block with
        | some ⟨ηe, he⟩ => match tyEq? hE' f t (funextType ηe) with
          | some ⟨_, ht⟩ => .ok ⟨.funext ηe h he ht⟩
          | none => .error "an axiom with two level parameters that is not funext"
        | none => .error "an axiom with two level parameters, and Eq is not declared as in Lean"
      | .«axiom» (ℓ := _ + 3) _ => .error "an axiom with more than two level parameters"

/-- `a = b` at `Nat` in Lean. -/
def eqNatE (a b : Lean.Expr) : Lean.Expr :=
  mkApp3 (.const ``Eq (.succ .zero :: [])) (.const ``Nat []) a b

/-- **The check of the equation**: `pf` is a Lean term, the proof of `e₀ = p.e`. -/
def repl? (fs : List Nat) (p : AdeqProg) (H : AdeqHypB p) (e₀ pf : Lean.Expr) : Except String (ReplOK p e₀) :=
  match eqHead? p.E p.B with
  | none => .error "Eq is not declared as in Lean"
  | some ⟨ηE, _, hb⟩ => firstOk (fun f =>
    match declAt H.henv H.hwf f [] (.const ``Nat []) e₀, declAt H.henv H.hwf f [] (eqNatE e₀ p.e) pf,
        (chkD f).checkAgainst H.hwf ctxWF_nil (LM.Init.natTyM p.ηN) (.sort (.succ .zero)) ⟨_, .sortDF⟩, stdAx? f p.E H.hwf with
    | some ⟨(N, t₀, _), _, ht, _, hty⟩, some ⟨(T, pr, _), _, _, _, hpr⟩, .ok ⟨hN⟩, .ok ⟨hS⟩ =>
      match Metalean.Expr.decEq? N (LM.Init.natTyM p.ηN), Metalean.Expr.decEq? T (eqNatM ηE p.ηN t₀ p.t) with
      | .ok ⟨h1⟩, .ok ⟨h2⟩ => .ok ⟨t₀, ht, h1 ▸ hty, hN, ηE, hb, pr, h2 ▸ hpr, hS⟩
      | .error _, _ => .error "the type of the user's term is not Nat"
      | _, .error _ => .error "the translation of the equation"
    | none, _, _, _ => .error "the user's term is not typed"
    | _, none, _, _ => .error "the proof of the equation is not typed"
    | _, _, .error _, _ => .error "Nat is not in Type"
    | _, _, _, .error m => .error m) fs

/-- **The front's model at type `Nat` by the builder with quotients** (`adeqGen` with `buildEnvK`). A theorem enters by its statement, and its
proof is typed. The program may have blocks of several functions (`preDefsD`, as in the kernel front). -/
def adeqGenD (fs : List Nat) (s : FrontSrc) : Except String (AdeqOKB s) :=
  match buildEnvK fs s.P.length s.P with
  | .error e => .error e
  | .ok ⟨g, K⟩ =>
    if hv : viewNamesB s.view s.names = true then
      match preDefsD g.henv g.hwf K fs s.view s.cfg with
      | .error e => .error e
      | .ok ⟨hpre⟩ => match natHead? g.B with
        | none => .error "Nat: no binding of Nat's signature"
        | some ⟨ηN, hB⟩ => firstOk (fun f => match declAt g.henv g.hwf f [] (.const ``Nat []) s.e K with
          | none => .error "main term: not typed at Nat"
          | some ⟨(N, t, _), _, ht, _, hty⟩ => match Metalean.Expr.decEq? N (LM.Init.natTyM ηN) with
            | .error _ => .error "Nat: another type"
            | .ok ⟨h⟩ => .ok ⟨⟨s.P, g.ζ, g.E, g.B, s.view, s.cfg, s.e, t, ηN⟩, rfl, rfl, rfl, rfl,
                ⟨g.henv, g.hwf, viewAgrees_of_B hv, hpre, ht, hB, h ▸ hty⟩⟩) fs
    else .error "view: names"

end

end LcnfGen
