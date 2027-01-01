import Hydropus.BoxOfClass
import Hydropus.ClassEnv
import Hydropus.CorrectTotalNum
import Hydropus.FastRn

/-!
# If the compiler returns a program, the program is right

`compileChecked` is the compiler of the kernel front with the premises of the value theorem as steps that can refuse. So its theorem,
`compileChecked_correct`, has one premise: the compiler returned.

* `boxRB`, the check of the λ□ program, takes a fraction of the time of the code generator.
* `classC`, the class of the value theorem, is the expensive step, and it comes last. Before it, `early` finds without a typed environment
  two frequent reasons for a refusal.

`compileChecked_ok_iff`: it returns `o` exactly if the compiler without these steps returns `o` and the checks hold, so no output
changes. The class cannot be replaced by a theorem about every accepted program: the compiler accepts `False.elim` of an axiom, which has
no value; and a program whose declarations contain `Acc` has no typed environment (`EraseProof.no_indBlock_of_ih`).
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof Erasure
open EraseProof.ProgModel.Gen (GEnv)
open EraseProof.ProgModel.SlowC (cOff)
open EraseProof.Machine.NV Middle.FrontProg.Closed
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach

namespace Hydropus

universe u

/-! ## The class -/

/-- What the class reads besides the source: the declarations of the model (the names, the newest first, and the view in which they are
looked up), the parameters of the type checker that are tried at each declaration (`envs`) and for the operations (`ops`), and the largest
literal that is read as a unary numeral (`maxLit`; one above it, up to `2 ^ 62 - 1`, stays a machine number, `Decode.lean`). The theorem holds at every
choice; the choice decides which programs are accepted. A larger `maxLit` needs a larger stack. -/
structure ClassInput where
  names : List Name
  view : EnvView
  envs : List Nat := stepParams
  ops : List Nat := (cOff + 3000) :: (cOff + 30000) :: .nil
  maxLit : Nat := 20000

/-- The declarations of the model. -/
def ClassInput.P (a : ClassInput) : List ConstantInfo := classP a.view a.names

theorem firstOk_ok {α : Type} {f : Nat → Except String α} {a : α} : ∀ {ks : List Nat}, firstOk f ks = .ok a → ∃ k ∈ ks, f k = .ok a
  | .nil, h => by cases h
  | k :: .nil, h => ⟨k, List.mem_cons_self, h⟩
  | k :: k' :: ks, h => by
    unfold firstOk at h
    split at h
    · rename_i hk
      cases h
      exact ⟨k, List.mem_cons_self, hk⟩
    · obtain ⟨j, hj, h⟩ := firstOk_ok h
      exact ⟨j, List.mem_cons_of_mem _ hj, h⟩

/-- **The class**: the typed environment of the declarations, and the checks of the source and of its λ□ program in it. It returns this
λ□ program, or the reason of the refusal. -/
def classC (a : ClassInput) (s : FrontSrc) : Except String (GlobalDeclarations × LBTerm) :=
  match buildEnvC a.envs a.P with
  | .error m => .error s!"environment: {m}"
  | .ok g => firstOk (fun k => accept a.maxLit k g s.view s.cfg s.e) a.ops

theorem classC_ok {a : ClassInput} {s : FrontSrc} {q : GlobalDeclarations × LBTerm} (h : classC a s = .ok q) :
    ∃ (g : GEnv a.P) (k : Nat), accept a.maxLit k g s.view s.cfg s.e = .ok q := by
  unfold classC at h
  split at h
  · cases h
  · rename_i g _
    obtain ⟨k, -, hk⟩ := firstOk_ok h
    exact ⟨g, k, hk⟩

/-- **A program of the class has a value**: the front emits the λ□ program `q`, which evaluates to the number `n` of the source term. -/
theorem runs_of_classC {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {a : ClassInput} {s : FrontSrc}
    {q : GlobalDeclarations × LBTerm} (h : classC a s = .ok q) :
    frontMDOf s.view s.cfg s.e = .ok q ∧ ∃ n : ℕ, EvM q.1 q.2 (AsmNat.enc n) ∧ KernelNatStd.{u} a.P s.e n := by
  obtain ⟨g, k, h⟩ := classC_ok h
  obtain ⟨lenv, tb⟩ := q
  obtain ⟨⟨decls, hr⟩, n, hev, hn⟩ := runs_of_accept hm hi h
  obtain ⟨h8, inl, h9⟩ := runM_ok hr
  exact ⟨by simp only [frontMDOf, h8, h9], n, hev, hn⟩

/-! ## The early refusals -/

/-- The end of a type is `Prop`. -/
def endsProp : Lean.Expr → Bool
  | .forallE _ _ b _ => endsProp b
  | .sort .zero => true
  | _ => false

/-- The recursors of the declarations with the shape of `Acc.rec`: a recursive inductive proposition that eliminates into every sort. No
typed environment has such a recursor (`EraseProof.no_indBlock_of_ih`). So the class refuses these programs, but only after it has built the
environment of all older declarations. This search comes first and costs nothing. -/
def accLike (P : List ConstantInfo) : List Name :=
  P.filterMap fun
    | .recInfo r => match P.find? (·.name == r.getMajorInduct) with
      | some (.inductInfo i) =>
        if i.isRec && endsProp i.type && i.levelParams.length < r.levelParams.length then some r.name else none
      | _ => none
    | _ => none

/-- The class accepts no program that it cannot read: one with a literal above `2 ^ 62 - 1`, or a form outside the decoding. -/
theorem decodes_of_class {a : ClassInput} {s : FrontSrc} {q : GlobalDeclarations × LBTerm} (h : classC a s = .ok q) :
    decodesL a.maxLit s.view s.cfg s.e = true := by
  obtain ⟨g, k, h⟩ := classC_ok h
  unfold accept at h
  repeat' split at h
  all_goals cases h
  rename_i o ho
  exact decodes_of_runL ho

/-- The refusals of the class that need no typed environment. -/
def early (a : ClassInput) (s : FrontSrc) : Option String :=
  if !(accLike a.P).isEmpty then some s!"no model of the recursive propositions that eliminate into data: {accLike a.P}"
  else if !decodesL a.maxLit s.view s.cfg s.e then some s!"a literal above {AsmNat.smallMax}, or a form of λ□ outside the decoding"
  else none

theorem early_none {a : ClassInput} {s : FrontSrc} (h : early a s = none) : (accLike a.P).isEmpty = true := by
  unfold early at h
  split at h
  · cases h
  · rename_i h'
    simpa using h'

theorem early_of_class {a : ClassInput} {s : FrontSrc} {q : GlobalDeclarations × LBTerm} (h : classC a s = .ok q)
    (ha : (accLike a.P).isEmpty = true) : early a s = none := by
  simp [early, ha, decodes_of_class h]

/-! ## The compiler -/

/-- **The compiler that gives no program without its theorem.** The λ□ program is checked before the code generator `emit` runs, also by
`early`, and the class after it. -/
def compileChecked (c : Config) (a : ClassInput) (s : FrontSrc) : Except Refusal Output :=
  match kernelPureR c.route.box s with
  | .error r => .error r
  | .ok ds =>
    if boxRB s then
      match early a s with
      | some m => .error ⟨"theorem", m⟩
      | none => match emit c ds with
        | .error r => .error r
        | .ok o => match classC a s with
          | .ok _ => .ok o
          | .error m => .error ⟨"theorem", s!"no proof that the program has a value: {m}"⟩
    else .error ⟨"theorem", "the λ□ program is not well formed (`boxRB`)"⟩

/-- **`compileChecked` returns what the compiler returns**, exactly at the programs that pass the checks. That the class refuses each
program with a recursor `accLike` is tested (`earlySound`), not proved; if it were wrong, a program would be refused and no output would
change. -/
theorem compileChecked_ok_iff {c : Config} {a : ClassInput} {s : FrontSrc} {o : Output} :
    compileChecked c a s = .ok o ↔
      (∃ ds, kernelPureR c.route.box s = .ok ds ∧ emit c ds = .ok o) ∧ boxRB s = true ∧ (accLike a.P).isEmpty = true ∧
        ∃ q, classC a s = .ok q := by
  constructor
  · intro h
    unfold compileChecked at h
    split at h
    · cases h
    rename_i ds hds
    split at h
    case isFalse => cases h
    rename_i hb
    split at h
    · cases h
    rename_i hacc
    split at h
    · cases h
    rename_i o' ho
    split at h
    · rename_i q hq
      cases h
      exact ⟨⟨ds, hds, ho⟩, hb, early_none hacc, q, hq⟩
    · cases h
  · rintro ⟨⟨ds, hds, ho⟩, hb, hacc, q, hq⟩
    have hacc := early_of_class hq hacc
    unfold compileChecked
    simp only [hds, hb, ho, hacc, hq, ite_true]

/-- An output of the compiler is correct for the value of the λ□ program. -/
theorem correct_of_value {c : Config} {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} {L : GlobalDeclarations × LBTerm} {n : Nat}
    (hL : frontMDOf s.view s.cfg s.e = .ok L) (hev : EvM L.1 L.2 (AsmNat.enc n)) (hbox : boxRB s = true)
    (hp : kernelPureR c.route.box s = .ok ds) (ho : emit c ds = .ok o) : o.Correct c n := by
  unfold boxRB at hbox
  rw [hL] at hbox
  simp only [Bool.and_eq_true] at hbox
  obtain ⟨L', hL', h1, hds⟩ := kernelPureR_ok hp
  cases hL.symm.trans hL'
  obtain ⟨hpure, hw⟩ := pure_of_box (n := n) (wfLBN_of_B hbox.1) (Middle.EtaOps.opsDeclP_of_B hbox.2) (rnOps_eval h1 hev) hds
  exact emit_correct hpure hw.wcheck ho

/-- **If the compiler returns a program, it is right**, in a tower of inaccessible cardinals: there is a number `n` that is the number
of the source term in every standard environment of the declarations, and the text is that of a module that is correct for `n`. -/
theorem compileChecked_correct_of {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {a : ClassInput} {s : FrontSrc} {o : Output} (h : compileChecked c a s = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNatStd.{u} a.P s.e n := by
  obtain ⟨⟨ds, hds, ho⟩, hb, -, q, hq⟩ := compileChecked_ok_iff.1 h
  obtain ⟨hL, n, hev, hn⟩ := runs_of_classC hm hi hq
  exact ⟨n, correct_of_value hL hev hb hds ho, hn⟩

/-- **The theorem to read: if the compiler returns a program, it is right.** The axiom `Cardinal.exists_inaccessibles` gives the tower
of `compileChecked_correct_of`. -/
theorem compileChecked_correct {c : Config} {a : ClassInput} {s : FrontSrc} {o : Output} (h : compileChecked c a s = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNatStd.{u} a.P s.e n := by
  obtain ⟨κ, hm, hi⟩ := Cardinal.exists_inaccessibles.{u}
  exact compileChecked_correct_of hm hi h

/-- **With the number**: if the evaluation in the model finds a numeral (`numB`), then the source term **is equal** to `n` there
(`KernelNum`). The premise is not a step of `compileChecked`: it evaluates the program in the model, which takes too long for a large one. -/
theorem compileChecked_num {c : Config} {a : ClassInput} {s : FrontSrc} {o : Output} (h : compileChecked c a s = .ok o) {k d : Nat}
    (hnum : numB k d a.names a.view s = true) :
    ∃ n : Nat, o.Correct c n ∧ KernelNum.{u} a.P s.e n := by
  obtain ⟨n, h1, h2⟩ := compileChecked_correct.{u} h
  exact ⟨n, h1, kernelNum_of_B hnum h2⟩

/-- The output is that of the command, which runs `kernelPure`, if no operation of the table keeps its Lean body. -/
theorem compileChecked_command {c : Config} {a : ClassInput} {s : FrontSrc} {o : Output} (h : compileChecked c a s = .ok o)
    {L : Pipeline.Spec.LProg} (hL : frontMDOf s.view s.cfg s.e = .ok L) (hx : LcnfProof.PassB.N.axNoBodyB L.1 = true) :
    (kernelPure c.route.box s >>= emit c) = .ok o := by
  obtain ⟨⟨ds, hds, ho⟩, -⟩ := compileChecked_ok_iff.1 h
  rw [← kernelPureR_eq hL hx, hds]
  exact ho

/-- The number of `compileChecked_correct` does not depend on the options of the compiler, nor on the input of the class. -/
theorem compileChecked_same {c c' : Config} {a a' : ClassInput} {s : FrontSrc} {o o' : Output}
    (h : compileChecked c a s = .ok o) (h' : compileChecked c' a' s = .ok o') :
    ∃ n : Nat, o.Correct c n ∧ o'.Correct c' n := by
  obtain ⟨κ, hm, hi⟩ := Cardinal.exists_inaccessibles.{0}
  obtain ⟨⟨ds, hds, ho⟩, hb, -, q, hq⟩ := compileChecked_ok_iff.1 h
  obtain ⟨⟨ds', hds', ho'⟩, -⟩ := compileChecked_ok_iff.1 h'
  obtain ⟨hL, n, hev, -⟩ := runs_of_classC hm hi hq
  exact ⟨n, correct_of_value hL hev hb hds ho, correct_of_value hL hev hb hds' ho'⟩

end Hydropus
