import Pipeline.Spec.MachineA
import Pipeline.Spec.Statements
import EraseProof.Partial.AppOther9
import EraseProof.Partial.SoundOpen12

/-!
# The fragment `Nat`, functions, `Nat.rec`: every term has a value

The terms of the front's source language (`Lean.Expr`) over the simple types `Nat` and `A → B`:
bound variables, λ, application, literals, `Nat.zero`, `Nat.succ`, a saturated `Nat.rec` with a
constant motive, definitions unfolded by δ, and the numerals `OfNat.ofNat Nat k i` whose instance
computes to `k`.

* `STyped σ Θ e A`: `e` has the simple type `A`; `infer` is a checker (`infer_sound`);
* `VMA σ C A v`: `v` is a value of `A` that behaves as one (the logical relation, for the source
  evaluation `SrcEvalMA`);
* `styped_eval`: an instance of a term of the fragment by values evaluates to a value of its type;
* `styped_nat`: a closed term of type `Nat` of the fragment evaluates to a literal.

There is no premise on evaluation: termination is proved. The premise on the environment is
`NatRecOK`, the shape of the declarations `Nat.zero`, `Nat.succ`, `Nat.rec`, a Boolean check
(`natRecOKB`).

Counterpart: none in CertiRocq or MetaRocq, whose theorems take the evaluation or strong
normalisation as a premise (MetaRocq's axiom `Normalisation`).
-/

open Lean Erasure EraseProof EraseProof.Partial EraseProof.Machine
open Pipeline Pipeline.Spec AsmNat

namespace Middle.Typed

/-- Simple types over `Nat` and `Bool`. -/
inductive STy where
  | nat : STy
  | bool : STy
  | arr : STy → STy → STy
deriving DecidableEq, Repr

/-- The simple type a Lean type expression denotes: `Nat`, `Bool`, or a Π whose codomain, read alone, is a
simple type (so it does not mention the bound variable). -/
def rdTy : Lean.Expr → Option STy
  | .const c us => if c = ``Nat ∧ us = [] then some .nat else
      if c = ``Bool ∧ us = [] then some .bool else none
  | .forallE _ T b _ => (rdTy T).bind fun A => (rdTy b).map fun B => .arr A B
  | _ => none

/-- The constructors of `Bool`. -/
def bName : Bool → Name
  | false => ``Bool.false
  | true => ``Bool.true

/-- **The declaration of `Bool.rec`** has the shape that the ι rule of the recursors reads. -/
def BoolRecOK (σ : EvalEnv) : Prop :=
  ∃ rv iv cvs motives m0 m1, findDecl σ.decls ``Bool.rec = some (.recInfo rv) ∧
    rv.all = [``Bool] ∧ σ.recBlock? rv = some ([iv], cvs) ∧ rv.numIndices = 0 ∧
    recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, [m0, m1]) ∧
    rv.numParams = 0 ∧ rv.numMotives = 1 ∧ rv.numMinors = 2 ∧ m0.ihs = [] ∧ m1.ihs = []

/-- **Simple typing of the fragment**, over the declarations of `σ`. -/
inductive STyped (σ : EvalEnv) : List STy → Lean.Expr → STy → Prop
  | bvar {Θ i A} : Θ[i]? = some A → STyped σ Θ (.bvar i) A
  | lam {Θ n T b bi A B} : rdTy T = some A → STyped σ (A :: Θ) b B →
      STyped σ Θ (.lam n T b bi) (.arr A B)
  | app {Θ f a A B} : ¬ ShortSpine σ (.app f a) → STyped σ Θ f (.arr A B) → STyped σ Θ a A →
      STyped σ Θ (.app f a) B
  | lit {Θ k} : STyped σ Θ (.lit (.natVal k)) .nat
  | zero {Θ us} : STyped σ Θ (.const ``Nat.zero us) .nat
  | succ {Θ us a} : STyped σ Θ a .nat → STyped σ Θ (.app (.const ``Nat.succ us) a) .nat
  /-- A saturated `Nat.rec` with the constant motive `fun _ : Nat => C`. -/
  | natRec {Θ us n T C bi z s m A} : rdTy T = some .nat → rdTy C = some A → STyped σ Θ z A →
      STyped σ Θ s (.arr .nat (.arr A A)) → STyped σ Θ m .nat →
      STyped σ Θ (.app (.app (.app (.app (.const ``Nat.rec us) (.lam n T C bi)) z) s) m) A
  | bool {Θ us} (b : Bool) : STyped σ Θ (.const (bName b) us) .bool
  /-- A saturated `Bool.rec` with the constant motive `fun _ : Bool => C`. -/
  | boolRec {Θ us n T C bi f t m A} : BoolRecOK σ → rdTy T = some .bool → rdTy C = some A →
      STyped σ Θ f A → STyped σ Θ t A → STyped σ Θ m .bool →
      STyped σ Θ (.app (.app (.app (.app (.const ``Bool.rec us) (.lam n T C bi)) f) t) m) A
  /-- A definition, through its body. -/
  | delta {Θ c us ci body A} : kernelOp? c = none → σ.unfold? c = some (ci, body) →
      STyped σ List.nil (Pure.instLevels ci.levelParams us body) A → STyped σ Θ (.const c us) A
  /-- A numeral of `Nat` whose instance is closed and computes to the numeral's literal. -/
  | ofNat {Θ us k i} : ClosedE6 i →
      (∀ C, SrcEvalMA σ C (.app (.app (.app (.const ``OfNat.ofNat us) (.const ``Nat List.nil))
        (.lit (.natVal k))) i) (.lit (.natVal k))) →
      STyped σ Θ (.app (.app (.app (.const ``OfNat.ofNat us) (.const ``Nat List.nil))
        (.lit (.natVal k))) i) .nat

/-- **The declarations of `Nat`** have the shape that the ι rule of `Nat.rec` reads. -/
def NatRecOK (σ : EvalEnv) : Prop :=
  (∃ rv iv cvs motives m0 m1 h, findDecl σ.decls ``Nat.rec = some (.recInfo rv) ∧
    rv.all = [``Nat] ∧ σ.recBlock? rv = some ([iv], cvs) ∧ rv.numIndices = 0 ∧
    recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, [m0, m1]) ∧
    rv.numParams = 0 ∧ rv.numMotives = 1 ∧ rv.numMinors = 2 ∧ m0.ihs = [] ∧ m1.ihs = [h] ∧
    h.field = 0 ∧ h.binders = [] ∧ m1.fields.length = 1) ∧
  (∃ cv, findDecl σ.decls ``Nat.zero = some (.ctorInfo cv) ∧ cv.induct = ``Nat ∧ cv.cidx = 0 ∧
    cv.numParams = 0 ∧ cv.numFields = 0) ∧
  ∃ cv, findDecl σ.decls ``Nat.succ = some (.ctorInfo cv) ∧ cv.induct = ``Nat ∧ cv.cidx = 1 ∧
    cv.numParams = 0 ∧ cv.numFields = 1

section
variable (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop)

/-- **No spine with the head constant of `v` is short**: the constant has no arity, or the arity `0`. -/
def NoShort (v : Lean.Expr) : Prop :=
  ∀ c us, v.getAppFn = .const c us → ∀ ar, specialArity σ c = some ar → ar = 0

/-- A `Bool` value: a constructor, which evaluates to itself. -/
def BoolVal (b : Bool) (v : Lean.Expr) : Prop :=
  (∃ us, v = .const (bName b) us) ∧ SrcEvalMA σ C v v ∧ NoShort σ v

/-- **The values of a simple type**: a literal; a constructor of `Bool`; a closed λ that maps values to
terms that evaluate to values. -/
def VMA : STy → Lean.Expr → Prop
  | .nat, v => ∃ n, v = .lit (.natVal n)
  | .bool, v => ∃ b, BoolVal σ C b v
  | .arr A B, v => ClosedE6 v ∧ ∃ n T b bi, v = .lam n T b bi ∧
      ∀ a, VMA A a → ∃ w, VMA B w ∧ SrcEvalMA σ C (b.instantiate1' a) w

variable {σ C}

theorem closedE6_lit (l : Literal) : ClosedE6 (.lit l) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem closedE6_const (c : Name) (us : List Level) : ClosedE6 (.const c us) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem BoolVal.closed {b : Bool} {v : Lean.Expr} (h : BoolVal σ C b v) : ClosedE6 v := by
  obtain ⟨⟨us, rfl⟩, -⟩ := h
  exact closedE6_const _ _

/-- The constructors of `Bool` are values, when `Bool` is declared as in Lean. -/
theorem boolVal (hB : BoolDecl σ) (b : Bool) (us : List Level) :
    BoolVal σ C b (.const (bName b) us) := by
  have key : ∀ {cv : ConstructorVal}, findDecl σ.decls (bName b) = some (.ctorInfo cv) →
      cv.induct = ``Bool → cv.numParams = 0 → cv.numFields = 0 →
      BoolVal σ C b (.const (bName b) us) := by
    intro cv h1 h2 h3 h4
    refine ⟨⟨us, rfl⟩, ?_, fun c vs hf ar har => ?_⟩
    · exact SrcEvalMA.ctor (as := []) (vs := []) h1 (by rw [h2]; decide) (by simp [h3, h4]) rfl
        (fun i a v ha => by simp at ha)
    · cases hf
      unfold specialArity at har
      rw [h1] at har
      simp [h3, h4] at har
      exact har.symm
  obtain ⟨-, ⟨cf, f1, -, f2, f3, f4⟩, ⟨ct, t1, -, t2, t3, t4⟩⟩ := hB
  cases b with
  | false => exact key f1 f2 f3 f4
  | true => exact key t1 t2 t3 t4

theorem VMA.closed : ∀ {A : STy} {v : Lean.Expr}, VMA σ C A v → ClosedE6 v
  | .nat, _, ⟨_, h⟩ => h ▸ closedE6_lit _
  | .bool, _, ⟨_, h⟩ => h.closed
  | .arr _ _, _, h => h.1

/-- A value evaluates to itself. -/
theorem VMA.self : ∀ {A : STy} {v : Lean.Expr}, VMA σ C A v → SrcEvalMA σ C v v
  | .nat, _, ⟨_, h⟩ => h ▸ .lit
  | .bool, _, ⟨_, h⟩ => h.2.1
  | .arr _ _, _, ⟨_, _, _, _, _, h, _⟩ => h ▸ .atom trivial

/-- A term without a constant head makes no short spine. -/
theorem noShort_of {v : Lean.Expr} (h : ∀ c us, v.getAppFn ≠ .const c us) : NoShort σ v :=
  fun c us hf => absurd hf (h c us)

/-- A function value has no constant head. -/
theorem VMA.head {A B : STy} {v : Lean.Expr} (h : VMA σ C (.arr A B) v) :
    ∀ c us, v.getAppFn ≠ .const c us := by
  obtain ⟨_, _, _, _, _, h, _⟩ := h
  intro c us
  subst h
  simp [Lean.Expr.getAppFn]

theorem VMA.noShort : ∀ {A : STy} {v : Lean.Expr}, VMA σ C A v → NoShort σ v
  | .nat, _, ⟨_, h⟩ => noShort_of fun _ _ => by subst h; simp [Lean.Expr.getAppFn]
  | .bool, _, ⟨_, h⟩ => h.2.2
  | .arr _ _, _, h => noShort_of (VMA.head h)

/-- An application of a function value is no short spine. -/
theorem VMA.not_short {A B : STy} {v a : Lean.Expr} (h : VMA σ C (.arr A B) v) :
    ¬ ShortSpine σ (.app v a) := by
  rintro ⟨c, us, _, hf, -⟩
  exact h.head c us (by simpa [Lean.Expr.getAppFn] using hf)

/-- **The step of `Bool.rec`**: the value of the minor of the constructor. -/
theorem boolRec_step (hR : BoolRecOK σ) (hB : BoolDecl σ) {us : List Level} {M fv tv f t m : Lean.Expr}
    {b : Bool} {mv : Lean.Expr} (ef : SrcEvalMA σ C f fv) (et : SrcEvalMA σ C t tv)
    (hf : SrcEvalMA σ C fv fv) (ht : SrcEvalMA σ C tv tv) (hm : BoolVal σ C b mv)
    (em : SrcEvalMA σ C m mv) :
    SrcEvalMA σ C (.app (.app (.app (.app (.const ``Bool.rec us) M) f) t) m)
      (match b with | false => fv | true => tv) := by
  obtain ⟨rv, iv, cvs, mots, m0, m1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hR
  obtain ⟨-, ⟨cf, f1, f2, f3, f4, f5⟩, ⟨ct, t1, t2, t3, t4, t5⟩⟩ := hB
  obtain ⟨⟨vs, rfl⟩, -, -⟩ := hm
  have hmins : ∀ (i : Nat) m mv, [f, t][i]? = some m → [fv, tv][i]? = some mv → SrcEvalMA σ C m mv := by
    intro i m mv hm hmv
    match i with
    | 0 => simp at hm hmv; subst hm hmv; exact ef
    | 1 => simp at hm hmv; subst hm hmv; exact et
    | _ + 2 => simp at hm
  have hih : ∀ mi ∈ [m0, m1], mi.ihs = [] := by
    intro mi hmi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmi
    rcases hmi with rfl | rfl
    · exact h9
    · exact h10
  have hsat : ∀ (i : Nat) m mi, [f, t][i]? = some m → [m0, m1][i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m := by
    intro i m mi _ hmi hne
    refine absurd ?_ hne
    rw [hih mi (List.mem_of_getElem? hmi)]
    rfl
  have hbind : ∀ mi ∈ [m0, m1], ∀ h ∈ mi.ihs, h.binders = [] := by
    intro mi hmi h' hh'
    rw [hih mi hmi] at hh'
    cases hh'
  cases b with
  | false =>
    refine SrcEvalMA.recIota (c := ``Bool.rec) (T := ``Bool) (ps := []) (ms := [M]) (mins := [f, t])
      (mvs := [fv, tv]) (maj := m) (fs := []) (rfs := []) (ihvs := []) (k := 0) (mi := m0)
      (mk := fv) h1 h2 rfl h3 h4 h5 hbind h6.symm h7.symm h8.symm rfl hmins hsat em
      ⟨``Bool.false, vs, cf, [], f1, f3, f2, f4.symm, f5.symm, rfl⟩ rfl rfl ?_ rfl ?_ hf
    · rw [h9]; rfl
    · intro i f w hf; simp at hf
  | true =>
    refine SrcEvalMA.recIota (c := ``Bool.rec) (T := ``Bool) (ps := []) (ms := [M]) (mins := [f, t])
      (mvs := [fv, tv]) (maj := m) (fs := []) (rfs := []) (ihvs := []) (k := 1) (mi := m1)
      (mk := tv) h1 h2 rfl h3 h4 h5 hbind h6.symm h7.symm h8.symm rfl hmins hsat em
      ⟨``Bool.true, vs, ct, [], t1, t3, t2, t4.symm, t5.symm, rfl⟩ rfl rfl ?_ rfl ?_ ht
    · rw [h10]; rfl
    · intro i f w hf; simp at hf

/-- **The two steps of the recursor**: at `0` the value of the zero minor, at `n + 1` the value of the
successor minor applied to `n` and to the value at `n`. -/
theorem natRec_steps (hR : NatRecOK σ) {us : List Level} {M zv sv z s m : Lean.Expr}
    (ez : SrcEvalMA σ C z zv) (es : SrcEvalMA σ C s sv) :
    (SrcEvalMA σ C zv zv → SrcEvalMA σ C m (.lit (.natVal 0)) →
      SrcEvalMA σ C (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) m) zv) ∧
    ∀ (n : Nat) (w r : Lean.Expr), SrcEvalMA σ C m (.lit (.natVal (n + 1))) →
      SrcEvalMA σ C (.app (.app (.app (.app (.const ``Nat.rec us) M) zv) sv) (.lit (.natVal n))) w →
      SrcEvalMA σ C (.app (.app sv (.lit (.natVal n))) w) r →
      SrcEvalMA σ C (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) m) r := by
  obtain ⟨⟨rv, iv, cvs, mots, m0, m1, h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩,
    ⟨cz, z1, z2, z3, z4, z5⟩, ⟨cs, s1, s2, s3, s4, s5⟩⟩ := hR
  have hmins : ∀ {z s : Lean.Expr}, SrcEvalMA σ C z zv → SrcEvalMA σ C s sv →
      ∀ (i : Nat) m mv, [z, s][i]? = some m → [zv, sv][i]? = some mv → SrcEvalMA σ C m mv := by
    intro z s ez es i m mv hm hmv
    match i with
    | 0 => simp at hm hmv; subst hm hmv; exact ez
    | 1 => simp at hm hmv; subst hm hmv; exact es
    | _ + 2 => simp at hm
  have hsat : ∀ {z s : Lean.Expr} (i : Nat) m mi, [z, s][i]? = some m → [m0, m1][i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m := by
    intro z s i m mi _ hmi hne
    refine absurd ?_ hne
    match i with
    | 0 => simp at hmi; subst hmi; simp [h9]
    | 1 => simp at hmi; subst hmi; simp [h10, h11, h12, h13]
    | _ + 2 => simp at hmi
  have hbind : ∀ mi ∈ [m0, m1], ∀ h ∈ mi.ihs, h.binders = [] := by
    intro mi hmi h' hh'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmi
    rcases hmi with rfl | rfl
    · rw [h9] at hh'; cases hh'
    · rw [h10] at hh'; simp only [List.mem_singleton] at hh'; rw [hh']; exact h12
  constructor
  · intro hz em
    refine SrcEvalMA.recIota (c := ``Nat.rec) (T := ``Nat) (ps := []) (ms := [M]) (mins := [z, s])
      (mvs := [zv, sv]) (maj := m) (fs := []) (rfs := []) (ihvs := []) (k := 0) (mi := m0)
      (mk := zv) h1 h2 rfl h3 h4 h5 hbind h6.symm h7.symm h8.symm rfl (hmins ez es) hsat em
      ⟨``Nat.zero, [], cz, [], z1, z2, z3, z4.symm, z5.symm, rfl⟩ rfl rfl ?_ rfl ?_ hz
    · rw [h9]; rfl
    · intro i f w hf; simp at hf
  · intro n w r em ew e2
    refine SrcEvalMA.recIota (c := ``Nat.rec) (T := ``Nat) (ps := []) (ms := [M]) (mins := [z, s])
      (mvs := [zv, sv]) (maj := m) (fs := [.lit (.natVal n)]) (rfs := [.lit (.natVal n)])
      (ihvs := [w]) (k := 1) (mi := m1)
      (mk := sv) h1 h2 rfl h3 h4 h5 hbind h6.symm h7.symm h8.symm rfl (hmins ez es) hsat em
      ⟨``Nat.succ, [], cs, [], s1, s2, s3, s4.symm, s5.symm, rfl⟩ rfl rfl ?_ rfl ?_ e2
    · rw [h10]; simp [h11]
    · intro i f w' hf hw'
      match i with
      | 0 => simp at hf hw'; subst hf hw'; exact ew
      | _ + 1 => simp at hf

/-- **The recursor on a literal**, by induction on the literal. -/
theorem natRec_eval (hR : NatRecOK σ) {us : List Level} {M zv sv : Lean.Expr} {A : STy}
    (hz : VMA σ C A zv) (hs : VMA σ C (.arr .nat (.arr A A)) sv) :
    ∀ (n : Nat) {z s m : Lean.Expr}, SrcEvalMA σ C z zv → SrcEvalMA σ C s sv →
      SrcEvalMA σ C m (.lit (.natVal n)) →
      ∃ w, VMA σ C A w ∧
        SrcEvalMA σ C (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) m) w := by
  intro n
  induction n with
  | zero =>
    intro z s m ez es em
    exact ⟨zv, hz, (natRec_steps hR ez es).1 hz.self em⟩
  | succ n ih =>
    intro z s m ez es em
    obtain ⟨w, hw, ew⟩ := ih (m := .lit (.natVal n)) hz.self hs.self .lit
    obtain ⟨-, x1, T1, b1, i1, hsv, hb1⟩ := id hs
    obtain ⟨g, hg, eg⟩ := hb1 (.lit (.natVal n)) ⟨n, rfl⟩
    obtain ⟨-, x2, T2, b2, i2, hgv, hb2⟩ := id hg
    obtain ⟨r, hr, er⟩ := hb2 w hw
    refine ⟨r, hr, ?_⟩
    have e1 : SrcEvalMA σ C (.app sv (.lit (.natVal n))) g :=
      .beta hs.not_short (show SrcEvalMA σ C sv (.lam x1 T1 b1 i1) by rw [← hsv]; exact hs.self)
        .lit eg
    have e2 : SrcEvalMA σ C (.app (.app sv (.lit (.natVal n))) w) r := by
      refine .beta ?_ (show SrcEvalMA σ C _ (.lam x2 T2 b2 i2) by rw [← hgv]; exact e1) hw.self er
      rintro ⟨c, vs, _, hf, -⟩
      exact hs.head c vs (by simpa [Lean.Expr.getAppFn] using hf)
    exact (natRec_steps hR ez es).2 n w r em ew e2

/-- The entries of a substitution are values of the types of the context. -/
def VEnv (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) (Θ : List STy) (γ : List Lean.Expr) :
    Prop :=
  List.Forall₂ (VMA σ C) Θ γ

theorem VEnv.closed {Θ : List STy} {γ : List Lean.Expr} (h : VEnv σ C Θ γ) :
    ∀ y ∈ γ, ClosedE6 y := by
  induction h with
  | nil => intro y hy; cases hy
  | cons h _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.closed
    · exact ih y hy

theorem VEnv.noShort {Θ : List STy} {γ : List Lean.Expr} (h : VEnv σ C Θ γ) :
    ∀ y ∈ γ, NoShort σ y := by
  induction h with
  | nil => intro y hy; cases hy
  | cons h _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.noShort
    · exact ih y hy

theorem VEnv.get {Θ : List STy} {γ : List Lean.Expr} (h : VEnv σ C Θ γ) :
    ∀ {i : Nat} {A : STy}, Θ[i]? = some A → ∃ v, γ[i]? = some v ∧ VMA σ C A v := by
  induction h with
  | nil => intro i A h; simp at h
  | cons h _ ih =>
    intro i A hi
    match i with
    | 0 => simp at hi; subst hi; exact ⟨_, rfl, h⟩
    | i + 1 => exact ih (by simpa using hi)

/-- An instance by values of a spine that is not short is not short. -/
theorem not_short_instL {γ : List Lean.Expr} (hc : ∀ y ∈ γ, ClosedE6 y)
    (hh : ∀ y ∈ γ, NoShort σ y) {f a : Lean.Expr}
    (hs : ¬ ShortSpine σ (.app f a)) : ¬ ShortSpine σ (instL γ (.app f a)) := by
  rintro ⟨c, us, ar, hf, har, hle⟩
  rcases instL_getAppFn_const9 γ hf with h | ⟨i, hi⟩
  · exact hs ⟨c, us, ar, h, har, (instL_numArgs_ge9 γ _).trans hle⟩
  · obtain ⟨x, hx, hxf, -⟩ := instL_bvar_head9 γ hc hi hf
    have h0 := hh x hx c us hxf ar har
    have h1 := (instL_numArgs_ge9 γ (.app f a)).trans hle
    rw [h0, OracleAtom.getAppNumArgs_app] at h1
    omega

/-- The body of an instance of a λ, at a value, is the instance by the longer substitution. -/
theorem inst_instLd_one {γ : List Lean.Expr} (hc : ∀ y ∈ γ, ClosedE6 y) {b a : Lean.Expr}
    (ha : ClosedE6 a) : (instLd 1 γ b).instantiate1' a = instL (a :: γ) b := by
  have := instL_inst07 γ hc b a
  rw [instL_closed ha] at this
  exact this.symm

end

section
variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

theorem ClosedE6.lbnd {e : Lean.Expr} (h : ClosedE6 e) (k : Nat) : LBnd k e :=
  lbnd_mono e (lbnd_of_lift e (h.2 0 1)) (Nat.zero_le k)

/-- A simple type is closed. -/
theorem rdTy_lbnd : ∀ {T : Lean.Expr} {A : STy} {k : Nat}, rdTy T = some A → LBnd k T := by
  intro T
  induction T with
  | const => intros; trivial
  | forallE _ T b _ ih1 ih2 =>
    intro A k h
    obtain ⟨A', h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨B', h2, -⟩ := Option.map_eq_some_iff.1 h
    exact ⟨ih1 h1, ih2 h2⟩
  | _ => intro A k h; simp [rdTy] at h

/-- A term typed in a context has no loose bound variable beyond it. -/
theorem STyped.lbnd {Θ : List STy} {e : Lean.Expr} {A : STy} (h : STyped σ Θ e A) :
    LBnd Θ.length e := by
  induction h with
  | bvar h => exact (List.getElem?_eq_some_iff.1 h).1
  | lam hT _ ih => exact ⟨rdTy_lbnd hT, ih⟩
  | app _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | lit => trivial
  | zero => trivial
  | succ _ ih => exact ⟨trivial, ih⟩
  | natRec hT hC _ _ _ ih1 ih2 ih3 =>
    exact ⟨⟨⟨⟨trivial, rdTy_lbnd hT, rdTy_lbnd hC⟩, ih1⟩, ih2⟩, ih3⟩
  | bool => trivial
  | boolRec _ hT hC _ _ _ ih1 ih2 ih3 =>
    exact ⟨⟨⟨⟨trivial, rdTy_lbnd hT, rdTy_lbnd hC⟩, ih1⟩, ih2⟩, ih3⟩
  | delta => trivial
  | ofNat hi _ => exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, ClosedE6.lbnd hi _⟩

/-- **Every instance of a term of the fragment by values evaluates to a value of its type.**
Counterpart: the fundamental theorem of a logical relation for a total language; none in
CertiRocq. -/
theorem styped_eval (hR : NatRecOK σ) (hB : BoolDecl σ) {Θ : List STy} {e : Lean.Expr} {A : STy}
    (h : STyped σ Θ e A) :
    ∀ {γ : List Lean.Expr}, VEnv σ C Θ γ → ∃ v, VMA σ C A v ∧ SrcEvalMA σ C (instL γ e) v := by
  induction h with
  | bvar h =>
    intro γ hγ
    obtain ⟨v, hv, hV⟩ := hγ.get h
    exact ⟨v, hV, by rw [instL_bvar hγ.closed hv]; exact hV.self⟩
  | @lam Θ n T b bi A B hT hb ih =>
    intro γ hγ
    have hcl : ClosedE6 (instL γ (.lam n T b bi)) := by
      refine lbnd_closed (lbnd_instL γ _ (fun x hx => ClosedE6.lbnd (hγ.closed x hx) 0) ?_)
      have := (STyped.lam (n := n) (bi := bi) hT hb).lbnd
      rwa [hγ.length_eq] at this
    have hl : instL γ (.lam n T b bi) = .lam n (instL γ T) (instLd 1 γ b) bi := instLd_lam γ T b
    refine ⟨_, ⟨hcl, n, _, _, bi, hl, fun a ha => ?_⟩, by rw [hl]; exact .atom trivial⟩
    rw [inst_instLd_one hγ.closed ha.closed]
    exact ih (.cons ha hγ)
  | app hs _ _ ih1 ih2 =>
    intro γ hγ
    obtain ⟨g, hg, eg⟩ := ih1 hγ
    obtain ⟨a', ha, ea⟩ := ih2 hγ
    obtain ⟨-, n, T, b, bi, rfl, hb⟩ := hg
    obtain ⟨w, hw, ew⟩ := hb a' ha
    have hs' := not_short_instL hγ.closed hγ.noShort hs
    rw [instL_app] at hs' ⊢
    exact ⟨w, hw, .beta hs' eg ea ew⟩
  | lit => intro γ _; exact ⟨_, ⟨_, rfl⟩, by rw [instL_lit]; exact .lit⟩
  | zero => intro γ _; exact ⟨_, ⟨0, rfl⟩, by rw [instL_const7]; exact .natZero⟩
  | succ _ ih =>
    intro γ hγ
    obtain ⟨_, ⟨n, rfl⟩, ea⟩ := ih hγ
    exact ⟨_, ⟨n + 1, rfl⟩, by rw [instL_app, instL_const7]; exact .natSucc ea⟩
  | natRec _ _ _ _ _ ih1 ih2 ih3 =>
    intro γ hγ
    obtain ⟨zv, hz, ez⟩ := ih1 hγ
    obtain ⟨sv, hs, es⟩ := ih2 hγ
    obtain ⟨_, ⟨n, rfl⟩, em⟩ := ih3 hγ
    simp only [instL_app, instL_const7]
    exact natRec_eval hR hz hs n ez es em
  | @bool Θ us b => intro γ _; exact ⟨_, ⟨b, boolVal hB b us⟩, by rw [instL_const7]; exact (boolVal hB b us).2.1⟩
  | boolRec hBR _ _ _ _ _ ih1 ih2 ih3 =>
    intro γ hγ
    obtain ⟨fv, hf, ef⟩ := ih1 hγ
    obtain ⟨tv, ht, et⟩ := ih2 hγ
    obtain ⟨mv, ⟨b, hb⟩, em⟩ := ih3 hγ
    simp only [instL_app, instL_const7]
    refine ⟨_, ?_, boolRec_step hBR hB ef et hf.self ht.self hb em⟩
    cases b
    · exact hf
    · exact ht
  | delta hk hu _ ih =>
    intro γ _
    obtain ⟨v, hv, ev⟩ := ih .nil
    exact ⟨v, hv, by rw [instL_const7]; exact .delta hk hu ev⟩
  | @ofNat Θ us k i hi he =>
    intro γ _
    refine ⟨_, ⟨k, rfl⟩, ?_⟩
    simp only [instL_app, instL_const7, instL_lit, instL_closed hi]
    exact he C

/-- **A closed term of type `Nat` of the fragment evaluates to a literal.** -/
theorem styped_nat (hR : NatRecOK σ) (hB : BoolDecl σ) {e : Lean.Expr} (h : STyped σ List.nil e .nat) :
    ∃ n, SrcEvalMA σ C e (.lit (.natVal n)) := by
  obtain ⟨_, ⟨n, rfl⟩, ev⟩ := styped_eval (C := C) hR hB h (γ := []) .nil
  exact ⟨n, ev⟩

end

/-! ## The checks -/

/-- `NatRecOK` as a test. -/
def natRecOKB (σ : EvalEnv) : Bool :=
  (match findDecl σ.decls ``Nat.rec with
    | some (.recInfo rv) =>
      rv.all == [``Nat] && rv.numIndices == 0 && rv.numParams == 0 && rv.numMotives == 1 &&
      rv.numMinors == 2 &&
      match σ.recBlock? rv with
      | some ([_], cvs) =>
        match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
        | some (_, [m0, m1]) => m0.ihs.isEmpty && m1.fields.length == 1 &&
          match m1.ihs with
          | [h] => h.field == 0 && h.binders.isEmpty
          | _ => false
        | _ => false
      | _ => false
    | _ => false) &&
  (match findDecl σ.decls ``Nat.zero with
    | some (.ctorInfo cv) =>
      cv.induct == ``Nat && cv.cidx == 0 && cv.numParams == 0 && cv.numFields == 0
    | _ => false) &&
  match findDecl σ.decls ``Nat.succ with
    | some (.ctorInfo cv) =>
      cv.induct == ``Nat && cv.cidx == 1 && cv.numParams == 0 && cv.numFields == 1
    | _ => false

theorem natRecOK_of_B {σ : EvalEnv} (h : natRecOKB σ = true) : NatRecOK σ := by
  unfold natRecOKB at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · split at h1
    · rename_i rv hrv
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, h1⟩ := h1
      split at h1
      · rename_i iv cvs hb
        split at h1
        · rename_i mots m0 m1 hsh
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
          obtain ⟨⟨b1, b2⟩, h1⟩ := h1
          split at h1
          · rename_i h hh
            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
            exact ⟨rv, iv, cvs, mots, m0, m1, h, hrv, a1, hb, a2, hsh, a3, a4, a5, b1, hh, h1.1,
              h1.2, b2⟩
          · cases h1
        · cases h1
      · cases h1
    · cases h1
  · split at h2
    · rename_i cv hcv
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact ⟨cv, hcv, h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
    · cases h2
  · split at h3
    · rename_i cv hcv
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      exact ⟨cv, hcv, h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩
    · cases h3

/-- `BoolRecOK` as a test. -/
def boolRecOKB (σ : EvalEnv) : Bool :=
  match findDecl σ.decls ``Bool.rec with
  | some (.recInfo rv) =>
    rv.all == [``Bool] && rv.numIndices == 0 && rv.numParams == 0 && rv.numMotives == 1 &&
    rv.numMinors == 2 &&
    match σ.recBlock? rv with
    | some ([_], cvs) =>
      match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
      | some (_, [m0, m1]) => m0.ihs.isEmpty && m1.ihs.isEmpty
      | _ => false
    | _ => false
  | _ => false

theorem boolRecOK_of_B {σ : EvalEnv} (h1 : boolRecOKB σ = true) : BoolRecOK σ := by
  unfold boolRecOKB at h1
  split at h1
  · rename_i rv hrv
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, h1⟩ := h1
    split at h1
    · rename_i iv cvs hb
      split at h1
      · rename_i mots m0 m1 hsh
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h1
        exact ⟨rv, iv, cvs, mots, m0, m1, hrv, a1, hb, a2, hsh, a3, a4, a5, h1.1, h1.2⟩
      · cases h1
    · cases h1
  · cases h1

end Middle.Typed
