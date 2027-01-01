import Hydropus.Univ.PartialTreeEnd

/-!
# The program is a given number, and the module returns it

`cert_correct` gives a number `n` for the module, and says that no derivation in the bound gives the program another one. Here such a derivation is
a premise, and then `n` is known.

* `IsNatB m k P e i`: in the environment of the program, `e` is convertible to the numeral `i`, by a derivation with levels up to `m`. `IsEqB` is the
  same with a proof of the equation `e = i`.
* `isNatB`, `isEqB`: tests of certificates for them. Their environment and instances need not be those of the certificate for the erasure.
* `KernelIs P e i`: **in a standard environment of the program, `e` is convertible to the numeral `i` and to no other one**, at all levels.
* **`cert_is`: the program is `i` in Lean's theory, and the module is correct for `i`**, with computed premises only. `cert_eq` is the same for a
  proof of the equation.
-/

set_option autoImplicit false
set_option Elab.async false

open Lean Lean.Compiler.LCNF EraseProof Erasure Pipeline Pipeline.Spec
open EraseProof.Machine.NV Middle.FrontProg.Closed Middle.FrontProg.Inst
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.E4
open EraseProof.Test.NVL (mN nSig nBlock)
open Metalean (Sigs Env Head Defeq)
open Pm.Metalean.StructSemantics (EnvP)
open Pm.Metalean.StructSemantics.Cert (ProgCert Jd okAt okAt_sound insts hasTy hasTy_ok)
open Pm.NaturalModel.E4.Gen (JCert)

namespace Hydropus.Univ

/-! ## The number by a derivation -/

/-- **`e` is convertible to the numeral `i`, by a derivation with levels up to `m`**, in the environment that the class builds with the fuel `k`. -/
def IsNatB (m k : ℕ) (P : List ConstantInfo) (e : Lean.Expr) (i : ℕ) : Prop :=
  ∃ g, buildEnvL k P.length P = .ok g ∧ ∃ p, natTermAt g k k e = some p ∧ ∃ W, EnvP (· ≤ m) g.E W ∧
    ClosedB m g.E W p.1.2 (natLitM p.1.1 i) (mN p.1.1)

/-- **The equation `e = i` has a proof with a derivation with levels up to `m`**, in the same environment. -/
def IsEqB (m k : ℕ) (P : List ConstantInfo) (e : Lean.Expr) (i : ℕ) : Prop :=
  ∃ g, buildEnvL k P.length P = .ok g ∧ ∃ p, natTermAt g k k e = some p ∧ ∃ W, EnvP (· ≤ m) g.E W ∧
    ∃ (ηQ : Head g.ζ (.inductive Metalean.Eq.sig)) (q : Metalean.Expr g.ζ 0 0), (g.E.get ηQ).block = Metalean.Eq.block ∧
      ClosedB m g.E W q q (Metalean.Quot.eqApp ηQ (.succ .zero) (mN p.1.1) p.1.2 (natLitM p.1.1 i))

/-- **`e` is the number `i` in Lean's theory**: in a standard environment of the program, `e` has the type `Nat`, and the numeral `i` is the only one
that is convertible to `e`. There is no bound on the levels. -/
def KernelIs (P : List ConstantInfo) (e : Lean.Expr) (i : ℕ) : Prop :=
  ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
    StdEnv P E B ηN ∧ TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN ∧ ∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN ↔ j = i

section
variable {m k i n : ℕ} {P : List ConstantInfo} {e : Lean.Expr}

/-- The number that the class finds is the one of the derivation. -/
theorem NatAtB.eq (h : NatAtB m k P e n) (hi : IsNatB m k P e i) : i = n := by
  obtain ⟨g, hg, p, hp, -, hn⟩ := h
  obtain ⟨g', hg', p', hp', W, hW, hc⟩ := hi
  cases hg.symm.trans hg'
  cases hp.symm.trans hp'
  exact (hn W hW).1 i hc

/-- The number that the class finds is the one of the proof. -/
theorem NatAtB.eq_of_proof (h : NatAtB m k P e n) (hi : IsEqB m k P e i) : i = n := by
  obtain ⟨g, hg, p, hp, -, hn⟩ := h
  obtain ⟨g', hg', p', hp', W, hW, ηQ, q, hQ, hc⟩ := hi
  cases hg.symm.trans hg'
  cases hp.symm.trans hp'
  exact (hn W hW).2 i ηQ q hQ hc

/-- **A derivation in the bound gives the number in Lean's theory**, for a program of the class. -/
theorem IsNatB.kernel {ns : List Name} {v : EnvView} {s : FrontSrc} (hcl : inClass k ns v s = true) (h : IsNatB m k (classP v ns) s.e i) :
    KernelIs (classP v ns) s.e i := by
  obtain ⟨g, hg, p, hp, W, -, hc⟩ := h
  exact ⟨g.ζ, g.E, g.B, p.1.1, p.1.2, std_of_inClass hcl hg hp, p.2.2.2.1, p.2.2.2.2,
    fun j => ⟨fun hj => conv_unique g.hwf p.2.2.1 hj hc.defeq, fun hj => hj ▸ hc.defeq⟩⟩

/-- A proof in the bound gives an equation in Lean's theory, for a program of the class. -/
theorem IsEqB.kernel {ns : List Name} {v : EnvView} {s : FrontSrc} (hcl : inClass k ns v s = true) (h : IsEqB m k (classP v ns) s.e i) :
    HasNum (classP v ns) s.e i := by
  obtain ⟨g, hg, p, hp, W, -, ηQ, q, hQ, hc⟩ := h
  exact ⟨g.ζ, g.E, g.B, p.1.1, std_of_inClass hcl hg hp, p.1.2, p.2.2.2.1, p.2.2.2.2, .inr ⟨ηQ, q, hQ, hc.defeq⟩⟩

end

/-- The conversion clause of `KernelIs` implies `HasNum`. -/
theorem KernelIs.hasNum {P : List ConstantInfo} {e : Lean.Expr} {i : ℕ} (h : KernelIs P e i) : HasNum P e i := by
  obtain ⟨ζ, E, B, ηN, t, S, h1, h2, h3⟩ := h
  exact ⟨ζ, E, B, ηN, S, t, h1, h2, .inl ((h3 i).2 rfl)⟩

/-- **A program that is `i` by a derivation in the bound returns `i`**: the module is correct for `i`, and `i` is the number in Lean's theory. -/
theorem given_is {k i : ℕ} {c : Config} {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} {ns : List Name} {v : EnvView}
    (hbox : boxB s = true) (hcl : inClass k ns v s = true) (hl : DerivedJ 7 k (classP v ns) s) (hi : IsNatB 7 k (classP v ns) s.e i)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    o.Correct c i ∧ KernelIs (classP v ns) s.e i ∧ KernelNatB 7 (classP v ns) s.e i := by
  obtain ⟨n, h, hn⟩ := finite_chain (by decide) SetUniverses.eightChain hbox hcl hl hp ho
  obtain rfl := hn.eq hi
  exact ⟨h, hi.kernel hcl, hn.kernel⟩

/-- **The same for a proof of the equation `e = i`** in the bound. -/
theorem given_eq {k i : ℕ} {c : Config} {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} {ns : List Name} {v : EnvView}
    (hbox : boxB s = true) (hcl : inClass k ns v s = true) (hl : DerivedJ 7 k (classP v ns) s) (hi : IsEqB 7 k (classP v ns) s.e i)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    o.Correct c i ∧ HasNum (classP v ns) s.e i ∧ KernelNatB 7 (classP v ns) s.e i := by
  obtain ⟨n, h, hn⟩ := finite_chain (by decide) SetUniverses.eightChain hbox hcl hl hp ho
  obtain rfl := hn.eq_of_proof hi
  exact ⟨h, hi.kernel hcl, hn.kernel⟩

/-! ## The tests -/

/-- The certificate gives the environment, and the judgement `j` is among its conclusions. -/
def jdIn {ζ : Sigs} {E : Env ζ} (m : ℕ) (c : ProgCert E) (j : Jd ζ 0) : Bool :=
  c.env.ok m c.L && okAt m c.L c.main (fun js => js.any (·.same j)) (·.elim0)

/-- The test of a judgement is correct. -/
theorem jdIn_ok {ζ : Sigs} {E : Env ζ} {m : ℕ} {c : ProgCert E} {a b t : Metalean.Expr ζ 0 0} (h : jdIn m c ⟨.nil, a, b, t⟩ = true) :
    EnvP (· ≤ m) E (insts c.L ζ) ∧ ClosedB m E (insts c.L ζ) a b t := by
  simp only [jdIn, Bool.and_eq_true] at h
  obtain ⟨js, h1, h2⟩ := okAt_sound h.2
  obtain ⟨j, hm, hs⟩ := Array.any_eq_true'.1 h1
  have h3 := h2 j hm
  rw [Jd.same_eq hs] at h3
  exact ⟨c.env.sound h.1, h3⟩

/-- **The test for the number `i`**: `find` writes a certificate for `t ≡ i : Nat`, given `t`, the numeral `i`, and `Nat`. -/
def isNatB (find : {ζ : Sigs} → (E : Env ζ) → Binds ζ → (t l a : Metalean.Expr ζ 0 0) → Except String (ProgCert E)) (m k i : ℕ)
    (P : List ConstantInfo) (e : Lean.Expr) : Bool :=
  match buildEnvL k P.length P with
  | .error _ => false
  | .ok g => match natTermAt g k k e with
    | none => false
    | some p => match find g.E g.B p.1.2 (natLitM p.1.1 i) (mN p.1.1) with
      | .error _ => false
      | .ok c => jdIn m c ⟨.nil, p.1.2, natLitM p.1.1 i, mN p.1.1⟩

/-- **The test is correct, for each `find`.** -/
theorem isNatB_ok {find : {ζ : Sigs} → (E : Env ζ) → Binds ζ → (t l a : Metalean.Expr ζ 0 0) → Except String (ProgCert E)} {m k i : ℕ}
    {P : List ConstantInfo} {e : Lean.Expr} (h : isNatB find m k i P e = true) : IsNatB m k P e i := by
  unfold isNatB at h
  split at h <;> try cases h
  rename_i g hg
  split at h <;> try cases h
  rename_i p hp
  split at h <;> try cases h
  exact ⟨g, hg, p, hp, _, jdIn_ok h⟩

/-- The test for a proof of the equation: `find` gives a proof and a certificate for it. -/
def isEqB (find : {ζ : Sigs} → (E : Env ζ) → Binds ζ → (T : Metalean.Expr ζ 0 0) → Except String (Metalean.Expr ζ 0 0 × ProgCert E))
    (m k i : ℕ) (P : List ConstantInfo) (e : Lean.Expr) : Bool :=
  match buildEnvL k P.length P with
  | .error _ => false
  | .ok g => match natTermAt g k k e, eqHeadE? g.E g.B with
    | some p, some ηQ =>
      let T := Metalean.Quot.eqApp ηQ.1 (.succ .zero) (mN p.1.1) p.1.2 (natLitM p.1.1 i)
      match find g.E g.B T with
      | .error _ => false
      | .ok (q, c) => jdIn m c ⟨.nil, q, q, T⟩
    | _, _ => false

/-- **The test for a proof is correct, for each `find`.** -/
theorem isEqB_ok {find : {ζ : Sigs} → (E : Env ζ) → Binds ζ → (T : Metalean.Expr ζ 0 0) → Except String (Metalean.Expr ζ 0 0 × ProgCert E)}
    {m k i : ℕ} {P : List ConstantInfo} {e : Lean.Expr} (h : isEqB find m k i P e = true) : IsEqB m k P e i := by
  unfold isEqB at h
  split at h <;> try cases h
  rename_i g hg
  split at h <;> try cases h
  rename_i p ηQ hp _
  dsimp only at h
  split at h <;> try cases h
  obtain ⟨h1, h2⟩ := jdIn_ok h
  exact ⟨g, hg, p, hp, _, h1, ηQ.1, _, ηQ.2.2, h2⟩

/-! ## The theorems with computed premises -/

section
variable {find : {ζ : Sigs} → (E : Env ζ) → Binds ζ → (P ds : List ConstantInfo) → GlobalDeclarations → Head ζ (.inductive nSig) →
    Metalean.Expr ζ 0 0 → LBTerm → Except String (JCert E)} {k i : ℕ} {c : Config} {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output}
  {ns : List Name} {v : EnvView}

/-- **The program is `i` in Lean's theory, and the module returns `i`.** All premises are computed: the class, the two certificates, and the
compiler. There is no assumption on sets or cardinals. The programs `find` and `find'`, which write the certificates, are not verified. -/
theorem cert_is {find' : {ζ : Sigs} → (E : Env ζ) → Binds ζ → (t l a : Metalean.Expr ζ 0 0) → Except String (ProgCert E)}
    (hbox : boxB s = true) (hcl : inClass k ns v s = true) (hd : derivedJB find 7 k (classP v ns) s = true)
    (hi : isNatB find' 7 k i (classP v ns) s.e = true) (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    o.Correct c i ∧ KernelIs (classP v ns) s.e i ∧ KernelNatB 7 (classP v ns) s.e i :=
  given_is hbox hcl (derivedJ_of_B hd) (isNatB_ok hi) hp ho

/-- **The same for a program with a proof of the equation `e = i`**, whose certificate is accepted. -/
theorem cert_eq {find' : {ζ : Sigs} → (E : Env ζ) → Binds ζ → (T : Metalean.Expr ζ 0 0) → Except String (Metalean.Expr ζ 0 0 × ProgCert E)}
    (hbox : boxB s = true) (hcl : inClass k ns v s = true) (hd : derivedJB find 7 k (classP v ns) s = true)
    (hi : isEqB find' 7 k i (classP v ns) s.e = true) (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    o.Correct c i ∧ HasNum (classP v ns) s.e i ∧ KernelNatB 7 (classP v ns) s.e i :=
  given_eq hbox hcl (derivedJ_of_B hd) (isEqB_ok hi) hp ho

end

end Hydropus.Univ

/-- info: 'Hydropus.Univ.cert_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.cert_is
/-- info: 'Hydropus.Univ.cert_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.cert_eq
