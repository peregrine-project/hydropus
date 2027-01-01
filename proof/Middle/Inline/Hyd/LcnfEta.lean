import Middle.Inline.Hyd.LcnfNested
import Middle.ComposeK.NestFront.Eta
import Middle.ComposeK.NestFront.Source

/-!
# Functions without all their arguments in the source of the compiler front

`SrcEval` unfolds a function with a compiled body only at all its arguments (`deltaRec`), so the bare function has no value (`recConst_noValue`). `instAddNat` is
`⟨Nat.add⟩`: with this value no program that adds two numbers through the instance has one, and the theorems of the compiler front, whose premise is
`SrcEval P.x.s.e v`, say nothing about it.

`LcnfProgram.expanded` writes `fun a b => Nat.add a b` there (`etaRec`), as `saturate` does on the kernel front. Lean's kernel compares each new value with the old
one. The λpure program and its text do not depend on the source (`LcnfProgram.withSource`), and every theorem holds for each source.
-/

open Lean Meta Erasure EraseProof
open Middle.FrontProg.Closed (FrontSrc)

namespace Middle.Inline.Hyd

/-- **A function with a compiled body has no value without its arguments**, for every relation `C`. -/
theorem recConst_noValue {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {c : Name} {us : List Level} {ci : ConstantInfo} {pre v : Lean.Expr}
    (hd : findDecl σ.decls c = some ci) (hi : ci.isDefinition = true) (hc : σ.casesOn? c = none) (ha : σ.isAtom c = false)
    (hp : σ.recPre? ci = some pre) (h0 : 0 < lamArity pre) : ¬ SrcEval σ C (.const c us) v := by
  have hu : σ.unfold? c = none := by
    unfold EvalEnv.unfold?
    rw [hd]
    cases ci <;> simp_all [ConstantInfo.isDefinition]
  have he : specialArity σ c = none := by
    unfold specialArity
    rw [hd]
    cases ci <;> simp_all [ConstantInfo.isDefinition]
  have hs : σ.etaSpine? c us .nil = none := by
    unfold EvalEnv.etaSpine?
    rw [hd, he]
  have hnil : ∀ {c' : Name} {us' : List Level} {as : List Lean.Expr},
      Lean.Expr.const c us = mkAppN (.const c' us') as.toArray → c' = c ∧ us' = us ∧ as = .nil := by
    intro c' us' as hx
    have := EraseProof.Nest.mkAppN_const_inj' (c := c) (us := us) (as := .nil) (c' := c') (us' := us') (as' := as) hx
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
  intro h
  generalize hx : Lean.Expr.const c us = x at h
  cases h with
  | beta => cases hx
  | zeta => cases hx
  | appCong => cases hx
  | lit => cases hx
  | proj => cases hx
  | projProp => cases hx
  | mdata => cases hx
  | atom ha => subst hx; exact ha.elim
  | delta h1 => cases hx; rw [hu] at h1; cases h1
  | constAtom h1 => cases hx; rw [ha] at h1; cases h1
  | deltaRec h1 _ _ _ _ h2 h3 h4 =>
    obtain ⟨rfl, -, rfl⟩ := hnil hx
    rw [hd] at h1; cases h1
    rw [hp] at h2; cases h2
    rw [← h4] at h0
    exact absurd h0 (by simp)
  | eta h1 => obtain ⟨rfl, rfl, rfl⟩ := hnil hx; rw [hs] at h1; cases h1
  | ctor h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hd] at h1; cases h1; cases hi
  | casesIota h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | casesProof h1 => obtain ⟨rfl, -, -⟩ := hnil hx; rw [hc] at h1; cases h1
  | quotMk => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | quotLift => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIota => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIotaMut => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3
  | recIotaNested => obtain ⟨-, -, h3⟩ := hnil hx; simp at h3

/-- The functions with a compiled body that the source uses with too few arguments. -/
def underOf (s : FrontSrc) : List Name := Middle.FrontProg.EqDef.unsaturated s.view s.cfg s.names (List.cons s.e .nil)

/-- **The source with all arguments at each use of a function with a compiled body.** Where Lean's kernel does not accept the new value of a definition, the old
one stays, and `underOf` still names the function. -/
def expandSource (s : FrontSrc) : MetaM FrontSrc := do
  let under : NameSet := (underOf s).foldl (·.insert ·) {}
  if under.isEmpty then return s
  let slot (f : Name) : Option DefinitionVal := if !under.contains f then none else match s.view.find? (Compiler.mkUnsafeRecName f) with
    | some (.defnInfo u) => some u
    | _ => none
  let mut vals : NameMap Lean.Expr := {}
  for n in s.names do
    for m in [n, Compiler.mkUnsafeRecName n] do
      if let some (.defnInfo d) := s.view.find? m then
        let v := NestFront.etaRec slot d.value
        if v != d.value && (← tryCatchRuntimeEx (RCBDriver.checkVal s.view m v) fun _ => pure false) then vals := vals.insert m v
  let find (n : Name) : Option ConstantInfo := match s.view.find? n, vals.find? n with
    | some (.defnInfo d), some value => some (.defnInfo { d with value })
    | ci, _ => ci
  return { s with view := { s.view with find? := find } }

/-- **The program with the expanded source.** The λpure program is the same. -/
def LcnfProgram.expanded (P : LcnfProgram) : CoreM LcnfProgram := return P.withSource (← (expandSource P.x.s).run')

end Middle.Inline.Hyd
