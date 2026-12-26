import LcnfProof.Typed.Check
import LcnfProof.Typed.Soundness

/-!
# The type check of a program, and the discharge of `evalDeclT`

`typeCheck F comps` checks every declaration of the components (`checkDecl`) and the entries of
`F` that the builtins' results depend on (`primEnvOk`: `Bool` and `Decidable`). Its success gives
`ProgTy` and `PrimTy` for the program `progOfComps F comps` (`typeCheck_sound`), hence
`evalDeclT_of_typeCheck`: a successful run of `evalDecl` is a successful run of `evalDeclT`.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Typed

open Sim (ctorInduct inductOf propLike allErased evalDeclT)
open Erasure.FromLCNF (Component)

/-- The signature of the program of components `comps` over the constants `F`. -/
def sigOf (F : Name → Option ConstantInfo) (comps : List Component) : Sig :=
  ⟨F, progOfComps F comps⟩

/-- A constructor without parameters and fields of the inductive `t`, as the builtins return. -/
def ctor0Ok (S : Sig) (c t : Name) : Bool :=
  ctorInduct S.F c == some t && t != ``Nat &&
    (match inductOf S.F t with
     | some iv => iv.ctors.contains c
     | none => false) &&
    S.P.ctor? c == some (0, 0) && (ctorFields S.F c).isEmpty

/-- The entries of `F` that the results of the builtins depend on: `Bool.false`, `Bool.true`, and
`Decidable.intro` with one parameter, a `Bool` field and an erased field. -/
def primEnvOk (S : Sig) : Bool :=
  ctor0Ok S ``Bool.false ``Bool && ctor0Ok S ``Bool.true ``Bool &&
    ctorInduct S.F ``Decidable.intro == some ``Decidable &&
    (match inductOf S.F ``Decidable with
     | some iv => iv.ctors.contains ``Decidable.intro
     | none => false) &&
    S.P.ctor? ``Decidable.intro == some (1, 2) &&
    (match fieldTy S ``Decidable.intro [.top] with
     | [A, E] => decide (Le boolTy A) && erasedOk S.F E
     | _ => false)

/-- The type check of a program. -/
def typeCheck (F : Name → Option ConstantInfo) (comps : List Component) : Bool :=
  comps.flatten.all (fun p => match p.2 with
    | some d => checkDecl (sigOf F comps) d
    | none => true) &&
  primEnvOk (sigOf F comps)

section
variable {S : Sig}

theorem ctor0Ok_vt {c t : Name} (h : ctor0Ok S c t = true) : VT S (.ctor c []) (.ind t []) := by
  simp only [ctor0Ok, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  split at h3
  · rename_i iv hiv
    refine .ctor h1 h2 hiv (by simpa using h3) h4 rfl (fun _ _ => rfl) ?_
    simp [fieldTy, h5]; exact .nil
  · cases h3

theorem boolV_vt (h : primEnvOk S = true) (b : Bool) : VT S (boolV b) boolTy := by
  simp only [primEnvOk, Bool.and_eq_true] at h
  cases b
  · exact ctor0Ok_vt h.1.1.1.1.1
  · exact ctor0Ok_vt h.1.1.1.1.2

theorem decV_vt (h : primEnvOk S = true) (b : Bool) : VT S (decV b) decTy := by
  have hb := boolV_vt h b
  simp only [primEnvOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h5⟩ := h
  split at h2
  · rename_i iv hiv
    split at h5
    · rename_i A E hf
      simp only [Bool.and_eq_true] at h5
      refine .ctor h1 (by decide) hiv (by simpa using h2) h3 rfl (fun h => absurd rfl h) ?_
      simp only [List.drop_one, List.tail_cons]
      rw [hf]
      exact .cons (hb.mono (of_decide_eq_true h5.1)) (.cons (.erased h5.2) .nil)
    · cases h5
  · cases h2

theorem resultBounded_boolV (b : Bool) : resultBounded (boolV b) = true := by cases b <;> rfl
theorem resultBounded_decV (b : Bool) : resultBounded (decV b) = true := rfl

theorem natPrims63_result {c : Name} {ar : Nat} {f : List Val → Option Val} {As : List Ty}
    {R : Ty} {vs : List Val} {r : Val} (hp : natPrims63 c = some (ar, f))
    (hs : primSig c = some (As, R)) (hf : f vs = some r) :
    ((∃ m, r = .nat m) ∧ R = natTy) ∨ ((∃ b, r = boolV b) ∧ R = boolTy) ∨
      ((∃ b, r = decV b) ∧ R = decTy) := by
  unfold primSig at hs
  split at hs
  · rename_i hc
    cases hs
    left; refine ⟨?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp [natPrims63, natPrims, nat2] at hp
      obtain ⟨rfl, rfl⟩ := hp
      dsimp only at hf; split at hf <;> simp_all [Option.bind, resultBounded] <;> first | exact ⟨_, hf.2.symm⟩ | exact ⟨_, hf.symm⟩ | (obtain ⟨-, rfl⟩ := hf; exact ⟨_, rfl⟩) | (subst hf; exact ⟨_, rfl⟩)
  · split at hs
    · rename_i _ hc
      cases hs
      left; refine ⟨?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
      · simp [natPrims63, natPrims, nat1] at hp
        obtain ⟨rfl, rfl⟩ := hp
        dsimp only at hf; split at hf <;> simp_all [Option.bind, resultBounded] <;> first | exact ⟨_, hf.2.symm⟩ | exact ⟨_, hf.symm⟩ | (obtain ⟨-, rfl⟩ := hf; exact ⟨_, rfl⟩) | (subst hf; exact ⟨_, rfl⟩)
    · split at hs
      · rename_i _ _ hc
        cases hs
        right; left; refine ⟨?_, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;>
        · simp [natPrims63, natPrims, nat2] at hp
          obtain ⟨rfl, rfl⟩ := hp
          dsimp only at hf; split at hf
          · simp only [Option.bind, resultBounded_boolV, ↓reduceIte, Option.some.injEq] at hf
            exact ⟨_, hf.symm⟩
          · simp [Option.bind] at hf
      · split at hs
        · rename_i _ _ _ hc
          cases hs
          right; right; refine ⟨?_, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;>
          · simp [natPrims63, natPrims, nat2] at hp
            obtain ⟨rfl, rfl⟩ := hp
            dsimp only at hf; split at hf
            · simp only [Option.bind, resultBounded_decV, ↓reduceIte, Option.some.injEq] at hf
              exact ⟨_, hf.symm⟩
            · simp [Option.bind] at hf
        · cases hs

theorem primTy_of (h : primEnvOk S = true) (hP : S.P.prim? = natPrims63) : PrimTy S := by
  intro c ar f As R hp hs vs r _ hf
  rw [hP] at hp
  rcases natPrims63_result hp hs hf with ⟨⟨m, rfl⟩, rfl⟩ | ⟨⟨b, rfl⟩, rfl⟩ | ⟨⟨b, rfl⟩, rfl⟩
  · exact .nat rfl
  · exact boolV_vt h b
  · exact decV_vt h b

end

theorem typeCheck_sound {F : Name → Option ConstantInfo} {comps : List Component}
    (h : typeCheck F comps = true) : ProgTy (sigOf F comps) ∧ PrimTy (sigOf F comps) := by
  simp only [typeCheck, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨?_, primTy_of h.2 rfl⟩
  intro c d hd
  have hd' : ((comps.flatten.find? (·.1 == c)).bind (·.2)) = some d := hd
  cases hf : comps.flatten.find? (·.1 == c) with
  | none => rw [hf] at hd'; cases hd'
  | some p =>
    rw [hf] at hd'
    have hmem := List.mem_of_find?_eq_some hf
    have := h.1 p hmem
    simp only [Option.bind_some] at hd'
    rw [hd'] at this
    exact checkDecl_sound this

/-- A successful run of a declaration of a program that type-checks is a successful run of
`evalDeclT`: the hypothesis `hTyped` of `erase_lcnf_correct` follows from `typeCheck`. -/
theorem evalDeclT_of_typeCheck {F : Name → Option ConstantInfo} {comps : List Component}
    {fuel : Nat} {f : Name} {v : Val} (h : typeCheck F comps = true)
    (hrun : evalDecl (progOfComps F comps) fuel f = .ok v) :
    evalDeclT F (progOfComps F comps) fuel f = .ok v :=
  evalDeclT_of_typed (S := sigOf F comps) (typeCheck_sound h).1 (typeCheck_sound h).2 hrun

end LcnfProof.Typed
