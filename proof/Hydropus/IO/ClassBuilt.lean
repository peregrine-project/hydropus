import Hydropus.IO.CodePairWord
import Hydropus.IO.CodeWordData
import Middle.E2E.EnvBuilt

/-!
# The class from checks at the literal of the environment

`BuiltAt k n P L` (`EnvBuilt.lean`) says that `buildEnvQ` gives the literal `L` for the program `P`. So the checks of `inClassFun` and `inClassPair` after the
environment are checks at `L`, and each can be a theorem of its own; no one of them builds the environment again.

* `opsRangeAt`: the equations of a range of the table of operations.
* `ClassAt`: the checks that do not need the main term. `inClassFun_of_built`, `inClassPair_of_built`: **the class from the parts**.
* `#class_lits x := c` adds the data of `addLits` for the declarations of the model for `c`: the programs `x.tlm` without the first `m` heads, and their
  environments `x.atm`. Compiled code proposes them; the kernel checks them (`#env_built`, `#class_ops`, `#class_built`).
-/

set_option autoImplicit false

open Lean Erasure EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV EraseProof.ProgModel.Gen
open Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit Middle.E2E.EnvSteps Pipeline.Spec
open NaturalModel.E4.Gen
open NaturalModel.E4.Gen.Mach

namespace Hydropus.IO

/-- The equations of the `n` operations of the table from `i` on. -/
def opsRangeAt (i n k : Nat) {P : List ConstantInfo} (g : GEnv P) : Bool :=
  ((Middle.Word.opTable.drop i).take n).all fun e => e.run (opsFuels k) g.E g.hwf g.B

/-- A range from its first entry and the entries after it. -/
theorem opsRangeAt_cons {i n k : Nat} {P : List ConstantInfo} {g : GEnv P} (h₁ : opsRangeAt i 1 k g = true) (h₂ : opsRangeAt (i + 1) n k g = true) :
    opsRangeAt i n k g = true := by
  unfold opsRangeAt at *
  rw [List.all_eq_true] at *
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 he
  rcases j with _ | j
  · exact h₁ _ (List.mem_take_iff_getElem.2 ⟨0, by simp at hj ⊢; omega, rfl⟩)
  · refine h₂ _ (List.mem_take_iff_getElem.2 ⟨j, by simp at hj ⊢; omega, ?_⟩)
    simp [Nat.add_assoc, Nat.add_comm 1 j]

/-- The checks of the class that do not need the main term, at the environment `g`. The table of operations is in two parts. -/
structure ClassAt (k n : Nat) {P : List ConstantInfo} (g : GEnv P) : Prop where
  ax : (pre? g.E).isSome = true
  eq : eqB g.E g.B = true
  nat : Mach.natCtorsB P = true
  add : (g.B ``Nat.add).isSome = true
  binds : opsChk (fun g => natBindsB g.B && boolBindsB g.B) g = true
  ops₁ : opsRangeAt 0 n k g = true
  ops₂ : opsRangeAt n Middle.Word.opTable.length k g = true
  cmp : ((opsFuels k).any fun k => decOpB k k g.E g.hwf g.B) = true

theorem ClassAt.ops {k n : Nat} {P : List ConstantInfo} {g : GEnv P} (h : ClassAt k n g) : opsChk (opsKB k) g = true := by
  have hb := h.binds
  have h₁ := h.ops₁
  have h₂ := h.ops₂
  unfold opsRangeAt at h₁ h₂
  unfold opsChk at hb ⊢
  split at hb <;> [skip; cases hb]
  rw [Bool.and_eq_true] at hb ⊢
  refine ⟨hb.1, Bool.and_eq_true_iff.2 ⟨hb.2, Bool.and_eq_true_iff.2 ⟨?_, h.cmp⟩⟩⟩
  rw [← List.take_append_drop n Middle.Word.opTable, List.all_append]
  rw [List.drop_zero] at h₁
  rw [List.take_of_length_le (by simp)] at h₂
  exact Bool.and_eq_true_iff.2 ⟨h₁, h₂⟩

/-- The erased program is accepted. -/
def acceptedAt (P : List ConstantInfo) (Y : Name → Bool) (s : FrontSrc) : Bool := match acceptRunM Y P s.view s.cfg s.e with
  | .ok _ => true
  | .error _ => false

variable {k n j : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} {L : CLit}

/-- **`inClassFun` from checks at the literal.** -/
theorem inClassFun_of_built (hb : BuiltAt k j (classP v ns) L) (hj : j ≤ (classP v ns).length) (h : ClassAt k n (L.genv hb.lit : GEnv (classP v ns)))
    (hm : (fnTermAt (L.genv hb.lit : GEnv (classP v ns)) k k s.e).isSome = true) (hr : acceptedAt (classP v ns) (youngB L.B) s = true) :
    inClassFun k ns v s = true := by
  unfold inClassFun acceptFunM
  rw [hb.run _ hj]
  dsimp only
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h.ax
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hm
  have hr' : acceptedAt (classP v ns) (youngB (L.genv hb.lit : GEnv (classP v ns)).B) s = true := hr
  unfold acceptedAt at hr'
  split at hr' <;> [skip; cases hr']
  rename_i o ho
  simp only [hp, h.eq, h.nat, h.add, h.ops, hq, ho, ite_true]

/-- **`inClassPair` from checks at the literal.** -/
theorem inClassPair_of_built (hb : BuiltAt k j (classP v ns) L) (hj : j ≤ (classP v ns).length) (h : ClassAt k n (L.genv hb.lit : GEnv (classP v ns)))
    (hm : (pairTermAt (L.genv hb.lit : GEnv (classP v ns)) k k s.e).isSome = true) (hr : acceptedAt (classP v ns) (youngB L.B) s = true) :
    Pair.inClassPair k ns v s = true := by
  unfold Pair.inClassPair acceptPairM
  rw [hb.run _ hj]
  dsimp only
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h.ax
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hm
  have hr' : acceptedAt (classP v ns) (youngB (L.genv hb.lit : GEnv (classP v ns)).B) s = true := hr
  unfold acceptedAt at hr'
  split at hr' <;> [skip; cases hr']
  rename_i o ho
  simp only [hp, h.eq, h.nat, h.add, h.ops, hq, ho, ite_true]

/-- **`inClass`, the class for a closed number, from checks at the literal.** -/
theorem inClass_of_built (hb : BuiltAt k j (classP v ns) L) (hj : k < EraseProof.ProgModel.SlowW.wOff ∧ j ≤ (classP v ns).length)
    (h : ClassAt k n (L.genv hb.lit : GEnv (classP v ns)))
    (hm : (natTermAt (L.genv hb.lit : GEnv (classP v ns)) k k s.e).isSome = true) (hr : acceptedAt (classP v ns) (youngB L.B) s = true) :
    inClass k ns v s = true := by
  have hL : buildEnvL k (classP v ns).length (classP v ns) = .ok (L.genv hb.lit) := by
    unfold buildEnvL
    rw [ite_eq_right (by omega)]
    exact hb.run _ hj.2
  unfold inClass acceptK acceptAllM
  rw [hL]
  dsimp only
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h.ax
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hm
  have hr' : acceptedAt (classP v ns) (youngB (L.genv hb.lit : GEnv (classP v ns)).B) s = true := hr
  unfold acceptedAt at hr'
  split at hr' <;> [skip; cases hr']
  rename_i o ho
  simp only [hp, h.eq, h.nat, h.add, h.ops, hq, ho, ite_true]

/-! ## The commands for a program -/

namespace Instance

open Elab Command

open NaturalModel.E4.Gen.Mach GenMachTest in
/-- The declarations of the model for the constant `c`, as `#io_class` and `#io_pair` compute them. -/
def modelOf (c : TSyntax `ident) : CommandElabM (List ConstantInfo) := do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  -- the unfolding equations have to be in the environment before the view is taken
  discard <| liftTermElabM <| progM cn cfgM
  let s := (← liftCoreM <| (sourceOf {} (mkConst cn)).run').toUserSource.src
  let v := classView (Erasure.EnvView.ofEnvironment (← getEnv)) s
  let D := (classNames v s.cfg s.e).filterMap v.find?
  return classP (modelView D) (modelNames D)

/-- Adds the literals for the constant `c`. -/
elab "#class_lits " x:ident " := " c:ident : command => do
  let P ← modelOf c
  liftTermElabM <| addLits ((← getCurrNamespace) ++ x.getId) P

/-- The names `dE.s`, the program of the stored data `d.model`, and the environment of `dE.built`. -/
def classTerms (d : TSyntax `ident) : CommandElabM ((String → TSyntax `ident) × Term × Term) := do
  let id := fun (s : String) => mkIdent (d.getId.appendAfter "E" ++ .mkSimple s)
  let (D, L, h) := (mkIdent (d.getId ++ `model), id "at0", id "built")
  return (id, ← `(classP (modelView $D) (modelNames $D)), ← `(CLit.genv $L (BuiltAt.lit $h)))

/-- `#class_ops d`, after `dE.b0`: the literal is the environment of the data `d.model` (`dE.built`), and the last four operations of the table hold at it. Each entry is
a theorem of its own: the kernel evaluates one entry in seconds, but the four in one term for more than 20 minutes. -/
elab "#class_ops " d:ident : command => do
  let (id, P, g) ← classTerms d
  let t := quote (headsOf (← getEnv) ((← getCurrNamespace) ++ d.getId.appendAfter "E"))
  let (L, h, h₀, h₂, o₁, o₂, o₃, o₄) := (id "at0", id "built", id "b0", id "ops₂", id "op14", id "op15", id "op16", id "op17")
  elabCommand (← `(theorem $h : BuiltAt 300 $t $P $L := builtAt_eq (by kernel_rfl) $h₀))
  for (o, i) in [(o₁, 14), (o₂, 15), (o₃, 16), (o₄, 17)] do
    let i := quote i
    elabCommand (← `(theorem $o : opsRangeAt $i 1 300 $g = true := by decide +kernel))
  elabCommand (← `(theorem $h₂ : opsRangeAt 14 Middle.Word.opTable.length 300 $g = true :=
    opsRangeAt_cons $o₁ (opsRangeAt_cons $o₂ (opsRangeAt_cons $o₃ (opsRangeAt_cons $o₄ rfl)))))

/-- `#class_built d`, after `#class_ops d`: **the program with the stored data `d` is in the class**, `d_class_built : inClassFun …`; with `pair` it is `inClassPair`, and with
`nat`, for a closed number, `inClass`. -/
elab "#class_built " d:ident p:(&" pair")? q:(&" nat")? : command => do
  let (id, P, g) ← classTerms d
  let (D, U, h) := (mkIdent (d.getId ++ `model), mkIdent (d.getId.appendAfter "U"), mkIdent (d.getId.appendAfter "_class_built"))
  let s ← `(Middle.Inline.Hyd.Prep.UserSource.src $U)
  let (term, cls, of) ← if p.isSome then pure (← `(pairTermAt), ← `(Pair.inClassPair), ← `(inClassPair_of_built))
    else if q.isSome then pure (← `(natTermAt), ← `(inClass), ← `(inClass_of_built))
    else pure (← `(fnTermAt), ← `(inClassFun), ← `(inClassFun_of_built))
  let (L, hb, h₂, hm, hr, hc) := (id "at0", id "built", id "ops₂", id "main", id "runAt", id "classAt")
  elabCommand (← `(theorem $hm : ($term $g 300 300 (FrontSrc.e $s)).isSome = true := by decide +kernel))
  elabCommand (← `(theorem $hr : acceptedAt $P (youngB (CLit.B $L)) $s = true := by decide +kernel))
  elabCommand (← `(theorem $hc : ClassAt 300 14 $g := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, $h₂, by decide +kernel⟩))
  elabCommand (← `(theorem $h : $cls 300 (modelNames $D) (modelView $D) $s = true := $of $hb (by decide +kernel) $hc $hm $hr))

end Instance

end Hydropus.IO
