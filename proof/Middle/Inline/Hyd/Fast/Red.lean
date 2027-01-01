import Middle.Inline.Hyd.Fast.Box
import Middle.Inline.Hyd.Fast.Round

/-!
# Faster code for the guard of the optional λ□ passes

Each function here is equal to one of the route, and `@[csimp]` lets the compiler use it in every module that imports this one. The guard
`Middle.Red.boxOK` runs the checks before pass B, pass B, the λpure passes, their check and the inliner on each candidate program.

* `reachN` iterates a step as many times as the program has declarations; `reachNF` stops when a round adds nothing.
* The guard and the passes are compiled again, so that they use this and the functions of `Front.lean`, `Chain.lean`, `Box.lean` and `Round.lean`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof

namespace Middle.Inline.Hyd.Fast.Red

section
open Middle.InstSpec

theorem addNames_suffix (cs : List Kername) : ∀ S, ∃ r, addNames S cs = r ++ S := by
  induction cs with
  | nil => exact fun S => ⟨[], rfl⟩
  | cons c cs ih =>
    intro S
    unfold addNames
    rw [List.foldl_cons]
    split
    · exact ih S
    · obtain ⟨r, h⟩ := ih (c :: S)
      exact ⟨r ++ [c], by unfold addNames at h; rw [h]; simp⟩

theorem reachStep_suffix (L : GlobalDeclarations) (S : List Kername) : ∃ r, reachStep L S = r ++ S := by
  unfold reachStep
  suffices ∀ (l acc : List Kername), ∃ r, l.foldl (fun acc c => match bodyOf L c with
      | some b => addNames acc (constsOf b)
      | none => acc) acc = r ++ acc from this S S
  intro l
  induction l with
  | nil => exact fun acc => ⟨[], rfl⟩
  | cons a l ih =>
    intro acc
    rw [List.foldl_cons]
    split
    · rename_i b _
      obtain ⟨r, h⟩ := addNames_suffix (constsOf b) acc
      obtain ⟨r', h'⟩ := ih (r ++ acc)
      exact ⟨r' ++ r, by rw [h, h', List.append_assoc]⟩
    · exact ih acc

/-- `n` rounds of `reachStep`, or fewer if one adds nothing. -/
def reachNF (L : GlobalDeclarations) : Nat → List Kername → List Kername
  | 0, S => S
  | n + 1, S =>
    let S' := reachStep L S
    if S'.length = S.length then S else reachNF L n S'

theorem reachN_fix {L : GlobalDeclarations} {S : List Kername} (h : reachStep L S = S) : ∀ n, reachN L n S = S
  | 0 => rfl
  | n + 1 => by rw [reachN, h]; exact reachN_fix h n

@[csimp] theorem reachN_eq : @reachN = @reachNF := by
  funext L n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext S
    rw [reachNF, reachN]
    dsimp only
    split
    · rename_i h
      obtain ⟨r, hr⟩ := reachStep_suffix L S
      have h0 : reachStep L S = S := by
        rw [hr, List.length_append] at h
        rw [hr, List.length_eq_zero_iff.1 (by omega : r.length = 0), List.nil_append]
      rw [h0]
      exact reachN_fix h0 n
    · rw [ih]

def reachNames' := value_of% Middle.InstSpec.reachNames
@[csimp] theorem reachNames_eq : @Middle.InstSpec.reachNames = @reachNames' := rfl

end

/-! ### The program without the declarations that it does not reach

`reachStep` reads all bodies again in each round. `reachF` (`Box.lean`) reads each once and finds the same constants. -/

section
open LcnfProof.PassB LcnfProof.PassB5

mutual
theorem consts_eq : ∀ t : LBTerm, Middle.InstSpec.constsOf t = constsOf t
  | .const _ => rfl
  | .lambda _ b => by rw [Middle.InstSpec.constsOf, constsOf, consts_eq b]
  | .letIn _ v b => by rw [Middle.InstSpec.constsOf, constsOf, consts_eq v, consts_eq b]
  | .app f a => by rw [Middle.InstSpec.constsOf, constsOf, consts_eq f, consts_eq a]
  | .construct _ _ as => by rw [Middle.InstSpec.constsOf, constsOf, constsL_eq as]
  | .case _ d bs => by rw [Middle.InstSpec.constsOf, constsOf, consts_eq d, constsB_eq bs]
  | .proj _ d => by rw [Middle.InstSpec.constsOf, constsOf, consts_eq d]
  | .fix ds _ => by rw [Middle.InstSpec.constsOf, constsOf, constsD_eq ds]
  | .box => rfl
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .prim _ => rfl
theorem constsL_eq : ∀ l : List LBTerm, Middle.InstSpec.constsOfL l = constsOfL l
  | [] => rfl
  | a :: l => by rw [Middle.InstSpec.constsOfL, constsOfL, consts_eq a, constsL_eq l]
theorem constsB_eq : ∀ l : List (List BinderName × LBTerm), Middle.InstSpec.constsOfB l = constsOfB l
  | [] => rfl
  | (_, a) :: l => by rw [Middle.InstSpec.constsOfB, constsOfB, consts_eq a, constsB_eq l]
theorem constsD_eq : ∀ l : List (@FixDef LBTerm), Middle.InstSpec.constsOfD l = constsOfD l
  | [] => rfl
  | ⟨_, a, _⟩ :: l => by rw [Middle.InstSpec.constsOfD, constsOfD, consts_eq a, constsD_eq l]
end

theorem declared_iff {S : List Kername} {c : Kername} : Middle.InstSpec.declared (Middle.InstSpec.nameEnv S) c = true ↔ c ∈ S := by
  refine ⟨Middle.InstSpec.declared_nameEnv, fun h => ?_⟩
  unfold Middle.InstSpec.declared Middle.InstSpec.nameEnv
  rw [List.find?_isSome]
  exact ⟨_, List.mem_map_of_mem h, by simp⟩

theorem mem_addNames {x : Kername} : ∀ (cs S : List Kername), x ∈ Middle.InstSpec.addNames S cs ↔ x ∈ S ∨ x ∈ cs
  | [], S => by simp [Middle.InstSpec.addNames]
  | c :: cs, S => by
    have ih := mem_addNames (x := x) cs
    unfold Middle.InstSpec.addNames at ih ⊢
    rw [List.foldl_cons, ih]
    split
    · rename_i h
      have := declared_iff.1 h
      grind
    · grind

theorem mem_step {L : GlobalDeclarations} {x : Kername} (S : List Kername) :
    x ∈ Middle.InstSpec.reachStep L S ↔ x ∈ S ∨ ∃ c ∈ S, x ∈ refsOf L c := by
  unfold Middle.InstSpec.reachStep
  suffices ∀ l acc : List Kername, x ∈ l.foldl (fun acc c => match Middle.InstSpec.bodyOf L c with
      | some b => Middle.InstSpec.addNames acc (Middle.InstSpec.constsOf b)
      | none => acc) acc ↔ x ∈ acc ∨ ∃ c ∈ l, x ∈ refsOf L c from this S S
  intro l
  induction l with
  | nil => simp
  | cons c l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    have h : (x ∈ match Middle.InstSpec.bodyOf L c with
        | some b => Middle.InstSpec.addNames acc (Middle.InstSpec.constsOf b)
        | none => acc) ↔ x ∈ acc ∨ x ∈ refsOf L c := by
      unfold Middle.InstSpec.bodyOf refsOf
      rcases lookupConst L c with _ | ⟨_ | b⟩
      · simp
      · simp
      · simp [mem_addNames, consts_eq]
    rw [h]
    simp [or_assoc]

theorem mem_reachN {L : GlobalDeclarations} {x : Kername} : ∀ (n : Nat) (S S' : List Kername), (∀ y, y ∈ S ↔ y ∈ S') →
    (x ∈ Middle.InstSpec.reachN L n S ↔ x ∈ iter L n S')
  | 0, _, _, h => h x
  | n + 1, S, S', h => by
    rw [Middle.InstSpec.reachN, iter_succ']
    refine mem_reachN n _ _ fun y => ?_
    rw [mem_step, mem_reachStep, h]
    simp only [h]

theorem mem_reachNames {p : Pipeline.Spec.LProg} {x : Kername} : x ∈ Middle.InstSpec.reachNames p ↔ x ∈ reachable p.1 p.2 := by
  unfold Middle.InstSpec.reachNames reachable
  dsimp only
  rw [foldl_range_eq_iter]
  refine mem_reachN _ _ _ fun y => ?_
  rw [mem_addNames, consts_eq]
  exact (mem_foldl_addNew (constsOf p.2) List.nil y).symm

/-- `pruneProgram` with the set of the constants that `reachF` finds. -/
def pruneProgram' (p : Pipeline.Spec.LProg) : Pipeline.Spec.LProg :=
  let S := Std.HashSet.ofList (reachable p.1 p.2)
  (p.1.filter fun e => match e.2 with
    | .inductiveDecl _ => true
    | .constantDecl _ => S.contains e.1, p.2)

@[csimp] theorem pruneProgram_eq : @Middle.InstSpec.pruneProgram = @pruneProgram' := by
  funext p
  unfold Middle.InstSpec.pruneProgram pruneProgram' Middle.InstSpec.pruneEnv
  dsimp only
  congr 1
  refine List.filter_congr fun e _ => ?_
  unfold Middle.InstSpec.keepDecl
  obtain ⟨k, _ | _⟩ := e
  · dsimp only
    rw [Bool.eq_iff_iff, declared_iff, mem_reachNames, Std.HashSet.contains_ofList, List.contains_iff_mem]
  · rfl

end

/-! ## The guard and the passes -/

section
open Middle.Red

def passBCompile' := value_of% Pipeline.Spec.passBCompile
@[csimp] theorem passBCompile_eq : @Pipeline.Spec.passBCompile = @passBCompile' := rfl

def boxSize' := value_of% Middle.Red.boxSize
@[csimp] theorem boxSize_eq : @boxSize = @boxSize' := rfl

def backOK' := value_of% Middle.Red.backOK
@[csimp] theorem backOK_eq : @backOK = @backOK' := rfl

def backPaths' := value_of% Middle.Red.backPaths
@[csimp] theorem backPaths_eq : @backPaths = @backPaths' := rfl

def pathsOK' := value_of% Middle.Red.pathsOK
@[csimp] theorem pathsOK_eq : @pathsOK = @pathsOK' := rfl

def boxOK' := value_of% Middle.Red.boxOK
@[csimp] theorem boxOK_eq : @boxOK = @boxOK' := rfl

def orElseOf' := value_of% Middle.Red.orElseOf
@[csimp] theorem orElseOf_eq : @orElseOf = @orElseOf' := rfl

def orElse' := value_of% Middle.Red.orElse
@[csimp] theorem orElse_eq : @orElse = @orElse' := rfl

def instStep' := value_of% Middle.Red.instStep
@[csimp] theorem instStep_eq : @instStep = @instStep' := rfl

def reachOK' := value_of% Middle.One.reachOK
@[csimp] theorem reachOK_eq : @Middle.One.reachOK = @reachOK' := rfl

def pruneC' := value_of% Middle.One.pruneC
@[csimp] theorem pruneC_eq : @Middle.One.pruneC = @pruneC' := rfl

def orSmaller' := value_of% Middle.Red.orSmaller
@[csimp] theorem orSmaller_eq : @orSmaller = @orSmaller' := rfl

def oneStep' := value_of% Middle.Red.oneStep
@[csimp] theorem oneStep_eq : @oneStep = @oneStep' := rfl

def fcStep' := value_of% Middle.Red.fcStep
@[csimp] theorem fcStep_eq : @fcStep = @fcStep' := rfl

def optBoxK' := value_of% Middle.Red.optBoxK
@[csimp] theorem optBoxK_eq : @optBoxK = @optBoxK' := rfl

/-- `optBox` is inlined, and its stored code calls the `optBoxK` from before `optBoxK_eq`. So it has an equation of its own. -/
def optBox' (o : BoxOpts) (n : Nat) (q₀ : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  optBoxK Middle.LBoxNat.natKeep o n q₀
@[csimp] theorem optBox_eq : @optBox = @optBox' := rfl

def boxRun' := value_of% Middle.Red.boxRun
@[csimp] theorem boxRun_eq : @boxRun = @boxRun' := rfl

end

end Middle.Inline.Hyd.Fast.Red
