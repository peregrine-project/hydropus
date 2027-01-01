import Middle.E2E.EnvSteps

/-!
# The environment that `buildEnvQ` computes, in parts

`EnvSteps.lean` shows that a literal is an environment of a program (`LitAt`). A theorem on `buildEnvQ` needs more: that `buildEnvQ` gives this literal. This is
`BuiltAt`. Each head of the program has a theorem of its own, and the kernel evaluates only the step of this head, from the literal of the older declarations.

* `headB`: the head of a program with the step of `buildEnvQ`; it differs from `headQ` at a theorem. `buildEnvQ_head`: **one step of `buildEnvQ`**.
* `built_run`: a block; `built_thm`, `built_def`: a theorem or a definition. They are `litAt_run`, `litAt_thm`, `litAt_def` for `BuiltAt`.
* `#env_built x a b` proves `x.bm : BuiltAt 300 _ x.tlm x.atm` for `b ≤ m < a`, from `x.ba`, for the data of `addLits`.
* `#env_shared x m := y n` takes the environment of another program with the same older declarations.
-/

set_option autoImplicit false

namespace Middle.E2E.EnvSteps

open Lean Erasure EraseProof EraseProof.ProgModel EraseProof.ProgModel.Gen NaturalModel.E4.Gen Middle.FrontProg.EnvLit
open Middle.Prim (LitAt)

/-- **The first declaration or block of a program**, with the step of `buildEnvQ`. -/
def headB (k : Nat) : (P : List ConstantInfo) → Option (Head P)
  | .thmInfo v :: P' => some ⟨P', sigOfDecl (.thmInfo v), fun g => stepDecl k k g (.thmInfo v)⟩
  | P => headQ k P

/-- The program without its head. -/
def restB (k : Nat) (P : List ConstantInfo) : List ConstantInfo := (headB k P).elim P fun h => h.rest

/-- The step of the head. -/
def stepB (k : Nat) (P : List ConstantInfo) (g : GEnv (restB k P)) : Except String (GEnv P) :=
  match headB k P, (show GEnv ((headB k P).elim P fun h => h.rest) from g) with
  | none, _ => .error "no head"
  | some h, g => h.step g

theorem castStep_ok {R P Q : List ConstantInfo} {h : P = Q} {s : GEnv R → Except String (GEnv P)} {g : GEnv R} {g' : GEnv Q}
    (hs : castStep h s g = .ok g') : ∃ g₁, s g = .ok g₁ ∧ g' = ⟨g₁.ζ, g₁.E, g₁.B, h ▸ g₁.henv, g₁.hwf⟩ := by
  unfold castStep at hs
  split at hs
  · rename_i g₁ h₁
    exact ⟨g₁, h₁, by cases hs; rfl⟩
  · cases hs

/-- **One step of `buildEnvQ`.** -/
theorem buildEnvQ_head {k n : Nat} {P : List ConstantInfo} {h : Head P} {g : GEnv h.rest} {g' : GEnv P} (hh : headB k P = some h)
    (h₀ : buildEnvQ k n h.rest = .ok g) (h₁ : h.step g = .ok g') : buildEnvQ k (n + 1) P = .ok g' := by
  unfold buildEnvQ at h₀ ⊢
  unfold headB at hh
  split at hh
  · cases hh
    simp only [buildEnvW, h₀]
    exact h₁
  unfold headQ at hh
  split at hh
  · cases hh
  · rename_i rv rest _
    unfold buildEnvW
    split at hh
    · rename_i cvs iv P' hr hs
      split
      case h_2 hn => exact absurd hs (hn _ _ _ _)
      rename_i e
      rw [hs] at e
      cases e
      repeat' split at hh
      all_goals cases hh
      all_goals
        dsimp only at g h₀ h₁
        obtain ⟨g₁, h₂, rfl⟩ := castStep_ok h₁
        simp_all only [and_self, implies_true, dite_true, dite_false]
    · split at hh
      · cases hh
        dsimp only at g h₀ h₁
        obtain ⟨g₁, h₂, rfl⟩ := castStep_ok h₁
        split
        · grind
        · simp_all
      · cases hh
  · cases hh
    simp only [buildEnvW, h₀]
    exact h₁
  · grind
  · cases hh
    dsimp only at g h₀ h₁
    rw [buildEnvW, h₀]
    · exact h₁
    all_goals assumption

/-- **`buildEnvQ` gives the literal `L` for the program `P`**, at every fuel from `n` on. -/
structure BuiltAt (k n : Nat) (P : List ConstantInfo) (L : CLit) : Prop where
  lit : LitAt P L
  run : ∀ m, n ≤ m → buildEnvQ k m P = .ok (L.genv lit)

theorem builtAt_empty (k : Nat) : BuiltAt k 0 .nil emptyLit := ⟨litAt_empty, fun m _ => by cases m <;> rfl⟩

theorem builtAt_eq {k n : Nat} {P Q : List ConstantInfo} {L : CLit} (e : Q = P) (h : BuiltAt k n P L) : BuiltAt k n Q L := e ▸ h

theorem builtAt_same {k n : Nat} {P Q : List ConstantInfo} {L M : CLit} (e : Q = P) (e' : M = L) (h : BuiltAt k n P L) : BuiltAt k n Q M := e ▸ e' ▸ h

theorem builtAt_step {k n : Nat} {P : List ConstantInfo} {h : Head P} {g₀ : GEnv h.rest} {L : CLit} (hh : headB k P = some h)
    (h₀ : ∀ m, n ≤ m → buildEnvQ k m h.rest = .ok g₀) (hl : LitAt P L) (hs : h.step g₀ = .ok (L.genv hl)) : BuiltAt k (n + 1) P L := by
  refine ⟨hl, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  exact buildEnvQ_head hh (h₀ m (by omega)) hs

/-- **One block more**, compared with the literal `L`. -/
theorem built_run {k n : Nat} {P : List ConstantInfo} {L₀ L : CLit} (h₀ : BuiltAt k n (restB k P) L₀)
    (hr : (stepB k P (L₀.genv h₀.lit)).map (cMatch · L) = .ok true) : BuiltAt k (n + 1) P L := by
  obtain ⟨g, hs, hm⟩ := except_map_ok hr
  have hl : LitAt P L := cLit_props hm
  rw [GEnv.eq_cLit hm hl] at hs
  have h₁ := h₀.run
  generalize L₀.genv h₀.lit = g₀ at hs h₁
  clear h₀ hr
  unfold stepB at hs
  unfold restB at g₀ h₁
  revert g₀
  cases hh : headB k P with
  | none => intro g₀ hs _; cases hs
  | some h => intro g₀ hs h₁; exact builtAt_step hh h₁ hl hs

/-- An environment with the data of the literal `L` is that of `L`. -/
theorem genv_of_data {P : List ConstantInfo} {L : CLit} {g : GEnv P} (h1 : g.ζ = L.ζ) (h2 : HEq g.E L.E) (h3 : HEq g.B L.B) :
    ∃ hl : LitAt P L, g = L.genv hl := by
  obtain ⟨ζ, E, tab⟩ := L
  obtain ⟨ζ', E', B', henv, hwf⟩ := g
  cases h1
  cases h2
  cases h3
  exact ⟨⟨henv, hwf⟩, rfl⟩

/-- **One theorem more**: only the step is evaluated. -/
theorem built_thm {k n : Nat} {P : List ConstantInfo} {L : CLit} {v : TheoremVal} {t} (h₀ : BuiltAt k n P L)
    (hr : (stepDecl k k (L.genv h₀.lit) (.thmInfo v)).isOk = true) (ht : trIs k L h₀.lit.2 v.levelParams v.type t = true) :
    BuiltAt k (n + 1) (.thmInfo v :: P) (thmLit L v t) := by
  obtain ⟨hl, hs⟩ : ∃ hl : LitAt (.thmInfo v :: P) (thmLit L v t), stepDecl k k (L.genv h₀.lit) (.thmInfo v) = .ok ((thmLit L v t).genv hl) := by
    rcases hs : stepDecl k k (L.genv h₀.lit) (.thmInfo v) with _ | g
    · rw [hs] at hr; cases hr
    · unfold stepDecl at hs
      simp only at hs
      iterate 4 split at hs <;> [skip; cases hs]
      simp only [bind, Except.bind, CLit.genv] at hs
      split at hs <;> [cases hs; skip]
      rename_i x hx
      split at hs <;> [cases hs; skip]
      split at hs <;> [cases hs; skip]
      split at hs <;> [cases hs; skip]
      obtain ⟨_, htr⟩ := x
      obtain rfl := trIs_eq ht hx
      cases hs
      obtain ⟨hl, e⟩ := genv_of_data (L := thmLit L v _) (g := ⟨_, _, _, _, _⟩) rfl HEq.rfl (heq_of_eq (snocLit_B ..).symm)
      exact ⟨hl, congrArg _ e⟩
  exact builtAt_step rfl h₀.run hl hs

theorem trIs_some {L : CLit} {k : Nat} {h lps e t} (hs : trIs k L h lps e t = true) : ∃ ht, trAny L.E L.B h k k lps e = some ⟨t, ht⟩ := by
  unfold trIs at hs
  rcases hu : trAny L.E L.B h k k lps e with _ | ⟨u, hu'⟩ <;> rw [hu] at hs
  · cases hs
  · obtain rfl : u = t := eqE_sound hs
    exact ⟨hu', rfl⟩

theorem ok_of_toBool {ε α : Type} {x : Except ε α} (h : x.toBool = true) : ∃ a, x = .ok a := by
  rcases x with _ | a
  · cases h
  · exact ⟨a, rfl⟩

/-- **One theorem more, in four parts**: its names, the translations `t` and `e` of the statement and of the proof, and the typing of these two literals. -/
theorem built_thmOf {k n : Nat} {P : List ConstantInfo} {L : CLit} {v : TheoremVal} {t e} (h₀ : BuiltAt k n P L)
    (hn : ((findDecl P v.name).isNone && decide v.levelParams.Nodup && decide (v.all = [v.name]) && constsInB (fun c => c != v.name) v.value) = true)
    (ht : trIs k L h₀.lit.2 v.levelParams v.type t = true) (he : trIs k L h₀.lit.2 v.levelParams v.value e = true)
    (hs : SlowW.recSel (E := L.E) (ℓ := v.levelParams.length) k = SlowF.recF k)
    (hp : ((SlowF.recF k).checkAgainst h₀.lit.2 SlowF.ctxWF_nil t .prop ⟨_, .sortDF⟩).toBool = true)
    (hc : (SlowF.checkTypedP (SlowF.recF k) h₀.lit.2 SlowF.ctxWF_nil e t).toBool = true) : BuiltAt k (n + 1) (.thmInfo v :: P) (thmLit L v t) := by
  refine built_thm h₀ ?_ ht
  rw [← hs] at hp hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
  obtain ⟨_, ht'⟩ := trIs_some ht
  obtain ⟨_, he'⟩ := trIs_some he
  obtain ⟨⟨hp'⟩, hp⟩ := ok_of_toBool hp
  obtain ⟨⟨hc'⟩, hc⟩ := ok_of_toBool hc
  unfold stepDecl
  simp only [CLit.genv, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left h4, ht', he', orErr, hp, hc, chk, bind, Except.bind]
  rfl

/-- **One definition more**: only the step is evaluated. -/
theorem built_def {k n : Nat} {P : List ConstantInfo} {L : CLit} {v : DefinitionVal} {t e} (h₀ : BuiltAt k n P L)
    (hr : (stepDecl k k (L.genv h₀.lit) (.defnInfo v)).isOk = true)
    (ht : (trIs k L h₀.lit.2 v.levelParams v.type t && trIs k L h₀.lit.2 v.levelParams v.value e) = true) :
    BuiltAt k (n + 1) (.defnInfo v :: P) (defLit L v t e) := by
  obtain ⟨hl, hs⟩ : ∃ hl : LitAt (.defnInfo v :: P) (defLit L v t e), stepDecl k k (L.genv h₀.lit) (.defnInfo v) = .ok ((defLit L v t e).genv hl) := by
    rcases hs : stepDecl k k (L.genv h₀.lit) (.defnInfo v) with _ | g
    · rw [hs] at hr; cases hr
    · unfold stepDecl at hs
      simp only at hs
      iterate 4 split at hs <;> [skip; cases hs]
      simp only [bind, Except.bind, CLit.genv] at hs
      split at hs <;> [cases hs; skip]
      rename_i x hx
      split at hs <;> [cases hs; skip]
      rename_i y hy
      split at hs <;> [cases hs; skip]
      obtain ⟨_, htr⟩ := x
      obtain ⟨_, her⟩ := y
      rw [Bool.and_eq_true] at ht
      obtain rfl := trIs_eq ht.1 hx
      obtain rfl := trIs_eq ht.2 hy
      cases hs
      obtain ⟨hl, e⟩ := genv_of_data (L := defLit L v _ _) (g := ⟨_, _, _, _, _⟩) rfl HEq.rfl (heq_of_eq (snocLit_B ..).symm)
      exact ⟨hl, congrArg _ e⟩
  exact builtAt_step rfl h₀.run hl hs

open Lean Elab Command

/-- The number of heads of the program with the data `x` of `addLits`. -/
def headsOf (env : Environment) (x : Name) : Nat := Id.run do
  let mut t := 0
  while env.contains (x ++ .mkSimple s!"tl{t + 1}") do t := t + 1
  return t

/-- `#env_built x a b` proves `x.bm : BuiltAt 300 (t - m) x.tlm x.atm` for `b ≤ m < a`, from `x.ba`. `t` is the number of heads; for `a = t` it also adds `x.bt`. -/
elab "#env_built " x:ident a:num b:num : command => do
  let y := (← getCurrNamespace) ++ x.getId
  let t := headsOf (← getEnv) y
  let id := fun (s : String) (m : Nat) => Lean.mkIdent (x.getId ++ .mkSimple s!"{s}{m}")
  if a.getNat = t then
    let (P, L, h) := (id "tl" t, id "at" t, id "b" t)
    elabCommand (← `(theorem $h : BuiltAt 300 0 $P $L := builtAt_empty 300))
  for m in (List.range' b.getNat (a.getNat - b.getNat)).reverse do
    let (P₀, L₀, h₀, P, L, h, v) := (id "tl" (m + 1), id "at" (m + 1), id "b" (m + 1), id "tl" m, id "at" m, id "b" m, id "ci" m)
    let (hr, ht, t', e) := (id "bstep" m, id "btype" m, id "ty" m, id "val" m)
    let (n₀, n) := (quote (t - m - 1), quote (t - m))
    match ((← getEnv).find? (y ++ .mkSimple s!"ci{m}")).bind (·.type.constName?) with
    | some ``TheoremVal =>
      elabCommand (← `(theorem $hr : (stepDecl 300 300 (CLit.genv $L₀ (BuiltAt.lit $h₀)) (.thmInfo $v)).isOk = true := by kernel_rfl))
      elabCommand (← `(theorem $ht : trIs 300 $L₀ (And.right (BuiltAt.lit $h₀)) (ConstantVal.levelParams (TheoremVal.toConstantVal $v))
        (ConstantVal.type (TheoremVal.toConstantVal $v)) $t' = true := by kernel_rfl))
      elabCommand (← `(theorem $h : BuiltAt 300 $n $P $L := built_thm $h₀ $hr $ht))
    | some _ =>
      elabCommand (← `(theorem $hr : (stepDecl 300 300 (CLit.genv $L₀ (BuiltAt.lit $h₀)) (.defnInfo $v)).isOk = true := by kernel_rfl))
      elabCommand (← `(theorem $ht : (trIs 300 $L₀ (And.right (BuiltAt.lit $h₀)) (ConstantVal.levelParams (DefinitionVal.toConstantVal $v))
          (ConstantVal.type (DefinitionVal.toConstantVal $v)) $t' &&
        trIs 300 $L₀ (And.right (BuiltAt.lit $h₀)) (ConstantVal.levelParams (DefinitionVal.toConstantVal $v)) (DefinitionVal.value $v) $e) = true := by kernel_rfl))
      elabCommand (← `(theorem $h : BuiltAt 300 $n $P $L := built_def $h₀ $hr $ht))
    | none =>
      elabCommand (← `(theorem $ht : BuiltAt 300 $n₀ (restB 300 $P) $L₀ := builtAt_eq (P := $P₀) (by kernel_rfl) $h₀))
      elabCommand (← `(theorem $h : BuiltAt 300 $n $P $L := built_run $ht (by decide +kernel)))

/-- `#env_shared x m := y n` proves `x.bm` from `y.bn`, if the programs of `x` and `y` are the same without the first `m` and `n` heads. -/
elab "#env_shared " x:ident m:num " := " y:ident n:num : command => do
  let id := fun (x : TSyntax `ident) (s : String) (m : TSyntax `num) => Lean.mkIdent (x.getId ++ .mkSimple s!"{s}{m.getNat}")
  let t := quote (headsOf (← getEnv) ((← getCurrNamespace) ++ x.getId) - m.getNat)
  let (P, L, h, h₀) := (id x "tl" m, id x "at" m, id x "b" m, id y "b" n)
  elabCommand (← `(theorem $h : BuiltAt 300 $t $P $L := builtAt_same (by kernel_rfl) (by kernel_rfl) $h₀))

end Middle.E2E.EnvSteps
