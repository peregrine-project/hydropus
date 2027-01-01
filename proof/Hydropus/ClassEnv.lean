import EraseProof.MachineEnv.EnvBuildD
import EraseProof.MachineEnv.SlowC
import Hydropus.CorrectTotalRn
import Hydropus.Decode

/-!
# A builder of the typed environment that chooses the checker for each declaration

The class builds a typed environment of the declarations with one parameter of the type checker for all of them (`buildEnvQ`). A small
one refuses hard declarations, and a large one spends its whole budget at each comparison that fails. `buildEnvC` tries a list of parameters
at each declaration, among them the checker with shared comparisons that the command uses for the operations (`SlowC.recC`).

A checked environment `GEnv P` has the proofs that it is one, so no theorem depends on the builder. `accept` is the class at a given
environment, and `accept_correct` is `runs_of_acceptAllM_std` for it.

`buildEnvM` is the builder in a monad: in `Id` it is `buildEnvC`; in `IO` it shows the time of each declaration.
-/

set_option autoImplicit false

open Lean Erasure EraseProof
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open EraseProof.ProgModel.SlowC (recSelC cOff)
open EraseProof.ProgModel.SlowW (wOff)
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach

namespace Hydropus

universe u

/-! ## The builder -/

/-- The parameter of the parts that do not know `recC`: the translation, and the inductive blocks. -/
def oldParam (k : Nat) : Nat := if k < cOff then k else wOff + 30000

/-- From here on a parameter `dOff + f` stands for the step of the driver with lazy unfolding, at the fuel `f` (`MachineEnv.Lazy.stepDeclD`). Lean's proofs of
the equations of `WellFounded.fix` need it. -/
def dOff : Nat := 2 ^ 24

/-- `stepDecl` with the checker `recSelC k`, or with lazy unfolding from `dOff` on. -/
def stepDeclC (k : Nat) {P : List ConstantInfo} (g : GEnv P) (ci : ConstantInfo) : Except String (GEnv (ci :: P)) :=
  if dOff ≤ k then MachineEnv.Lazy.stepDeclD g ci (k - dOff) else
  let j := oldParam k
  match ci with
  | .axiomInfo v => stepDecl j j g (.axiomInfo v)
  | .defnInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if hs : safeB v.safety = true then
    if ha : v.name ∈ v.all then do
      let ⟨t, ht⟩ ← orErr s!"definition {v.name}: type not translated" (trAny g.E g.B g.hwf j j v.levelParams v.type)
      let ⟨e, he⟩ ← orErr s!"definition {v.name}: value not translated" (trAny g.E g.B g.hwf j j v.levelParams v.value)
      let ⟨hd⟩ ← chk s!"definition {v.name}: not typed" (checkDef (recSelC k) g.hwf t e)
      pure ⟨_, _, _, .defn g.henv (Option.isNone_iff_eq_none.mp hf) hn (safe_of_B hs) ha ht he, .snoc g.hwf (.def hd.1 hd.2)⟩
    else .error s!"definition {v.name}: not in its own block (all)"
    else .error s!"definition {v.name}: not safe"
    else .error s!"definition {v.name}: level parameters"
    else .error s!"definition {v.name}: name not fresh"
  | .thmInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if ha : v.all = v.name :: .nil then
    if hc : constsInB (fun c => c != v.name) v.value = true then do
      let ⟨t, ht⟩ ← orErr s!"theorem {v.name}: statement not translated" (trAny g.E g.B g.hwf j j v.levelParams v.type)
      let ⟨hp⟩ ← chk s!"theorem {v.name}: statement not a proposition"
        ((recSelC k).checkAgainst g.hwf ctxWF_nil t .prop ⟨_, .sortDF⟩)
      let ⟨e, _⟩ ← orErr s!"theorem {v.name}: proof not translated" (trAny g.E g.B g.hwf j j v.levelParams v.value)
      let ⟨hpf⟩ ← chk s!"theorem {v.name}: proof not typed" (checkTypedP (recSelC k) g.hwf ctxWF_nil e t)
      pure ⟨_, _, _, .thm g.henv (Option.isNone_iff_eq_none.mp hf) hn ha (constsIn_of_B (fun c h => by simpa using h) hc) ht hp,
        .snoc g.hwf (.«opaque» hpf ⟨_, hp⟩)⟩
    else .error s!"theorem {v.name}: proof names the theorem"
    else .error s!"theorem {v.name}: all"
    else .error s!"theorem {v.name}: level parameters"
    else .error s!"theorem {v.name}: name not fresh"
  | .opaqueInfo v => stepDecl j j g (.opaqueInfo v)
  | .quotInfo v => stepDecl j j g (.quotInfo v)
  | .inductInfo v => stepDecl j j g (.inductInfo v)
  | .ctorInfo v => stepDecl j j g (.ctorInfo v)
  | .recInfo v => stepDecl j j g (.recInfo v)

/-- The environment of equal declarations. Its data does not change. -/
def castG {P P' : List ConstantInfo} (h : P = P') (g : GEnv P) : GEnv P' := ⟨g.ζ, g.E, g.B, h ▸ g.henv, g.hwf⟩

/-- One step for the block at the head of the declarations, with the checks of `buildEnvQ`. -/
def stepBlockAt (k : Nat) {P : List ConstantInfo} (g : GEnv P) (d : BlockData) :
    Except String (GEnv (.recInfo d.rv :: (d.cvs.map .ctorInfo ++ .inductInfo d.iv :: P))) :=
  if hN : d.iv.name = ``Nat ∧ d.cvs.length = 2 then
    match stepNat k g d hN.2 with
    | .ok g' => .ok (castG (by rw [natDecls_eq d hN.2]; simp) g')
    | .error e => .error e
  else match classicalBlock? d.iv.name with
    | some ⟨ι, I⟩ =>
      if h : ι.nsorts = 1 ∧ ∀ s, ι.nctors s = d.cvs.length then
        match stepAt d k g (I g.ζ) h.1 h.2 with
        | .ok g' => .ok (castG (by rw [blockDecls_eq d h.1 h.2]; simp) g')
        | .error e => .error e
      else .error s!"block {d.iv.name}: not that of ClassicalEnv.E"
    | none => match stepBlock k g d with
      | .ok g' => .ok (castG (by rw [decls_eq d]; simp) g')
      | .error e => .error e

section builder
variable {m : Type → Type} [Monad m] (run : {α : Type} → Name → (Nat → Except String α) → m (Except String α))

/-- `buildEnvQ`, where `run` chooses the parameter of each step. -/
def buildEnvM : (fuel : Nat) → (P : List ConstantInfo) → m (Except String (GEnv P))
  | _, .nil => pure (.ok ⟨_, _, _, .nil, .nil⟩)
  | 0, _ :: _ => pure (.error "fuel")
  | fuel + 1, .recInfo rv :: rest =>
    match splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: P'), hr⟩ => do
      match ← buildEnvM fuel P' with
      | .ok g => match ← run iv.name fun k => stepBlockAt (oldParam k) g ⟨iv, cvs, rv⟩ with
        | .ok g' => pure (.ok (castG (by rw [hr]) g'))
        | .error e => pure (.error e)
      | .error e => pure (.error e)
    | _ => match NaturalModel.E4.Gen.splitBlock (.recInfo rv :: rest) with
      | some ⟨(d :: S, P'), hr⟩ => do
        match ← buildEnvM fuel P' with
        | .ok g => match ← run d.iv.name fun k => stepMut (oldParam k) g d (d :: S) with
          | .ok g' => pure (.ok (castG (hr _ _) g'))
          | .error e => pure (.error e)
        | .error e => pure (.error e)
      | _ => pure (.error s!"recursor {rv.name}: not a block")
  | fuel + 1, .quotInfo qi :: .quotInfo ql :: .quotInfo qm :: .quotInfo qt :: P' => do
    match ← buildEnvM fuel P' with
    | .ok g => run ``Quot fun k => stepQuotE (oldParam k) g qi ql qm qt
    | .error e => pure (.error e)
  | fuel + 1, ci :: P' => do
    match ← buildEnvM fuel P' with
    | .ok g => run ci.name fun k => stepDeclC k g ci
    | .error e => pure (.error e)

end builder

/-- The first parameter at which a step succeeds; else the last refusal. -/
def firstOk {α : Type} (f : Nat → Except String α) : List Nat → Except String α
  | .nil => .error "no parameter is left"
  | k :: .nil => f k
  | k :: ks => match f k with
    | .ok a => .ok a
    | .error _ => firstOk f ks

/-- The parameters that are tried at each declaration: lazy unfolding first, then the checker with shared comparisons, and small budgets before large ones. The fuels
of the lazy step are those of the driver (`driverFuels`): at 10000 a declaration on `Char` needs more than 10 GB. Only the lazy step has compact numerals: the checker
with shared comparisons does not end in 27 s at `Char.ofNatAux`, which every program with a string or a character has, and the lazy step takes 1 s. On feature programs
without characters this order takes 0.5 to 0.9 of the time of the other one. -/
def stepParams : List Nat := (dOff + 300) :: (cOff + 3000) :: (wOff + 30000) :: (cOff + 30000) :: (dOff + 3000) :: .nil

/-- **The typed environment of the declarations `P`**, with the parameters `ks` tried at each declaration. -/
def buildEnvC (ks : List Nat) (P : List ConstantInfo) : Except String (GEnv P) :=
  Id.run (buildEnvM (m := Id) (fun _ f => firstOk f ks) P.length P)

/-- `buildEnvC` with a line for each step of at least `ms` milliseconds. -/
def buildEnvIO (ms : Nat) (ks : List Nat) (P : List ConstantInfo) : IO (Except String (GEnv P)) :=
  buildEnvM (m := IO) (fun {α} n f => do
    let rec go : List Nat → IO (Except String α)
      | .nil => pure (.error "no parameter is left")
      | k :: ks => do
        let t ← IO.monoMsNow
        let r := f k
        let e := match r with | .ok _ => "ok" | .error m => m
        let d := (← IO.monoMsNow) - t
        if d ≥ ms then IO.eprintln s!"  {n} at {k}: {e} | {d} ms"
        match r with
        | .ok a => pure (.ok a)
        | .error m => if ks.isEmpty then pure (.error m) else go ks
    go ks) P.length P

/-! ## The class at a given environment -/

section
open Metalean (EnvWF Env Sigs Head Defeq)
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.E4 NaturalModel.Struct3
open NaturalModel.Tower.Cmp (axOK_classical towerModels_of_axOK)

/-- **The class at the environment `g`**: the checks of `acceptAllM` after the environment is built. `k`: the parameter of the checks of
the operations; `oldParam k`: that of the main term; `m`: the bound on literals. -/
def accept (m k : Nat) {P : List ConstantInfo} (g : GEnv P) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Except String (GlobalDeclarations × LBTerm) :=
  match pre? g.E with
  | none => .error "axioms"
  | some _ => if eqB g.E g.B then if natCtorsB P then if (g.B ``Nat.add).isSome then if opsChk (opsKB k) g then
      match natTermAt g (oldParam k) (oldParam k) e with
      | none => .error "main term"
      | some _ => match acceptRunL m (youngB g.B) P view cfg e with
        | .error m => .error s!"erased program: {m}"
        | .ok o => .ok o.1
    else .error "kernel operations" else .error "Nat.add" else .error "constructors of Nat" else .error "Eq"

/-- **`runs_of_acceptAllM_std` for a given environment**, with the same proof: it uses of the environment only what each `GEnv P` has. -/
theorem runs_of_accept {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {m k : Nat} {P : List ConstantInfo}
    {g : GEnv P} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : LBTerm}
    (h : accept m k g view cfg e = .ok (lenv, tb)) :
    (∃ decls, runM view cfg e = some (decls, lenv, tb)) ∧ ∃ n : ℕ, EvM lenv tb (AsmNat.enc n) ∧ KernelNatStd.{u} P e n := by
  unfold accept at h
  split at h
  · cases h
  rename_i p _
  split at h
  case isFalse => cases h
  rename_i hQ
  split at h
  case isFalse => cases h
  rename_i hct
  split at h
  case isFalse => cases h
  rename_i had
  split at h
  case isFalse => cases h
  rename_i hck
  split at h
  · cases h
  rename_i q _
  split at h
  · cases h
  rename_i o _
  simp only [Except.ok.injEq] at h
  obtain ⟨o, ho⟩ := o
  subst h
  obtain ⟨decls, ds, lu, ub, S₀, sws, hrun, hsub, EU, hub, hcl, h3, h4, h5⟩ := ho
  have S : StdEnv P g.E g.B q.1.1 := ⟨g.henv, g.hwf, eqOK_of_B hQ, axOK_classical.of_forall p.1 p.2, q.2.1, q.2.2.1,
    opsChk_snd (fun h => opsK_of_B g h) hck⟩
  have key : ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}, StdEnv P E B ηN →
      ∀ {t : Metalean.Expr ζ 0 0}, TrM E B .nil .nil .nil e t → E[.nil] ⊢ t : mN ηN →
      ∃ n : ℕ, EvM lenv tb (AsmNat.enc n) ∧
        (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ (∀ j : ℕ, ProvEq E ηN t j → j = n) ∧
          ∃ N : NaturalModel.Tower.Cmp.SetModelOf.{u} E, N.val t = N.val (natLitM ηN n) := by
    intro ζ E B ηN S' t ht hty
    have had' : (B ``Nat.add).isSome = true := by
      have hmem := g.henv.bound (c := ``Nat.add) (by intro h0; rw [h0] at had; cases had)
      cases hf : findDecl P ``Nat.add with
      | none => exact absurd hmem (not_mem_of_findDecl_none hf)
      | some ci =>
        obtain ⟨b, hb, -⟩ := S'.prog.lookup S'.wf hf
        rw [hb]; rfl
    exact program_value_model hm hi EU S'.prog S'.wf S'.eq (towerModels_of_axOK hm hi S'.ax S'.wf) S'.nat S'.block hct S'.ops had' hsub
      h3 h4 ht hty hub hcl (youngB_eq g.henv S'.prog ▸ h5)
  obtain ⟨n, hn, -⟩ := key S q.2.2.2.1 q.2.2.2.2
  refine ⟨⟨decls, hrun⟩, n, hn, ⟨g.ζ, g.E, g.B, q.1.1, q.1.2, S, q.2.2.2.1, q.2.2.2.2⟩, fun {ζ E B ηN} S' j hj => ?_,
    fun {ζ E B ηN} S' {t} ht hty => ?_⟩
  · obtain ⟨t, ht, hty, hj⟩ := hj
    obtain ⟨n', hn', h6, h7, _⟩ := key S' ht hty
    obtain rfl : n' = n := AsmNat.enc_injective (AsmNat.LBEvalD.deterministic hn'.toD hn.toD)
    exact hj.elim (h6 j) (h7 j)
  · obtain ⟨n', hn', _, _, h8⟩ := key S' ht hty
    obtain rfl : n' = n := AsmNat.enc_injective (AsmNat.LBEvalD.deterministic hn'.toD hn.toD)
    exact h8

end

end Hydropus
