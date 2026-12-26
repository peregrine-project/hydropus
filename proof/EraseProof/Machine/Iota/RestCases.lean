import EraseProof.Machine.Iota.SimMA6
import EraseProof.Machine.SimMARest
import EraseProof.Machine.EtaTotal

/-!
# `EtaTotal` from `ProgEnv` and a condition on `casesOn`

`EtaTotal σ` says that the declared type of every special head shows at least as many leading
Π-binders as the head's arity, so that short spines have an η-expansion. `ProgEnv` fixes the
syntactic Π-telescopes of constructors (`IndBlock.ctorType`), recursors (`IndBlock.recrType`) and of
`Quot.mk`, `Quot.lift` (`QuotShape`), so the condition holds at those heads
(`arity_le_piCount_of_progEnv`). A head recognized as `casesOn` is a definition, whose type
`ProgEnv` relates to Metalean's only through `TrM`, without a syntactic shape; there the condition
is the hypothesis `EtaTotalCases`. `etaTotal_of_progEnv` combines the two.

Counterpart: none (MetaRocq has no short spines in its source evaluation).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

/-- `peelForalls` succeeds only below the number of leading Π-binders. -/
theorem le_piCount_of_peel : ∀ (k : Nat) (e b : Lean.Expr), peelForalls k e = some b →
    k ≤ piCount e
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, e, b, h => by
    have hnone : ∀ j, (fun o : Option Lean.Expr => o.bind fun e =>
        if e.isForall then some e.bindingBody! else none)^[j] none = none := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply]; exact ih
    unfold peelForalls at h
    rw [Function.iterate_succ_apply] at h
    simp only [Option.bind_some] at h
    split at h
    · rename_i hf
      cases e with
      | forallE n d body bi =>
        have := le_piCount_of_peel k body b h
        simp only [piCount]; omega
      | _ => simp [Lean.Expr.isForall] at hf
    · rw [hnone] at h; cases h

/-- The arity of a constructor, recursor or evaluated quotient head of an environment with
`ProgEnv` is at most the number of leading Π-binders of its declared type. -/
structure ArityTyped (ci : ConstantInfo) : Prop where
  ctor : ∀ cv, ci = .ctorInfo cv → cv.numParams + cv.numFields ≤ piCount cv.type
  recr : ∀ rv, ci = .recInfo rv →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ piCount rv.type
  quot : ∀ qv ar, ci = .quotInfo qv → quotEvalArity qv.kind = some ar → ar ≤ piCount qv.type

theorem arityTyped_other {ci : ConstantInfo}
    (h1 : ∀ cv, ci ≠ .ctorInfo cv) (h2 : ∀ rv, ci ≠ .recInfo rv) (h3 : ∀ qv, ci ≠ .quotInfo qv) :
    ArityTyped ci :=
  ⟨fun cv h => absurd h (h1 cv), fun rv h => absurd h (h2 rv), fun qv _ h => absurd h (h3 qv)⟩

/-- **The Π-telescopes `ProgEnv` fixes.** -/
theorem arity_le_piCount_of_progEnv {P : List ConstantInfo} {ζ : Metalean.Sigs}
    {E : Metalean.Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) : ∀ ci ∈ P, ArityTyped ci := by
  induction henv with
  | nil => intro ci h; cases h
  | «axiom» _ _ _ _ _ ih =>
    intro ci h
    rcases List.mem_cons.mp h with rfl | h
    · exact arityTyped_other (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    · exact ih ci h
  | defn _ _ _ _ _ _ _ ih =>
    intro ci h
    rcases List.mem_cons.mp h with rfl | h
    · exact arityTyped_other (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    · exact ih ci h
  | thm _ _ _ _ _ _ _ ih =>
    intro ci h
    rcases List.mem_cons.mp h with rfl | h
    · exact arityTyped_other (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    · exact ih ci h
  | «opaque» _ _ _ _ _ _ _ _ ih =>
    intro ci h
    rcases List.mem_cons.mp h with rfl | h
    · exact arityTyped_other (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    · exact ih ci h
  | @induct _ _ _ _ ι I B' lps Is Cs Rs orders _ _ _ _ _ hblk _ ih =>
    intro ci h
    rcases List.mem_append.mp h with h | h
    · unfold IndBlock.decls at h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp h
          refine ⟨fun _ h => (by cases h), fun rv h => ?_, fun _ _ h => (by cases h)⟩
          cases h
          obtain ⟨-, -, -, -, -, -, hp, hm, hmin, hi⟩ := hblk.recr s
          have := le_piCount_of_peel _ _ _ (hblk.recrType s)
          rw [hp, hm, hmin, hi, ← CasesWhred.fin_sum_eq]
          simpa [Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd,
            Metalean.IndSig.motivesEnd] using this
        · obtain ⟨l, hl, hci⟩ := List.mem_flatten.mp h
          obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hl
          obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hci
          refine ⟨fun cv h => ?_, fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
          cases h
          obtain ⟨body, idx, hpeel, -⟩ := hblk.ctorType s c
          obtain ⟨-, -, -, -, hp, -⟩ := hblk.ctor s c
          rw [hp]
          exact le_piCount_of_peel _ _ _ hpeel
      · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp h
        exact arityTyped_other (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)
    · exact ih ci h
  | @quot _ _ _ _ _ qs _ _ _ _ _ _ _ hq ih =>
    intro ci h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp h
      refine ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun qv ar h har => ?_⟩
      cases h
      obtain ⟨-, -, hsh⟩ := hq _ (List.mem_reverse.mp hq')
      rcases hsh with ⟨-, hk, -⟩ | ⟨-, hk, hp⟩ | ⟨-, hk, hp⟩ | ⟨-, hk⟩
      · rw [hk] at har; cases har
      · rw [hk] at har; cases har
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
        exact le_piCount_of_peel _ _ _ hb
      · rw [hk] at har; cases har
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
        exact le_piCount_of_peel _ _ _ hb
      · rw [hk] at har; cases har
    · exact ih ci h

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- `RestAltM` at a head recognized as `casesOn` whose declared type shows fewer Π-binders than
its arity. -/
def RestAltCasesM (σ : EvalEnv) (alt : Lean.Expr) : Prop :=
  RestAltM σ alt ∧ ∃ c' us' bs ci iv, alt = mkAppN (.const c' us') (bs : List Lean.Expr).toArray ∧
    findDecl σ.decls c' = some ci ∧ σ.casesOn? c' = some iv ∧ piCount ci.type < casesArity iv

/-- **Under `ProgEnv`, `RestAltM` has a `casesOn` head.** -/
theorem restAltCasesM_of (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {alt : Lean.Expr}
    (h : RestAltM σ alt) : RestAltCasesM σ alt := by
  refine ⟨h, ?_⟩
  obtain ⟨c', us', bs, ar, rfl, har, hlt, hnone⟩ := h
  obtain ⟨ci, hci⟩ := findDecl_of_specialArity har
  have hP := SrcDefeq.findDecl_sub hsub hci
  have hAT := arity_le_piCount_of_progEnv henv ci (findDecl_eq_some hP).1
  have hpi : ¬ ar ≤ piCount ci.type := fun hle => by
    have := etaSpine?_isSome (us := us') hci har hlt hle
    rw [hnone] at this
    cases this
  have har' := har
  unfold specialArity at har'
  rw [hci] at har'
  split at har'
  · rename_i cv hcv
    cases hcv
    cases har'
    exact absurd (hAT.ctor cv rfl) hpi
  · rename_i qv hqv
    cases hqv
    exact absurd (hAT.quot qv ar rfl har') hpi
  · rename_i rv hrv
    cases hrv
    cases har'
    exact absurd (hAT.recr rv rfl) hpi
  · obtain ⟨iv, hiv, rfl⟩ := Option.map_eq_some_iff.mp har'
    exact ⟨c', us', bs, ci, iv, rfl, hci, hiv, by omega⟩

/-- `OpenCasesMAR` with `casesLitSucc` at `RestAltCasesM`: the fields of `OpenCasesMA5` and
`casesLitSucc` at a `casesOn`-headed short alternative without η-expansion. -/
structure OpenCasesMAR2 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop extends OpenCasesMA5 E B lps σ lenv where
  /-- The `casesLitSucc` case at a successor alternative `RestAltCasesM`. -/
  casesLitSucc : ∀ {c : Name} {us : List Level} {iv : InductiveVal} {m alt v : Lean.Expr} {k : Nat}
      {as : List Lean.Expr}, RestAltCasesM σ alt →
      σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv m (.lit (.natVal (k + 1))) →
      SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v

/-- `OpenCasesMAR2` is implied by `OpenCasesMAR`. -/
theorem OpenCasesMAR.toR2 (O : OpenCasesMAR E B lps σ lenv) : OpenCasesMAR2 E B lps σ lenv :=
  { etaNatRec := O.etaNatRec, casesIota := O.casesIota, recIota := O.recIota,
    recIotaMut := O.recIotaMut,
    casesLitSucc := fun h => O.casesLitSucc h.1 }

/-- **The simulation over `SrcEvalMA` without `EtaTotal`**, from `OpenCasesMAR2`. -/
theorem simMA_ofR2 (H : MachineEnv E B lps σ lenv) (O : OpenCasesMAR2 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  simMA_ofR H
    { etaNatRec := O.etaNatRec
      casesIota := O.casesIota
      casesLitSucc := fun hr h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
        O.casesLitSucc (restAltCasesM_of henv hsub hr) h1 h2 h3 h4 h5 h6 h7 i1 i2
      recIota := O.recIota
      recIotaMut := O.recIotaMut }
    henv hE hsub hB hinj hbinj harity hev

/-- `EtaTotal` at the heads recognized as `casesOn` (other than constructors, quotient heads and
recursors). -/
def EtaTotalCases (σ : EvalEnv) : Prop :=
  ∀ c ci iv, findDecl σ.decls c = some ci → σ.casesOn? c = some iv →
    (∀ cv, ci ≠ .ctorInfo cv) → (∀ qv, ci ≠ .quotInfo qv) → (∀ rv, ci ≠ .recInfo rv) →
    casesArity iv ≤ piCount ci.type

/-- **`EtaTotal` from `ProgEnv` and `EtaTotalCases`**: `ProgEnv` gives the condition at
constructors, recursors and quotient heads. -/
theorem etaTotal_of_progEnv (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hC : EtaTotalCases σ) : EtaTotal σ := by
  intro c ci ar hci har
  have hAT := arity_le_piCount_of_progEnv henv ci (findDecl_eq_some (SrcDefeq.findDecl_sub hsub hci)).1
  unfold specialArity at har
  rw [hci] at har
  split at har
  · rename_i cv hcv
    cases hcv
    cases har
    exact hAT.ctor cv rfl
  · rename_i qv hqv
    cases hqv
    exact hAT.quot qv ar rfl har
  · rename_i rv hrv
    cases hrv
    cases har
    exact hAT.recr rv rfl
  · rename_i h1 h2 h3
    obtain ⟨iv, hiv, rfl⟩ := Option.map_eq_some_iff.mp har
    exact hC c ci iv hci hiv (fun cv h => h1 cv (by rw [h])) (fun qv h => h2 qv (by rw [h]))
      (fun rv h => h3 rv (by rw [h]))

end EraseProof.Machine
