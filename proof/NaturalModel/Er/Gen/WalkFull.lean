import NaturalModel.Er.Gen.MutEnv
import EraseProof.MachineEnv.QuotBlock

/-!
# All premises by computation, and what the program `P` is

`acceptAll P view cfg e` computes the environment of the program `P` with its proofs, compares its beginning with
`ClassicalEnv.E`, translates and types the main term, runs the shipped eraser on `view` and checks the output against `P`.
**`value_of_acceptAll`**: if it accepts, then the emitted program has exactly one value, a numeral, and this is the numeral
that the kernel gives to the main term. The only premise besides this computation is the tower of inaccessible cardinals.

**What `P` is.** `P` is not literally the environment of Lean 4.37. `premises_false`: no program that contains the
quotients as Lean 4.37 declares them has an environment that begins with `ClassicalEnv.E`, since Lean puts `Quot` in `Sort u`
and Metalean in `Sort (max 1 u)` (`not_constTyped_quot`). So `program_value_run` and `program_value_kernel`, whose view agrees
with `P`, have contradictory premises there. `modelDecl` gives the declarations of `P`: those of Lean, with `Quot` and
`Quot.sound` at the level `max 1 u`, also definitions that are a `Quot` (`Quotient`, by its form: `quotTy?`), and without the names
of mutual blocks. Every declaration of `P` is type-checked in `P`.
For the reader: the theorem speaks of the main term in `P`. Trusted: that the change of these levels does not change
what the term means. A program that uses a quotient of a proposition as a proposition is refused by the type checker.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Sig Entry Head Defeq)
open EraseProof.ProgModel.Gen
open NaturalModel.Struct3 NaturalModel.E4
open EraseProof.Test.NVL (nSig nBlock mN)

universe u

/-! ## The declarations of the model -/

/-- The type in the model of a definition that is a quotient, as `Quotient`: if the value is a `Quot` below its abstractions, and the
type ends in a sort that may be `Prop`, then this sort is at the level `max 1 u`, that of `Quot` in the model. None for every other
definition. With the sort of Lean such a definition is not typed in the model. -/
def quotTy? : Lean.Expr → Lean.Expr → Option Lean.Expr
  | .forallE x A b c, .lam _ _ v _ => (quotTy? b v).map (.forallE x A · c)
  | .sort l, v => if v.getAppFn.isConstOf ``Quot && !l.isNeverZero then some (.sort (.max (.succ .zero) l)) else none
  | _, _ => none

/-- The declaration of the model for a declaration of Lean: `Quot` at `Sort (max 1 u)`, the equation of `Quot.sound` at
this level, and a definition by `Quot` too (`quotTy?`); no names of a mutual block. -/
def modelDecl : ConstantInfo → ConstantInfo
  | .defnInfo d => match quotTy? d.type d.value with
    | some T => .defnInfo { d with all := d.name :: .nil, type := T }
    | none => noBlock (.defnInfo d)
  | .quotInfo q => match q.kind, q.type, q.levelParams with
    | .type, .forallE x A (.forallE y D _ b) c, u :: _ =>
      .quotInfo { q with type := .forallE x A (.forallE y D (.sort (.max (.succ .zero) (.param u))) b) c }
    | _, _, _ => .quotInfo q
  | .axiomInfo a => if a.name == ``Quot.sound then .axiomInfo { a with type := a.type.replaceNoCache fun
      | .const ``Eq (u :: _) => some (.const ``Eq (.max (.succ .zero) u :: .nil))
      | _ => none } else .axiomInfo a
  | ci => noBlock ci

/-! ## The environment -/

/-- `buildEnv` with the step for the quotient constants, with the blocks of `ClassicalEnv.E` and of the types of data
`Bool`, `List`, `Prod` and `Subtype` at their fixed signatures, and with blocks of several inductive types (`stepMut`). `st`: the step for a declaration outside of a block. The derivation is part of the result,
so the choice of the step changes only which programs are accepted. -/
def buildEnvW (st : ∀ {P : List ConstantInfo}, GEnv P → (ci : ConstantInfo) → Except String (GEnv (ci :: P))) (k : Nat) : (fuel : Nat) → (P : List ConstantInfo) → Except String (GEnv P)
  | _, .nil => .ok ⟨_, _, _, .nil, .nil⟩
  | 0, _ :: _ => .error "fuel"
  | fuel + 1, .recInfo rv :: rest =>
    match hs : splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: P'), hr⟩ =>
      match buildEnvW st k fuel P' with
      | .ok g =>
        if hN : iv.name = ``Nat ∧ cvs.length = 2 then
          match stepNat k g ⟨iv, cvs, rv⟩ hN.2 with
          | .ok g' =>
            have heq : IndBlock.decls (ι := natSig) (fun _ => iv)
                (fun _ c => ctorAt ⟨iv, cvs, rv⟩ c.val) (fun _ => rv) ++ P' = .recInfo rv :: rest := by
              rw [natDecls_eq ⟨iv, cvs, rv⟩ hN.2, hr]; simp
            .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
          | .error e => .error e
        else
        match classicalBlock? iv.name with
        | some ⟨ι, I⟩ =>
          if h : ι.nsorts = 1 ∧ ∀ s, ι.nctors s = cvs.length then
            match stepAt ⟨iv, cvs, rv⟩ k g (I g.ζ) h.1 h.2 with
            | .ok g' =>
              have heq : blockDecls ⟨iv, cvs, rv⟩ ι ++ P' = .recInfo rv :: rest := by
                rw [blockDecls_eq _ h.1 h.2, hr]; simp
              .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
            | .error e => .error e
          else .error s!"block {iv.name}: not the fixed one"
        | none =>
        match stepBlock k g ⟨iv, cvs, rv⟩ with
        | .ok g' =>
          have heq : IndBlock.decls (IsOf ⟨iv, cvs, rv⟩) (CsOf ⟨iv, cvs, rv⟩) (RsOf ⟨iv, cvs, rv⟩) ++ P' =
              .recInfo rv :: rest := by rw [decls_eq, hr]; simp
          .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
        | .error e => .error e
      | .error e => .error e
    | _ => match splitBlock (.recInfo rv :: rest) with
      | some ⟨(d :: S, P'), hr⟩ =>
        match buildEnvW st k fuel P' with
        | .ok g => match stepMut k g d (d :: S) with
          | .ok g' => .ok ⟨g'.ζ, g'.E, g'.B, hr _ _ ▸ g'.henv, g'.hwf⟩
          | .error e => .error e
        | .error e => .error e
      | _ => .error s!"recursor {rv.name}: not a block"
  | fuel + 1, .quotInfo qi :: .quotInfo ql :: .quotInfo qm :: .quotInfo qt :: P' =>
    match buildEnvW st k fuel P' with
    | .ok g => stepQuotE k g qi ql qm qt
    | .error e => .error e
  | fuel + 1, ci :: P' =>
    match buildEnvW st k fuel P' with
    | .ok g => st g ci
    | .error e => .error e

/-- `buildEnvW` with the step `stepDecl` at the fuel `k`. -/
def buildEnvQ (k fuel : Nat) (P : List ConstantInfo) : Except String (GEnv P) := buildEnvW (stepDecl k k) k fuel P

/-! ## The prefix -/

def sigsEq? : (a b : Sigs) → Option (PLift (a = b))
  | .nil, .nil => some ⟨rfl⟩
  | .snoc a s, .snoc b t => match sigsEq? a b with
    | some ⟨h⟩ => if ht : s = t then some ⟨by rw [h, ht]⟩ else none
    | none => none
  | _, _ => none

def entryEq? {ζ : Sigs} {s : Sig} (a b : Entry ζ s) : Option (PLift (a = b)) :=
  if h : EnvEq.entEqB a b = true then some ⟨EnvEq.entEqB_sound h⟩ else none

/-- The comparison of two environments. -/
def envEq? : {ζ : Sigs} → (E F : Env ζ) → Option (PLift (E = F))
  | _, .nil, .nil => some ⟨rfl⟩
  | _, .snoc E a, .snoc F b => match envEq? E F, entryEq? a b with
    | some ⟨h⟩, some ⟨h'⟩ => some ⟨by rw [h, h']⟩
    | _, _ => none

/-- The environment begins with `ClassicalEnv.E`, and has no other axiom. -/
abbrev Pre {ζ : Sigs} (E : Env ζ) : Type :=
  {pre : Metalean.ClassicalEnv.E.as ⟶ E.as // pre.Forall fun entry => ¬ Metalean.StructSemantics.IsAxiom entry}

def base? {ζ : Sigs} (E : Env ζ) : Option (Pre E) :=
  match sigsEq? Metalean.ClassicalEnv.ζ ζ with
  | some ⟨h⟩ => by
    subst h
    exact match envEq? Metalean.ClassicalEnv.E E with
      | some ⟨h⟩ => some (h ▸ ⟨.refl, .refl⟩)
      | none => none
  | none => none

/-- **The premise on axioms as a computation.** -/
def pre? : {ζ : Sigs} → (E : Env ζ) → Option (Pre E)
  | _, .nil => none
  | _, .snoc E a => match base? (E.snoc a) with
    | some p => some p
    | none => match pre? E, a with
      | some ⟨p, hp⟩, .def _ _ => some ⟨p.step, .step hp nofun⟩
      | some ⟨p, hp⟩, .«opaque» _ => some ⟨p.step, .step hp nofun⟩
      | some ⟨p, hp⟩, .«inductive» _ => some ⟨p.step, .step hp nofun⟩
      | some ⟨p, hp⟩, .quot _ => some ⟨p.step, .step hp nofun⟩
      | _, _ => none

/-! ## The theorem -/

/-- **The whole check**: the output of the shipped eraser, or the name of the first check that refuses. `k`: the fuel of the
type checker. -/
def acceptAll (k : Nat) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Except String (GlobalDeclarations × LBTerm × InductiveId) :=
  match buildEnvQ k P.length P with
  | .error m => .error s!"environment: {m}"
  | .ok g => match pre? g.E with
    | none => .error "axioms"
    | some _ => if eqB g.E g.B then match natTermAt g k k e with
        | none => .error "main term"
        | some _ => match acceptProg P view cfg e with
          | none => .error "erased program"
          | some o => .ok o
      else .error "Eq"

/-- **The value theorem with all premises computed.** If `acceptAll` accepts, then `(lenv, tb)` is the output of the shipped
eraser, and there are an environment `E` of the program `P` and a translation `t` of the main term, of type `Nat`, such that
the emitted program has exactly one value, a numeral `n`, and `n` is the numeral that is equal to `t` in the kernel, by
computation or by a proof of the equation `t = j` in `E` (`ProvEq`), if there is one. -/
theorem value_of_acceptAll {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {lenv : GlobalDeclarations}
    {tb : LBTerm} {i : InductiveId} (h : acceptAll k P view cfg e = .ok (lenv, tb, i)) :
    (∃ decls inl, collectDeps view cfg e = .ok decls ∧ erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) ∧
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
      ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN ∧
      ∃ n : ℕ, (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i n) ∧
        (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = n := by
  unfold acceptAll at h
  split at h
  · cases h
  · rename_i g _
    split at h
    · cases h
    · rename_i p _
      split at h
      · rename_i hQ
        split at h
        · cases h
        · rename_i q hq
          split at h
          · cases h
          · rename_i o ho
            cases h
            exact ⟨(acceptProg_ok ho).1, g.ζ, g.E, g.B, q.1.1, q.1.2, g.henv, g.hwf, q.2.1, q.2.2.2.1, q.2.2.2.2,
              program_value_checked hm hi g p.1 p.2 hQ hq ho⟩
      · cases h

/-! ## Lean's own declaration of `Quot` -/

/-- An environment with a quotient entry has a typed declaration named `Quot`. -/
theorem quot_mem {ζ : Sigs} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} (h : ProgEnv P ζ E B) (hE : EnvWF E)
    (η : Head ζ .quot) : ∃ (q : QuotVal) (ζ' : Sigs) (E' : Env ζ') (B' : Binds ζ') (η' : Head ζ' .quot),
      .quotInfo q ∈ P ∧ q.name = ``Quot ∧ EnvWF E' ∧ B' q.name = some (.quot η' .type) ∧ ConstTyped E' B' (.quotInfo q) := by
  induction h with
  | nil => cases η
  | «axiom» _ _ _ _ _ ih | defn _ _ _ _ _ _ _ ih | thm _ _ _ _ _ _ _ ih | «opaque» _ _ _ _ _ _ _ _ ih =>
    cases η with
    | there η =>
      cases hE with
      | snoc hE _ =>
        obtain ⟨q, _, _, _, _, hq, h⟩ := ih hE η
        exact ⟨q, _, _, _, _, List.mem_cons_of_mem _ hq, h⟩
  | induct _ _ _ _ _ _ _ ih =>
    cases η with
    | there η =>
      cases hE with
      | snoc hE _ =>
        obtain ⟨q, _, _, _, _, hq, h⟩ := ih hE η
        exact ⟨q, _, _, _, _, List.mem_append_right _ hq, h⟩
  | @quot ζ₀ E₀ P₀ B₀ ηEq qs B' _ _ hn _ _ _ hq ih =>
    have h0 : ``Quot ∈ qs.map (·.name) := by rw [hn]; simp
    obtain ⟨q, hm, hqn⟩ := List.mem_map.1 h0
    obtain ⟨hB, hT, hs⟩ := hq q hm
    have hk : quotKindOf q.kind = .type := by
      rcases hs with ⟨-, hk, -⟩ | ⟨hn', -⟩ | ⟨hn', -⟩ | ⟨hn', -⟩
      · rw [hk]; rfl
      all_goals rw [hqn] at hn'; simp at hn'
    exact ⟨q, _, _, _, _, List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_reverse.2 hm, rfl⟩), hqn, hE, hk ▸ hB, hT⟩

/-- A prefix keeps a quotient entry. -/
theorem quot_head {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) (η : Head ζ₁ .quot) :
    Nonempty (Head ζ₂ .quot) := by
  induction pre with
  | refl => exact ⟨η⟩
  | step _ ih => exact ih.map .there

/-- The view has the declaration of `Quot` of Lean 4.37: `{α : Sort u} → D → Sort u`. -/
def LeanQuot (view : EnvView) : Prop := ∀ q, view.find? ``Quot = some (.quotInfo q) →
  ∃ (u x y : Name) (D : Lean.Expr) (bi bi' : BinderInfo),
    q.levelParams = u :: .nil ∧ q.type = .forallE x (.sort (.param u)) (.forallE y D (.sort (.param u)) bi') bi

/-- **The premises `henv`, `hE`, `pre` and `hview` of `program_value_run` contradict each other** for a view of Lean 4.37. -/
theorem premises_false {ζ : Sigs} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (pre : Metalean.ClassicalEnv.E.as ⟶ E.as) {view : EnvView} (hview : ViewAgrees view P) (hQ : LeanQuot view) : False := by
  obtain ⟨η⟩ := quot_head pre (.there (.there (.there (.there (.there .here)))))
  obtain ⟨q, ζ', E', B', η', hm, hn, hE', hB, hT⟩ := quot_mem henv hE η
  have hv := hview _ hm
  rw [show (ConstantInfo.quotInfo q).name = q.name from rfl, hn] at hv
  obtain ⟨u, x, y, D, bi, bi', hl, ht⟩ := hQ q hv
  exact not_constTyped_quot hE' hl ht hB hT

end NaturalModel.E4.Gen
