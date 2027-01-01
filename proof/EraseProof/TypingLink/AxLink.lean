import EraseProof.TypingLink.Stage
import EraseProof.TypingLink.AxElem
import NaturalModel.Er.Gen.WalkFix
import EraseProof.MachineEnv.QuotBlock
import EraseProof.Core.NonRec

/-!
# Hole 4: the axioms of the source are justified

`LeanAx` is the condition on the declarations: every axiom is `propext`, `Quot.sound` or `Classical.choice`, with Lean's type over Lean's
`Iff`, `Nonempty` and `Quot`. `axLink : AxLink LeanAx`. For `propext` and `Classical.choice` the environment is extended by a literal
copy of the block of `Iff` (`Nonempty`) and the classical axiom over it (`AxExt.inhab`), and `AxElem.lean` gives the element there.
-/

set_option autoImplicit false

namespace TypingLink

open Metalean (Sigs Sig Env Ctx Head ConstKind Expr Defeq EnvWF EntryWF Level Inductive IndSig Entry TypeEq)
open Metalean.ClassicalEnv (propextType quotSoundType classicalChoiceType)
open Lean (ConstantInfo AxiomVal InductiveVal RecursorVal QuotVal)
open EraseProof (TrM ProgEnv Binds MBinding findDecl IndBlock SatTr TrLevels TrLevel)
open NaturalModel.Tower.Cmp (AxOK AxExt)
open NaturalModel.E4.Gen.Mach (quotDeclB)

variable {ζ : Sigs}

/-! ## The types, as Lean has them -/

/-- `Iff a b`. -/
abbrev iffE (a b : Lean.Expr) : Lean.Expr := .app (.app (.const ``Iff List.nil) a) b
/-- `Nonempty.{u} a`. -/
abbrev neE (u : Lean.Name) (a : Lean.Expr) : Lean.Expr := .app (.const ``Nonempty (List.cons (.param u) List.nil)) a

/-- `∀ {a b : Prop}, (a ↔ b) → a = b`. The names and the kinds of the binders are free. -/
def propextTy (n : Nat → Lean.Name) (b : Nat → Lean.BinderInfo) : Lean.Expr :=
  .forallE (n 0) (.sort .zero) (.forallE (n 1) (.sort .zero) (.forallE (n 2) (iffE (.bvar 1) (.bvar 0))
    (.app (.app (.app (.const ``Eq (List.cons (.succ .zero) List.nil)) (.sort .zero)) (.bvar 2)) (.bvar 1)) (b 2)) (b 1)) (b 0)

/-- `∀ {α : Sort u}, Nonempty α → α`. -/
def choiceTy (u : Lean.Name) (n : Nat → Lean.Name) (b : Nat → Lean.BinderInfo) : Lean.Expr :=
  .forallE (n 0) (.sort (.param u)) (.forallE (n 1) (neE u (.bvar 0)) (.bvar 1) (b 1)) (b 0)

/-- `∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → Eq.{l} (Quot.mk r a) (Quot.mk r b)`. Lean has `l = u`; Metalean has `Quot r`
in `Sort (max 1 u)`, so only `l = max 1 u` is typed there. The level is free, and the typing fixes it (`sound_type`). -/
def soundTy (u : Lean.Name) (l : Lean.Level) (n : Nat → Lean.Name) (b : Nat → Lean.BinderInfo) : Lean.Expr :=
  let us := List.cons (Lean.Level.param u) List.nil
  let mk (x : Lean.Expr) : Lean.Expr := .app (.app (.app (.const ``Quot.mk us) (.bvar 4)) (.bvar 3)) x
  .forallE (n 0) (.sort (.param u)) (.forallE (n 1) (.forallE (n 2) (.bvar 0) (.forallE (n 3) (.bvar 1) (.sort .zero) (b 3)) (b 2))
    (.forallE (n 4) (.bvar 1) (.forallE (n 5) (.bvar 2) (.forallE (n 6) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.const ``Eq (List.cons l List.nil)) (.app (.app (.const ``Quot us) (.bvar 4)) (.bvar 3))) (mk (.bvar 2)))
        (mk (.bvar 1))) (b 6)) (b 5)) (b 4)) (b 1)) (b 0)

/-- The type of `Iff.rec.{u}`. -/
def iffRecTy (u : Lean.Name) (n : Nat → Lean.Name) (b : Nat → Lean.BinderInfo) : Lean.Expr :=
  .forallE (n 0) (.sort .zero) (.forallE (n 1) (.sort .zero)
    (.forallE (n 2) (.forallE (n 3) (iffE (.bvar 1) (.bvar 0)) (.sort (.param u)) (b 3))
      (.forallE (n 4) (.forallE (n 5) (.forallE (n 6) (.bvar 2) (.bvar 2) (b 6)) (.forallE (n 7) (.forallE (n 8) (.bvar 2) (.bvar 4) (b 8))
          (.app (.bvar 2) (.app (.app (.app (.app (.const ``Iff.intro List.nil) (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0))) (b 7)) (b 5))
        (.forallE (n 9) (iffE (.bvar 3) (.bvar 2)) (.app (.bvar 2) (.bvar 0)) (b 9)) (b 4)) (b 2)) (b 1)) (b 0)

/-- The type of `Nonempty.rec.{u}`. -/
def nonemptyRecTy (u : Lean.Name) (n : Nat → Lean.Name) (b : Nat → Lean.BinderInfo) : Lean.Expr :=
  .forallE (n 0) (.sort (.param u)) (.forallE (n 1) (.forallE (n 2) (neE u (.bvar 0)) (.sort .zero) (b 2))
    (.forallE (n 3) (.forallE (n 4) (.bvar 1)
        (.app (.bvar 1) (.app (.app (.const ``Nonempty.intro (List.cons (.param u) List.nil)) (.bvar 2)) (.bvar 0))) (b 4))
      (.forallE (n 5) (neE u (.bvar 2)) (.app (.bvar 2) (.bvar 0)) (b 5)) (b 3)) (b 1)) (b 0)

/-- `Iff` is declared as in Lean's prelude: its counts and the type of its recursor. -/
def IffOK (P : List ConstantInfo) : Prop :=
  (∃ v, findDecl P ``Iff = some (.inductInfo v) ∧ v.numParams = 2 ∧ v.numIndices = 0) ∧
    ∃ v u n b, findDecl P ``Iff.rec = some (.recInfo v) ∧ v.levelParams = List.cons u List.nil ∧ v.type = iffRecTy u n b

/-- `Nonempty` is declared as in Lean's prelude. -/
def NonemptyOK (P : List ConstantInfo) : Prop :=
  (∃ v, findDecl P ``Nonempty = some (.inductInfo v) ∧ v.numParams = 1 ∧ v.numIndices = 0) ∧
    ∃ v u n b, findDecl P ``Nonempty.rec = some (.recInfo v) ∧ v.levelParams = List.cons u List.nil ∧ v.type = nonemptyRecTy u n b

/-- `Quot` and `Quot.mk` are the constants of the kernel. -/
def QuotOK (P : List ConstantInfo) : Prop :=
  (∃ q, findDecl P ``Quot = some (.quotInfo q) ∧ q.kind = .type) ∧ ∃ q, findDecl P ``Quot.mk = some (.quotInfo q) ∧ q.kind = .ctor

/-- **An axiom of Lean** over the older declarations `P`. -/
inductive AxiomOK (P : List ConstantInfo) (v : AxiomVal) : Prop
  | propext (n b) : v.name = ``propext → v.levelParams = List.nil → v.type = propextTy n b → IffOK P → AxiomOK P v
  | sound (u l n b) : v.name = ``Quot.sound → v.levelParams = List.cons u List.nil → v.type = soundTy u l n b → QuotOK P → AxiomOK P v
  | choice (u n b) : v.name = ``Classical.choice → v.levelParams = List.cons u List.nil → v.type = choiceTy u n b → NonemptyOK P →
      AxiomOK P v

/-- Every axiom of the source is one of Lean's three. -/
def AxSrc : List ConstantInfo → Prop
  | [] => True
  | .axiomInfo v :: P => AxiomOK P v ∧ AxSrc P
  | _ :: P => AxSrc P

/-- **The condition of hole 4**: the axioms are Lean's three, and `Quot` is declared (which makes `Eq` the literal block). -/
def LeanAx (P : List ConstantInfo) : Prop := quotDeclB P = true ∧ AxSrc P

theorem AxSrc.append : ∀ {L P : List ConstantInfo}, AxSrc (L ++ P) → AxSrc P
  | [], _, h => h
  | .axiomInfo _ :: _, _, h => AxSrc.append h.2
  | .defnInfo _ :: L, _, h => AxSrc.append (L := L) h
  | .thmInfo _ :: L, _, h => AxSrc.append (L := L) h
  | .opaqueInfo _ :: L, _, h => AxSrc.append (L := L) h
  | .quotInfo _ :: L, _, h => AxSrc.append (L := L) h
  | .inductInfo _ :: L, _, h => AxSrc.append (L := L) h
  | .ctorInfo _ :: L, _, h => AxSrc.append (L := L) h
  | .recInfo _ :: L, _, h => AxSrc.append (L := L) h

/-! ## The block of `Eq` is literal in every older environment -/

theorem var_of_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ n : Nat} {e : Expr ζ₁ ℓ n} {v : Fin n} (h : e.map pre = .var v) : e = .var v := by
  cases e <;> cases h; rfl

theorem sort_of_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ n : Nat} {e : Expr ζ₁ ℓ n} {l : Level ℓ} (h : e.map pre = .sort l) : e = .sort l := by
  cases e <;> cases h; rfl

theorem tele_le {A : Nat → Type} {n m : Nat} (T : Tele A n m) : n ≤ m := by
  induction T with
  | nil => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le_succ_of_le ih

theorem tele_nil {A : Nat → Type} {n m : Nat} (T : Tele A n m) (h : n = m) : HEq T (Tele.nil : Tele A n n) := by
  cases T with
  | nil => rfl
  | snoc T _ => have := tele_le T; omega

theorem eqBlock_of_map{ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (I : Inductive ζ₁ Metalean.Eq.sig) (h : I.map pre = Metalean.Eq.block) :
    I = Metalean.Eq.block := by
  obtain ⟨ps, is, l, cs⟩ := I
  have h1 := congrArg Inductive.params h
  have h2 := congrFun (congrArg Inductive.indices h) 0
  have h3 := congrArg Inductive.level h
  have h4 := congrFun (congrFun (congrArg Inductive.ctors h) 0) 0
  obtain rfl : ps = Metalean.Eq.block.params := by
    cases ps with
    | snoc ps A =>
      cases ps with
      | snoc ps A' =>
        cases ps
        injection h1 with _ h5 h6
        injection h5 with _ _ h7
        rw [var_of_map pre h6, sort_of_map pre h7]
  obtain rfl : is = Metalean.Eq.block.indices := by
    funext s
    obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) _ _
    change (is 0).map pre = Tele.snoc .nil _ at h2
    generalize is 0 = is at h2
    cases is with
    | snoc is A =>
      injection h2 with _ h5 h6
      rw [var_of_map pre h6, eq_of_heq (tele_nil is rfl)]
  obtain rfl : l = .zero := h3
  obtain rfl : cs = Metalean.Eq.block.ctors := by
    funext s c
    obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
    change (cs 0 0).map pre = Metalean.Eq.ctorDecl at h4
    generalize cs 0 0 = x at h4
    obtain ⟨a, b, d⟩ := x
    have h5 := congrFun (congrArg Metalean.Ctor.targetIndices h4) 0
    show _ = Metalean.Eq.ctorDecl
    unfold Metalean.Eq.ctorDecl
    congr
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact var_of_map pre h5
  rfl

/-- `Eq` is bound to the literal block, if it is bound. -/
def EqLit (E : Env ζ) (B : Binds ζ) : Prop :=
  ∀ b, B ``Eq = some b → ∃ η : Head ζ (.inductive Metalean.Eq.sig), b = .ind η 0 ∧ (E.get η).block = Metalean.Eq.block

theorem EqLit.down {E : Env ζ} {B : Binds ζ} {sig : Sig} {ent : Entry ζ sig} {B' : Binds (ζ.snoc sig)} (h : EqLit (E.snoc ent) B')
    (hB : ∀ c b, B c = some b → B' c = some b.wk) : EqLit E B := by
  intro b hb
  obtain ⟨η', h1, h2⟩ := h _ (hB _ _ hb)
  cases b with
  | ind η s =>
    cases h1
    exact ⟨η, rfl, eqBlock_of_map (EraseProof.wkS (sig := sig)) _ ((EraseProof.get_there_block (ent := ent) η).symm.trans h2)⟩
  | _ => cases h1

/-! ## The translations of the types -/

section Tr
variable {E : Env ζ} {B : Binds ζ} {lps : List Lean.Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : EraseProof.MLCtx ζ lps.length n}

/-- An inductive type at all its parameters and indices, with the translations of the arguments. -/
theorem trM_ind_args {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Lean.Name} (hB : B c = some (.ind η s))
    {us : List Lean.Level} {as : List Lean.Expr} {t : Expr ζ lps.length n} (hl : as.length = ι.nparams + ι.nindices s)
    (h : TrM E B lps Γ Δ (Lean.mkAppN (.const c us) as.toArray) t) :
    ∃ ls ps is, t = .ind η s ls ps is ∧ TrLevels lps us ι.nlevels = some ls ∧
      ∀ (i : Nat) a a', as[i]? = some a → (List.ofFn ps ++ List.ofFn is)[i]? = some a' → TrM E B lps Γ Δ a a' := by
  obtain ⟨bs', hlen, hget, hsat⟩ := EraseProof.TrM.special_inv hB rfl h
  cases hsat with
  | indEta _ hlt => omega
  | indSat ps is rest hls =>
    have hr : rest = List.nil := by
      refine List.length_eq_zero_iff.1 ?_
      simp only [List.length_append, List.length_ofFn] at hlen
      omega
    subst hr
    exact ⟨_, ps, is, rfl, hls, by simpa using hget⟩

/-- A type with two parameters and no index. -/
theorem trM_ind2 {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Lean.Name} (hB : B c = some (.ind η s))
    (hp : ι.nparams = 2) (hi : ι.nindices s = 0) {us : List Lean.Level} {a b : Lean.Expr} {t : Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.app (.app (.const c us) a) b) t) :
    ∃ ls a' b', t = ind2 η s hi ls a' b' ∧ TrLevels lps us ι.nlevels = some ls ∧ TrM E B lps Γ Δ a a' ∧ TrM E B lps Γ Δ b b' := by
  obtain ⟨ls, ps, is, rfl, hls, hget⟩ := trM_ind_args (as := List.cons a (List.cons b List.nil)) hB (by simp [hp, hi]) h
  refine ⟨ls, ps ⟨0, by omega⟩, ps ⟨1, by omega⟩, ?_, hls, hget 0 a _ rfl ?_, hget 1 b _ rfl ?_⟩
  · unfold ind2
    congr 1
    · funext p
      split
      · congr 1; exact Fin.ext ‹_›
      · congr 1; exact Fin.ext (by have := p.isLt; show p.val = 1; omega)
    · funext i; exact absurd i.isLt (by omega)
  · rw [List.getElem?_append_left (by simp [hp]), List.getElem?_ofFn]; simp [hp]
  · rw [List.getElem?_append_left (by simp [hp]), List.getElem?_ofFn]; simp [hp]

/-- A type with one parameter and no index. -/
theorem trM_ind1 {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Lean.Name} (hB : B c = some (.ind η s))
    (hp : ι.nparams = 1) (hi : ι.nindices s = 0) {us : List Lean.Level} {a : Lean.Expr} {t : Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.app (.const c us) a) t) :
    ∃ ls a', t = ind1 η s hi ls a' ∧ TrLevels lps us ι.nlevels = some ls ∧ TrM E B lps Γ Δ a a' := by
  obtain ⟨ls, ps, is, rfl, hls, hget⟩ := trM_ind_args (as := List.cons a List.nil) hB (by simp [hp, hi]) h
  refine ⟨ls, ps ⟨0, by omega⟩, ?_, hls, hget 0 a _ rfl ?_⟩
  · unfold ind1
    congr 1
    · funext p; congr 1; exact Fin.ext (by have := p.isLt; show p.val = 0; omega)
    · funext i; exact absurd i.isLt (by omega)
  · rw [List.getElem?_append_left (by simp [hp]), List.getElem?_ofFn]; simp [hp]

/-- An equation. -/
theorem trM_eq {ηeq : Head ζ (.inductive Metalean.Eq.sig)} (hB : B ``Eq = some (.ind ηeq 0)) {l : Lean.Level} {α a b : Lean.Expr}
    {t : Expr ζ lps.length n} (h : TrM E B lps Γ Δ (.app (.app (.app (.const ``Eq (List.cons l List.nil)) α) a) b) t) :
    ∃ l' α' a' b', t = Metalean.Quot.eqApp ηeq l' α' a' b' ∧ TrLevel lps l = some l' ∧ TrM E B lps Γ Δ α α' ∧ TrM E B lps Γ Δ a a' ∧
      TrM E B lps Γ Δ b b' := by
  obtain ⟨ls, ps, is, rfl, hls, hget⟩ := trM_ind_args (as := List.cons α (List.cons a (List.cons b List.nil))) hB rfl h
  refine ⟨ls 0, ps 0, ps 1, is 0, ?_, ?_, hget 0 _ _ rfl rfl, hget 1 _ _ rfl rfl, hget 2 _ _ rfl rfl⟩
  · unfold Metalean.Quot.eqApp
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  · exact (EraseProof.TrLevels_get hls).choose_spec 0

theorem trM_bvarApp {i : Nat} {a : Lean.Expr} {t : Expr ζ lps.length n} (h : TrM E B lps Γ Δ (.app (.bvar i) a) t) :
    ∃ f' a', t = .app f' a' ∧ Δ.findB i = some f' ∧ TrM E B lps Γ Δ a a' := by
  obtain ⟨f', a', rfl, hf, ha⟩ := NaturalModel.EraseSim.trM_app_inv (fun ⟨_, _, _, h, _⟩ => by cases h) h
  exact ⟨f', a', rfl, NaturalModel.EraseSim.trM_bvar_inv hf, ha⟩

theorem trM_var {i : Nat} {t t' : Expr ζ lps.length n} (hi : Δ.findB i = some t') (h : TrM E B lps Γ Δ (.bvar i) t) : t = t' :=
  Option.some.inj ((NaturalModel.EraseSim.trM_bvar_inv h).symm.trans hi)

theorem trM_prop {t : Expr ζ lps.length n} (h : TrM E B lps Γ Δ (.sort .zero) t) : t = .prop := by
  obtain ⟨l, hl, rfl⟩ := EraseProof.trM_sort_level h
  cases hl; rfl

theorem trLevel_param (u : Lean.Name) : TrLevel (List.cons u List.nil) (.param u) = some (.param 0) := by
  simp [TrLevel, List.finIdxOf?_cons]

theorem trLevels_param {u : Lean.Name} {k : Nat} {ls : Fin k → Level (List.cons u List.nil).length}
    (h : TrLevels (List.cons u List.nil) (List.cons (.param u) List.nil) k = some ls) : ls = fun _ => .param 0 := by
  obtain ⟨hk, hg⟩ := EraseProof.TrLevels_get h
  have hk : 1 = k := hk
  subst hk
  funext i
  have := hg i
  rw [show (List.cons (Lean.Level.param u) List.nil)[i.val]'(by simp) = .param u by simp, trLevel_param] at this
  exact (Option.some.inj this).symm

end Tr

theorem trM_sortParam {E : Env ζ} {B : Binds ζ} {u : Lean.Name} {n : Nat} {Γ : Ctx ζ (List.cons u List.nil).length 0 n} {Δ}
    {t : Expr ζ (List.cons u List.nil).length n} (h : TrM E B (List.cons u List.nil) Γ Δ (.sort (.param u)) t) : t = .sort (.param 0) := by
  obtain ⟨l, hl, rfl⟩ := EraseProof.trM_sort_level h
  rw [trLevel_param] at hl
  cases hl; rfl

/-- The type of `Iff.rec.{u}` in Metalean. -/
def iffRecTu {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (hi : ι.nindices s = 0) (ls : Fin ι.nlevels → Level 1)
    (c₀ : Expr ζ 1 5) : Expr ζ 1 0 :=
  .forallE .prop (.forallE .prop (.forallE (.forallE (ind2 η s hi ls #0 #1) (.sort (.param 0)))
    (.forallE (.forallE (.forallE #0 #1) (.forallE (.forallE #1 #0) (.app #2 c₀))) (.forallE (ind2 η s hi ls #0 #1) (.app #2 #4)))))

/-- The type of `propext` over the `Iff` of the program. -/
def propextShape {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (hi : ι.nindices s = 0) (ls : Fin ι.nlevels → Level 0)
    (ηeq : Head ζ (.inductive Metalean.Eq.sig)) : Expr ζ 0 0 :=
  .forallE .prop (.forallE .prop (.forallE (ind2 η s hi ls #0 #1) (eqP ηeq #0 #1)))

/-- The type of `Classical.choice` over the `Nonempty` of the program. -/
def choiceShape {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (hi : ι.nindices s = 0) (ls : Fin ι.nlevels → Level 1) :
    Expr ζ 1 0 :=
  .forallE (.sort (.param 0)) (.forallE (ind1 η s hi ls #0) #0)

/-- The universe `0` for the one parameter. -/
def z1 : Metalean.Param 1 → Level 0 := fun _ => .zero

section
variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {hi : ι.nindices s = 0}

theorem ind2_instL {ℓ ℓ' n : Nat} {ls : Fin ι.nlevels → Level ℓ} {a b : Expr ζ ℓ n} (σ : Metalean.Param ℓ → Level ℓ') :
    (ind2 η s hi ls a b).instL σ = ind2 η s hi (fun i => (ls i){σ}) (a.instL σ) (b.instL σ) := by
  simp only [ind2, Expr.instL]
  congr 1
  · funext p; split <;> rfl
  · funext i; exact absurd i.isLt (by omega)

theorem iffRecTu_inst {ls : Fin ι.nlevels → Level 1} {c₀ : Expr ζ 1 5} :
    (iffRecTu η s hi ls c₀).instL z1 = iffRecT η s hi (fun i => (ls i){z1}) (c₀.instL z1) := by
  simp only [iffRecTu, iffRecT, Expr.instL, ind2_instL]
  rfl

theorem iffRecT_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ls : Fin ι.nlevels → Level 0} {c₀ : Expr ζ 0 5} :
    (iffRecT η s hi ls c₀).map pre = iffRecT (η.map pre) s hi ls (c₀.map pre) := by
  simp [iffRecT, Expr.map]

theorem nonemptyRecT_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ls : Fin ι.nlevels → Level 1} {c₀ : Expr ζ 1 3} :
    (nonemptyRecT η s hi ls c₀).map pre = nonemptyRecT (η.map pre) s hi ls (c₀.map pre) := by
  simp [nonemptyRecT, Expr.map]

theorem propextShape_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ls : Fin ι.nlevels → Level 0} {ηeq : Head ζ (.inductive Metalean.Eq.sig)} :
    (propextShape η s hi ls ηeq).map pre = propextShape (η.map pre) s hi ls (ηeq.map pre) := by
  simp [propextShape, Expr.map, eqP, funext_iff, Fin.forall_fin_two]

theorem choiceShape_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ls : Fin ι.nlevels → Level 1} :
    (choiceShape η s hi ls).map pre = choiceShape (η.map pre) s hi ls := by
  simp [choiceShape, Expr.map]

end

theorem trM_iffRec {E : Env ζ} {B : Binds ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    (hB : B ``Iff = some (.ind η s)) (hp : ι.nparams = 2) (hi : ι.nindices s = 0) {u : Lean.Name} {n b}
    {X : Expr ζ (List.cons u List.nil).length 0} (h : TrM E B (List.cons u List.nil) .nil List.nil (iffRecTy u n b) X) :
    ι.nlevels = 0 ∧ ∃ ls c₀, X = iffRecTu η s hi ls c₀ := by
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain rfl := trM_prop hA
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain rfl := trM_prop hA
  obtain ⟨_, _, rfl, hM, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain ⟨_, _, rfl, hA, hS⟩ := EraseProof.SrcDefeq.trM_forallE_inv hM
  obtain rfl := trM_sortParam hS
  obtain ⟨ls, _, _, rfl, hls, ha, hb⟩ := trM_ind2 hB hp hi hA
  obtain rfl := trM_var rfl ha
  obtain rfl := trM_var rfl hb
  obtain ⟨_, _, rfl, hm, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain ⟨_, _, rfl, hA, hm⟩ := EraseProof.SrcDefeq.trM_forallE_inv hm
  obtain ⟨_, _, rfl, ha, hb⟩ := EraseProof.SrcDefeq.trM_forallE_inv hA
  obtain rfl := trM_var rfl ha
  obtain rfl := trM_var rfl hb
  obtain ⟨_, _, rfl, hA, hm⟩ := EraseProof.SrcDefeq.trM_forallE_inv hm
  obtain ⟨_, _, rfl, ha, hb⟩ := EraseProof.SrcDefeq.trM_forallE_inv hA
  obtain rfl := trM_var rfl ha
  obtain rfl := trM_var rfl hb
  obtain ⟨_, c₀, rfl, hf, -⟩ := trM_bvarApp hm
  cases hf
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain ⟨ls', _, _, rfl, hls', ha, hb⟩ := trM_ind2 hB hp hi hA
  obtain rfl := trM_var rfl ha
  obtain rfl := trM_var rfl hb
  obtain rfl := EraseProof.TrDet.TrLevels.det hls hls'
  obtain ⟨_, _, rfl, hf, ha⟩ := trM_bvarApp h
  cases hf
  obtain rfl := trM_var rfl ha
  exact ⟨(EraseProof.TrLevels_get hls).choose.symm, ls, c₀, rfl⟩

theorem trM_nonemptyRec {E : Env ζ} {B : Binds ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    (hB : B ``Nonempty = some (.ind η s)) (hp : ι.nparams = 1) (hi : ι.nindices s = 0) {u : Lean.Name} {n b}
    {X : Expr ζ (List.cons u List.nil).length 0} (h : TrM E B (List.cons u List.nil) .nil List.nil (nonemptyRecTy u n b) X) :
    ∃ c₀, X = nonemptyRecT η s hi (fun _ => .param 0) c₀ := by
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain rfl := trM_sortParam hA
  obtain ⟨_, _, rfl, hM, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain ⟨_, _, rfl, hA, hS⟩ := EraseProof.SrcDefeq.trM_forallE_inv hM
  obtain rfl := trM_prop hS
  obtain ⟨ls, _, rfl, hls, ha⟩ := trM_ind1 hB hp hi hA
  obtain rfl := trM_var rfl ha
  obtain rfl := trLevels_param hls
  obtain ⟨_, _, rfl, hm, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain ⟨_, _, rfl, hA, hm⟩ := EraseProof.SrcDefeq.trM_forallE_inv hm
  obtain rfl := trM_var rfl hA
  obtain ⟨_, c₀, rfl, hf, -⟩ := trM_bvarApp hm
  cases hf
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain ⟨ls', _, rfl, hls', ha⟩ := trM_ind1 hB hp hi hA
  obtain rfl := trM_var rfl ha
  obtain rfl := trLevels_param hls'
  obtain ⟨_, _, rfl, hf, ha⟩ := trM_bvarApp h
  cases hf
  obtain rfl := trM_var rfl ha
  exact ⟨c₀, rfl⟩

theorem trM_choice {E : Env ζ} {B : Binds ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    (hB : B ``Nonempty = some (.ind η s)) (hp : ι.nparams = 1) (hi : ι.nindices s = 0) {u : Lean.Name} {n b}
    {X : Expr ζ (List.cons u List.nil).length 0} (h : TrM E B (List.cons u List.nil) .nil List.nil (choiceTy u n b) X) :
    X = choiceShape η s hi fun _ => .param 0 := by
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain rfl := trM_sortParam hA
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain ⟨ls, _, rfl, hls, ha⟩ := trM_ind1 hB hp hi hA
  obtain rfl := trM_var rfl ha
  obtain rfl := trLevels_param hls
  obtain rfl := trM_var rfl h
  rfl

theorem trM_propext {E : Env ζ} {B : Binds ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ηeq : Head ζ (.inductive Metalean.Eq.sig)} (he : B ``Eq = some (.ind ηeq 0))
    (hB : B ``Iff = some (.ind η s)) (hp : ι.nparams = 2) (hi : ι.nindices s = 0) {n b}
    {X : Expr ζ 0 0} (h : TrM E B List.nil .nil List.nil (propextTy n b) X) :
    ∃ ls, X = propextShape η s hi ls ηeq := by
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain rfl := trM_prop hA
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain rfl := trM_prop hA
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain ⟨ls, _, _, rfl, hls, ha, hb⟩ := trM_ind2 hB hp hi hA
  obtain rfl := trM_var rfl ha
  obtain rfl := trM_var rfl hb
  obtain ⟨_, _, _, _, rfl, hl, hα, ha, hb⟩ := trM_eq he h
  cases hl
  obtain rfl := trM_prop hα
  obtain rfl := trM_var rfl ha
  obtain rfl := trM_var rfl hb
  refine ⟨ls, ?_⟩
  have : (![Level.succ .zero] : Fin 1 → Level 0) = fun _ => .succ .zero := by funext i; fin_cases i; rfl
  simp only [Metalean.Quot.eqApp]
  erw [this]
  rfl

/-- `Quot.{u} α r`. -/
theorem trM_quot {E : Env ζ} {B : Binds ζ} {η : Head ζ .quot} (hB : B ``Quot = some (.quot η .type)) {u : Lean.Name} {n : Nat}
    {Γ : Ctx ζ (List.cons u List.nil).length 0 n} {Δ} {a r : Lean.Expr} {t : Expr ζ (List.cons u List.nil).length n}
    (h : TrM E B (List.cons u List.nil) Γ Δ (.app (.app (.const ``Quot (List.cons (.param u) List.nil)) a) r) t) :
    ∃ a' r', t = .quot η (.param 0) a' r' ∧ TrM E B (List.cons u List.nil) Γ Δ a a' ∧ TrM E B (List.cons u List.nil) Γ Δ r r' := by
  obtain ⟨bs', hlen, hget, hsat⟩ := EraseProof.TrM.special_inv (bs := List.cons a (List.cons r List.nil)) hB rfl h
  cases hsat with
  | quotEta _ hlt => simp [EraseProof.quotArity] at hlt hlen; omega
  | @quotType _ _ _ rest _ u' hu =>
    have hr : rest = List.nil := by simpa using hlen
    subst hr
    simp [trLevel_param] at hu
    subst hu
    exact ⟨_, _, rfl, hget 0 _ _ rfl rfl, hget 1 _ _ rfl rfl⟩

/-- `Quot.mk.{u} r x`. -/
theorem trM_quotMk {E : Env ζ} {B : Binds ζ} {η : Head ζ .quot} (hB : B ``Quot.mk = some (.quot η .ctor)) {u : Lean.Name} {n : Nat}
    {Γ : Ctx ζ (List.cons u List.nil).length 0 n} {Δ} {a r x : Lean.Expr} {t : Expr ζ (List.cons u List.nil).length n}
    (h : TrM E B (List.cons u List.nil) Γ Δ (.app (.app (.app (.const ``Quot.mk (List.cons (.param u) List.nil)) a) r) x) t) :
    ∃ a' r' x', t = .quotMk η (.param 0) a' r' x' ∧ TrM E B (List.cons u List.nil) Γ Δ a a' ∧
      TrM E B (List.cons u List.nil) Γ Δ r r' ∧ TrM E B (List.cons u List.nil) Γ Δ x x' := by
  obtain ⟨bs', hlen, hget, hsat⟩ :=
    EraseProof.TrM.special_inv (bs := List.cons a (List.cons r (List.cons x List.nil))) hB rfl h
  cases hsat with
  | quotEta _ hlt => simp [EraseProof.quotArity] at hlt hlen; omega
  | @quotMk _ _ _ _ rest _ u' hu =>
    have hr : rest = List.nil := by simpa using hlen
    subst hr
    simp [trLevel_param] at hu
    subst hu
    exact ⟨_, _, _, rfl, hget 0 _ _ rfl rfl, hget 1 _ _ rfl rfl, hget 2 _ _ rfl rfl⟩

/-- The type of `Quot.sound` with an equation at the level `l`. -/
def soundShape (ηeq : Head ζ (.inductive Metalean.Eq.sig)) (η : Head ζ .quot) (l : Level 1) : Expr ζ 1 0 :=
  .forallE (.sort (.param 0)) (.forallE (.forallE #0 (.forallE #0 .prop)) (.forallE #0 (.forallE #0 (.forallE (.app (.app #1 #2) #3)
    (Metalean.Quot.eqApp ηeq l (.quot η (.param 0) #0 #1) (.quotMk η (.param 0) #0 #1 #2) (.quotMk η (.param 0) #0 #1 #3))))))

theorem trM_sound {E : Env ζ} {B : Binds ζ} {η : Head ζ .quot} (hQ : B ``Quot = some (.quot η .type))
    (hM : B ``Quot.mk = some (.quot η .ctor)) {ηeq : Head ζ (.inductive Metalean.Eq.sig)} (he : B ``Eq = some (.ind ηeq 0))
    {u : Lean.Name} {l n b} {X : Expr ζ (List.cons u List.nil).length 0}
    (h : TrM E B (List.cons u List.nil) .nil List.nil (soundTy u l n b) X) : ∃ l', X = soundShape ηeq η l' := by
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain rfl := trM_sortParam hA
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain ⟨_, _, rfl, hA, hB⟩ := EraseProof.SrcDefeq.trM_forallE_inv hA
  obtain rfl := trM_var rfl hA
  obtain ⟨_, _, rfl, hA, hB⟩ := EraseProof.SrcDefeq.trM_forallE_inv hB
  obtain rfl := trM_var rfl hA
  obtain rfl := trM_prop hB
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain rfl := trM_var rfl hA
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain rfl := trM_var rfl hA
  obtain ⟨_, _, rfl, hA, h⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
  obtain ⟨_, _, rfl, hf, hb⟩ := NaturalModel.EraseSim.trM_app_inv (fun ⟨_, _, _, h, _⟩ => by cases h) hA
  obtain rfl := trM_var rfl hb
  obtain ⟨_, _, rfl, hf, ha⟩ := trM_bvarApp hf
  cases hf
  obtain rfl := trM_var rfl ha
  obtain ⟨l', _, _, _, rfl, -, hα, ha, hb⟩ := trM_eq he h
  obtain ⟨_, _, rfl, h1, h2⟩ := trM_quot hQ hα
  obtain rfl := trM_var rfl h1
  obtain rfl := trM_var rfl h2
  obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := trM_quotMk hM ha
  obtain rfl := trM_var rfl h1
  obtain rfl := trM_var rfl h2
  obtain rfl := trM_var rfl h3
  obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := trM_quotMk hM hb
  obtain rfl := trM_var rfl h1
  obtain rfl := trM_var rfl h2
  obtain rfl := trM_var rfl h3
  exact ⟨l', rfl⟩

/-- **The typing fixes the level of the equation.** -/
theorem sound_type {E : Env ζ} (hE : EnvWF E) {ηeq : Head ζ (.inductive Metalean.Eq.sig)} {η : Head ζ .quot}
    (hbe : (E.get ηeq).block = Metalean.Eq.block) {l l₀ : Level 1} (h : E[.nil] ⊢ soundShape ηeq η l : .sort l₀) :
    soundShape ηeq η l = quotSoundType ηeq η := by
  obtain ⟨h1, _, h⟩ := h.forallE_inv
  obtain ⟨h2, _, h⟩ := h.forallE_inv
  obtain ⟨h3, _, h⟩ := h.forallE_inv
  obtain ⟨h4, _, h⟩ := h.forallE_inv
  obtain ⟨h5, _, h⟩ := h.forallE_inv
  have hΓ : E[_] ⊢ ok := .snoc (.snoc (.snoc (.snoc (.snoc .nil h1) h2) h3) h4) h5
  have hq := (NaturalModel.E4.Gen.eqApp_inv hE hbe h).1
  obtain rfl := TypeEq.sort_model_inj hE hΓ (Defeq.quot_inv hq)
  rfl

/-! ## The three axioms -/

variable {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ}

/-- The type of the new axiom. -/
theorem axiom_typed {nl : Nat} {T : Expr ζ nl 0} (hE : EnvWF (E.snoc (.axiom T))) :
    (E.snoc (.axiom T))[.nil] ⊢ .const .here (fun i => .param i) : T.map EraseProof.wkS := by
  let ps : Fin nl → Level nl := fun i => .param i
  obtain ⟨_, hT⟩ := EntryWF.constType (Γ := (.nil : Ctx (ζ.snoc (.const .axiom nl)) nl 0 0)) (hE.entryWF .here) ps
  have h1 := Defeq.constDF hT
  have e : (((E.snoc (.axiom T)).get .here).constType{ps}).wkClosed (n := 0) = T.map EraseProof.wkS := by
    rw [show ps = fun i => .param i from rfl, Expr.instL_param]
    rfl
  exact e ▸ h1

theorem axiom_isType {nl : Nat} {T : Expr ζ nl 0} (hE : EnvWF (E.snoc (.axiom T))) : ∃ l, E[.nil] ⊢ T : .sort l := by
  cases Metalean.StructSemantics.entryWF_of_snoc hE with | «axiom» h => exact h

theorem axOK_propext (hP : ProgEnv P ζ E B) (hE : EnvWF E) (hL : EqLit E B) (hI : IffOK P) (h : AxOK E) {n b} {t : Expr ζ 0 0}
    (ht : TrM E B List.nil .nil List.nil (propextTy n b) t) (hwf : EnvWF (E.snoc (.axiom t))) : AxOK (E.snoc (.axiom t)) := by
  obtain ⟨⟨v, hv, hp, hi⟩, ⟨r, u, n', b', hr, hrl, hrt⟩⟩ := hI
  obtain ⟨ι, η, s, hB, h1, h2, -⟩ := hP.lookup_ind hv
  have hp := h1.symm.trans hp
  have hi := h2.symm.trans hi
  have hbEq : B ``Eq ≠ none := (EraseProof.NonRec.TrM.consts ht).2.2.2.1.1.1
  obtain ⟨b₀, hb₀⟩ := Option.ne_none_iff_exists'.mp hbEq
  obtain ⟨ηeq, rfl, hbe⟩ := hL _ hb₀
  obtain ⟨ls, rfl⟩ := trM_propext hb₀ hB hp hi ht
  obtain ⟨l, hT⟩ := axiom_isType hwf
  obtain ⟨-, -, X, t₀, hX, -, hty⟩ := hP.lookup hE hr
  obtain ⟨⟨nm, lps, ty⟩, _⟩ := r
  cases hrl
  cases hrt
  obtain ⟨h0, ls', c₀, rfl⟩ := trM_iffRec hB hp hi hX
  let E₁ := E.snoc (.inductive Metalean.Iff.block)
  have hE₁ : EnvWF E₁ := .snoc hE (.inductive (Metalean.Iff.wf _))
  have he : (E₁.get ηeq.there).block = Metalean.Eq.block :=
    (EraseProof.get_there_block ηeq).trans (by rw [hbe, Metalean.Eq.block_map])
  have hif : (E₁.get Head.here).block = Metalean.Iff.block := (block_map _ _).trans (Metalean.Iff.block_map _)
  have hE₂ := EnvWF.snoc hE₁ (.axiom (Metalean.ClassicalEnv.propextType_isType he hif))
  obtain ⟨_, h⟩ := h
  let pre : E.as ⟶ (E₁.snoc (.axiom (propextType ηeq.there Head.here))).as := .step (.step .refl)
  have hx : AxExt E (E₁.snoc (.axiom (propextType ηeq.there Head.here))) pre := .propext (.entry (.refl E) (fun h => by cases h)) he hif
  have hls : (fun i => (ls' i){z1}) = ls := by funext i; exact absurd i.isLt (by omega)
  have hty := EraseProof.Test.NV1.typed_of_eq ((hty.instLevel z1).map pre)
    ((congrArg (Expr.map pre.sigs) iffRecTu_inst).trans (iffRecT_map _))
  rw [hls] at hty
  have hT := Defeq.left (hT.map pre)
  erw [propextShape_map] at hT
  obtain ⟨a, ha⟩ := propext_elem hE₂ hi (ηeq := ηeq.there.there) (η' := Head.here.there)
    ((EraseProof.get_there_block ηeq.there).trans (by rw [he, Metalean.Eq.block_map]))
    ((EraseProof.get_there_block Head.here).trans (by rw [hif, Metalean.Iff.block_map])) ⟨_, hT⟩ hty
    (EraseProof.Test.NV1.typed_of_eq (axiom_typed hE₂) (by
      simp [propextType_eq, Expr.map, ifT, eqP, funext_iff, Fin.forall_fin_two]
      and_intros <;> rfl))
  exact ⟨_, h.inhab hx hE₂ (a := a) (by rw [propextShape_map]; exact ha)⟩

theorem axOK_choice (hP : ProgEnv P ζ E B) (hE : EnvWF E) (hI : NonemptyOK P) (h : AxOK E) {u n b}
    {t : Expr ζ (List.cons u List.nil).length 0} (ht : TrM E B (List.cons u List.nil) .nil List.nil (choiceTy u n b) t)
    (hwf : EnvWF (E.snoc (.axiom t))) : AxOK (E.snoc (.axiom t)) := by
  obtain ⟨⟨v, hv, hp, hi⟩, ⟨r, u', n', b', hr, hrl, hrt⟩⟩ := hI
  obtain ⟨ι, η, s, hB, h1, h2, -⟩ := hP.lookup_ind hv
  have hp := h1.symm.trans hp
  have hi := h2.symm.trans hi
  obtain rfl := trM_choice hB hp hi ht
  obtain ⟨l, hT⟩ := axiom_isType hwf
  obtain ⟨-, -, X, t₀, hX, -, hty⟩ := hP.lookup hE hr
  obtain ⟨⟨nm, lps, ty⟩, _⟩ := r
  cases hrl
  cases hrt
  obtain ⟨c₀, rfl⟩ := trM_nonemptyRec hB hp hi hX
  let E₁ := E.snoc (.inductive Metalean.Nonempty.block)
  have hE₁ : EnvWF E₁ := .snoc hE (.inductive (Metalean.Nonempty.wf _))
  have hne : (E₁.get Head.here).block = Metalean.Nonempty.block := (block_map _ _).trans (Metalean.Nonempty.block_map _)
  have hE₂ := EnvWF.snoc hE₁ (.axiom (Metalean.ClassicalEnv.classicalChoiceType_isType hne))
  obtain ⟨_, h⟩ := h
  let pre : E.as ⟶ (E₁.snoc (.axiom (classicalChoiceType Head.here))).as := .step (.step .refl)
  have hx : AxExt E (E₁.snoc (.axiom (classicalChoiceType Head.here))) pre := .choice (.entry (.refl E) (fun h => by cases h)) hne
  have hty := EraseProof.Test.NV1.typed_of_eq (hty.map pre) (nonemptyRecT_map _)
  have hT := Defeq.left (hT.map pre)
  erw [choiceShape_map] at hT
  obtain ⟨a, ha⟩ := choice_elem hE₂ hi (η' := Head.here.there)
    ((EraseProof.get_there_block Head.here).trans (by rw [hne, Metalean.Nonempty.block_map])) ⟨_, hT⟩ hty
    (EraseProof.Test.NV1.typed_of_eq (axiom_typed hE₂) (by
      simp [classicalChoiceType, Expr.map, funext_iff]
      rfl))
  exact ⟨_, h.inhab hx hE₂ (a := a) (by erw [choiceShape_map]; exact ha)⟩

theorem axOK_sound (hP : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : QuotOK P) (h : AxOK E) {u l n b}
    {t : Expr ζ (List.cons u List.nil).length 0} (ht : TrM E B (List.cons u List.nil) .nil List.nil (soundTy u l n b) t)
    (hwf : EnvWF (E.snoc (.axiom t))) : AxOK (E.snoc (.axiom t)) := by
  obtain ⟨⟨q, hq, hk⟩, ⟨q', hq', hk'⟩⟩ := hQ
  obtain ⟨η, hB⟩ := hP.lookup_quot hq
  obtain ⟨η', hB'⟩ := hP.lookup_quot hq'
  rw [hk] at hB
  rw [hk'] at hB'
  obtain rfl := hP.quot_head_unique hB hB'
  obtain ⟨ηeq, he, hbe⟩ := NaturalModel.E4.Gen.Mach.eqOK_of_quot hP hE hB
  obtain ⟨l', rfl⟩ := trM_sound hB hB' he ht
  obtain ⟨l₀, hT⟩ := axiom_isType hwf
  obtain ⟨_, h⟩ := h
  exact ⟨_, (sound_type hE hbe hT).symm ▸ h.quotSound hbe⟩

theorem axOK_entry {E : Env ζ} (h : AxOK E) {sig : Sig} {e : Entry ζ sig} (he : ¬ Metalean.StructSemantics.IsAxiom e) :
    AxOK (E.snoc e) := by
  obtain ⟨_, h⟩ := h; exact ⟨_, h.entry he⟩

theorem axOK_of_src {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (hP : ProgEnv P ζ E B) (hE : EnvWF E) (hA : AxSrc P)
    (hL : EqLit E B) : AxOK E := by
  induction hP with
  | nil => exact ⟨_, .refl _⟩
  | @«axiom» _ _ _ _ v t hP hfr _ _ ht ih =>
    have hE' := Metalean.StructSemantics.envWF_of_snoc hE
    have hL' := hL.down (hP.set_ext hfr _)
    have h := ih hE' hA.2 hL'
    obtain ⟨hv, -⟩ := hA
    obtain ⟨⟨nm, lps, ty⟩, uns⟩ := v
    cases hv with
    | propext n b _ h1 h2 h3 => cases h1; cases h2; exact axOK_propext hP hE' hL' h3 h ht hE
    | sound u l n b _ h1 h2 h3 => cases h1; cases h2; exact axOK_sound hP hE' h3 h ht hE
    | choice u n b _ h1 h2 h3 => cases h1; cases h2; exact axOK_choice hP hE' h3 h ht hE
  | defn hP hfr _ _ _ _ _ ih =>
    exact axOK_entry (ih (Metalean.StructSemantics.envWF_of_snoc hE) hA (hL.down (hP.set_ext hfr _))) nofun
  | thm hP hfr _ _ _ _ _ ih =>
    exact axOK_entry (ih (Metalean.StructSemantics.envWF_of_snoc hE) hA (hL.down (hP.set_ext hfr _))) nofun
  | «opaque» hP hfr _ _ _ _ _ _ ih =>
    exact axOK_entry (ih (Metalean.StructSemantics.envWF_of_snoc hE) hA (hL.down (hP.set_ext hfr _))) nofun
  | induct hP _ hfr _ hext _ _ ih =>
    exact axOK_entry (ih (Metalean.StructSemantics.envWF_of_snoc hE) hA.append (hL.down (hP.ext_ext hfr hext))) nofun
  | @quot _ _ _ _ ηEq qs B' hP _ _ hfr _ hext _ ih =>
    exact axOK_entry (ih (Metalean.StructSemantics.envWF_of_snoc hE) hA.append (hL.down (hP.ext_ext (decls := qs.map .quotInfo)
      (fun ci hci => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hci; exact hfr q hq)
      (by rw [List.map_map]; exact hext)))) nofun

/-- **Hole 4, closed.** -/
theorem axLink : AxLink LeanAx := by
  intro P ζ E B hA hP hE
  refine axOK_of_src hP hE hA.2 fun b hb => ?_
  obtain ⟨η, h1, h2⟩ := NaturalModel.E4.Gen.Mach.eqOK_of_declB hP hE hA.1 (by rw [hb]; simp)
  rw [hb] at h1
  exact ⟨η, Option.some.inj h1, h2⟩

end TypingLink
