import Hydropus.Univ.PartialEnd

/-!
# A checker for conversions under the equations of a branch

A tree (`Cvt`) names the rule of `CvJ` at each node, and the places of its judgements among the conclusions `js` of an accepted certificate. `cvk`
follows the tree from a term `a`, and gives the term `b` that is equal to `a` where the equations `G` hold. Of the 12 rules it has all but the one
for substitutions; symmetry is in the leaves.
-/

set_option autoImplicit false
set_option Elab.async false

open Metalean EraseProof

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.Metalean.StructSemantics.Cert
open _root_.NaturalModel.Struct3 (ν0)
open _root_.NaturalModel.E4.Gen (Guards)
open _root_.NaturalModel.E4.Gen.EnvEq (eqE eqE_sound indEqB indEqB_sound)

variable {ζ : Sigs}

/-! ## Judgements by their places -/

/-- The type of the judgement `a ≡ b` in `Γ` at the place `i`. -/
def eqAt (js : Array (Jd ζ 0)) (i : ℕ) {n : ℕ} (Γ : Ctx ζ 0 0 n) (a b : Expr ζ 0 n) : Option (Expr ζ 0 n) :=
  match js[i]? with
  | some j => if h : j.n = n then if j.same ⟨Γ, a, b, h ▸ j.t⟩ then some (h ▸ j.t) else none else none
  | none => none

/-- The level of the type `t`, by the judgement at the place `i`. -/
def srtAt (js : Array (Jd ζ 0)) (i : ℕ) {n : ℕ} (Γ : Ctx ζ 0 0 n) (t : Expr ζ 0 n) : Option (Level 0) :=
  match eqAt js i Γ t t with
  | some (.sort l) => some l
  | _ => none

/-- The results of `f`, if all are defined. -/
def seqF {α : Type} : {k : ℕ} → (f : Fin k → Option α) → Option {g : Fin k → α // ∀ i, f i = some (g i)}
  | 0, _ => some ⟨Fin.elim0, fun i => i.elim0⟩
  | _ + 1, f => match h : f 0, seqF fun i => f i.succ with
    | some a, some ⟨g, hg⟩ => some ⟨Fin.cons a g, Fin.cases h hg⟩
    | _, _ => none

theorem guard_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  by_cases h : p <;> simp [guard, h]

theorem discard_some {α : Type} {x : Option α} {u : PUnit} : discard x = some u ↔ ∃ a, x = some a := by
  cases x with
  | none => exact ⟨nofun, nofun⟩
  | some a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩

section
variable {J : Judg ζ} {js : Array (Jd ζ 0)} (hj : ∀ j ∈ js, J j.Γ j.a j.b j.t)
include hj

theorem eqAt_ok {i n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n} (h : eqAt js i Γ a b = some t) : J Γ a b t := by
  unfold eqAt at h
  split at h
  · rename_i j hm
    split at h
    · rename_i hn
      split at h
      · rename_i hs
        have h1 := hj j (Array.mem_of_getElem? hm)
        rw [Jd.same_eq hs] at h1
        cases h; exact h1
      · cases h
    · cases h
  · cases h

theorem srtAt_ok {i n : ℕ} {Γ : Ctx ζ 0 0 n} {t : Expr ζ 0 n} {l : Level 0} (h : srtAt js i Γ t = some l) : J Γ t t (.sort l) := by
  unfold srtAt at h
  split at h
  · rename_i h1; cases h; exact eqAt_ok hj h1
  · cases h

end

/-! ## The tree -/

/-- A tree of rule instances of `CvJ`. The numbers are places of judgements, except in `guard` (the place of the equation) and `cong`. A leaf with
`flip` is read from right to left. -/
inductive Cvt (ζ : Sigs) : Type
  | eq (flip : Bool) {m : ℕ} (b : Expr ζ 0 m) (i : ℕ)
  | guard (flip : Bool) (g : ℕ)
  | trans (s t : Cvt ζ)
  | app (s t : Cvt ζ)
  | lam (i j k l : ℕ) (gs : List (ℕ × ℕ × ℕ)) (t : Cvt ζ)
  | proofs {m : ℕ} (b : Expr ζ 0 m) (i i' j j' : ℕ)
  | eqn {m : ℕ} (η : Head ζ (.inductive Eq.sig)) (pr α b : Expr ζ 0 m) (p q i j k : ℕ) (t : Cvt ζ)
  | cong (k : ℕ) (ts : Fin k → Cvt ζ)

/-- The equations of `G` that go under a `λ`: the place of each, and those of the judgements of its two sides. -/
def under (js : Array (Jd ζ 0)) {n : ℕ} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) : List (ℕ × ℕ × ℕ) → Option (Guards ζ n)
  | .nil => some .nil
  | (g, i, j) :: gs => do
    let p ← G[g]?
    discard <| eqAt js i Γ p.1 p.1
    discard <| eqAt js j Γ p.2 p.2
    return p :: (← under js Γ G gs)

/-- **The checker**: the term that the tree gives for `a`. -/
def cvk (E : Env ζ) (js : Array (Jd ζ 0)) : Cvt ζ → {n : ℕ} → Ctx ζ 0 0 n → Guards ζ n → Expr ζ 0 n → Option (Expr ζ 0 n)
  | .eq (m := m) flip b i, n, Γ, _, a =>
    if h : m = n then do
      discard <| if flip then eqAt js i Γ (h ▸ b) a else eqAt js i Γ a (h ▸ b)
      return h ▸ b
    else none
  | .guard flip g, _, _, G, a => do
    let p ← G[g]?
    guard (eqE a (if flip then p.2 else p.1))
    return if flip then p.1 else p.2
  | .trans s t, _, Γ, G, a => do cvk E js t Γ G (← cvk E js s Γ G a)
  | .app s t, _, Γ, G, a => match a with
    | .app f x => do return .app (← cvk E js s Γ G f) (← cvk E js t Γ G x)
    | _ => none
  | .lam i j k l gs t, _, Γ, G, a => match a with
    | .lam A b => do
      discard <| srtAt js i Γ A
      let B ← eqAt js j (Γ.snoc A) b b
      discard <| srtAt js l (Γ.snoc A) B
      let G₀ ← under js Γ G gs
      let b' ← cvk E js t (Γ.snoc A) (G₀.map fun p => (p.1.wk, p.2.wk)) b
      guard (eqE (← eqAt js k (Γ.snoc A) b' b') B)
      return .lam A b'
    | _ => none
  | .proofs (m := m) b i i' j j', n, Γ, _, a =>
    if h : m = n then do
      let A ← eqAt js i Γ a a
      guard (eqE (← eqAt js i' Γ A A) (.sort .zero))
      let B ← eqAt js j Γ (h ▸ b) (h ▸ b)
      guard (eqE (← eqAt js j' Γ B B) (.sort .zero))
      return h ▸ b
    else none
  | .eqn (m := m) η pr α b p q i j k t, n, Γ, G, a =>
    if h : m = n then do
      let l ← srtAt js i Γ (h ▸ α : Expr ζ 0 n)
      let T := Quot.eqApp η l (h ▸ α) a (h ▸ b)
      guard (indEqB (E.get η).block Eq.block)
      guard (eqE (← cvk E js t Γ G (← eqAt js p Γ (h ▸ pr) (h ▸ pr))) T)
      discard <| srtAt js q Γ T
      guard (eqE (← eqAt js j Γ a a) (h ▸ α))
      guard (eqE (← eqAt js k Γ (h ▸ b) (h ▸ b)) (h ▸ α))
      return h ▸ b
    else none
  | .cong k ts, _, Γ, G, a => match a with
    | .ind (ι := ι) η s ls ps is =>
      if h : k = ι.nparams + ι.nindices s then do
        let ps' ← seqF fun p => cvk E js (ts ⟨p.val, by omega⟩) Γ G (ps p)
        let is' ← seqF fun i => cvk E js (ts ⟨ι.nparams + i.val, by omega⟩) Γ G (is i)
        return .ind η s ls ps'.1 is'.1
      else none
    | .ctor (ι := ι) η s c ls ps fds rs =>
      if h : k = ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields then do
        let ps' ← seqF fun p => cvk E js (ts ⟨p.val, by omega⟩) Γ G (ps p)
        let fds' ← seqF fun f => cvk E js (ts ⟨ι.nparams + f.val, by omega⟩) Γ G (fds f)
        let rs' ← seqF fun f => cvk E js (ts ⟨ι.nparams + (ι.ctors s c).nfields + f.val, by omega⟩) Γ G (rs f)
        return .ctor η s c ls ps'.1 fds'.1 rs'.1
      else none
    | .recr (ι := ι) η s ls l ps ms mins is maj =>
      if h : k = ι.nindices s + 1 then do
        let is' ← seqF fun i => cvk E js (ts ⟨i.val, by omega⟩) Γ G (is i)
        return .recr η s ls l ps ms mins is'.1 (← cvk E js (ts ⟨ι.nindices s, by omega⟩) Γ G maj)
      else none
    | _ => none

/-! ## The checker is correct -/

section
variable {E : Env ζ} {J : Judg ζ} {js : Array (Jd ζ 0)} (hj : ∀ j ∈ js, J j.Γ j.a j.b j.t)
  (hd : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}, J Γ a b t → E[Γ] ⊢ a ≡ b : t)
include hj hd

/-- Reads a hypothesis `cvk … = some _` as the results of its parts. -/
local macro "parts " h:ident : tactic => `(tactic| simp only [cvk, under, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, discard_some,
  Option.pure_def, Option.some.injEq, exists_const, reduceCtorEq] at $h:ident)

theorem under_ok {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} : ∀ {gs : List (ℕ × ℕ × ℕ)} {G₀ : Guards ζ n}, under js Γ G gs = some G₀ →
    ∀ p ∈ G₀, p ∈ G ∧ _root_.NaturalModel.E4.Gen.Typed E Γ p.1 ∧ _root_.NaturalModel.E4.Gen.Typed E Γ p.2
  | .nil, _, h, p, hp => by cases h; cases hp
  | (g, i, j) :: gs, _, h, p, hp => by
    parts h
    obtain ⟨q, hq, ⟨_, h1⟩, ⟨_, h2⟩, G₁, h3, rfl⟩ := h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨List.mem_of_getElem? hq, ⟨_, hd (eqAt_ok hj h1)⟩, _, hd (eqAt_ok hj h2)⟩
    · exact under_ok h3 p hp

/-- **An accepted tree gives a conversion under the equations.** -/
theorem cvk_ok : ∀ (τ : Cvt ζ) {n : ℕ} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) (a b : Expr ζ 0 n), cvk E js τ Γ G a = some b → CvJ E J Γ G a b := by
  intro τ
  induction τ with
  | eq flip b i =>
    intro n Γ G a b' h
    simp only [cvk] at h
    split at h
    · rename_i hm; subst hm
      parts h
      obtain ⟨⟨T, h1⟩, rfl⟩ := h
      cases flip
      · exact .defeq (eqAt_ok hj h1)
      · exact .symm (.defeq (eqAt_ok hj h1))
    · cases h
  | guard flip g =>
    intro n Γ G a b h
    parts h
    obtain ⟨p, h1, h2, rfl⟩ := h
    obtain rfl := eqE_sound h2
    cases flip
    · exact .guard (List.mem_of_getElem? h1)
    · exact .symm (.guard (List.mem_of_getElem? h1))
  | trans s t ihs iht =>
    intro n Γ G a b h
    parts h
    obtain ⟨c, h1, h2⟩ := h
    exact .trans (ihs Γ G a c h1) (iht Γ G c b h2)
  | app s t ihs iht =>
    intro n Γ G a b h
    cases a <;> simp only [cvk, reduceCtorEq] at h
    parts h
    obtain ⟨f, h1, x, h2, rfl⟩ := h
    exact .app (ihs Γ G _ f h1) (iht Γ G _ x h2)
  | lam i j k l gs t ih =>
    intro n Γ G a b h
    cases a <;> simp only [cvk, reduceCtorEq] at h
    parts h
    obtain ⟨⟨_, h1⟩, B, h2, ⟨_, h3⟩, G₀, h4, b', h5, B', h6, h7, rfl⟩ := h
    obtain rfl := eqE_sound h7
    exact .lam G₀ (hd (srtAt_ok hj h1)) (eqAt_ok hj h2) (eqAt_ok hj h6) (srtAt_ok hj h3) (under_ok hj hd h4) (ih _ _ _ _ h5)
  | proofs b i i' j j' =>
    intro n Γ G a b' h
    simp only [cvk] at h
    split at h
    · rename_i hm; subst hm
      parts h
      obtain ⟨A, h1, _, h2, h3, B, h4, _, h5, h6, rfl⟩ := h
      obtain rfl := eqE_sound h3
      obtain rfl := eqE_sound h6
      exact .proofs (eqAt_ok hj h1) (eqAt_ok hj h2) (eqAt_ok hj h4) (eqAt_ok hj h5)
    · cases h
  | eqn η pr α b p q i j k t ih =>
    intro n Γ G a b' h
    simp only [cvk] at h
    split at h
    · rename_i hm; subst hm
      parts h
      obtain ⟨l, h1, h2, A, h3, T, h4, h5, ⟨_, h6⟩, _, h7, h8, _, h9, h10, rfl⟩ := h
      obtain rfl := eqE_sound h5
      obtain rfl := eqE_sound h8
      obtain rfl := eqE_sound h10
      exact .eqn η (indEqB_sound h2) (eqAt_ok hj h3) (ih Γ G A _ h4) (srtAt_ok hj h6) (srtAt_ok hj h1) (eqAt_ok hj h7) (eqAt_ok hj h9)
    · cases h
  | cong k ts ih =>
    intro n Γ G a b h
    cases a <;> simp only [cvk, reduceCtorEq] at h
    · split at h
      · parts h
        obtain ⟨ps', -, is', -, rfl⟩ := h
        exact .ind (fun p => ih _ Γ G _ _ (ps'.2 p)) fun i => ih _ Γ G _ _ (is'.2 i)
      · cases h
    · split at h
      · parts h
        obtain ⟨ps', -, fds', -, rs', -, rfl⟩ := h
        exact .ctor (fun p => ih _ Γ G _ _ (ps'.2 p)) (fun f => ih _ Γ G _ _ (fds'.2 f)) fun f => ih _ Γ G _ _ (rs'.2 f)
      · cases h
    · split at h
      · parts h
        obtain ⟨is', -, maj', h1, rfl⟩ := h
        exact .recr (fun i => ih _ Γ G _ _ (is'.2 i)) (ih _ Γ G _ _ h1)
      · cases h

end

end Pm.NaturalModel.E4.Gen
