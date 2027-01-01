import NaturalModel.Er.Gen.LevelBound

/-!
# Each accepted program has derivations with bounded levels

`LevelBound` names the bound `M + 2`, and has no proof. Here is what holds without it: a derivation is finite, so it has a largest level, and
a program has finitely many declarations at finitely many instances.

* `DefeqB.mono`: a larger set of levels.
* `exists_defeqB`: each derivation is one with levels up to some `k`.
* `levels_bounded`: **for each program that the check types there is a `k`** such that the main term, the type of each declaration and the value
  of each definition and opaque constant have derivations with levels up to `k`, at all instances.

The number `k` is not computed: the type checker returns the proposition that there is a derivation. The proof of a theorem has no
derivation in the environment (`ProgEnv.thm`), so the statement has only its type.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Lvl

open Lean Erasure EraseProof
open Metalean (Env Sigs Head Defeq)

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-! ## A larger set of levels -/

theorem LvOK.mono {al al' : Metalean.Level ℓ → Prop} (H : ∀ l, al l → al' l) {n : Nat} (e : Metalean.Expr ζ ℓ n) (h : LvOK al e) : LvOK al' e := by
  induction e <;> simp only [LvOK] at h ⊢ <;> grind

theorem JOk.mono {al al' : Metalean.Level ℓ → Prop} (H : ∀ l, al l → al' l) {n : Nat} {a b t : Metalean.Expr ζ ℓ n} (h : JOk al a b t) :
    JOk al' a b t := ⟨LvOK.mono H _ h.1, LvOK.mono H _ h.2.1, LvOK.mono H _ h.2.2⟩

theorem DefeqB.mono {al al' : Metalean.Level ℓ → Prop} (H : ∀ l, al l → al' l) {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {a b t : Metalean.Expr ζ ℓ n} (h : DefeqB E al Γ a b t) : DefeqB E al' Γ a b t := by
  induction h with
  | var _ j i1 => exact .var i1 (j.mono H)
  | symm _ j i1 => exact .symm i1 (j.mono H)
  | trans _ _ j i1 i2 => exact .trans i1 i2 (j.mono H)
  | sortDF j => exact .sortDF (j.mono H)
  | constDF _ j i1 => exact .constDF i1 (j.mono H)
  | indDF _ _ j i1 i2 => exact .indDF i1 i2 (j.mono H)
  | ctorDF _ _ _ _ _ _ j i1 i2 i3 i4 i5 i6 => exact .ctorDF i1 i2 i3 i4 i5 i6 (j.mono H)
  | recrDF h _ _ _ _ _ _ j i1 i2 i3 i4 i5 i6 => exact .recrDF h i1 i2 i3 i4 i5 i6 (j.mono H)
  | appDF _ _ _ _ _ j i1 i2 i3 i4 i5 => exact .appDF i1 i2 i3 i4 i5 (j.mono H)
  | lamDF _ _ _ _ _ j i1 i2 i3 i4 i5 => exact .lamDF i1 i2 i3 i4 i5 (j.mono H)
  | forallEDF _ _ _ j i1 i2 i3 => exact .forallEDF i1 i2 i3 (j.mono H)
  | defeqDF _ _ j i1 i2 => exact .defeqDF i1 i2 (j.mono H)
  | beta _ _ _ _ _ _ j i1 i2 i3 i4 i5 i6 => exact .beta i1 i2 i3 i4 i5 i6 (j.mono H)
  | zeta _ _ _ _ j i1 i2 i3 i4 => exact .zeta i1 i2 i3 i4 (j.mono H)
  | eta _ _ _ _ _ j i1 i2 i3 i4 i5 => exact .eta i1 i2 i3 i4 i5 (j.mono H)
  | etaStruct h _ _ _ j i1 i2 i3 => exact .etaStruct h i1 i2 i3 (j.mono H)
  | proofIrrel _ _ _ j i1 i2 i3 => exact .proofIrrel i1 i2 i3 (j.mono H)
  | iota h _ _ _ _ _ _ _ _ j i1 i2 i3 i4 i5 i6 i7 i8 => exact .iota h i1 i2 i3 i4 i5 i6 i7 i8 (j.mono H)
  | quotDF _ _ j i1 i2 => exact .quotDF i1 i2 (j.mono H)
  | quotMkDF _ _ _ j i1 i2 i3 => exact .quotMkDF i1 i2 i3 (j.mono H)
  | quotLiftDF _ _ _ _ _ _ j i1 i2 i3 i4 i5 i6 => exact .quotLiftDF i1 i2 i3 i4 i5 i6 (j.mono H)
  | quotIndDF _ _ _ _ _ _ j i1 i2 i3 i4 i5 i6 => exact .quotIndDF i1 i2 i3 i4 i5 i6 (j.mono H)
  | quotIota _ _ _ _ _ _ _ _ j i1 i2 i3 i4 i5 i6 i7 i8 => exact .quotIota i1 i2 i3 i4 i5 i6 i7 i8 (j.mono H)
  | delta _ _ j i1 i2 => exact .delta i1 i2 (j.mono H)

/-! ## Finitely many bounds -/

/-- The property `p` holds from some number on. -/
def Ev (p : Nat → Prop) : Prop := ∃ k, ∀ m, k ≤ m → p m

theorem Ev.and {p q : Nat → Prop} : Ev p → Ev q → Ev fun k => p k ∧ q k
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨max a b, fun m hm => ⟨ha m (by omega), hb m (by omega)⟩⟩

theorem Ev.of {p : Nat → Prop} (h : ∀ k, p k) : Ev p := ⟨0, fun m _ => h m⟩

theorem Ev.imp {p q : Nat → Prop} (H : ∀ k, p k → q k) : Ev p → Ev q
  | ⟨a, ha⟩ => ⟨a, fun m hm => H m (ha m hm)⟩

theorem Ev.list {α : Type} {p : α → Nat → Prop} : ∀ {xs : List α}, (∀ x ∈ xs, Ev (p x)) → Ev fun k => ∀ x ∈ xs, p x k
  | .nil, _ => .of fun _ _ h => by cases h
  | x :: xs, h => ((h x List.mem_cons_self).and (Ev.list fun y hy => h y (List.mem_cons_of_mem _ hy))).imp fun _ hk y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hk.1
      · exact hk.2 y hy

theorem Ev.fin {n : Nat} {p : Fin n → Nat → Prop} (h : ∀ i, Ev (p i)) : Ev fun k => ∀ i, p i k :=
  (Ev.list (xs := List.finRange n) fun i _ => h i).imp fun _ hk i => hk i (List.mem_finRange i)

theorem ev_le (ns : List Nat) (l : Metalean.Level ℓ) : Ev fun k => LeAt ns k l := ⟨_, fun _ h => h⟩

theorem ev_lvOK (ns : List Nat) {n : Nat} (e : Metalean.Expr ζ ℓ n) : Ev fun k => LvOK (LeAt ns k) e := by
  induction e <;> simp only [LvOK] <;>
    first
    | exact .of fun _ => trivial
    | (repeat' first | apply Ev.and | exact ev_le ns _ | (refine Ev.fin fun _ => ?_) | apply_assumption)

theorem ev_jOk (ns : List Nat) {n : Nat} (a b t : Metalean.Expr ζ ℓ n) : Ev fun k => JOk (LeAt ns k) a b t :=
  (ev_lvOK ns a).and ((ev_lvOK ns b).and (ev_lvOK ns t))

/-! ## A derivation has a largest level -/

/-- **Each derivation has a bound**, and it is one for every larger bound. -/
theorem ev_defeqB (ns : List Nat) {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {a b t : Metalean.Expr ζ ℓ n} (h : Defeq E Γ a b t) :
    Ev fun k => DefeqB E (LeAt ns k) Γ a b t := by
  have J {n : Nat} (a b t : Metalean.Expr ζ ℓ n) := ev_jOk ns a b t
  induction h with
  | var _ i1 => exact (i1.and (J ..)).imp fun _ h => .var h.1 h.2
  | symm _ i1 => exact (i1.and (J ..)).imp fun _ h => .symm h.1 h.2
  | trans _ _ i1 i2 => exact (i1.and (i2.and (J ..))).imp fun _ h => .trans h.1 h.2.1 h.2.2
  | sortDF => exact (J ..).imp fun _ h => .sortDF h
  | constDF _ i1 => exact (i1.and (J ..)).imp fun _ h => .constDF h.1 h.2
  | indDF _ _ i1 i2 => exact ((Ev.fin i1).and ((Ev.fin i2).and (J ..))).imp fun _ h => .indDF h.1 h.2.1 h.2.2
  | ctorDF _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 =>
    exact ((Ev.fin i1).and ((Ev.fin i2).and ((Ev.fin i3).and ((Ev.fin i4).and ((Ev.fin i5).and (i6.and (J ..))))))).imp
      fun _ h => .ctorDF h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  | recrDF h₀ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 =>
    exact ((Ev.fin i1).and ((Ev.fin i2).and ((Ev.fin fun s => Ev.fin (i3 s)).and ((Ev.fin i4).and (i5.and (i6.and (J ..))))))).imp
      fun _ h => .recrDF h₀ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  | appDF _ _ _ _ _ i1 i2 i3 i4 i5 =>
    exact (i1.and (i2.and (i3.and (i4.and (i5.and (J ..)))))).imp fun _ h => .appDF h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  | lamDF _ _ _ _ _ i1 i2 i3 i4 i5 =>
    exact (i1.and (i2.and (i3.and (i4.and (i5.and (J ..)))))).imp fun _ h => .lamDF h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  | forallEDF _ _ _ i1 i2 i3 =>
    exact (i1.and (i2.and (i3.and (J ..)))).imp fun _ h => .forallEDF h.1 h.2.1 h.2.2.1 h.2.2.2
  | defeqDF _ _ i1 i2 => exact (i1.and (i2.and (J ..))).imp fun _ h => .defeqDF h.1 h.2.1 h.2.2
  | beta _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 =>
    exact (i1.and (i2.and (i3.and (i4.and (i5.and (i6.and (J ..))))))).imp
      fun _ h => .beta h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  | zeta _ _ _ _ i1 i2 i3 i4 =>
    exact (i1.and (i2.and (i3.and (i4.and (J ..))))).imp fun _ h => .zeta h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  | eta _ _ _ _ _ i1 i2 i3 i4 i5 =>
    exact (i1.and (i2.and (i3.and (i4.and (i5.and (J ..)))))).imp fun _ h => .eta h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  | etaStruct h₀ _ _ _ i1 i2 i3 =>
    exact ((Ev.fin i1).and (i2.and (i3.and (J ..)))).imp fun _ h => .etaStruct h₀ h.1 h.2.1 h.2.2.1 h.2.2.2
  | proofIrrel _ _ _ i1 i2 i3 =>
    exact (i1.and (i2.and (i3.and (J ..)))).imp fun _ h => .proofIrrel h.1 h.2.1 h.2.2.1 h.2.2.2
  | iota h₀ _ _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 i7 i8 =>
    exact ((Ev.fin i1).and ((Ev.fin i2).and ((Ev.fin fun s => Ev.fin (i3 s)).and ((Ev.fin i4).and ((Ev.fin i5).and (i6.and (i7.and
      (i8.and (J ..))))))))).imp fun _ h => .iota h₀ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
        h.2.2.2.2.2.2.2.2
  | quotDF _ _ i1 i2 => exact (i1.and (i2.and (J ..))).imp fun _ h => .quotDF h.1 h.2.1 h.2.2
  | quotMkDF _ _ _ i1 i2 i3 => exact (i1.and (i2.and (i3.and (J ..)))).imp fun _ h => .quotMkDF h.1 h.2.1 h.2.2.1 h.2.2.2
  | quotLiftDF _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 =>
    exact (i1.and (i2.and (i3.and (i4.and (i5.and (i6.and (J ..))))))).imp
      fun _ h => .quotLiftDF h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  | quotIndDF _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 =>
    exact (i1.and (i2.and (i3.and (i4.and (i5.and (i6.and (J ..))))))).imp
      fun _ h => .quotIndDF h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  | quotIota _ _ _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 i7 i8 =>
    exact (i1.and (i2.and (i3.and (i4.and (i5.and (i6.and (i7.and (i8.and (J ..))))))))).imp
      fun _ h => .quotIota h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2
  | delta _ _ i1 i2 => exact (i1.and (i2.and (J ..))).imp fun _ h => .delta h.1 h.2.1 h.2.2

theorem exists_defeqB (ns : List Nat) {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {a b t : Metalean.Expr ζ ℓ n} (h : Defeq E Γ a b t) :
    ∃ k, DefeqB E (LeAt ns k) Γ a b t := (ev_defeqB ns h).elim fun k hk => ⟨k, hk k (Nat.le_refl k)⟩

/-! ## The program -/

/-- The declarations of `P` have, at the instances `W`, derivations with levels up to `k`: the type of each declaration, and the value of
each definition and opaque constant. Unlike `BoundAt` it speaks of one translation of each term: the translation is not a function, since that
of a projection depends on a derivation. -/
def BoundSome {P : List ConstantInfo} (g : ProgModel.Gen.GEnv P) (W : Insts) (k : Nat) : Prop :=
  ∀ ci ∈ P, ∀ ns, In (ci.name, ns) W →
    (∃ t l, TrM g.E g.B ci.levelParams .nil .nil ci.type t ∧ DefeqB g.E (LeAt ns k) .nil t t (.sort l)) ∧
    ∀ v, ci.value? (allowOpaque := true) = some v → IsThm ci = false →
      ∃ a t, TrM g.E g.B ci.levelParams .nil .nil v a ∧ DefeqB g.E (LeAt ns k) .nil a a t

theorem ev_boundSome {P : List ConstantInfo} (g : ProgModel.Gen.GEnv P) (W : Insts) : Ev (BoundSome g W) := by
  have key : Ev fun k => ∀ ci ∈ P, ∀ ns ∈ W.getD ci.name .nil,
      (∃ t l, TrM g.E g.B ci.levelParams .nil .nil ci.type t ∧ DefeqB g.E (LeAt ns k) .nil t t (.sort l)) ∧
      ∀ v, ci.value? (allowOpaque := true) = some v → IsThm ci = false →
        ∃ a t, TrM g.E g.B ci.levelParams .nil .nil v a ∧ DefeqB g.E (LeAt ns k) .nil a a t := by
    refine Ev.list fun ci hci => Ev.list fun ns _ => Ev.and ?_ ?_
    · obtain ⟨-, -, T, t₀, hT, -, hty⟩ := g.henv.lookup g.hwf (CasesWhred.findDecl_of_nodup g.henv.fresh hci)
      obtain ⟨l, hl⟩ := hty.regular
      exact (ev_defeqB ns hl).imp fun _ h => ⟨T, l, hT, h⟩
    · cases hv : ci.value? (allowOpaque := true) with
      | none => exact .of fun _ v h => by cases h
      | some v =>
        by_cases ht : IsThm ci = false
        · obtain ⟨a, T, ha, hty⟩ := Steps.ProgEnv.value_typed g.henv g.hwf hci hv ht
          exact (ev_defeqB ns hty).imp fun _ h v' hv' _ => by cases hv'; exact ⟨a, T, ha, h⟩
        · exact .of fun _ _ _ h => absurd h ht
  exact key.imp fun _ h ci hci ns hns => h ci hci ns hns

/-- **Each program that the check types has derivations with levels up to some `k`**: for the main term, and for all its declarations at the
instances that it reaches. With `LevelBound`, `k` would be the largest ground level and 2; here it is not computed. -/
theorem levels_bounded {k : Nat} {P : List ConstantInfo} {e : Lean.Expr} (Q : List (List ConstantInfo)) (h : srcTyped k P e = true) :
    ∃ g, buildEnvQ k P.length P = .ok g ∧ ∃ p, natTermAt g k k e = some p ∧
      ∃ m, DefeqB g.E (LeAt .nil m) .nil p.1.2 p.1.2 (Test.NVL.mN p.1.1) ∧ BoundSome g (instances (fun _ => none) Q e) m := by
  obtain ⟨g, h1, -, -, p, h2⟩ := srcTyped_run h
  obtain ⟨m, hm⟩ := (ev_defeqB .nil p.2.2.2.2).and (ev_boundSome g (instances (fun _ => none) Q e))
  exact ⟨g, h1, p, h2, m, hm m (Nat.le_refl m)⟩

end NaturalModel.E4.Gen.Lvl
