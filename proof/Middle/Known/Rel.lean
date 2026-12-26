import Middle.Known.Defs

/-!
# Known-function calls: the invariant

* `Inv K ρ`: every known partial application `(y, f, zs)` of `K` is a partial application of `f`
  to the values of `zs` in `ρ`.

Lemmas: lookups and argument values under bindings that the invariant does not read, and the
preservation of `Inv` by the bindings (`extendK`, `kill`, `killAll`). The value relation of the
pass, `VR ar`, is an instance of the λpure passes' relation `LPure.V` (`Middle/Known/Val.lean`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Known

open LcnfProof.Impure

instance instLawfulBEqFVarIdKnown : LawfulBEq FVarId where
  eq_of_beq {a b} h := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    have : (a == b) = true := h
    rw [eq_of_beq this]
  rfl {a} := by obtain ⟨a⟩ := a; exact beq_self_eq_true a

instance instLawfulMonadResKnown : LawfulMonad LcnfProof.Res := LawfulMonad.mk'
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

/-- The known partial applications hold in `ρ`. -/
def Inv (K : KEnv) (ρ : IEnv) : Prop :=
  ∀ y f zs, (y, f, zs) ∈ K → ∃ us, ρ.find? y = some (.pap f us) ∧ LcnfProof.Impure.argVals ρ zs = .ok us



/-! ## Lookups and arguments -/

theorem find?_cons_eq {x : FVarId} {v : IVal} {ρ : IEnv} :
    IEnv.find? ((x, v) :: ρ) x = some v := by
  simp [IEnv.find?]

theorem find?_cons_ne {x y : FVarId} {v : IVal} {ρ : IEnv} (h : y ≠ x) :
    IEnv.find? ((y, v) :: ρ) x = IEnv.find? ρ x := by
  simp [IEnv.find?, h]

theorem mapM_argVal_length {ρ : IEnv} : ∀ {l : List (Arg .impure)} {vs : List IVal},
    l.mapM (LcnfProof.Impure.argVal ρ) = .ok vs → vs.length = l.length
  | [], vs, h => by cases h; rfl
  | a :: l, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, -, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    simp [mapM_argVal_length h3]

theorem argVals_length {ρ : IEnv} {args : Array (Arg .impure)} {vs : List IVal}
    (h : LcnfProof.Impure.argVals ρ args = .ok vs) : vs.length = args.size := by
  have := mapM_argVal_length h
  simpa using this

theorem argVals_append {ρ : IEnv} {zs args : Array (Arg .impure)} {us vs : List IVal}
    (h1 : LcnfProof.Impure.argVals ρ zs = .ok us) (h2 : LcnfProof.Impure.argVals ρ args = .ok vs) :
    LcnfProof.Impure.argVals ρ (zs ++ args) = .ok (us ++ vs) := by
  unfold LcnfProof.Impure.argVals at h1 h2 ⊢
  rw [Array.toList_append, List.mapM_append, h1, h2]
  rfl

/-! ## The invariant -/

/-- `LcnfProof.Impure.argVal` does not read a variable that the argument does not mention. -/
theorem argVal_cons_ne {x : FVarId} {w : IVal} {ρ : IEnv} {a : Arg .impure}
    (h : (match a with | .fvar y => y == x | _ => false) = false) :
    LcnfProof.Impure.argVal ((x, w) :: ρ) a = LcnfProof.Impure.argVal ρ a := by
  cases a with
  | fvar y =>
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    simp only [LcnfProof.Impure.argVal]
    rw [find?_cons_ne (fun e => h e.symm)]
  | _ => rfl

theorem argVals_cons_ne {x : FVarId} {w : IVal} {ρ : IEnv} {zs : Array (Arg .impure)}
    (h : argsMention x zs = false) : LcnfProof.Impure.argVals ((x, w) :: ρ) zs = LcnfProof.Impure.argVals ρ zs := by
  unfold LcnfProof.Impure.argVals
  unfold argsMention at h
  generalize zs.toList = l at h ⊢
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.mapM_cons, List.mapM_cons, argVal_cons_ne h.1, ih h.2]

theorem mem_kill {x : FVarId} {K : KEnv} {e : FVarId × Name × Array (Arg .impure)} :
    e ∈ kill x K ↔ e ∈ K ∧ e.1 ≠ x ∧ argsMention x e.2.2 = false := by
  simp [kill, List.mem_filter, bne_iff_ne]

/-- `kill x` keeps the invariant under a new binding of `x`. -/
theorem Inv.kill {K : KEnv} {ρ : IEnv} (h : Inv K ρ) (x : FVarId) (w : IVal) :
    Inv (Known.kill x K) ((x, w) :: ρ) := by
  intro y f zs hm
  obtain ⟨hm, hy, hz⟩ := mem_kill.mp hm
  obtain ⟨us, h1, h2⟩ := h y f zs hm
  refine ⟨us, ?_, ?_⟩
  · rw [find?_cons_ne (fun e => hy e.symm)]; exact h1
  · rw [argVals_cons_ne hz]; exact h2

theorem Inv.extendK {K : KEnv} {ρ : IEnv} (h : Inv K ρ) (x : FVarId) (v : LetValue .impure)
    (w : IVal) (hw : ∀ f zs (hp : (.impure : Purity) = .impure), v = .pap f zs hp →
      ∃ us, w = .pap f us ∧ LcnfProof.Impure.argVals ρ zs = .ok us) :
    Inv (Known.extendK K x v) ((x, w) :: ρ) := by
  cases v with
  | pap f zs hp =>
    simp only [Known.extendK]
    split
    · exact h.kill x w
    · rename_i hz
      simp only [Bool.not_eq_true] at hz
      obtain ⟨us, rfl, h1⟩ := hw f zs hp rfl
      intro y g zs' hm
      rcases List.mem_cons.mp hm with e | hm
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        refine ⟨us, ?_, ?_⟩
        · rw [find?_cons_eq]
        · rw [argVals_cons_ne hz]; exact h1
      · exact h.kill x _ y g zs' hm
  | _ => exact h.kill x w

theorem mem_killAll : ∀ {ps : List FVarId} {K : KEnv} {e : FVarId × Name × Array (Arg .impure)},
    e ∈ Known.killAll ps K → e ∈ K ∧ ∀ p ∈ ps, e.1 ≠ p ∧ argsMention p e.2.2 = false
  | [], _, _, h => ⟨h, fun _ hp => by simp at hp⟩
  | p :: ps, K, e, h => by
    obtain ⟨h1, h2⟩ := mem_killAll (ps := ps) h
    obtain ⟨h3, h4, h5⟩ := mem_kill.mp h1
    refine ⟨h3, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h4, h5⟩
    · exact h2 q hq

theorem find?_append_notin {y : FVarId} {ρ : IEnv} : ∀ {δ : IEnv}, (∀ q ∈ δ, q.1 ≠ y) →
    IEnv.find? (δ ++ ρ) y = IEnv.find? ρ y
  | [], _ => rfl
  | (x, w) :: δ, h => by
    rw [List.cons_append, find?_cons_ne (h (x, w) List.mem_cons_self)]
    exact find?_append_notin fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem argVals_append_notin {zs : Array (Arg .impure)} {ρ : IEnv} : ∀ {δ : IEnv},
    (∀ q ∈ δ, argsMention q.1 zs = false) → LcnfProof.Impure.argVals (δ ++ ρ) zs = LcnfProof.Impure.argVals ρ zs
  | [], _ => rfl
  | (x, w) :: δ, h => by
    rw [List.cons_append, argVals_cons_ne (h (x, w) List.mem_cons_self)]
    exact argVals_append_notin fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- The entries that avoid the parameters survive their binding. -/
theorem Inv.killAll {K : KEnv} {ρ : IEnv} (h : Inv K ρ) (ps : List FVarId) (vs : List IVal) :
    Inv (Known.killAll ps K) (LcnfProof.Impure.bindParams ρ ps vs) := by
  intro y f zs hm
  obtain ⟨hm, hp⟩ := mem_killAll hm
  obtain ⟨us, h1, h2⟩ := h y f zs hm
  have hk : ∀ q ∈ (ps.zip vs).reverse, q.1 ∈ ps := by
    intro q hq
    exact (List.of_mem_zip (List.mem_reverse.mp hq)).1
  refine ⟨us, ?_, ?_⟩
  · unfold LcnfProof.Impure.bindParams
    rw [find?_append_notin fun q hq e => (hp q.1 (hk q hq)).1 e.symm]
    exact h1
  · unfold LcnfProof.Impure.bindParams
    rw [argVals_append_notin fun q hq => (hp q.1 (hk q hq)).2]
    exact h2

theorem Inv.nil (ρ : IEnv) : Inv [] ρ := fun _ _ _ h => by cases h

end Middle.Known
