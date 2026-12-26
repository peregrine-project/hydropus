import Middle.Inline.KcDefs
import Middle.LPure.Rel

/-!
# Projection and case of a known constructor: invariant and value relation

`KInv K ρ`: every entry of `K` holds in the environment `ρ` of the source: `(y, ctor i args)`
means that `y` is bound to a constructor object of `i` whose object fields are the values of
`args` in `ρ`; `(y, tag t)` means that `y` is bound to a value with tag `t`. A binding of `x`
keeps the entries that `kill x` keeps; a binding of the parameters of a join point keeps those of
`killAll ps` (`KInv.killAll`).

`VC B`: the value relation of the λpure passes (`LPure.V`) with the same arguments of partial
applications and the join-point invariant `JC B`: the target body of a join point is the source
body translated by `kcC (killAll ps K)` for some `K` that holds in the join point's environment,
and the source body has at most `B` `cases` (the bound of the timeout clause).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline

open LcnfProof.Impure
open Middle.Known (argsMention find?_cons_eq find?_cons_ne argVals_cons_ne find?_append_notin
  argVals_append_notin)

/-- The known value `kv` of `y` holds in `ρ`. -/
def KHolds (ρ : IEnv) (y : FVarId) : KV → Prop
  | .ctor i args => ∃ vs sc, ρ.find? y = some (.ctor i vs sc) ∧ argVals ρ args = .ok vs
  | .tag t => ∃ v, ρ.find? y = some v ∧ tagOf v = some t

/-- Every entry of `K` holds in `ρ`. -/
def KInv (K : KEnv) (ρ : IEnv) : Prop := ∀ y kv, (y, kv) ∈ K → KHolds ρ y kv

theorem KInv.nil (ρ : IEnv) : KInv [] ρ := fun _ _ h => by cases h

theorem mem_kill {x : FVarId} {K : KEnv} {e : FVarId × KV} :
    e ∈ kill x K ↔ e ∈ K ∧ e.1 ≠ x ∧ kvMention x e.2 = false := by
  simp [kill, List.mem_filter, bne_iff_ne]

/-- `kill x` keeps the invariant under a new binding of `x`. -/
theorem KInv.kill {K : KEnv} {ρ : IEnv} (h : KInv K ρ) (x : FVarId) (w : IVal) :
    KInv (Inline.kill x K) ((x, w) :: ρ) := by
  intro y kv hm
  obtain ⟨hm, hy, hz⟩ := mem_kill.mp hm
  have hy' : y ≠ x := hy
  have := h y kv hm
  cases kv with
  | ctor i args =>
    obtain ⟨vs, sc, h1, h2⟩ := this
    refine ⟨vs, sc, ?_, ?_⟩
    · rw [find?_cons_ne (fun e => hy' e.symm)]; exact h1
    · rw [argVals_cons_ne hz]; exact h2
  | tag t =>
    obtain ⟨v, h1, h2⟩ := this
    exact ⟨v, by rw [find?_cons_ne (fun e => hy' e.symm)]; exact h1, h2⟩

theorem litTag_tagOf {l : LitValue} {t : Nat} (h : litTag l = some t) : tagOf (litVal l) = some t := by
  unfold litTag at h
  revert h
  cases litVal l <;> simp [tagOf]

/-- The entries after `let x := v`, where `w` is the value of `v`. -/
theorem KInv.extendK {K : KEnv} {ρ : IEnv} (h : KInv K ρ) (x : FVarId) (v : LetValue .impure)
    (w : IVal)
    (hc : ∀ i args (hp : (.impure : Purity) = .impure), v = .ctor i args hp →
      ∃ vs, w = .ctor i vs [] ∧ argVals ρ args = .ok vs)
    (hl : ∀ l, v = .lit l → w = litVal l) :
    KInv (extendK K x v) ((x, w) :: ρ) := by
  cases v with
  | ctor i args hp =>
    simp only [Inline.extendK]
    split
    · exact h.kill x w
    · rename_i hz
      simp only [Bool.not_eq_true] at hz
      obtain ⟨vs, rfl, h1⟩ := hc i args hp rfl
      intro y kv hm
      rcases List.mem_cons.mp hm with e | hm
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨vs, [], find?_cons_eq, by rw [argVals_cons_ne hz]; exact h1⟩
      · exact h.kill x _ y kv hm
  | lit l =>
    simp only [Inline.extendK]
    split
    · rename_i t ht
      have hw := hl l rfl
      subst hw
      intro y kv hm
      rcases List.mem_cons.mp hm with e | hm
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨_, find?_cons_eq, litTag_tagOf ht⟩
      · exact h.kill x _ y kv hm
    · exact h.kill x w
  | _ => exact h.kill x w

theorem mem_killAll : ∀ {ps : List FVarId} {K : KEnv} {e : FVarId × KV},
    e ∈ killAll ps K → e ∈ K ∧ ∀ p ∈ ps, e.1 ≠ p ∧ kvMention p e.2 = false
  | [], _, _, h => ⟨h, fun _ hp => by simp at hp⟩
  | p :: ps, K, e, h => by
    obtain ⟨h1, h2⟩ := mem_killAll (ps := ps) h
    obtain ⟨h3, h4, h5⟩ := mem_kill.mp h1
    refine ⟨h3, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h4, h5⟩
    · exact h2 q hq

/-- The entries that avoid the parameters survive their binding. -/
theorem KInv.killAll {K : KEnv} {ρ : IEnv} (h : KInv K ρ) (ps : List FVarId) (vs : List IVal) :
    KInv (Inline.killAll ps K) (bindParams ρ ps vs) := by
  intro y kv hm
  obtain ⟨hm, hp⟩ := mem_killAll hm
  have hk : ∀ q ∈ (ps.zip vs).reverse, q.1 ∈ ps := by
    intro q hq
    exact (List.of_mem_zip (List.mem_reverse.mp hq)).1
  have hy : IEnv.find? (bindParams ρ ps vs) y = IEnv.find? ρ y := by
    unfold bindParams
    exact find?_append_notin fun q hq e => (hp q.1 (hk q hq)).1 e.symm
  have := h y kv hm
  cases kv with
  | ctor i args =>
    obtain ⟨us, sc, h1, h2⟩ := this
    refine ⟨us, sc, hy ▸ h1, ?_⟩
    unfold bindParams
    rw [argVals_append_notin fun q hq => (hp q.1 (hk q hq)).2]
    exact h2
  | tag t =>
    obtain ⟨v, h1, h2⟩ := this
    exact ⟨v, hy ▸ h1, h2⟩

theorem lookupK_mem {K : KEnv} {y : FVarId} {kv : KV} (h : lookupK K y = some kv) :
    (y, kv) ∈ K := by
  unfold lookupK at h
  obtain ⟨e, he, he2⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some he
  have h2 := List.find?_some he
  simp only [beq_iff_eq] at h2
  obtain ⟨y', kv'⟩ := e
  simp only at h2 he2
  subst h2 he2
  exact h1

/-- The tag of a known value. -/
theorem KInv.tag {K : KEnv} {ρ : IEnv} (h : KInv K ρ) {y : FVarId} {kv : KV}
    (hk : lookupK K y = some kv) : (ρ.find? y).bind tagOf = some kv.tagOf := by
  have := h y kv (lookupK_mem hk)
  cases kv with
  | ctor i args =>
    obtain ⟨vs, sc, h1, -⟩ := this
    rw [h1]; rfl
  | tag t =>
    obtain ⟨v, h1, h2⟩ := this
    rw [h1]; exact h2

theorem mapM_argVal_get {ρ : IEnv} : ∀ {l : List (Arg .impure)} {vs : List IVal},
    l.mapM (argVal ρ) = .ok vs → ∀ {i : Nat} {a : Arg .impure}, l[i]? = some a →
      ∃ v, argVal ρ a = .ok v ∧ vs[i]? = some v
  | [], _, _, _, _, h => by simp at h
  | b :: l, vs, h, i, a, hi => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨v, h1, rfl⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨u, e1, e2⟩ := mapM_argVal_get h3 hi
      exact ⟨u, e1, by simpa using e2⟩

/-- The value of an argument at index `i` is the `i`-th of the values. -/
theorem argVals_get {ρ : IEnv} {args : Array (Arg .impure)} {vs : List IVal}
    (h : argVals ρ args = .ok vs) {i : Nat} {a : Arg .impure} (hi : args[i]? = some a) :
    ∃ v, argVal ρ a = .ok v ∧ vs[i]? = some v :=
  mapM_argVal_get (l := args.toList) h (by simpa using hi)

/-! ## The value relation -/

/-- The invariant of a join point of the pass. -/
def JC (B : Nat) : LPure.JInv := fun G env _ ps body body' =>
  (∀ x, ¬ G x) ∧ ∃ K, KInv K env ∧ body' = kcC (killAll ps K) body ∧ casesC body ≤ B

abbrev VC (B : Nat) : IVal → IVal → Prop := LPure.V LPure.eqP (JC B)
abbrev VCL (B : Nat) : List IVal → List IVal → Prop := LPure.VL LPure.eqP (JC B)
/-- Environments related on every variable. -/
abbrev VCE (B : Nat) (ρ ρ' : IEnv) : Prop := LPure.EnvV LPure.eqP (JC B) LPure.noG ρ ρ'

theorem VC.jp {B : Nat} {env env' : IEnv} {ps : List FVarId} {body : Code .impure} {K : KEnv}
    (hE : VCE B env env') (hK : KInv K env) (hb : casesC body ≤ B) :
    VC B (.jp env ps body) (.jp env' ps (kcC (killAll ps K) body)) :=
  LPure.V.jp hE ⟨fun _ h => h, K, hK, rfl, hb⟩

end Middle.Inline
