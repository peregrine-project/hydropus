import Middle.FrontProg.SimLem

/-!
# A program over nested types and its translation: the relation on λ□

`p` uses a nested inductive type; `p'` uses the mutual block in which each container at an instance is a further type of the block, a
*copy*, and two maps lead from the container to the copy and back. `NRel S t t'` relates a term `t` of the λ□ program of `p` and a term `t'`
of that of `p'`:

* a constructor or a `case` of a copy corresponds to that of the container, with the same index. A parameter in which the two differ is erased or,
  if it is a value (`vp`), a term that has a value (`ParOK`) or that corresponds to a parameter of the copy. The other parameters correspond;
* a map applied to `t'` corresponds to what `t'` corresponds to;
* a field that is a function into a copied type is converted under a `λ`: the rule `eta`.

The specification `S` names the inductives, constants and maps. Nothing refers to a particular type or function.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.NestErase

open Middle (mkApps_snoc')
open Middle.FrontProg (notLimbs length_csubstB csubstB_getElem? csubstD_getElem? csubst_enc enc_ne_app enc_ne_box enc_ne_const
  enc_shape)

/-- **The operations of the two fronts.** The kernel front computes with the operations of `Nat` (`RNatS`). The compiler front has unary numbers, and
no constant without a body has a value. -/
def RU (una : Bool) : LcnfProof.Sim.Realizer := if una then fun _ => none else RNatS

theorem RU_false : RU false = RNatS := rfl

theorem RU_true (c : Kername) : RU true c = none := rfl

theorem RU_some {una : Bool} {c : Kername} {x : Nat × (List LBTerm → Option LBTerm)} (h : RU una c = some x) : una = false ∧ RNatS c = some x := by
  cases una with
  | false => exact ⟨rfl, h⟩
  | true => cases h

/-- **What corresponds to what.** Arguments are names of the translated program. -/
structure NSpec where
  /-- The numbers are unary: the programs are those of the compiler front. -/
  una : Bool
  /-- The container of a copy; the source inductive of another. -/
  ind : InductiveId → InductiveId
  /-- The number of leading parameters that differ, in the source, and in the translation. They are erased unless `vp` says that they may be values. -/
  nb : InductiveId → Nat
  nb' : InductiveId → Nat
  /-- The number of the other parameters. They correspond as arguments do. -/
  r : InductiveId → Nat
  /-- The parameters that differ may be values, and not only types. -/
  vp : InductiveId → Bool
  /-- The source name of a constant; none for a constant of the translation alone, as a map. -/
  con : Kername → Option Kername
  /-- The terms that are maps between a container and its copy, or back. -/
  map : LBTerm → Prop
  /-- The closed values of the source program. -/
  val : LBTerm → Prop
  /-- Closed terms of the source program that have a value. -/
  ter : LBTerm → Prop

/-- The number of parameters in the source, and in the translation. -/
def NSpec.np (S : NSpec) (i : InductiveId) : Nat := S.nb i + S.r i
def NSpec.np' (S : NSpec) (i : InductiveId) : Nat := S.nb' i + S.r i

/-- A constructor at its erased parameters. -/
def ctorB (i : InductiveId) (c n : Nat) : LBTerm := mkApps (.construct i c List.nil) (List.replicate n .box)

/-- A variable or a closed value: what may be moved under a `λ`. -/
def EtaOK (S : NSpec) (t : LBTerm) : Prop := (∃ i, t = .bvar i) ∨ S.val t

/-- A parameter of a constructor of the source that has a value whatever the translation computes: an erased one, a variable, a closed value, a
closed term with a value. -/
def ParOK (S : NSpec) (t : LBTerm) : Prop := t = .box ∨ EtaOK S t ∨ S.ter t

/-- **The source term `t` and the term `t'` of the translation compute the same.** -/
inductive NRel (S : NSpec) : LBTerm → LBTerm → Prop
  | box : NRel S .box .box
  | bvar (i : Nat) : NRel S (.bvar i) (.bvar i)
  | lam {na na' : BinderName} {b b' : LBTerm} : notLimbs na = true → notLimbs na' = true → NRel S b b' →
      NRel S (.lambda na b) (.lambda na' b')
  | letIn {na na' : BinderName} {a a' b b' : LBTerm} : NRel S a a' → NRel S b b' → NRel S (.letIn na a b) (.letIn na' a' b')
  | app {f f' a a' : LBTerm} : NRel S f f' → NRel S a a' → NRel S (.app f a) (.app f' a')
  | const {c c₀ : Kername} : S.con c = some c₀ → RU S.una c = none → RU S.una c₀ = none → NRel S (.const c₀) (.const c)
  | axiom {c : Kername} : RU S.una c ≠ none → NRel S (.const c) (.const c)
  /-- A constructor at the parameters that differ. Nothing is asked of a parameter of the translation: it is computed, and not used. One of the source
  has a value by itself (`g j = none`), or corresponds to the parameter `g j` of the translation. -/
  | ctor {i : InductiveId} {c : Nat} {ps qs : List LBTerm} (g : Nat → Option Nat) : ps.length = S.nb i → qs.length = S.nb' i →
      (S.vp i = false → ps = List.replicate (S.nb i) .box) →
      (∀ (j : Nat) p, ps[j]? = some p → g j = none → ParOK S p) → (∀ j k, g j = some k → k < S.nb' i) →
      (∀ (j k : Nat) p q, ps[j]? = some p → g j = some k → qs[k]? = some q → NRel S p q) →
      NRel S (mkApps (.construct (S.ind i) c List.nil) ps) (mkApps (.construct i c List.nil) qs)
  | case {i : InductiveId} {d d' : LBTerm} {brs brs' : List (List BinderName × LBTerm)} : NRel S d d' → brs.length = brs'.length →
      (∀ (j : Nat) (b b' : List BinderName × LBTerm), brs[j]? = some b → brs'[j]? = some b' → b.1.length = b'.1.length) →
      (∀ (j : Nat) (b b' : List BinderName × LBTerm), brs[j]? = some b → brs'[j]? = some b' → NRel S b.2 b'.2) →
      NRel S (.case (S.ind i, S.np i) d brs) (.case (i, S.np' i) d' brs')
  | proj {i : InductiveId} {k : Nat} {d d' : LBTerm} : NRel S d d' → NRel S (.proj ⟨S.ind i, S.np i, k⟩ d) (.proj ⟨i, S.np' i, k⟩ d')
  | fix {defs defs' : List (@FixDef LBTerm)} {i : Nat} : defs.length = defs'.length →
      (∀ (j : Nat) (x x' : @FixDef LBTerm), defs[j]? = some x → defs'[j]? = some x' → x.principalArgIdx = x'.principalArgIdx) →
      (∀ (j : Nat) (x x' : @FixDef LBTerm), defs[j]? = some x → defs'[j]? = some x' → NRel S x.body x'.body) →
      NRel S (.fix defs i) (.fix defs' i)
  | num (n : Nat) : NRel S (enc n) (enc n)
  /-- A map between a container and its copy is transparent. -/
  | conv {t m t' : LBTerm} : S.map m → NRel S t t' → NRel S t (.app m t')
  /-- A function converted at each result. -/
  | eta {t b' : LBTerm} {na' : BinderName} : EtaOK S t → notLimbs na' = true → NRel S (.app (lbLift 1 0 t) (.bvar 0)) b' →
      NRel S t (.lambda na' b')

/-- The rule `ctor` with one condition on the parameters of the source. -/
theorem NRel.ctor' {S : NSpec} {i : InductiveId} {c : Nat} {ps qs : List LBTerm} (hp : ps.length = S.nb i) (hq : qs.length = S.nb' i)
    (hb : S.vp i = false → ps = List.replicate (S.nb i) .box) (h : ∀ p ∈ ps, ParOK S p ∨ ∃ q ∈ qs, NRel S p q) :
    NRel S (mkApps (.construct (S.ind i) c List.nil) ps) (mkApps (.construct i c List.nil) qs) := by
  classical
  have h' : ∀ j : Nat, ∃ o : Option Nat, ∀ p, ps[j]? = some p → (o = none ∧ ParOK S p) ∨ ∃ k q, o = some k ∧ qs[k]? = some q ∧ NRel S p q := by
    intro j
    cases hj : ps[j]? with
    | none => exact ⟨none, fun p hp => by cases hp⟩
    | some p =>
      rcases h p (List.mem_of_getElem? hj) with h | ⟨q, hq, hr⟩
      · exact ⟨none, fun p' hp' => by cases hp'; exact .inl ⟨rfl, h⟩⟩
      · obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hq
        exact ⟨some k, fun p' hp' => by cases hp'; exact .inr ⟨k, q, rfl, by rw [List.getElem?_eq_getElem hk, e], hr⟩⟩
  choose g hg using h'
  refine .ctor (fun j => if j < ps.length then g j else none) hp hq hb (fun j p hj hn => ?_) (fun j k hj => ?_) fun j k p q hj hk hqk => ?_
  · rw [if_pos (List.getElem?_eq_some_iff.1 hj).1] at hn
    rcases hg j p hj with h | ⟨k, q, e, -⟩
    · exact h.2
    · rw [hn] at e; cases e
  · split at hj
    · rename_i hlt
      rcases hg j _ (List.getElem?_eq_getElem hlt) with ⟨e, -⟩ | ⟨k', q, e, hk', -⟩
      · rw [e] at hj; cases hj
      · rw [e] at hj; cases hj; rw [← hq]; exact (List.getElem?_eq_some_iff.1 hk').1
    · cases hj
  · rw [if_pos (List.getElem?_eq_some_iff.1 hj).1] at hk
    rcases hg j p hj with ⟨e, -⟩ | ⟨k', q', e, hk', hr⟩
    · rw [e] at hk; cases hk
    · rw [e] at hk; cases hk; rw [hk'] at hqk; cases hqk; exact hr

/-! ## Substitution -/

theorem csubst_spine (u : LBTerm) (k : Nat) : ∀ (f : LBTerm) (as : List LBTerm), csubst u k (mkApps f as) = mkApps (csubst u k f) (as.map (csubst u k))
  | _, List.nil => rfl
  | f, a :: as => csubst_spine u k (.app f a) as

theorem getElem?_map_some' {α β : Type} {f : α → β} {l : List α} {i : Nat} {y : β} (h : (l.map f)[i]? = some y) :
    ∃ x, l[i]? = some x ∧ y = f x := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, rfl⟩

/-- What `NRel.csubst` needs of `S`. -/
structure NSpec.Closed (S : NSpec) : Prop where
  map : ∀ m, S.map m → closedn 0 m = true
  val : ∀ v, S.val v → closedn 0 v = true
  ter : ∀ v, S.ter v → closedn 0 v = true

theorem EtaOK.csubst {S : NSpec} (hS : S.Closed) {a t : LBTerm} (hv : S.val a) (ht : EtaOK S t) (k : Nat) : EtaOK S (csubst a k t) := by
  rcases ht with ⟨i, rfl⟩ | ht
  · simp only [EraseProof.csubst]
    by_cases h1 : k = i
    · simp only [h1, if_true]; exact .inr hv
    · simp only [h1, if_false]
      by_cases h2 : k < i
      · simp only [h2, if_true]; exact .inl ⟨_, rfl⟩
      · simp only [h2, if_false]; exact .inl ⟨_, rfl⟩
  · rw [csubst_closedn a t 0 k (hS.val t ht) (Nat.zero_le _)]; exact .inr ht

theorem ParOK.csubst {S : NSpec} (hS : S.Closed) {a t : LBTerm} (hv : S.val a) (ht : ParOK S t) (k : Nat) : ParOK S (csubst a k t) := by
  rcases ht with rfl | ht | ht
  · exact .inl rfl
  · exact .inr (.inl (ht.csubst hS hv k))
  · rw [csubst_closedn a t 0 k (hS.ter t ht) (Nat.zero_le _)]; exact .inr (.inr ht)

/-- **`NRel` is closed under the substitution of related closed terms**; the source term is a value. -/
theorem NRel.csubst {S : NSpec} (hS : S.Closed) {a b : LBTerm} (hv : S.val a) (hb : closedn 0 b = true) (hab : NRel S a b)
    {p m : LBTerm} (h : NRel S p m) : ∀ k, NRel S (csubst a k p) (csubst b k m) := by
  have ha := hS.val a hv
  induction h with
  | box => intro k; exact .box
  | bvar i =>
    intro k
    simp only [EraseProof.csubst]
    by_cases h1 : k = i
    · simp only [h1, if_true]; exact hab
    · simp only [h1, if_false]
      by_cases h2 : k < i
      · simp only [h2, if_true]; exact .bvar _
      · simp only [h2, if_false]; exact .bvar _
  | lam hn hn' _ ih => intro k; exact .lam hn hn' (ih (k + 1))
  | letIn _ _ ih1 ih2 => intro k; exact .letIn (ih1 k) (ih2 (k + 1))
  | app _ _ ih1 ih2 => intro k; exact .app (ih1 k) (ih2 k)
  | const hs hc hc' => intro k; exact .const hs hc hc'
  | «axiom» hc => intro k; exact .axiom hc
  | @ctor i c ps qs g h1 h2 h3 h4 h5 _ ih =>
    intro k
    rw [csubst_spine, csubst_spine]
    refine .ctor g (by rw [List.length_map]; exact h1) (by rw [List.length_map]; exact h2) (fun hv' => ?_) (fun j p hj hn => ?_) h5
      fun j l p q hj hl hq => ?_
    · rw [h3 hv', List.map_replicate]; rfl
    · obtain ⟨p', hp', rfl⟩ := getElem?_map_some' hj
      exact (h4 j p' hp' hn).csubst hS hv k
    · obtain ⟨p', hp', rfl⟩ := getElem?_map_some' hj
      obtain ⟨q', hq', rfl⟩ := getElem?_map_some' hq
      exact ih j l p' q' hp' hl hq' k
  | @case i d d' brs brs' _ hlen hbl _ ihd ihb =>
    intro k
    simp only [EraseProof.csubst]
    refine .case (ihd k) (by rw [length_csubstB, length_csubstB, hlen]) ?_ ?_
    · intro i x x' hx hx'
      rw [csubstB_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact hbl i y y' hy hy'
    · intro i x x' hx hx'
      rw [csubstB_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      have e := hbl i y y' hy hy'
      have := ihb i y y' hy hy' (k + y.1.length)
      rw [e] at this ⊢
      exact this
  | proj _ ih => intro k; exact .proj (ih k)
  | @fix defs defs' i hlen hra _ ih =>
    intro k
    simp only [EraseProof.csubst]
    rw [← hlen]
    refine .fix (by rw [length_csubstD, length_csubstD, hlen]) ?_ ?_
    · intro j x x' hx hx'
      rw [csubstD_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact hra j y y' hy hy'
    · intro j x x' hx hx'
      rw [csubstD_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact ih j y y' hy hy' (k + defs.length)
  | num n => intro k; rw [csubst_enc, csubst_enc]; exact .num n
  | @conv t m t' hm _ ih =>
    intro k
    simp only [EraseProof.csubst]
    rw [csubst_closedn b m 0 k (hS.map m hm) (Nat.zero_le _)]
    exact .conv hm (ih k)
  | @eta t b' na' ht hn _ ih =>
    intro k
    have h1 := ih (k + 1)
    simp only [EraseProof.csubst] at h1 ⊢
    rw [EraseProof.TargetLift.csubst_lbLift ha 1 t k 0 (Nat.zero_le _), if_neg (by omega), if_neg (by omega)] at h1
    exact .eta (ht.csubst hS hv k) hn h1

/-- `NRel` is closed under `substl` of related values. -/
theorem NRel.substl {S : NSpec} (hS : S.Closed) : ∀ {as bs : List LBTerm}, List.Forall₂ (NRel S) as bs → (∀ a ∈ as, S.val a) →
    (∀ b ∈ bs, closedn 0 b = true) → ∀ {p m : LBTerm}, NRel S p m → NRel S (EraseProof.substl as p) (EraseProof.substl bs m)
  | List.nil, List.nil, .nil, _, _, _, _, h => h
  | a :: as, b :: bs, .cons hab hr, ha, hb, p, m, h => by
    show NRel S (EraseProof.substl as (EraseProof.csubst a 0 p)) (EraseProof.substl bs (EraseProof.csubst b 0 m))
    exact NRel.substl hS hr (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (NRel.csubst hS (ha a List.mem_cons_self) (hb b List.mem_cons_self) hab h 0)

end Middle.NestErase
