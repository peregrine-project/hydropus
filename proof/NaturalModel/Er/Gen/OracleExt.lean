import NaturalModel.Er.Gen.SrcModel
import EraseProof.Oracle.Agree

/-!
# The oracle in larger declarations

Two lists of declarations that agree on a set of names, closed under what the declarations of these names mention (`SameOn`), give the
same answers of the oracle on each term whose names are in the set (`NIn`): `whnf_ext`, `inferType_ext`, `isErasable_ext`,
`typeLevel_ext`. So an answer for a definition, computed on the declarations that it needs, is also the answer in a larger program.

`R` is the set of the structures of projections: for these the oracle reads the recursor too.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open EraseProof.OracleAgree (mem_of_mapM throw_ne_ok)

/-! ## The names of a term -/

/-- The constants of the term are in `C`, and the structures of its projections in `R`. -/
def NIn (C R : Name → Prop) : Expr → Prop
  | .const c _ => C c
  | .app f a => NIn C R f ∧ NIn C R a
  | .lam _ t b _ | .forallE _ t b _ => NIn C R t ∧ NIn C R b
  | .letE _ t v b _ => NIn C R t ∧ NIn C R v ∧ NIn C R b
  | .mdata _ e => NIn C R e
  | .proj S _ e => R S ∧ NIn C R e
  | .lit (.natVal _) => C ``Nat
  | _ => True

section nin

variable {C R : Name → Prop}

theorem NIn.lift : ∀ {e : Expr} {s d : Nat}, NIn C R e → NIn C R (e.liftLooseBVars' s d) := by
  intro e
  induction e <;> intro s d h <;> simp_all [Expr.liftLooseBVars', NIn]

theorem NIn.inst {a : Expr} (ha : NIn C R a) : ∀ {b : Expr} {d : Nat}, NIn C R b → NIn C R (b.instantiate1' a d) := by
  intro b
  induction b with
  | bvar i =>
    intro d _
    simp only [Expr.instantiate1']
    split_ifs
    · trivial
    · exact ha.lift
    · trivial
  | _ => intro d h; simp_all [Expr.instantiate1', NIn]

theorem NIn.instLevels (ps : List Name) (us : List Level) : ∀ {e : Expr}, NIn C R e → NIn C R (Pure.instLevels ps us e) := by
  intro e
  induction e <;> intro h <;> simp_all [Pure.instLevels, NIn]

theorem nin_foldl : ∀ (as : List Expr) (f : Expr), NIn C R (as.foldl .app f) ↔ NIn C R f ∧ ∀ a ∈ as, NIn C R a
  | .nil, f => by simp
  | a :: as, f => by rw [List.foldl_cons, nin_foldl as]; simp [NIn, and_assoc]

theorem nin_mk {as : List Expr} {f : Expr} : NIn C R (mkAppN f as.toArray) ↔ NIn C R f ∧ ∀ a ∈ as, NIn C R a := by
  rw [mkAppN_eq_foldl]; exact nin_foldl as f

theorem NIn.spine : ∀ {e : Expr}, NIn C R e → NIn C R (spine e).1 ∧ ∀ a ∈ (spine e).2, NIn C R a
  | .app f x, h => by
    have ih := NIn.spine h.1
    simp only [Erasure.spine, List.mem_append, List.mem_singleton]
    refine ⟨ih.1, ?_⟩
    rintro a (ha | rfl)
    · exact ih.2 a ha
    · exact h.2
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .const .., h | .lam .., h | .forallE .., h
  | .letE .., h | .lit _, h | .mdata .., h | .proj .., h => ⟨h, by simp [Erasure.spine]⟩

end nin

/-! ## Lists of declarations that agree on a closed set of names -/

/-- **The two lists agree on `C`, and `C` is closed**: it has the names that the types and the values of its declarations mention, the
constructors and the block of an inductive type, the inductive type of a constructor, the block of a recursor, and the inductive
type and the recursor of a `casesOn`. -/
structure SameOn (d₁ d₂ : List ConstantInfo) (C R : Name → Prop) : Prop where
  lk : ∀ {c}, C c → findConst d₁ c = findConst d₂ c
  pr : ∀ {S}, R S → C S ∧ C (mkRecName S)
  ty : ∀ {c ci}, C c → findConst d₁ c = some ci → NIn C R ci.type
  val : ∀ {c d}, C c → findConst d₁ c = some (.defnInfo d) → NIn C R d.value
  ctors : ∀ {c iv}, C c → findConst d₁ c = some (.inductInfo iv) → ∀ n ∈ iv.ctors, C n
  all : ∀ {c iv}, C c → findConst d₁ c = some (.inductInfo iv) → ∀ n ∈ iv.all, C n
  ind : ∀ {c cv}, C c → findConst d₁ c = some (.ctorInfo cv) → C cv.induct
  rall : ∀ {c r}, C c → findConst d₁ c = some (.recInfo r) → ∀ n ∈ r.all, C n
  cas : ∀ {T}, C (.str T "casesOn") → C T ∧ C (mkRecName T)

/-- The types and the values of the locals have their names in the set. -/
def LocIn (C R : Name → Prop) (ls : List Local) : Prop := ∀ l ∈ ls, NIn C R l.type ∧ ∀ v, l.value? = some v → NIn C R v

theorem LocIn.nil {C R : Name → Prop} : LocIn C R .nil := nofun

theorem LocIn.cons {C R : Name → Prop} {ls : List Local} (h : LocIn C R ls) {x : FVarId} {n : Name} {A : Expr} (hA : NIn C R A) :
    LocIn C R (⟨x, n, A, none⟩ :: ls) := fun l hl => by
  rcases List.mem_cons.1 hl with rfl | hl
  · exact ⟨hA, nofun⟩
  · exact h l hl

theorem LocIn.letv {C R : Name → Prop} {ls : List Local} (h : LocIn C R ls) {x : FVarId} {n : Name} {A v : Expr} (hA : NIn C R A)
    (hv : NIn C R v) : LocIn C R (⟨x, n, A, some v⟩ :: ls) := fun l hl => by
  rcases List.mem_cons.1 hl with rfl | hl
  · exact ⟨hA, fun _ h => by cases h; exact hv⟩
  · exact h l hl

/-- The two answers are the same, and a result has the property `Q`. -/
def Agr {ε α : Type} (Q : α → Prop) (x y : Except ε α) : Prop := x = y ∧ ∀ a, x = .ok a → Q a

theorem Agr.bind {ε α β : Type} {x₁ x₂ : Except ε α} {k₁ k₂ : α → Except ε β} {P : α → Prop} {Q : β → Prop}
    (hx : Agr P x₁ x₂) (hk : ∀ a, P a → Agr Q (k₁ a) (k₂ a)) : Agr Q (x₁ >>= k₁) (x₂ >>= k₂) := by
  obtain ⟨rfl, hP⟩ := hx
  rcases x₁ with e | a
  · exact ⟨rfl, fun b h => nomatch h⟩
  · exact hk a (hP a rfl)

theorem Agr.pure {ε α : Type} {Q : α → Prop} {a : α} (h : Q a) : Agr (ε := ε) Q (pure a) (pure a) :=
  ⟨rfl, fun _ e => by cases e; exact h⟩

theorem Agr.err {α : Type} {Q : α → Prop} {e : EraseError} : Agr Q (throw e : Except EraseError α) (throw e) :=
  ⟨rfl, fun _ h => absurd h throw_ne_ok⟩

theorem Agr.imp {ε α : Type} {P Q : α → Prop} {x y : Except ε α} (h : Agr P x y) (hi : ∀ a, P a → Q a) : Agr Q x y :=
  ⟨h.1, fun a e => hi a (h.2 a e)⟩

/-- `mapM` reads a function only at the members of the list. -/
theorem mapM_congr_mem {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self, mapM_congr_mem fun x hx => h x (List.mem_cons_of_mem _ hx)]

section ext

variable {d₁ d₂ : List ConstantInfo} {C R : Name → Prop} (H : SameOn d₁ d₂ C R)
include H

theorem ctorAlts_ext : ∀ cs, (∀ c ∈ cs, C c) → ctorAlts d₁ cs = ctorAlts d₂ cs
  | [], _ => rfl
  | c :: cs, h => by
    unfold ctorAlts
    rw [ctorAlts_ext cs fun x hx => h x (List.mem_cons_of_mem _ hx), H.lk (h c List.mem_cons_self)]

theorem blockCtorCount_ext : ∀ cs, (∀ c ∈ cs, C c) → blockCtorCount d₁ cs = blockCtorCount d₂ cs
  | [], _ => rfl
  | c :: cs, h => by
    unfold blockCtorCount
    rw [blockCtorCount_ext cs fun x hx => h x (List.mem_cons_of_mem _ hx), H.lk (h c List.mem_cons_self)]

theorem casesInfo_ext {n : Name} (hn : C n) : casesInfo? d₁ n = casesInfo? d₂ n := by
  unfold casesInfo?
  split
  · rename_i T
    obtain ⟨h1, h2⟩ := H.cas hn
    rw [← H.lk hn, ← H.lk h1, ← H.lk h2]
    split
    · rename_i d I r _ hI hr
      rw [ctorAlts_ext H _ (H.ctors h1 hI), blockCtorCount_ext H _ fun c hc => H.rall h2 hr c (List.mem_of_mem_take hc)]
    · rfl
  · rfl

theorem iotaMinors_ext {c : Name} {rv : RecursorVal} (hc : C c) (hr : findConst d₁ c = some (.recInfo rv)) :
    Pure.iotaMinors? d₁ rv = Pure.iotaMinors? d₂ rv := by
  unfold Pure.iotaMinors?
  split
  · rename_i T hT
    have h1 : C T := H.rall hc hr T (by rw [hT]; exact List.mem_cons_self)
    rw [← H.lk h1]
    split
    · rename_i iv hiv
      refine congrArg (· >>= _) (mapM_congr_mem fun c hc => ?_)
      rw [H.lk (H.ctors h1 hiv c hc)]
    · rfl
  · rfl

theorem iotaRhs_ext {t : Expr} (ht : NIn C R t) (r : Name) (us : List Level) (rv : RecursorVal) (ms : List RecMinor)
    (as : List Expr) : Pure.iotaRhs? d₁ r us rv ms as t = Pure.iotaRhs? d₂ r us rv ms as t := by
  unfold Pure.iotaRhs?
  split
  · rename_i c us' cargs hsp
    have hc := ht.spine.1
    rw [hsp] at hc
    rw [H.lk hc]
  · rfl

theorem iotaApp_ext {e : Expr} (he : NIn C R e) : Pure.iotaApp? d₁ e = Pure.iotaApp? d₂ e := by
  unfold Pure.iotaApp?
  split
  · rename_i r us args hsp
    have hc := he.spine.1
    rw [hsp] at hc
    rw [← H.lk hc]
    split
    · rename_i rv hr
      rw [iotaMinors_ext H hc hr]
    · rfl
  · rfl

omit H in
theorem iotaRhs_nin {X wa e : Expr} {r : Name} {us : List Level} {rv : RecursorVal} {minors : List RecMinor} {args : List Expr}
    (hsp : spine X = (.const r us, args)) (hX : NIn C R X) (hwa : NIn C R wa)
    (he : Pure.iotaRhs? d₁ r us rv minors args wa = some e) : NIn C R e := by
  obtain ⟨c, uC, cargs, cv, mi, mk, rfs, hspw, -, -, -, -, hmk, hrfs, rfl⟩ := OracleWhnf.iotaRhs?_spec he
  have hX' := hX.spine
  rw [hsp] at hX'
  obtain ⟨hr, hargs⟩ := hX'
  have hcargs : ∀ a ∈ cargs, NIn C R a := by
    have := hwa.spine.2; rw [hspw] at this; exact this
  have hfs : ∀ a ∈ cargs.drop cv.numParams, NIn C R a := fun a ha => hcargs a (List.mem_of_mem_drop ha)
  rw [nin_mk]
  refine ⟨hargs mk (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_getElem? hmk))), fun a ha => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact hfs a ha
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    rw [nin_mk]
    refine ⟨hr, fun b hb => ?_⟩
    rcases List.mem_append.mp hb with hb | hb
    · exact hargs b (List.mem_of_mem_take hb)
    · rw [List.mem_singleton] at hb
      rw [hb]
      obtain ⟨h, -, hh⟩ := mem_of_mapM hrfs f hf
      exact hfs _ (List.mem_of_getElem? hh)

theorem whnf_ext {ls : List Local} (hl : LocIn C R ls) : ∀ (f : Nat) (e : Expr), NIn C R e →
    Agr (NIn C R) (Pure.whnf ⟨d₁⟩ f ls e) (Pure.whnf ⟨d₂⟩ f ls e)
  | 0, e, _ => .err
  | f + 1, .app g a, ⟨hg, ha⟩ => by
    simp only [Pure.whnf]
    refine (whnf_ext hl f g hg).bind fun g' hg' => ?_
    split
    · exact whnf_ext hl f _ (ha.inst hg'.2)
    · have hX : NIn C R (.app g' a) := ⟨hg', ha⟩
      rw [← iotaApp_ext H hX]
      split
      · rename_i r us rv minors args hia
        refine (whnf_ext hl f a ha).bind fun wa hwa => ?_
        rw [← iotaRhs_ext H hwa]
        split
        · rename_i e he
          exact whnf_ext hl f e (iotaRhs_nin (OracleWhnf.iotaApp?_spec hia).1 hX hwa he)
        · exact .pure hX
      · exact .pure hX
  | f + 1, .letE _ _ v b _, ⟨_, hv, hb⟩ => by
    simp only [Pure.whnf]; exact whnf_ext hl f _ (hv.inst hb)
  | f + 1, .mdata _ e, h => by
    simp only [Pure.whnf]; exact whnf_ext hl f e h
  | f + 1, .fvar x, h => by
    simp only [Pure.whnf]
    split
    · rename_i fv nm ty v hx
      exact whnf_ext hl f v ((hl _ (List.mem_of_find?_eq_some hx)).2 v rfl)
    · exact .pure h
  | f + 1, .const c us, h => by
    simp only [Pure.whnf]
    rw [← H.lk h]
    split
    · rename_i v hv
      split
      · exact .pure h
      · exact whnf_ext hl f _ ((H.val h hv).instLevels _ _)
    · exact .pure h
  | f + 1, .proj S i s, h => by
    simp only [Pure.whnf]
    refine (whnf_ext hl f s h.2).bind fun ws hw => ?_
    have hw := hw.spine
    split
    · rename_i c us args hsp
      rw [hsp] at hw
      rw [← H.lk hw.1]
      split
      · rename_i cv _
        split
        · rename_i a hg
          exact whnf_ext hl f a (hw.2 a (List.mem_of_getElem? hg))
        · exact .pure h
      · exact .pure h
    · exact .pure h
  | f + 1, .bvar _, h | f + 1, .sort _, h | f + 1, .lam .., h | f + 1, .forallE .., h
  | f + 1, .lit _, h | f + 1, .mvar _, h => .pure h

theorem instForalls_ext {ls : List Local} (hl : LocIn C R ls) (f : Nat) : ∀ (as : List Expr) (r : Expr), NIn C R r →
    (∀ a ∈ as, NIn C R a) → Agr (NIn C R) (Pure.instForalls ⟨d₁⟩ f ls r as) (Pure.instForalls ⟨d₂⟩ f ls r as)
  | [], r, hr, _ => by simp only [Pure.instForalls]; exact .pure hr
  | a :: as, r, hr, has => by
    simp only [Pure.instForalls]
    refine (whnf_ext H hl f r hr).bind fun w hw => ?_
    split
    · exact instForalls_ext hl f as _ ((has a List.mem_cons_self).inst hw.2) fun x hx => has x (List.mem_cons_of_mem _ hx)
    · exact .err

theorem instProjs_ext {ls : List Local} (hl : LocIn C R ls) (f : Nat) {S : Name} {s : Expr} (hS : R S) (hs : NIn C R s) :
    ∀ (n j : Nat) (r : Expr), NIn C R r →
      Agr (NIn C R) (Pure.instProjs ⟨d₁⟩ f ls S s n j r) (Pure.instProjs ⟨d₂⟩ f ls S s n j r)
  | 0, _, r, hr => by simp only [Pure.instProjs]; exact .pure hr
  | n + 1, j, r, hr => by
    simp only [Pure.instProjs]
    refine (whnf_ext H hl f r hr).bind fun w hw => ?_
    split
    · exact instProjs_ext hl f hS hs n _ _ (NIn.inst (a := .proj S j s) ⟨hS, hs⟩ hw.2)
    · exact .err

theorem inferType_ext {ls : List Local} (hl : LocIn C R ls) : ∀ (f : Nat) (Γ : List Expr) (e : Expr), NIn C R e →
    (∀ A ∈ Γ, NIn C R A) → Agr (NIn C R) (Pure.inferType ⟨d₁⟩ f ls Γ e) (Pure.inferType ⟨d₂⟩ f ls Γ e)
  | 0, _, _, _, _ => .err
  | f + 1, Γ, .bvar i, _, hΓ => by
    simp only [Pure.inferType]
    split
    · rename_i A hA; exact .pure (hΓ A (List.mem_of_getElem? hA)).lift
    · exact .err
  | f + 1, Γ, .fvar x, _, _ => by
    simp only [Pure.inferType]
    split
    · rename_i l hx; exact .pure (hl l (List.mem_of_find?_eq_some hx)).1
    · exact .err
  | f + 1, Γ, .sort u, _, _ => by simp only [Pure.inferType]; exact .pure trivial
  | f + 1, Γ, .lit (.natVal _), h, _ => by simp only [Pure.inferType]; exact .pure h
  | f + 1, Γ, .lit (.strVal _), _, _ => by simp only [Pure.inferType]; exact .err
  | f + 1, Γ, .mvar _, _, _ => by simp only [Pure.inferType]; exact .err
  | f + 1, Γ, .const c us, h, _ => by
    simp only [Pure.inferType]
    rw [← H.lk h]
    split
    · rename_i ci hci
      split
      · exact .pure ((H.ty h hci).instLevels _ _)
      · exact .err
    · exact .err
  | f + 1, Γ, .app g a, ⟨hg, ha⟩, hΓ => by
    simp only [Pure.inferType]
    refine (inferType_ext hl f Γ g hg hΓ).bind fun Tg hTg => (whnf_ext H hl f Tg hTg).bind fun w hw => ?_
    split
    · exact .pure (ha.inst hw.2)
    · exact .err
  | f + 1, Γ, .lam n t b bi, ⟨ht, hb⟩, hΓ => by
    simp only [Pure.inferType]
    exact (inferType_ext hl f (t :: Γ) b hb (List.forall_mem_cons.2 ⟨ht, hΓ⟩)).bind fun B hB => .pure ⟨ht, hB⟩
  | f + 1, Γ, .forallE n t b bi, ⟨ht, hb⟩, hΓ => by
    simp only [Pure.inferType]
    refine (inferType_ext hl f Γ t ht hΓ).bind fun Tt hTt => (whnf_ext H hl f Tt hTt).bind fun w _ => ?_
    split
    · refine (inferType_ext hl f (t :: Γ) b hb (List.forall_mem_cons.2 ⟨ht, hΓ⟩)).bind fun Tb hTb =>
        (whnf_ext H hl f Tb hTb).bind fun w' _ => ?_
      split
      · exact .pure trivial
      · exact .err
    · exact .err
  | f + 1, Γ, .letE _ _ v b _, ⟨_, hv, hb⟩, hΓ => by
    simp only [Pure.inferType]; exact inferType_ext hl f Γ _ (hv.inst hb) hΓ
  | f + 1, Γ, .mdata _ e, h, hΓ => by
    simp only [Pure.inferType]; exact inferType_ext hl f Γ e h hΓ
  | f + 1, Γ, .proj S i s, ⟨hS, hs⟩, hΓ => by
    simp only [Pure.inferType]
    refine (inferType_ext hl f Γ s hs hΓ).bind fun T hT => (whnf_ext H hl f T hT).bind fun ws hw => ?_
    have hw := hw.spine
    split
    · rename_i S' us args hsp
      rw [hsp] at hw
      obtain ⟨h1, h2⟩ := H.pr hS
      rw [← H.lk h1, ← H.lk h2]
      split
      · rename_i I r _ hI hr
        split
        · exact .err
        split
        · rename_i c hct hlen
          have hc : C c := H.ctors h1 hI c (by rw [hct]; exact List.mem_cons_self)
          rw [← H.lk hc]
          split
          · rename_i ci cv hci
            split
            swap
            · exact .err
            refine (instForalls_ext H hl f _ _ ((H.ty hc hci).instLevels _ _)
              fun a ha => hw.2 a (List.mem_of_mem_take ha)).bind fun r hr => ?_
            refine (instProjs_ext H hl f hS hs i 0 r hr).bind fun x hx => (whnf_ext H hl f x hx).bind fun w hw' => ?_
            split
            · exact .pure hw'.1
            · exact .err
          · exact .err
        · exact .err
      · exact .err
    · exact .err

theorem isArity_ext {ls : List Local} (hl : LocIn C R ls) : ∀ (f : Nat) (T : Expr), NIn C R T →
    Agr (fun _ => True) (Pure.isArity ⟨d₁⟩ f ls T) (Pure.isArity ⟨d₂⟩ f ls T)
  | 0, _, _ => .err
  | f + 1, T, h => by
    simp only [Pure.isArity]
    refine (whnf_ext H hl f T h).bind fun w hw => ?_
    split
    · exact .pure trivial
    · exact isArity_ext hl f _ hw.2
    · exact .pure trivial

theorem isPropFormerType_ext {ls : List Local} (hl : LocIn C R ls) : ∀ (f : Nat) (T : Expr), NIn C R T →
    Agr (fun _ => True) (Pure.isPropFormerType ⟨d₁⟩ f ls T) (Pure.isPropFormerType ⟨d₂⟩ f ls T)
  | 0, _, _ => .err
  | f + 1, T, h => by
    simp only [Pure.isPropFormerType]
    refine (whnf_ext H hl f T h).bind fun w hw => ?_
    split
    · exact .pure trivial
    · exact isPropFormerType_ext hl f _ hw.2
    · exact .pure trivial

theorem typeLevel_ext {ls : List Local} (hl : LocIn C R ls) (f : Nat) {e : Expr} (he : NIn C R e) :
    Pure.typeLevel ⟨d₁⟩ f ls e = Pure.typeLevel ⟨d₂⟩ f ls e := by
  unfold Pure.typeLevel
  refine (((inferType_ext H hl f .nil e he nofun).bind fun T hT => (inferType_ext H hl f .nil T hT nofun).bind fun U hU =>
    (whnf_ext H hl f U hU).bind fun w _ => ?_) : Agr (fun _ => True) _ _).1
  split
  · exact .pure trivial
  · exact .err

/-- **The oracle has the same answer in larger declarations.** -/
theorem isErasable_ext {ls : List Local} (hl : LocIn C R ls) (f : Nat) {e : Expr} (he : NIn C R e) :
    Pure.isErasable ⟨d₁⟩ f ls e = Pure.isErasable ⟨d₂⟩ f ls e := by
  have rest : Agr (fun _ => True)
      (do let T ← Pure.inferType ⟨d₁⟩ f ls .nil e
          if ← Pure.isArity ⟨d₁⟩ f ls T then return true
          match ← Pure.whnf ⟨d₁⟩ f ls (← Pure.inferType ⟨d₁⟩ f ls .nil T) with
          | .sort u => return Pure.alwaysZero u
          | _ => return false)
      (do let T ← Pure.inferType ⟨d₂⟩ f ls .nil e
          if ← Pure.isArity ⟨d₂⟩ f ls T then return true
          match ← Pure.whnf ⟨d₂⟩ f ls (← Pure.inferType ⟨d₂⟩ f ls .nil T) with
          | .sort u => return Pure.alwaysZero u
          | _ => return false) := by
    refine (inferType_ext H hl f .nil e he nofun).bind fun T hT => (isArity_ext H hl f T hT).bind fun b _ => ?_
    split
    · exact .pure trivial
    · refine (inferType_ext H hl f .nil T hT nofun).bind fun U hU => (whnf_ext H hl f U hU).bind fun w _ => ?_
      split <;> exact .pure trivial
  unfold Pure.isErasable
  split
  · rename_i c us as hsp
    have hc := he.spine.1
    rw [hsp] at hc
    rw [← H.lk hc]
    cases findConst d₁ c with
    | none => exact rest.1
    | some ci => cases ci <;> first | rfl | exact rest.1
  · exact rest.1

end ext

end NaturalModel.E4.Gen
