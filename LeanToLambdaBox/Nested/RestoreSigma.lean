import LeanToLambdaBox.Nested.Syntax

/-!
# `restore ∘ sigma = id` on expressions without auxiliary names

`restore_sigma`: for a well-formed nest map `ρ` and an expression `e` that mentions no auxiliary
name, `ρ.restore (ρ.sigma e) = e`. The kernel's `restore_nested` is thus a left inverse of σ, the
fact behind `BlockCorr` for the recursors (whose translation is σ of the stored ones).
-/

namespace LeanToLambdaBox.Nested

open Lean (Name)

/-! ## Application spines -/

@[simp] theorem getAppFn_mkApps (f : X) (as : List X) : getAppFn (mkApps f as) = getAppFn f := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => simp [mkApps, ih, getAppFn]

@[simp] theorem getAppArgs_mkApps (f : X) (as : List X) :
    getAppArgs (mkApps f as) = getAppArgs f ++ as := by
  induction as generalizing f with
  | nil => simp [mkApps]
  | cons a as ih => simp [mkApps, ih, getAppArgs]

theorem mkApps_append (f : X) (as bs : List X) : mkApps f (as ++ bs) = mkApps (mkApps f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => simp [mkApps, ih]

theorem mkApps_getApp (e : X) : mkApps (getAppFn e) (getAppArgs e) = e := by
  induction e with
  | app f a ihf _ => simp [getAppFn, getAppArgs, mkApps_append, ihf, mkApps]
  | _ => rfl

theorem liftB_mkApps (c d : Nat) (f : X) (as : List X) :
    liftB c d (mkApps f as) = mkApps (liftB c d f) (as.map (liftB c d)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => simp [mkApps, ih, liftB]

@[simp] theorem paramsAt_length (np k : Nat) : (paramsAt np k).length = np := by
  simp [paramsAt]

theorem liftB_lowerB (c k : Nat) (e : X) (h : freeRange c k e = true) :
    liftB c k (lowerB c k e) = e := by
  induction e generalizing c with
  | bvar i =>
    simp only [freeRange, Bool.not_and, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, Nat.not_le, Nat.not_lt] at h
    by_cases h1 : c + k ≤ i
    · have h2 : c ≤ i - k := by omega
      simp only [lowerB, liftB, h1, h2, ↓reduceIte]
      congr 1; omega
    · have : i < c := by omega
      have h3 : ¬ c ≤ i := by omega
      simp only [lowerB, liftB, h1, h3, ↓reduceIte]
  | app f a ihf iha => simp_all [freeRange, lowerB, liftB]
  | lam t b iht ihb => simp_all [freeRange, lowerB, liftB]
  | forallE t b iht ihb => simp_all [freeRange, lowerB, liftB]
  | letE t v b iht ihv ihb => simp_all [freeRange, lowerB, liftB]
  | proj s i x ih => simp_all [freeRange, lowerB, liftB]
  | _ => rfl

/-! ## Lookups -/

theorem find_fst {α β : Type} [DecidableEq α] {l : List (α × β)} {p : α × β}
    (hn : (l.map (·.1)).Nodup) (hp : p ∈ l) : l.find? (fun q => decide (q.1 = p.1)) = some p := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp hp with h | h
    · subst h; simp
    · have hne : q.1 ≠ p.1 := fun he => hn.1 ⟨p, h, he.symm⟩
      simp [hne, ih hn.2 h]

theorem find_snd {α β : Type} [DecidableEq β] {l : List (α × β)} {p : α × β}
    (hn : (l.map (·.2)).Nodup) (hp : p ∈ l) : l.find? (fun q => decide (q.2 = p.2)) = some p := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp hp with h | h
    · subst h; simp
    · have hne : q.2 ≠ p.2 := fun he => hn.1 ⟨p, h, he.symm⟩
      simp [hne, ih hn.2 h]

theorem find_fst_none {α β : Type} [DecidableEq α] {l : List (α × β)} {a : α}
    (h : a ∉ l.map (·.1)) : l.find? (fun q => decide (q.1 = a)) = none := by
  rw [List.find?_eq_none]; intro q hq; simp only [decide_eq_true_eq]; intro he
  exact h (List.mem_map.mpr ⟨q, hq, he⟩)

theorem find_snd_none {α β : Type} [DecidableEq β] {l : List (α × β)} {a : β}
    (h : a ∉ l.map (·.2)) : l.find? (fun q => decide (q.2 = a)) = none := by
  rw [List.find?_eq_none]; intro q hq; simp only [decide_eq_true_eq]; intro he
  exact h (List.mem_map.mpr ⟨q, hq, he⟩)

namespace NestMap

variable {ρ : NestMap}

theorem keyOf_of_mem (hwf : ρ.WF) {p : X × Name} (hp : p ∈ ρ.aux) : ρ.keyOf p.2 = some p.1 := by
  simp [keyOf, find_snd hwf.auxNodup hp]

theorem keyOf_none {n : Name} (h : n ∉ ρ.aux.map (·.2)) : ρ.keyOf n = none := by
  simp [keyOf, find_snd_none h]

theorem keyOf_mem {n : Name} {key : X} (h : ρ.keyOf n = some key) : (key, n) ∈ ρ.aux := by
  simp only [keyOf, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hp
  have := List.find?_some hp
  simp only [decide_eq_true_eq] at this
  subst this; exact hm

/-! ## Matching a key -/

theorem matchKey_spec {k : Nat} {e key : X} {rest : List X} (h : matchKey k e key = some rest)
    (hk : ∃ n us, getAppFn key = .const n us) : mkApps (liftB 0 k key) rest = e := by
  simp only [matchKey] at h
  split at h
  · rename_i hc
    obtain ⟨hfn, hlen, hfree, hmap⟩ := hc
    cases h
    obtain ⟨n, us, hn⟩ := hk
    generalize hm : (getAppArgs key).length = m at *
    rw [← mkApps_getApp key, hn, ← hmap, liftB_mkApps]
    simp only [liftB]
    rw [List.map_map]
    have : List.map (liftB 0 k ∘ lowerB 0 k) ((getAppArgs e).take m) = (getAppArgs e).take m := by
      rw [List.map_congr_left (g := id), List.map_id]
      intro x hx
      exact liftB_lowerB 0 k x (List.all_eq_true.mp hfree x hx)
    rw [this, ← mkApps_append, List.take_append_drop, ← hn, ← hfn, mkApps_getApp]
  · cases h

/-- The constant-node part of `restoreNode`. -/
theorem restoreNode_mkApps_const {a : Name} {ls : List XLevel} {xs : List X}
    {k : Nat} (ha : a ∉ ρ.recMap.map (·.1)) :
    ρ.restoreNode k (mkApps (.const a ls) xs) =
      match ρ.keyOf a with
      | some key =>
        if ρ.nparams ≤ xs.length then some (mkApps (liftB 0 k key) (xs.drop ρ.nparams)) else none
      | none =>
        match ρ.auxCtors.find? (fun p => decide (p.1 = a)) with
        | some (_, auxI) =>
          match ρ.keyOf auxI with
          | some key =>
            match getAppFn key with
            | .const I us =>
              if ρ.nparams ≤ xs.length then
                some (mkApps (.const (a.replacePrefix auxI I) us)
                  ((getAppArgs key).map (liftB 0 k) ++ xs.drop ρ.nparams))
              else none
            | _ => none
          | none => none
        | none => none := by
  rcases List.eq_nil_or_concat xs with h | ⟨ys, y, h⟩ <;> subst h
  · show ρ.restoreNode k (.const a ls) = _
    simp only [restoreNode, find_fst_none ha, Option.map_none]
    rfl
  · rw [List.concat_eq_append, mkApps_append]
    simp only [restoreNode, mkApps, getAppFn_mkApps, getAppArgs_mkApps, getAppFn, getAppArgs,
      List.nil_append]
    rfl

/-! ## Lemma A: a σ step is undone by a restore step -/

theorem sigmaNode_cases {k : Nat} {e r : X} (h : ρ.sigmaNode k e = some r) :
    (∃ n us p, e = .const n us ∧ p ∈ ρ.recMap ∧ p.2 = n ∧ r = .const p.1 us) ∨
    ρ.sigmaApp k e = some r := by
  cases e with
  | const n us =>
    unfold sigmaNode at h
    cases hf : ρ.recMap.find? (fun p => decide (p.2 = n)) with
    | none => simp only [hf, Option.map_none] at h; exact Or.inr h
    | some p =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      exact Or.inl ⟨n, us, p, rfl, List.mem_of_find?_eq_some hf, this, h.symm⟩
  | _ => exact Or.inr h

theorem sigmaApp_cases {k : Nat} {e r : X} (h : ρ.sigmaApp k e = some r) :
    (∃ p ∈ ρ.aux, ∃ rest, matchKey k e p.1 = some rest ∧
      r = mkApps (.const p.2 ρ.lvls) (paramsAt ρ.nparams k ++ rest)) ∨
    (∃ p ∈ ρ.auxCtors, ∃ key c ls J us rest, ρ.keyOf p.2 = some key ∧
      getAppFn e = .const c ls ∧ getAppFn key = .const J us ∧ p.1.replacePrefix p.2 J = c ∧
      matchKey k e (mkApps (.const c us) (getAppArgs key)) = some rest ∧
      r = mkApps (.const p.1 ρ.lvls) (paramsAt ρ.nparams k ++ rest)) := by
  unfold sigmaApp at h
  split at h
  · rename_i r' hr
    cases h
    obtain ⟨p, hp, hpr⟩ := List.exists_of_findSome?_eq_some hr
    cases hm : matchKey k e p.1 with
    | none => simp [hm] at hpr
    | some rest =>
      simp only [hm, Option.map_some, Option.some.injEq] at hpr
      exact Or.inl ⟨p, hp, rest, hm, hpr.symm⟩
  · obtain ⟨p, hp, hpr⟩ := List.exists_of_findSome?_eq_some h
    right
    split at hpr
    · rename_i key c ls hkey he
      split at hpr
      · rename_i J us hJ
        split at hpr
        · rename_i hc
          cases hm : matchKey k e (mkApps (.const c us) (getAppArgs key)) with
          | none => simp [hm] at hpr
          | some rest =>
            simp only [hm, Option.map_some, Option.some.injEq] at hpr
            exact ⟨p, hp, key, c, ls, J, us, rest, hkey, he, hJ, hc, hm, hpr.symm⟩
        · cases hpr
      · cases hpr
    · cases hpr

theorem restore_of_sigmaNode (hwf : ρ.WF) {k : Nat} {e r : X} (h : ρ.sigmaNode k e = some r) :
    ρ.restoreNode k r = some e := by
  rcases sigmaNode_cases h with ⟨n, us, p, rfl, hp, hpn, rfl⟩ | h
  · -- a restored auxiliary recursor name
    show ρ.restoreNode k (mkApps (.const p.1 us) []) = _
    simp only [restoreNode, mkApps, find_fst hwf.recNodup hp, Option.map_some, hpn]
  · rcases sigmaApp_cases h with ⟨p, hp, rest, hm, rfl⟩ | ⟨p, hp, key, c, ls, J, us, rest, hkey, he, hJ, hc, hm, rfl⟩
    · -- a nested occurrence
      have hrec : p.2 ∉ ρ.recMap.map (·.1) := hwf.auxRec _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [restoreNode_mkApps_const hrec, keyOf_of_mem hwf hp]
      simp only [List.length_append, paramsAt_length, Nat.le_add_right, ↓reduceIte,
        List.drop_left' (paramsAt_length _ _)]
      rw [matchKey_spec hm (hwf.keyHead p hp)]
    · -- a constructor of a nested occurrence
      have hmem : p.1 ∈ ρ.auxCtors.map (·.1) := List.mem_map.mpr ⟨p, hp, rfl⟩
      have hrec : p.1 ∉ ρ.recMap.map (·.1) := hwf.ctorRec _ hmem
      have haux : p.1 ∉ ρ.aux.map (·.2) := fun h' => hwf.auxCtor _ h' hmem
      rw [restoreNode_mkApps_const hrec, keyOf_none haux]
      simp only [find_fst hwf.ctorNodup hp, hkey, hJ, List.length_append, paramsAt_length,
        Nat.le_add_right, ↓reduceIte, List.drop_left' (paramsAt_length _ _), hc]
      have := matchKey_spec hm ⟨c, us, by simp [getAppFn]⟩
      rw [liftB_mkApps] at this
      simp only [liftB] at this
      rw [← this, ← mkApps_append]

/-! ## Monotonicity: a σ step on `f` is a σ step on `f a` -/

theorem matchKey_app {k : Nat} {f a key : X} {rest : List X}
    (h : matchKey k f key = some rest) : matchKey k (.app f a) key = some (rest ++ [a]) := by
  simp only [matchKey] at h ⊢
  split at h
  · rename_i hc
    obtain ⟨hfn, hlen, hfree, hmap⟩ := hc
    cases h
    have ht : ((getAppArgs f ++ [a]).take (getAppArgs key).length) =
        (getAppArgs f).take (getAppArgs key).length := List.take_append_of_le_length hlen
    have hd : ((getAppArgs f ++ [a]).drop (getAppArgs key).length) =
        (getAppArgs f).drop (getAppArgs key).length ++ [a] := List.drop_append_of_le_length hlen
    simp only [getAppFn, getAppArgs, ht, hd, List.length_append, List.length_singleton]
    split
    · rfl
    · rename_i hn; exact absurd ⟨hfn, by omega, hfree, hmap⟩ hn
  · cases h

theorem sigmaApp_none {k : Nat} {e : X} (h : ρ.sigmaApp k e = none) :
    (∀ p ∈ ρ.aux, matchKey k e p.1 = none) ∧
    (∀ p ∈ ρ.auxCtors, ∀ key c ls J us, ρ.keyOf p.2 = some key → getAppFn e = .const c ls →
      getAppFn key = .const J us → p.1.replacePrefix p.2 J = c →
      matchKey k e (mkApps (.const c us) (getAppArgs key)) = none) := by
  unfold sigmaApp at h
  split at h
  · cases h
  · rename_i h1
    rw [List.findSome?_eq_none_iff] at h1 h
    refine ⟨fun p hp => ?_, fun p hp key c ls J us hkey he hJ hc => ?_⟩
    · have := h1 p hp
      cases hm : matchKey k e p.1 with
      | none => rfl
      | some _ => simp [hm] at this
    · have := h p hp
      simp only [hkey, he, hJ, hc, ↓reduceIte] at this
      cases hm : matchKey k e (mkApps (.const c us) (getAppArgs key)) with
      | none => rfl
      | some _ => simp [hm] at this

theorem sigmaApp_app {k : Nat} {f a r : X} (h : ρ.sigmaApp k f = some r) :
    ρ.sigmaApp k (.app f a) ≠ none := by
  intro hn
  obtain ⟨h1, h2⟩ := sigmaApp_none hn
  rcases sigmaApp_cases h with ⟨p, hp, rest, hm, _⟩ | ⟨p, hp, key, c, ls, J, us, rest, hkey, he, hJ, hc, hm, _⟩
  · have := h1 p hp; rw [matchKey_app hm] at this; cases this
  · have := h2 p hp key c ls J us hkey (by simp [getAppFn, he]) hJ hc
    rw [matchKey_app hm] at this; cases this

/-! ## The head of a non-firing σ -/

/-- The head of `x`, if a constant, is neither an auxiliary type nor an auxiliary constructor. -/
def HeadOK (ρ : NestMap) (x : X) : Prop :=
  ∀ n us, getAppFn x = .const n us → n ∉ ρ.aux.map (·.2) ∧ n ∉ ρ.auxCtors.map (·.1)

theorem noAux_const {n : Name} {us : List XLevel} (h : ρ.NoAux (.const n us)) :
    n ∉ ρ.aux.map (·.2) ∧ n ∉ ρ.auxCtors.map (·.1) ∧ n ∉ ρ.recMap.map (·.1) := by
  simp [NoAux, allConsts, auxNames] at h
  simp only [List.mem_map, not_exists, not_and]
  exact ⟨fun p hp he => h.1.1 p.1 (he ▸ hp), fun p hp he => h.1.2 p.2 (he ▸ hp),
    fun p hp he => h.2 p.2 (he ▸ hp)⟩

theorem noAux_app {f a : X} (h : ρ.NoAux (.app f a)) : ρ.NoAux f ∧ ρ.NoAux a := by
  simp only [NoAux, allConsts, Bool.and_eq_true] at h; exact h
theorem noAux_lam {t b : X} (h : ρ.NoAux (.lam t b)) : ρ.NoAux t ∧ ρ.NoAux b := by
  simp only [NoAux, allConsts, Bool.and_eq_true] at h; exact h
theorem noAux_forallE {t b : X} (h : ρ.NoAux (.forallE t b)) : ρ.NoAux t ∧ ρ.NoAux b := by
  simp only [NoAux, allConsts, Bool.and_eq_true] at h; exact h
theorem noAux_letE {t v b : X} (h : ρ.NoAux (.letE t v b)) :
    ρ.NoAux t ∧ ρ.NoAux v ∧ ρ.NoAux b := by
  simp only [NoAux, allConsts, Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩
theorem noAux_proj {s : Name} {i : Nat} {x : X} (h : ρ.NoAux (.proj s i x)) : ρ.NoAux x := by
  simp only [NoAux, allConsts] at h; exact h

/-! ## `replaceAt` equations -/

section
variable {f : Nat → X → Option X} {k : Nat}

theorem replaceAt_some {e r : X} (h : f k e = some r) : replaceAt f k e = r := by
  rw [replaceAt.eq_def, h]
theorem replaceAt_app {g a : X} (h : f k (.app g a) = none) :
    replaceAt f k (.app g a) = .app (replaceAt f k g) (replaceAt f k a) := by
  rw [replaceAt.eq_def, h]
theorem replaceAt_lam {t b : X} (h : f k (.lam t b) = none) :
    replaceAt f k (.lam t b) = .lam (replaceAt f k t) (replaceAt f (k + 1) b) := by
  rw [replaceAt.eq_def, h]
theorem replaceAt_forallE {t b : X} (h : f k (.forallE t b) = none) :
    replaceAt f k (.forallE t b) = .forallE (replaceAt f k t) (replaceAt f (k + 1) b) := by
  rw [replaceAt.eq_def, h]
theorem replaceAt_letE {t v b : X} (h : f k (.letE t v b) = none) :
    replaceAt f k (.letE t v b) =
      .letE (replaceAt f k t) (replaceAt f k v) (replaceAt f (k + 1) b) := by
  rw [replaceAt.eq_def, h]
theorem replaceAt_proj {s : Name} {i : Nat} {x : X} (h : f k (.proj s i x) = none) :
    replaceAt f k (.proj s i x) = .proj s i (replaceAt f k x) := by
  rw [replaceAt.eq_def, h]
theorem replaceAt_atom {e : X} (h : f k e = none)
    (ha : ∀ g a t b v s i x, e ≠ .app g a ∧ e ≠ .lam t b ∧ e ≠ .forallE t b ∧ e ≠ .letE t v b ∧
      e ≠ .proj s i x) : replaceAt f k e = e := by
  rw [replaceAt.eq_def, h]
  cases e <;> simp_all
end

/-! ## Lemma H: the head of a non-firing σ -/

theorem sigmaNode_app {k : Nat} {g a : X} : ρ.sigmaNode k (.app g a) = ρ.sigmaApp k (.app g a) := rfl

theorem headOK_sigma (hwf : ρ.WF) (k : Nat) :
    ∀ e : X, ρ.NoAux e → ρ.sigmaNode k e = none → HeadOK ρ (replaceAt ρ.sigmaNode k e) := by
  intro e
  induction e with
  | app g a ihg _ =>
    intro hna hs
    rw [replaceAt_app hs]
    intro n us hn
    simp only [getAppFn] at hn
    cases hg : ρ.sigmaNode k g with
    | some r =>
      rcases sigmaNode_cases hg with ⟨m, ls, p, rfl, hp, _, rfl⟩ | hg'
      · rw [replaceAt_some hg] at hn
        simp only [getAppFn, Metalean.Export.Expr.const.injEq] at hn
        obtain ⟨rfl, rfl⟩ := hn
        have hr : p.1 ∈ ρ.recMap.map (·.1) := List.mem_map.mpr ⟨p, hp, rfl⟩
        exact ⟨fun h => hwf.auxRec _ h hr, fun h => hwf.ctorRec _ h hr⟩
      · exact absurd (sigmaNode_app ▸ hs) (sigmaApp_app hg')
    | none => exact ihg (noAux_app hna).1 hg n us hn
  | const m ls =>
    intro hna hs
    rw [replaceAt_atom hs (by intros; simp)]
    intro n us hn
    simp only [getAppFn, Metalean.Export.Expr.const.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact ⟨(noAux_const hna).1, (noAux_const hna).2.1⟩
  | lam t b => intro _ hs; rw [replaceAt_lam hs]; intro n us hn; cases hn
  | forallE t b => intro _ hs; rw [replaceAt_forallE hs]; intro n us hn; cases hn
  | letE t v b => intro _ hs; rw [replaceAt_letE hs]; intro n us hn; cases hn
  | proj s i x => intro _ hs; rw [replaceAt_proj hs]; intro n us hn; cases hn
  | _ => intro _ hs; rw [replaceAt_atom hs (by intros; simp)]; intro n us hn; cases hn

/-! ## Lemma B: no restore step where σ did not fire -/

theorem restoreNode_none_of {k : Nat} {x : X}
    (hrec : ∀ n us, x = .const n us → n ∉ ρ.recMap.map (·.1)) (hh : HeadOK ρ x) :
    ρ.restoreNode k x = none := by
  have hk : ∀ n us, getAppFn x = .const n us →
      ρ.keyOf n = none ∧ ρ.auxCtors.find? (fun p => decide (p.1 = n)) = none :=
    fun n us h => ⟨keyOf_none (hh n us h).1, find_fst_none (hh n us h).2⟩
  cases x with
  | const n us =>
    obtain ⟨h1, h2⟩ := hk n us rfl
    simp [restoreNode, find_fst_none (hrec n us rfl), getAppFn, h1, h2]
  | app f a =>
    unfold restoreNode
    simp only []
    split
    · rename_i n _ hf
      obtain ⟨h1, h2⟩ := hk n _ hf
      simp [h1, h2]
    · rfl
  | _ => rfl

theorem restoreNode_sigma_none (hwf : ρ.WF) {k : Nat} {e : X} (hna : ρ.NoAux e)
    (hs : ρ.sigmaNode k e = none) : ρ.restoreNode k (replaceAt ρ.sigmaNode k e) = none := by
  refine restoreNode_none_of ?_ (headOK_sigma hwf k e hna hs)
  intro n us hx
  cases e with
  | const m ls =>
    rw [replaceAt_atom hs (by intros; simp)] at hx
    cases hx
    exact (noAux_const hna).2.2
  | app g a => rw [replaceAt_app hs] at hx; cases hx
  | lam t b => rw [replaceAt_lam hs] at hx; cases hx
  | forallE t b => rw [replaceAt_forallE hs] at hx; cases hx
  | letE t v b => rw [replaceAt_letE hs] at hx; cases hx
  | proj s i x => rw [replaceAt_proj hs] at hx; cases hx
  | _ => rw [replaceAt_atom hs (by intros; simp)] at hx; cases hx

/-! ## The theorem -/

theorem restore_sigma_atom (hwf : ρ.WF) {k : Nat} {e : X} (hna : ρ.NoAux e)
    (ha : ∀ g a t b v s i x, e ≠ .app g a ∧ e ≠ .lam t b ∧ e ≠ .forallE t b ∧ e ≠ .letE t v b ∧
      e ≠ .proj s i x) :
    replaceAt ρ.restoreNode k (replaceAt ρ.sigmaNode k e) = e := by
  cases hs : ρ.sigmaNode k e with
  | some r => rw [replaceAt_some hs, replaceAt_some (restore_of_sigmaNode hwf hs)]
  | none =>
    have hr := restoreNode_sigma_none hwf hna hs
    rw [replaceAt_atom hs ha] at hr ⊢
    rw [replaceAt_atom hr ha]

theorem restore_sigma_at (hwf : ρ.WF) :
    ∀ (e : X) (k : Nat), ρ.NoAux e →
      replaceAt ρ.restoreNode k (replaceAt ρ.sigmaNode k e) = e := by
  intro e
  induction e with
  | app g a ihg iha =>
    intro k hna
    cases hs : ρ.sigmaNode k (.app g a) with
    | some r => rw [replaceAt_some hs, replaceAt_some (restore_of_sigmaNode hwf hs)]
    | none =>
      have hr := restoreNode_sigma_none hwf hna hs
      rw [replaceAt_app hs] at hr ⊢
      rw [replaceAt_app hr, ihg k (noAux_app hna).1, iha k (noAux_app hna).2]
  | lam t b iht ihb =>
    intro k hna
    cases hs : ρ.sigmaNode k (.lam t b) with
    | some r => rw [replaceAt_some hs, replaceAt_some (restore_of_sigmaNode hwf hs)]
    | none =>
      have hr := restoreNode_sigma_none hwf hna hs
      rw [replaceAt_lam hs] at hr ⊢
      rw [replaceAt_lam hr, iht k (noAux_lam hna).1, ihb (k + 1) (noAux_lam hna).2]
  | forallE t b iht ihb =>
    intro k hna
    cases hs : ρ.sigmaNode k (.forallE t b) with
    | some r => rw [replaceAt_some hs, replaceAt_some (restore_of_sigmaNode hwf hs)]
    | none =>
      have hr := restoreNode_sigma_none hwf hna hs
      rw [replaceAt_forallE hs] at hr ⊢
      rw [replaceAt_forallE hr, iht k (noAux_forallE hna).1, ihb (k + 1) (noAux_forallE hna).2]
  | letE t v b iht ihv ihb =>
    intro k hna
    cases hs : ρ.sigmaNode k (.letE t v b) with
    | some r => rw [replaceAt_some hs, replaceAt_some (restore_of_sigmaNode hwf hs)]
    | none =>
      have hr := restoreNode_sigma_none hwf hna hs
      rw [replaceAt_letE hs] at hr ⊢
      rw [replaceAt_letE hr, iht k (noAux_letE hna).1, ihv k (noAux_letE hna).2.1,
        ihb (k + 1) (noAux_letE hna).2.2]
  | proj s i x ih =>
    intro k hna
    cases hs : ρ.sigmaNode k (.proj s i x) with
    | some r => rw [replaceAt_some hs, replaceAt_some (restore_of_sigmaNode hwf hs)]
    | none =>
      have hr := restoreNode_sigma_none hwf hna hs
      rw [replaceAt_proj hs] at hr ⊢
      rw [replaceAt_proj hr, ih k (noAux_proj hna)]
  | _ => intro k hna; exact restore_sigma_atom hwf hna (by intros; simp)

theorem underParams_comp (f g : X → X) :
    ∀ (n : Nat) (e : X), underParams g n (underParams f n e) = underParams (g ∘ f) n e := by
  intro n
  induction n with
  | zero => intro e; rfl
  | succ n ih =>
    intro e
    cases e with
    | forallE t b => simp [underParams, ih]
    | lam t b => simp [underParams, ih]
    | _ => rfl

theorem underParams_id (g : X → X) (P : X → Prop)
    (hf : ∀ t b, P (.forallE t b) → P b) (hl : ∀ t b, P (.lam t b) → P b)
    (hg : ∀ x, P x → g x = x) : ∀ (n : Nat) (e : X), P e → underParams g n e = e := by
  intro n
  induction n with
  | zero => intro e he; exact hg e he
  | succ n ih =>
    intro e he
    cases e with
    | forallE t b => simp [underParams, ih b (hf t b he)]
    | lam t b => simp [underParams, ih b (hl t b he)]
    | _ => rfl

/-- **`restore ∘ sigma = id`** on expressions mentioning no auxiliary name, for a well-formed nest
map. -/
theorem restore_sigma (hwf : ρ.WF) {e : X} (h : ρ.NoAux e) : ρ.restore (ρ.sigma e) = e := by
  unfold restore sigma
  rw [underParams_comp]
  exact underParams_id _ ρ.NoAux (fun _ _ h => (noAux_forallE h).2) (fun _ _ h => (noAux_lam h).2)
    (fun x hx => restore_sigma_at hwf x 0 hx) _ _ h

end NestMap

end LeanToLambdaBox.Nested

/-- info: 'LeanToLambdaBox.Nested.NestMap.restore_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToLambdaBox.Nested.NestMap.restore_sigma
