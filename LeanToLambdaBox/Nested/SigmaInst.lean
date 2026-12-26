import LeanToLambdaBox.Nested.Term
import LeanToLambdaBox.Nested.RestoreSigma

/-!
# σ on terms: equations, fuel adequacy, substitution

* `ts_succ`: the defining equation of the term pass (`tsigF` without the clone-key component);
* `rules_hit_bound`: the subterms a rule translates are no larger than an argument of the node;
* `ts_adequate`: `tsigF` with any fuel `≥ xsize e` gives `tsig S e` (the fuel never runs out);
* `tsig_eqn`: the equation of `tsig` itself;
* `sigma_inst`: σ commutes with the substitution of a closed term `a` (whose translation is
  closed) for a variable `x` of `b`, when `x` is `Rigid` in `b`: `x` is not the head of an
  application with arguments, and does not occur in the arguments a rule inspects (the key
  arguments of a container, its constructors and its recursor, the type-former arguments of a
  definition of the closure).
-/

namespace LeanToLambdaBox.Nested

open Lean (Name)

/-! ## Sizes and spines -/

theorem xsize_pos (e : X) : 0 < xsize e := by cases e <;> simp [xsize]

theorem xsize_lowerB (c d : Nat) (e : X) : xsize (lowerB c d e) = xsize e := by
  induction e generalizing c with
  | bvar i => simp only [lowerB]; split <;> rfl
  | _ => simp_all [lowerB, xsize]

theorem xsize_args_lt : ∀ (e a : X), a ∈ getAppArgs e → xsize a < xsize e
  | .app f b, a, h => by
    simp only [getAppArgs, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have := xsize_args_lt f a h; simp only [xsize]; omega
    · simp only [xsize]; omega
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .lam _ _, _, h | .forallE _ _, _, h
  | .letE _ _ _, _, h | .proj _ _ _, _, h | .natLit _, _, h | .stringLit _, _, h => by
    simp [getAppArgs] at h

theorem xsize_fn_le : ∀ (e : X), xsize (getAppFn e) ≤ xsize e
  | .app f _ => by have := xsize_fn_le f; simp only [getAppFn, xsize]; omega
  | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _
  | .natLit _ | .stringLit _ => Nat.le_refl _

theorem xsize_fn_lt : ∀ (e : X), getAppArgs e ≠ [] → xsize (getAppFn e) < xsize e
  | .app f _, _ => by have := xsize_fn_le f; simp only [getAppFn, xsize]; omega
  | .bvar _, h | .sort _, h | .const _ _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h
  | .proj _ _ _, h | .natLit _, h | .stringLit _, h => by simp [getAppArgs] at h

theorem getAppArgs_eq_nil_of_ne_app : ∀ (e : X), (∀ f a, e ≠ .app f a) → getAppArgs e = []
  | .app f a, h => absurd rfl (h f a)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lam _ _, _ | .forallE _ _, _ | .letE _ _ _, _
  | .proj _ _ _, _ | .natLit _, _ | .stringLit _, _ => rfl

theorem getAppFn_ne_app : ∀ (e f a : X), getAppFn e ≠ .app f a
  | .app g _, f, a => getAppFn_ne_app g f a
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lam _ _, _, _ | .forallE _ _, _, _
  | .letE _ _ _, _, _ | .proj _ _ _, _, _ | .natLit _, _, _ | .stringLit _, _, _ => by
    simp [getAppFn]

theorem getAppFn_getAppFn (e : X) : getAppFn (getAppFn e) = getAppFn e := by
  induction e <;> simp_all [getAppFn]

theorem getAppArgs_getAppFn (e : X) : getAppArgs (getAppFn e) = [] :=
  getAppArgs_eq_nil_of_ne_app _ (getAppFn_ne_app e)

/-! ## The equation of the pass -/

section Eqn

variable (S : Spec)

/-- The term component of `tsigF`. -/
def ts (n : Nat) (e : X) : X := (tsigF S n e).1

/-- The structural step of the pass (no rule applies at the node). -/
def tsStruct (n : Nat) (e : X) : X :=
  if (getAppArgs e).isEmpty then
    match e with
    | .lam t b => .lam (ts S n t) (ts S n b)
    | .forallE t b => .forallE (ts S n t) (ts S n b)
    | .letE t v b => .letE (ts S n t) (ts S n v) (ts S n b)
    | .proj s i x => .proj s i (ts S n x)
    | e => e
  else mkApps (ts S n (getAppFn e)) ((getAppArgs e).map (ts S n))

theorem ts_succ (n : Nat) (e : X) : ts S (n + 1) e =
    match rules S (getAppFn e) (getAppArgs e) with
    | .hit h => mkApps h.head (h.subs.map (ts S n))
    | .miss _ => tsStruct S n e := by
  unfold ts tsStruct
  rw [tsigF]
  try dsimp only
  cases rules S (getAppFn e) (getAppArgs e) with
  | hit h => simp [List.map_map, Function.comp_def]
  | miss ks =>
    by_cases hE : (getAppArgs e).isEmpty = true
    · simp only [hE, ite_true]
      cases e <;> rfl
    · have hE' : (getAppArgs e).isEmpty = false := by simpa using hE
      simp only [hE', Bool.false_eq_true, ↓reduceIte, List.map_map]
      rfl

end Eqn

/-! ## Bounds on the subterms of a hit -/

/-- Every assigned value has size at most `B`. -/
def Bnd (B : Nat) (xs : List (Option X)) : Prop := ∀ x, some x ∈ xs → xsize x ≤ B

theorem setOpt_bnd {xs ys : List (Option X)} {i : Nat} {v : X} {B : Nat}
    (h : setOpt xs i v = some ys) (hx : Bnd B xs) (hv : xsize v ≤ B) : Bnd B ys := by
  unfold setOpt at h
  split at h
  · cases h
    intro x hm
    rcases List.mem_or_eq_of_mem_set hm with hm | hm
    · exact hx x hm
    · cases hm; exact hv
  · split at h
    · cases h; exact hx
    · cases h
  · cases h

theorem matchX_bnd {np : Nat} {lps : List Name} {B : Nat} :
    ∀ (d : Nat) (p t : X) (s s' : Subst), matchX np lps d p t s = some s' → Bnd B s.ts →
      xsize t ≤ B → Bnd B s'.ts := by
  intro d p
  induction p generalizing d with
  | bvar j =>
    intro t s s' h hs ht
    simp only [matchX] at h
    split at h
    · split at h
      · cases h; exact hs
      · cases h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨ts, h1, rfl⟩ := h
        exact setOpt_bnd h1 hs (by rw [xsize_lowerB]; exact ht)
      · cases h
  | sort l =>
    intro t s s' h hs _
    cases t <;> simp only [matchX, reduceCtorEq] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; exact hs
  | const n ps =>
    intro t s s' h hs _
    cases t <;> simp only [matchX, reduceCtorEq] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; exact hs
    · cases h
  | app f a ihf iha =>
    intro t s s' h hs ht
    cases t <;> simp only [matchX, reduceCtorEq] at h
    rename_i g b
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    simp only [xsize] at ht
    exact iha d b s1 s' h2 (ihf d g s s1 h1 hs (by omega)) (by omega)
  | lam t b iht ihb =>
    intro e s s' h hs he
    cases e <;> simp only [matchX, reduceCtorEq] at h
    rename_i t' b'
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    simp only [xsize] at he
    exact ihb (d + 1) b' s1 s' h2 (iht d t' s s1 h1 hs (by omega)) (by omega)
  | forallE t b iht ihb =>
    intro e s s' h hs he
    cases e <;> simp only [matchX, reduceCtorEq] at h
    rename_i t' b'
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    simp only [xsize] at he
    exact ihb (d + 1) b' s1 s' h2 (iht d t' s s1 h1 hs (by omega)) (by omega)
  | letE t v b iht ihv ihb =>
    intro e s s' h hs he
    cases e <;> simp only [matchX, reduceCtorEq] at h
    rename_i t' v' b'
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s2, ⟨s1, h1, h2⟩, h3⟩ := h
    simp only [xsize] at he
    exact ihb (d + 1) b' s2 s' h3 (ihv d v' s1 s2 h2 (iht d t' s s1 h1 hs (by omega)) (by omega))
      (by omega)
  | proj n i x ih =>
    intro e s s' h hs he
    cases e <;> simp only [matchX, reduceCtorEq] at h
    rename_i n' i' x'
    split at h
    · simp only [xsize] at he
      exact ih d x' s s' h hs (by omega)
    · cases h
  | natLit n =>
    intro e s s' h hs _
    cases e <;> simp only [matchX, reduceCtorEq] at h
    split at h
    · cases h; exact hs
    · cases h
  | stringLit n =>
    intro e s s' h hs _
    cases e <;> simp only [matchX, reduceCtorEq] at h
    split at h
    · cases h; exact hs
    · cases h

theorem matchXs_bnd {np : Nat} {lps : List Name} {B : Nat} :
    ∀ (ps es : List X) (s s' : Subst), matchXs np lps ps es s = some s' → Bnd B s.ts →
      (∀ e ∈ es, xsize e ≤ B) → Bnd B s'.ts
  | [], [], s, s', h, hs, _ => by simp only [matchXs, Option.some.injEq] at h; cases h; exact hs
  | p :: ps, e :: es, s, s', h, hs, he => by
    simp only [matchXs, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    exact matchXs_bnd ps es s1 s' h2 (matchX_bnd 0 p e s s1 h1 hs (he e (by simp)))
      (fun x hx => he x (by simp [hx]))
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp [matchXs] at h

theorem mapM_id_mem : ∀ (l : List (Option X)) (r : List X), l.mapM id = some r →
    ∀ a ∈ r, some a ∈ l
  | [], r, h, a, ha => by simp at h; subst h; simp at ha
  | x :: l, r, h, a, ha => by
    cases x with
    | none => simp [List.mapM_cons] at h
    | some y =>
      cases hl : l.mapM id with
      | none => simp [List.mapM_cons, hl] at h
      | some r' =>
        simp only [List.mapM_cons, id, hl] at h
        simp only [bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · simp
        · exact List.mem_cons_of_mem _ (mapM_id_mem l r' hl a ha)

theorem full_mem {s : Subst} {As : List X} {us : List XLevel} (h : s.full = some (As, us)) :
    ∀ A ∈ As, some A ∈ s.ts := by
  unfold Subst.full at h
  split at h
  · rename_i ts ls h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact mapM_id_mem _ _ h1
  · cases h

theorem matchHead_spec {np : Nat} {lps : List Name} {n : Name} {ps : List XLevel} {Ds : List X}
    {m : Name} {ls : List XLevel} {args : List X} {As : List X} {us : List XLevel}
    {rest : List X} (h : matchHead np lps n ps Ds m ls args = some ((As, us), rest)) :
    rest = args.drop Ds.length ∧
      ∀ B, (∀ a ∈ args, xsize a ≤ B) → ∀ A ∈ As, xsize A ≤ B := by
  unfold matchHead at h
  split at h
  · dsimp only at h
    split at h
    · rename_i s hs
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨As', us'⟩, hf, ⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨rfl, fun B hB A hA => ?_⟩
      simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨ls', _, hs⟩ := hs
      have hb := matchXs_bnd (B := B) _ _ _ _ hs (by
        intro x hx; simp at hx) (fun e he => hB e (List.mem_of_mem_take he))
      exact hb A (full_mem hf A hA)
    · cases h
  · cases h

theorem findInst_bnd {Ts : List Name} {np : Nat} :
    ∀ (fuel d : Nat) (e : X) (us : List XLevel) (As : List X),
      findInst Ts np fuel d e = some (us, As) → ∀ A ∈ As, xsize A ≤ xsize e
  | 0, _, _, _, _, h => by simp [findInst] at h
  | fuel + 1, d, e, us, As, h => by
    unfold findInst at h
    simp only at h
    split at h
    · rename_i r hr
      cases h
      split at hr
      · rename_i T us' _
        split at hr
        · simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          intro A hA
          simp only [List.mem_map] at hA
          obtain ⟨a, ha, rfl⟩ := hA
          rw [xsize_lowerB]
          exact Nat.le_of_lt (xsize_args_lt e a (List.mem_of_mem_take ha))
        · cases hr
      · cases hr
    · intro A hA
      cases e with
      | app f a =>
        cases hf : findInst Ts np fuel d f with
        | some r =>
          simp only [hf, Option.some_or, Option.some.injEq] at h; subst h
          have := findInst_bnd fuel d f us As hf A hA; simp only [xsize]; omega
        | none =>
          simp only [hf, Option.none_or] at h
          have := findInst_bnd fuel d a us As h A hA; simp only [xsize]; omega
      | lam t x | forallE t x =>
        cases hf : findInst Ts np fuel d t with
        | some r =>
          simp only [hf, Option.some_or, Option.some.injEq] at h; subst h
          have := findInst_bnd fuel d t us As hf A hA; simp only [xsize]; omega
        | none =>
          simp only [hf, Option.none_or] at h
          have := findInst_bnd fuel (d + 1) x us As h A hA; simp only [xsize]; omega
      | letE t v x =>
        cases hf : findInst Ts np fuel d t with
        | some r =>
          simp only [hf, Option.some_or, Option.some.injEq] at h; subst h
          have := findInst_bnd fuel d t us As hf A hA; simp only [xsize]; omega
        | none =>
          cases hv : findInst Ts np fuel d v with
          | some r =>
            simp only [hf, hv, Option.none_or, Option.some_or, Option.some.injEq] at h; subst h
            have := findInst_bnd fuel d v us As hv A hA; simp only [xsize]; omega
          | none =>
            simp only [hf, hv, Option.none_or] at h
            have := findInst_bnd fuel (d + 1) x us As h A hA; simp only [xsize]; omega
      | proj s i x =>
        have := findInst_bnd fuel d x us As h A hA; simp only [xsize]; omega
      | _ => simp at h

/-! ## The subterms of a hit -/

/-- The subterms of a hit are matched values `As`, bounded by the arguments, followed by a suffix
of the arguments. -/
def SubsOK (args subs : List X) : Prop :=
  ∃ As L, subs = As ++ L ∧ (∀ x ∈ L, x ∈ args) ∧
    ∀ B, (∀ a ∈ args, xsize a ≤ B) → ∀ A ∈ As, xsize A ≤ B

theorem SubsOK.bound {args subs : List X} (h : SubsOK args subs) {B : Nat}
    (hB : ∀ a ∈ args, xsize a ≤ B) : ∀ s ∈ subs, xsize s ≤ B := by
  obtain ⟨As, L, rfl, hL, hA⟩ := h
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact hA B hB s hs
  · exact hB s (hL s hs)

theorem looseBelow_instL (ps : List Name) (us : List XLevel) :
    ∀ (k : Nat) (e : X), looseBelow k (instL ps us e) = looseBelow k e
  | _, .bvar _ | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .stringLit _ => rfl
  | k, .app f a => by simp only [instL, looseBelow, looseBelow_instL ps us k f,
      looseBelow_instL ps us k a]
  | k, .lam t b => by simp only [instL, looseBelow, looseBelow_instL ps us k t,
      looseBelow_instL ps us (k + 1) b]
  | k, .forallE t b => by simp only [instL, looseBelow, looseBelow_instL ps us k t,
      looseBelow_instL ps us (k + 1) b]
  | k, .letE t v b => by simp only [instL, looseBelow, looseBelow_instL ps us k t,
      looseBelow_instL ps us k v, looseBelow_instL ps us (k + 1) b]
  | k, .proj _ _ e => by simp only [instL, looseBelow, looseBelow_instL ps us k e]

/-- A hit of `ruleCases` translates the arguments and has a closed head. -/
theorem ruleCases_spec {S : Spec} {m : Name} {ls : List XLevel} {args : List X} {h : Hit}
    (hr : ruleCases S m ls args = some h) : h.subs = args ∧ looseBelow 0 h.head = true := by
  unfold ruleCases at hr
  split at hr
  · cases hr
  · split at hr
    · split at hr
      · rename_i hc
        cases hr
        exact ⟨rfl, by rw [looseBelow_instL]; exact hc.2⟩
      · cases hr
    · cases hr

/-- `ruleCases` does not inspect the arguments. -/
theorem ruleCases_map {S : Spec} {m : Name} {ls : List XLevel} (f : X → X) (args : List X) :
    ruleCases S m ls (args.map f) =
      (ruleCases S m ls args).map fun h => { h with subs := h.subs.map f } := by
  unfold ruleCases
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem ruleCases_none_of {S : Spec} {m : Name} {ls : List XLevel} {args : List X}
    (h : ∀ p ∈ S.cases, p.1 ≠ m) : ruleCases S m ls args = none := by
  unfold ruleCases
  split
  · rfl
  · rw [List.find?_eq_none.mpr (fun p hp => by simpa using h p hp)]

/-- `ruleCases` does not read the arguments. -/
theorem ruleCases_none_of_all {S : Spec} {m : Name} {ls : List XLevel} {args : List X}
    (h : (S.cases.all fun p => !decide (p.1 = m)) = true) : ruleCases S m ls args = none :=
  ruleCases_none_of fun p hp => by
    simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h p hp

theorem ruleCases_eq_nil {S : Spec} {m : Name} {ls : List XLevel} (args : List X) :
    ruleCases S m ls args =
      (ruleCases S m ls []).map fun h => { h with subs := args } := by
  unfold ruleCases
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem ruleCases_some_args {S : Spec} {m : Name} {ls : List XLevel} {xs : List X} {h : Hit}
    (args : List X) (hr : ruleCases S m ls xs = some h) :
    ∃ h', ruleCases S m ls args = some h' := by
  rw [ruleCases_eq_nil] at hr ⊢
  cases h0 : ruleCases S m ls [] with
  | none => rw [h0] at hr; cases hr
  | some h0 => exact ⟨_, rfl⟩

theorem ruleCases_none_args {S : Spec} {m : Name} {ls : List XLevel} {xs : List X}
    (args : List X) (hr : ruleCases S m ls xs = none) : ruleCases S m ls args = none := by
  rw [ruleCases_eq_nil] at hr ⊢
  cases h0 : ruleCases S m ls [] with
  | none => rfl
  | some h0 => rw [h0] at hr; cases hr

theorem ruleCases_noBlocks {S : Spec} (h : S.blocks = []) (m : Name) (ls : List XLevel)
    (args : List X) : ruleCases S m ls args = none := by
  unfold ruleCases; simp [h]

theorem keyRule_subsOK {args : List X} {h : Hit} {np : Nat} {lps : List Name}
    {n : Name} {ps : List XLevel} {Ds : List X} {m : Name} {ls : List XLevel} {mk : List XLevel → X}
    {r : (List X × List XLevel) × List X}
    (hm : matchHead np lps n ps Ds m ls args = some r)
    (hh : h = { head := mk r.1.2, subs := r.1.1 ++ r.2 }) : SubsOK args h.subs := by
  obtain ⟨⟨As, us⟩, rest⟩ := r
  obtain ⟨hr, hb⟩ := matchHead_spec hm
  subst hh
  exact ⟨As, args.drop Ds.length, by simp [hr], fun x hx => List.mem_of_mem_drop hx, hb⟩

section RuleBounds

variable (S : Spec)

theorem ruleType_subsOK {b : BlockInfo} {m : Name} {ls : List XLevel} {args : List X} {h : Hit}
    (hr : ruleType b m ls args = some h) : SubsOK args h.subs := by
  unfold ruleType at hr
  obtain ⟨⟨K, a⟩, _, hr⟩ := List.exists_of_findSome?_eq_some hr
  cases hk : BlockInfo.keyParts K with
  | none => simp [hk] at hr
  | some p =>
    obtain ⟨J, usK, DsK⟩ := p
    cases hm : matchHead b.np b.lps J usK DsK m ls args with
    | none => simp [hk, hm] at hr
    | some r =>
      simp [hk, hm] at hr
      subst hr
      exact keyRule_subsOK (mk := fun us => .const a us) hm rfl

theorem ruleCtor_subsOK {b : BlockInfo} {m : Name} {ls : List XLevel} {args : List X} {h : Hit}
    (hr : ruleCtor b m ls args = some h) : SubsOK args h.subs := by
  unfold ruleCtor at hr
  obtain ⟨⟨K, a⟩, _, hr⟩ := List.exists_of_findSome?_eq_some hr
  cases hk : BlockInfo.keyParts K with
  | none => simp [hk] at hr
  | some p =>
    obtain ⟨J, usK, DsK⟩ := p
    cases hJ : b.env.findInd J with
    | none => simp [hk, hJ] at hr
    | some Jv =>
      cases hc : Jv.ctors.find? (· = m) with
      | none => simp [hk, hJ, hc] at hr
      | some c =>
        cases hm : matchHead b.np b.lps c usK DsK m ls args with
        | none => simp [hk, hJ, hc, hm] at hr
        | some r =>
          simp [hk, hJ, hc, hm] at hr
          subst hr
          exact keyRule_subsOK (mk := fun us => .const (c.replacePrefix J a) us) hm rfl

theorem ruleRec_subsOK {b : BlockInfo} {m : Name} {ls : List XLevel} {args : List X} {h : Hit}
    (hr : ruleRec b m ls args = some h) : SubsOK args h.subs := by
  unfold ruleRec at hr
  cases ls with
  | nil => simp at hr
  | cons v ls' =>
    simp only at hr
    obtain ⟨⟨K, a⟩, _, hr⟩ := List.exists_of_findSome?_eq_some hr
    cases hk : BlockInfo.keyParts K with
    | none => simp [hk] at hr
    | some p =>
      obtain ⟨J, usK, DsK⟩ := p
      by_cases hJ : m = Name.str J "rec"
      · cases hm : matchHead b.np b.lps (Name.str J "rec") usK DsK m ls' args with
        | none => subst hJ; simp [hk, hm] at hr
        | some r =>
          cases hR : b.recOf a with
          | none => subst hJ; simp [hk, hm, hR] at hr
          | some R =>
            subst hJ
            simp [hk, hm, hR] at hr
            subst hr
            exact keyRule_subsOK (mk := fun us => .const (recPadName a) (v :: us)) hm rfl
      · simp [hk, hJ] at hr

theorem ruleRecName_subsOK {b : BlockInfo} {m : Name} {ls : List XLevel} {args : List X}
    {h : Hit} (hr : ruleRecName b m ls args = some h) : SubsOK args h.subs := by
  unfold ruleRecName at hr
  simp only [Option.map_eq_some_iff] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact ⟨[], args, by simp, fun x hx => hx, by simp⟩

theorem fst_mem_of_zipIdx {α : Type} {l : List α} {a : α} {i : Nat} (h : (a, i) ∈ l.zipIdx) :
    a ∈ l :=
  List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp h)

theorem selectKept_sub : ∀ (os : List (Option X)) (as : List X) (x : X),
    x ∈ selectKept os as → x ∈ as
  | none :: os, a :: as, x, h => by
    simp only [selectKept, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (selectKept_sub os as x h)
  | some _ :: os, a :: as, x, h => by
    simp only [selectKept] at h
    exact List.mem_cons_of_mem _ (selectKept_sub os as x h)
  | [], _, _, h | _ :: _, [], _, h => by simp [selectKept] at h

theorem selectKept_map (f : X → X) : ∀ (os : List (Option X)) (as : List X),
    selectKept os (as.map f) = (selectKept os as).map f
  | none :: os, a :: as => by simp [selectKept, selectKept_map f os as]
  | some _ :: os, a :: as => by simp [selectKept, selectKept_map f os as]
  | [], _ => by simp [selectKept]
  | o :: _, [] => by cases o <;> simp [selectKept]

theorem cloneAt_from {bi : Nat} {b : BlockInfo} {ci : XConst} {value : X} {ws : List XLevel}
    {pre : List X} {isCases : Bool} {r : CloneKey × List X × List XLevel × List XLevel × Nat}
    (h : cloneAt bi b ci value ws pre isCases = some r) :
    ∃ x ∈ pre, findInst b.typeNames b.np (xsize x + 1) 0 x = some (r.2.2.1, r.2.1) := by
  unfold cloneAt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i us As hf
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h
        obtain ⟨x, hx, hfx⟩ := List.exists_of_findSome?_eq_some hf
        simp only [List.mem_map, List.mem_filter] at hx
        obtain ⟨⟨y, i⟩, ⟨hy, _⟩, rfl⟩ := hx
        exact ⟨y, fst_mem_of_zipIdx hy, hfx⟩

theorem cloneKeyOf_from {bi : Nat} {b : BlockInfo} {ci : XConst} {ws : List XLevel}
    {pre : List X} {r : CloneKey × List X × List XLevel × List XLevel × Nat}
    (h : cloneKeyOf bi b ci ws pre = some r) :
    ∃ x ∈ pre, findInst b.typeNames b.np (xsize x + 1) 0 x = some (r.2.2.1, r.2.1) := by
  unfold cloneKeyOf at h
  split at h
  · split at h
    · cases h
    · exact cloneAt_from h
  · cases h

theorem cloneKeyOf_bound {bi : Nat} {b : BlockInfo} {ci : XConst} {ws : List XLevel}
    {pre : List X} {r : CloneKey × List X × List XLevel × List XLevel × Nat}
    (h : cloneKeyOf bi b ci ws pre = some r) :
    ∀ B, (∀ a ∈ pre, xsize a ≤ B) → ∀ A ∈ r.2.1, xsize A ≤ B := by
  intro B hB A hA
  obtain ⟨x, hx, hfx⟩ := cloneKeyOf_from h
  exact Nat.le_trans (findInst_bnd _ _ _ _ _ hfx A hA) (hB x hx)

theorem ruleClone_subsOK {m : Name} {ws : List XLevel} {args : List X} {h : Hit}
    (hr : ruleClone S m ws args = some (.ok h)) : SubsOK args h.subs := by
  unfold ruleClone at hr
  split at hr
  · cases hr
  · rename_i ci _
    dsimp only at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · rename_i key As us extras k hk
        split at hr
        · simp only [Option.some.injEq, Except.ok.injEq] at hr
          subst hr
          refine ⟨As, selectKept key.tmpl args ++ args.drop k, by simp, ?_, fun B hB A hA => ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact selectKept_sub _ _ x hx
            · exact List.mem_of_mem_drop hx
          · exact cloneKeyOf_bound hk B (fun a ha => hB a (List.mem_of_mem_take ha)) A hA
        · cases hr

theorem indCloneAt_from {bi : Nat} {b : BlockInfo} {v : XInd} {cts : List X} {ws : List XLevel}
    {pre : List X} {r : CloneKey × List X × List XLevel × List XLevel × Nat}
    (h : indCloneAt bi b v cts ws pre = some r) :
    ∃ x ∈ pre, findInst b.typeNames b.np (xsize x + 1) 0 x = some (r.2.2.1, r.2.1) := by
  unfold indCloneAt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i us As hf
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          obtain ⟨x, hx, hfx⟩ := List.exists_of_findSome?_eq_some hf
          simp only [List.mem_map, List.mem_filter] at hx
          obtain ⟨⟨y, i⟩, ⟨hy, _⟩, rfl⟩ := hx
          exact ⟨y, fst_mem_of_zipIdx hy, hfx⟩
        · cases h

theorem ruleIndClone_subsOK {m : Name} {ls : List XLevel} {args : List X} {h : Hit}
    (hr : ruleIndClone S m ls args = some (.ok h)) : SubsOK args h.subs := by
  unfold ruleIndClone at hr
  split at hr
  · cases hr
  · rename_i v d _
    dsimp only at hr
    split at hr
    · cases hr
    · rename_i bi b _
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · rename_i key As us extras k hk
          split at hr
          · simp only [Option.some.injEq, Except.ok.injEq] at hr
            subst hr
            refine ⟨As, selectKept key.tmpl args ++ args.drop k, by simp, ?_, fun B hB A hA => ?_⟩
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact selectKept_sub _ _ x hx
              · exact List.mem_of_mem_drop hx
            · obtain ⟨x, hx, hfx⟩ := indCloneAt_from hk
              exact Nat.le_trans (findInst_bnd _ _ _ _ _ hfx A hA) (hB x (List.mem_of_mem_take hx))
          · cases hr

theorem rules_subsOK {hd : X} {args : List X} {h : Hit} (hr : rules S hd args = .hit h) :
    SubsOK args h.subs := by
  unfold rules at hr
  cases hd with
  | const m ls =>
    simp only at hr
    split at hr
    · rename_i h' hc
      cases hr
      rw [(ruleCases_spec hc).1]
      exact ⟨[], args, rfl, fun x hx => hx, by simp⟩
    split at hr
    · rename_i h' hbh
      cases hr
      obtain ⟨b, _, hb⟩ := List.exists_of_findSome?_eq_some hbh
      rcases Option.or_eq_some_iff.mp hb with hb | ⟨_, hb⟩
      · exact ruleRecName_subsOK hb
      rcases Option.or_eq_some_iff.mp hb with hb | ⟨_, hb⟩
      · exact ruleType_subsOK hb
      rcases Option.or_eq_some_iff.mp hb with hb | ⟨_, hb⟩
      · exact ruleCtor_subsOK hb
      · exact ruleRec_subsOK hb
    · split at hr
      · rename_i h' hc
        cases hr
        exact ruleClone_subsOK S hc
      · cases hr
      · split at hr
        · rename_i h' hc
          cases hr
          exact ruleIndClone_subsOK S hc
        · cases hr
        · cases hr
  | _ => simp at hr

end RuleBounds

/-! ## Fuel adequacy and the equation of `tsig` -/

section Adequacy

variable (S : Spec)

theorem rules_hit_bound {hd : X} {args : List X} {h : Hit} (hr : rules S hd args = .hit h)
    {B : Nat} (hB : ∀ a ∈ args, xsize a ≤ B) : ∀ s ∈ h.subs, xsize s ≤ B :=
  (rules_subsOK S hr).bound hB

theorem args_le_pred (e : X) : ∀ a ∈ getAppArgs e, xsize a ≤ xsize e - 1 :=
  fun a ha => by have := xsize_args_lt e a ha; omega

/-- The fuel of `tsigF` is adequate: any fuel `≥ xsize e` gives the same term. -/
theorem ts_adequate : ∀ (n m : Nat) (e : X), xsize e ≤ n → xsize e ≤ m → ts S n e = ts S m e := by
  intro n
  induction n with
  | zero => intro m e h; have := xsize_pos e; omega
  | succ n ih =>
    intro m e hn hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := xsize_pos e; omega⟩
    rw [ts_succ, ts_succ]
    split
    · rename_i h hr
      congr 1
      apply List.map_congr_left
      intro s hs
      have := rules_hit_bound S hr (args_le_pred e) s hs
      exact ih m s (by omega) (by omega)
    · unfold tsStruct
      split
      · cases e <;> simp only [xsize] at hn hm <;>
          first | rfl | (dsimp only; congr 1 <;> apply ih <;> omega)
      · rename_i hE
        have hne : getAppArgs e ≠ [] := by simpa using hE
        have hf := xsize_fn_lt e hne
        congr 1
        · exact ih m _ (by omega) (by omega)
        · apply List.map_congr_left
          intro a ha
          have := xsize_args_lt e a ha
          exact ih m a (by omega) (by omega)

theorem tsig_eq_ts {e : X} {n : Nat} (h : xsize e ≤ n) : tsig S e = ts S n e :=
  ts_adequate S _ _ e (Nat.le_refl _) h

/-- The structural step with `tsig`. -/
def tsigStruct (e : X) : X :=
  if (getAppArgs e).isEmpty then
    match e with
    | .lam t b => .lam (tsig S t) (tsig S b)
    | .forallE t b => .forallE (tsig S t) (tsig S b)
    | .letE t v b => .letE (tsig S t) (tsig S v) (tsig S b)
    | .proj s i x => .proj s i (tsig S x)
    | e => e
  else mkApps (tsig S (getAppFn e)) ((getAppArgs e).map (tsig S))

/-- The equation of σ on terms. -/
theorem tsig_eqn (e : X) : tsig S e =
    match rules S (getAppFn e) (getAppArgs e) with
    | .hit h => mkApps h.head (h.subs.map (tsig S))
    | .miss _ => tsigStruct S e := by
  obtain ⟨n, hn⟩ : ∃ n, xsize e = n + 1 := ⟨xsize e - 1, by have := xsize_pos e; omega⟩
  rw [tsig_eq_ts S (Nat.le_of_eq hn), ts_succ]
  split
  · rename_i h hr
    congr 1
    apply List.map_congr_left
    intro s hs
    have := rules_hit_bound S hr (args_le_pred e) s hs
    exact (tsig_eq_ts S (by omega)).symm
  · unfold tsStruct tsigStruct
    split
    · cases e <;> simp only [xsize] at hn <;>
        first | rfl | (dsimp only; congr 1 <;> exact (tsig_eq_ts S (by omega)).symm)
    · rename_i hE
      have hne : getAppArgs e ≠ [] := by simpa using hE
      have hf := xsize_fn_lt e hne
      congr 1
      · exact (tsig_eq_ts S (by omega)).symm
      · apply List.map_congr_left
        intro a ha
        have := xsize_args_lt e a ha
        exact (tsig_eq_ts S (by omega)).symm

end Adequacy

/-! ## Substitution: basic facts -/

theorem looseBelow_mono : ∀ {k l : Nat} (e : X), k ≤ l → looseBelow k e = true →
    looseBelow l e = true
  | k, l, .bvar i, hkl, h => by simp [looseBelow] at *; omega
  | k, l, .app f a, hkl, h => by
    simp only [looseBelow, Bool.and_eq_true] at *
    exact ⟨looseBelow_mono f hkl h.1, looseBelow_mono a hkl h.2⟩
  | k, l, .lam t b, hkl, h | k, l, .forallE t b, hkl, h => by
    simp only [looseBelow, Bool.and_eq_true] at *
    exact ⟨looseBelow_mono t hkl h.1, looseBelow_mono b (by omega) h.2⟩
  | k, l, .letE t v b, hkl, h => by
    simp only [looseBelow, Bool.and_eq_true] at *
    exact ⟨⟨looseBelow_mono t hkl h.1.1, looseBelow_mono v hkl h.1.2⟩,
      looseBelow_mono b (by omega) h.2⟩
  | k, l, .proj _ _ e, hkl, h => by simp only [looseBelow] at *; exact looseBelow_mono e hkl h
  | _, _, .sort _, _, _ | _, _, .const _ _, _, _ | _, _, .natLit _, _, _
  | _, _, .stringLit _, _, _ => rfl

theorem liftB_of_looseBelow : ∀ {c : Nat} (d : Nat) (e : X), looseBelow c e = true →
    liftB c d e = e
  | c, d, .bvar i, h => by simp [looseBelow] at h; simp [liftB]; omega
  | c, d, .app f a, h => by
    simp only [looseBelow, Bool.and_eq_true] at h
    simp [liftB, liftB_of_looseBelow d f h.1, liftB_of_looseBelow d a h.2]
  | c, d, .lam t b, h => by
    simp only [looseBelow, Bool.and_eq_true] at h
    simp [liftB, liftB_of_looseBelow d t h.1, liftB_of_looseBelow d b h.2]
  | c, d, .forallE t b, h => by
    simp only [looseBelow, Bool.and_eq_true] at h
    simp [liftB, liftB_of_looseBelow d t h.1, liftB_of_looseBelow d b h.2]
  | c, d, .letE t v b, h => by
    simp only [looseBelow, Bool.and_eq_true] at h
    simp [liftB, liftB_of_looseBelow d t h.1.1, liftB_of_looseBelow d v h.1.2,
      liftB_of_looseBelow d b h.2]
  | c, d, .proj _ _ e, h => by
    simp only [looseBelow] at h; simp [liftB, liftB_of_looseBelow d e h]
  | _, _, .sort _, _ | _, _, .const _ _, _ | _, _, .natLit _, _ | _, _, .stringLit _, _ => rfl

/-- The substitution of `a` for the index `k` (and lowering above it). -/
abbrev sb (a : X) (k : Nat) (e : X) : X := substTop 1 [a] k e

theorem sb_of_looseBelow (a : X) : ∀ (k : Nat) (e : X), looseBelow k e = true → sb a k e = e
  | k, .bvar i, h => by simp [looseBelow] at h; simp [sb, substTop, h]
  | k, .app f x, h => by
    simp only [looseBelow, Bool.and_eq_true] at h
    simp [sb, substTop] at *
    exact ⟨sb_of_looseBelow a k f h.1, sb_of_looseBelow a k x h.2⟩
  | k, .lam t x, h => by
    simp only [looseBelow, Bool.and_eq_true] at h
    simp [sb, substTop] at *
    exact ⟨sb_of_looseBelow a k t h.1, sb_of_looseBelow a (k + 1) x h.2⟩
  | k, .forallE t x, h => by
    simp only [looseBelow, Bool.and_eq_true] at h
    simp [sb, substTop] at *
    exact ⟨sb_of_looseBelow a k t h.1, sb_of_looseBelow a (k + 1) x h.2⟩
  | k, .letE t v x, h => by
    simp only [looseBelow, Bool.and_eq_true] at h
    simp [sb, substTop] at *
    exact ⟨sb_of_looseBelow a k t h.1.1, sb_of_looseBelow a k v h.1.2,
      sb_of_looseBelow a (k + 1) x h.2⟩
  | k, .proj _ _ x, h => by
    simp only [looseBelow] at h
    simp [sb, substTop] at *
    exact sb_of_looseBelow a k x h
  | _, .sort _, _ | _, .const _ _, _ | _, .natLit _, _ | _, .stringLit _, _ => rfl

theorem substTop_mkApps (n : Nat) (Ds : List X) (b : Nat) (f : X) (as : List X) :
    substTop n Ds b (mkApps f as) = mkApps (substTop n Ds b f) (as.map (substTop n Ds b)) := by
  induction as generalizing f with
  | nil => rfl
  | cons x as ih => simp [mkApps, ih, substTop]

/-- The spine of a substituted term whose head is not the substituted index. -/
theorem sb_spine (a : X) (k : Nat) (e : X) (h : getAppFn e ≠ .bvar k) :
    getAppFn (sb a k e) = sb a k (getAppFn e) ∧
      getAppArgs (sb a k e) = (getAppArgs e).map (sb a k) := by
  have he := mkApps_getApp e
  have hs : sb a k e = mkApps (sb a k (getAppFn e)) ((getAppArgs e).map (sb a k)) := by
    conv => lhs; rw [← he]
    exact substTop_mkApps _ _ _ _ _
  have hna : getAppArgs (sb a k (getAppFn e)) = [] := by
    have hfn := getAppFn_ne_app e
    generalize getAppFn e = hd at h hfn
    cases hd with
    | bvar i =>
      simp only [sb, substTop]
      split
      · rfl
      · split
        · rename_i h1 h2; exact absurd (by omega : i = k) (fun hh => h (by rw [hh]))
        · rfl
    | app f x => exact absurd rfl (hfn f x)
    | _ => rfl
  have hnf : getAppFn (sb a k (getAppFn e)) = sb a k (getAppFn e) := by
    have := mkApps_getApp (sb a k (getAppFn e))
    rw [hna] at this
    exact this
  rw [hs, getAppFn_mkApps, getAppArgs_mkApps, hna, hnf]
  simp

theorem lowerB_looseBelow : ∀ (c d k : Nat) (e : X), freeRange c d e = true →
    looseBelow (c + d + k) e = true → looseBelow (c + k) (lowerB c d e) = true
  | c, d, k, .bvar i, hf, hl => by
    simp only [freeRange, looseBelow, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq] at hf hl
    simp only [lowerB]
    split
    · simp [looseBelow]; omega
    · simp [looseBelow]; omega
  | c, d, k, .app f x, hf, hl => by
    simp only [freeRange, looseBelow, lowerB, Bool.and_eq_true] at *
    exact ⟨lowerB_looseBelow c d k f hf.1 hl.1, lowerB_looseBelow c d k x hf.2 hl.2⟩
  | c, d, k, .lam t x, hf, hl => by
    simp only [freeRange, looseBelow, lowerB, Bool.and_eq_true] at *
    refine ⟨lowerB_looseBelow c d k t hf.1 hl.1, ?_⟩
    have := lowerB_looseBelow (c + 1) d k x hf.2 (by
      have := hl.2; rwa [show c + d + k + 1 = c + 1 + d + k by omega] at this)
    rwa [show c + 1 + k = c + k + 1 by omega] at this
  | c, d, k, .forallE t x, hf, hl => by
    simp only [freeRange, looseBelow, lowerB, Bool.and_eq_true] at *
    refine ⟨lowerB_looseBelow c d k t hf.1 hl.1, ?_⟩
    have := lowerB_looseBelow (c + 1) d k x hf.2 (by
      have := hl.2; rwa [show c + d + k + 1 = c + 1 + d + k by omega] at this)
    rwa [show c + 1 + k = c + k + 1 by omega] at this
  | c, d, k, .letE t v x, hf, hl => by
    simp only [freeRange, looseBelow, lowerB, Bool.and_eq_true] at *
    refine ⟨⟨lowerB_looseBelow c d k t hf.1.1 hl.1.1, lowerB_looseBelow c d k v hf.1.2 hl.1.2⟩, ?_⟩
    have := lowerB_looseBelow (c + 1) d k x hf.2 (by
      have := hl.2; rwa [show c + d + k + 1 = c + 1 + d + k by omega] at this)
    rwa [show c + 1 + k = c + k + 1 by omega] at this
  | c, d, k, .proj _ _ x, hf, hl => by
    simp only [freeRange, looseBelow, lowerB] at *
    exact lowerB_looseBelow c d k x hf hl
  | _, _, _, .sort _, _, _ | _, _, _, .const _ _, _, _ | _, _, _, .natLit _, _, _
  | _, _, _, .stringLit _, _, _ => rfl

theorem looseBelow_args (k : Nat) : ∀ (e : X), looseBelow k e = true →
    looseBelow k (getAppFn e) = true ∧ ∀ x ∈ getAppArgs e, looseBelow k x = true
  | .app f a, h => by
    simp only [looseBelow, Bool.and_eq_true] at h
    have := looseBelow_args k f h.1
    refine ⟨by simpa [getAppFn] using this.1, ?_⟩
    intro x hx
    simp only [getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact this.2 x hx
    · exact h.2
  | .bvar _, h | .sort _, h | .const _ _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h
  | .proj _ _ _, h | .natLit _, h | .stringLit _, h => ⟨h, by simp [getAppArgs]⟩

/-! ## Matched values have no loose index `≥ k` when the matched arguments have none -/

/-- Every assigned value has its loose indices below `k`. -/
def LB (k : Nat) (xs : List (Option X)) : Prop := ∀ x, some x ∈ xs → looseBelow k x = true

theorem setOpt_lb {xs ys : List (Option X)} {i : Nat} {v : X} {k : Nat}
    (h : setOpt xs i v = some ys) (hx : LB k xs) (hv : looseBelow k v = true) : LB k ys := by
  unfold setOpt at h
  split at h
  · cases h
    intro x hm
    rcases List.mem_or_eq_of_mem_set hm with hm | hm
    · exact hx x hm
    · cases hm; exact hv
  · split at h
    · cases h; exact hx
    · cases h
  · cases h

theorem matchX_lb {np : Nat} {lps : List Name} {k : Nat} :
    ∀ (d : Nat) (p t : X) (s s' : Subst), matchX np lps d p t s = some s' → LB k s.ts →
      looseBelow (k + d) t = true → LB k s'.ts := by
  intro d p
  induction p generalizing d with
  | bvar j =>
    intro t s s' h hs ht
    simp only [matchX] at h
    split at h
    · split at h
      · cases h; exact hs
      · cases h
    · split at h
      · rename_i hc
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ts, h1, rfl⟩ := h
        refine setOpt_lb h1 hs ?_
        have := lowerB_looseBelow 0 d k t hc.2 (by rwa [Nat.zero_add, Nat.add_comm])
        rwa [Nat.zero_add] at this
      · cases h
  | sort l =>
    intro t s s' h hs _
    cases t <;> simp only [matchX, reduceCtorEq] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; exact hs
  | const n ps =>
    intro t s s' h hs _
    cases t <;> simp only [matchX, reduceCtorEq] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; exact hs
    · cases h
  | app f a ihf iha =>
    intro t s s' h hs ht
    cases t <;> simp only [matchX, reduceCtorEq] at h
    rename_i g b
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    simp only [looseBelow, Bool.and_eq_true] at ht
    exact iha d b s1 s' h2 (ihf d g s s1 h1 hs ht.1) ht.2
  | lam t b iht ihb =>
    intro e s s' h hs he
    cases e <;> simp only [matchX, reduceCtorEq] at h
    rename_i t' b'
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    simp only [looseBelow, Bool.and_eq_true] at he
    exact ihb (d + 1) b' s1 s' h2 (iht d t' s s1 h1 hs he.1) (by rw [← Nat.add_assoc]; exact he.2)
  | forallE t b iht ihb =>
    intro e s s' h hs he
    cases e <;> simp only [matchX, reduceCtorEq] at h
    rename_i t' b'
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    simp only [looseBelow, Bool.and_eq_true] at he
    exact ihb (d + 1) b' s1 s' h2 (iht d t' s s1 h1 hs he.1) (by rw [← Nat.add_assoc]; exact he.2)
  | letE t v b iht ihv ihb =>
    intro e s s' h hs he
    cases e <;> simp only [matchX, reduceCtorEq] at h
    rename_i t' v' b'
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s2, ⟨s1, h1, h2⟩, h3⟩ := h
    simp only [looseBelow, Bool.and_eq_true] at he
    exact ihb (d + 1) b' s2 s' h3 (ihv d v' s1 s2 h2 (iht d t' s s1 h1 hs he.1.1) he.1.2)
      (by rw [← Nat.add_assoc]; exact he.2)
  | proj n i x ih =>
    intro e s s' h hs he
    cases e <;> simp only [matchX, reduceCtorEq] at h
    rename_i n' i' x'
    split at h
    · simp only [looseBelow] at he
      exact ih d x' s s' h hs he
    · cases h
  | natLit n =>
    intro e s s' h hs _
    cases e <;> simp only [matchX, reduceCtorEq] at h
    split at h
    · cases h; exact hs
    · cases h
  | stringLit n =>
    intro e s s' h hs _
    cases e <;> simp only [matchX, reduceCtorEq] at h
    split at h
    · cases h; exact hs
    · cases h

theorem matchXs_lb {np : Nat} {lps : List Name} {k : Nat} :
    ∀ (ps es : List X) (s s' : Subst), matchXs np lps ps es s = some s' → LB k s.ts →
      (∀ e ∈ es, looseBelow k e = true) → LB k s'.ts
  | [], [], s, s', h, hs, _ => by simp only [matchXs, Option.some.injEq] at h; cases h; exact hs
  | p :: ps, e :: es, s, s', h, hs, he => by
    simp only [matchXs, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    exact matchXs_lb ps es s1 s' h2 (matchX_lb 0 p e s s1 h1 hs (he e (by simp)))
      (fun x hx => he x (by simp [hx]))
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp [matchXs] at h

theorem matchHead_lb {np : Nat} {lps : List Name} {n : Name} {ps : List XLevel} {Ds : List X}
    {m : Name} {ls : List XLevel} {args : List X} {As : List X} {us : List XLevel}
    {rest : List X} {k : Nat} (h : matchHead np lps n ps Ds m ls args = some ((As, us), rest))
    (hp : ∀ a ∈ args.take Ds.length, looseBelow k a = true) :
    ∀ A ∈ As, looseBelow k A = true := by
  unfold matchHead at h
  split at h
  · dsimp only at h
    split at h
    · rename_i s hs
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨As', us'⟩, hf, ⟨rfl, rfl⟩, rfl⟩ := h
      intro A hA
      simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨ls', _, hs⟩ := hs
      have hb := matchXs_lb (k := k) _ _ _ _ hs (by intro x hx; simp at hx) hp
      exact hb A (full_mem hf A hA)
    · cases h
  · cases h

/-- `matchHead` reads only the first `Ds.length` arguments and the number of arguments. -/
theorem matchHead_sb (a : X) (k : Nat) {np : Nat} {lps : List Name} {n : Name}
    {ps : List XLevel} {Ds : List X} {m : Name} {ls : List XLevel} {args : List X}
    (hp : ∀ x ∈ args.take Ds.length, looseBelow k x = true) :
    matchHead np lps n ps Ds m ls (args.map (sb a k)) =
      (matchHead np lps n ps Ds m ls args).map fun r => (r.1, r.2.map (sb a k)) := by
  have htake : (args.map (sb a k)).take Ds.length = args.take Ds.length := by
    rw [← List.map_take]
    conv => rhs; rw [← List.map_id (args.take Ds.length)]
    exact List.map_congr_left fun x hx => sb_of_looseBelow a k x (hp x hx)
  unfold matchHead
  simp only [List.length_map, htake]
  split
  · split
    · rename_i s _
      cases s.full <;> simp
    · simp
  · rfl

theorem findInst_lb {Ts : List Name} {np k : Nat} :
    ∀ (fuel d : Nat) (e : X) (us : List XLevel) (As : List X),
      findInst Ts np fuel d e = some (us, As) → looseBelow (k + d) e = true →
      ∀ A ∈ As, looseBelow k A = true
  | 0, _, _, _, _, h, _ => by simp [findInst] at h
  | fuel + 1, d, e, us, As, h, hl => by
    unfold findInst at h
    simp only at h
    split at h
    · rename_i r hr
      cases h
      split at hr
      · rename_i T us' _
        split at hr
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          intro A hA
          simp only [List.mem_map] at hA
          obtain ⟨x, hx, rfl⟩ := hA
          have hxa := (looseBelow_args _ e hl).2 x (List.mem_of_mem_take hx)
          have hfr := List.all_eq_true.mp hc.2.2 x hx
          have := lowerB_looseBelow 0 d k x hfr (by rwa [Nat.zero_add, Nat.add_comm])
          rwa [Nat.zero_add] at this
        · cases hr
      · cases hr
    · intro A hA
      cases e with
      | app f a =>
        simp only [looseBelow, Bool.and_eq_true] at hl
        cases hf : findInst Ts np fuel d f with
        | some r =>
          simp only [hf, Option.some_or, Option.some.injEq] at h; subst h
          exact findInst_lb fuel d f us As hf hl.1 A hA
        | none =>
          simp only [hf, Option.none_or] at h
          exact findInst_lb fuel d a us As h hl.2 A hA
      | lam t x | forallE t x =>
        simp only [looseBelow, Bool.and_eq_true] at hl
        cases hf : findInst Ts np fuel d t with
        | some r =>
          simp only [hf, Option.some_or, Option.some.injEq] at h; subst h
          exact findInst_lb fuel d t us As hf hl.1 A hA
        | none =>
          simp only [hf, Option.none_or] at h
          exact findInst_lb fuel (d + 1) x us As h (by rw [← Nat.add_assoc]; exact hl.2) A hA
      | letE t v x =>
        simp only [looseBelow, Bool.and_eq_true] at hl
        cases hf : findInst Ts np fuel d t with
        | some r =>
          simp only [hf, Option.some_or, Option.some.injEq] at h; subst h
          exact findInst_lb fuel d t us As hf hl.1.1 A hA
        | none =>
          cases hv : findInst Ts np fuel d v with
          | some r =>
            simp only [hf, hv, Option.none_or, Option.some_or, Option.some.injEq] at h; subst h
            exact findInst_lb fuel d v us As hv hl.1.2 A hA
          | none =>
            simp only [hf, hv, Option.none_or] at h
            exact findInst_lb fuel (d + 1) x us As h (by rw [← Nat.add_assoc]; exact hl.2) A hA
      | proj s i x =>
        simp only [looseBelow] at hl
        exact findInst_lb fuel d x us As h hl A hA
      | _ => simp at h

/-! ## The rules commute with a substitution outside the inspected arguments -/

/-- Translate the subterms of a hit. -/
def Hit.mapSubs (f : X → X) (h : Hit) : Hit := { h with subs := h.subs.map f }

/-- The arguments of a node with head `m` that a rule inspects have no loose index `≥ k`: the
first `|Ds|` arguments where `m` is a container type, constructor or recursor of a key `J Ds`,
and the type-former arguments where `m` is a declaration of the closure. -/
def NodeArgsOK (S : Spec) (k : Nat) (m : Name) (args : List X) : Prop :=
  (∀ b ∈ S.blocks, ∀ p ∈ b.out.rho.aux, ∀ J us Ds, BlockInfo.keyParts p.1 = some (J, us, Ds) →
    (m = J ∨ m = Name.str J "rec" ∨ m ∈ ((b.env.findInd J).map (·.ctors)).getD []) →
    ∀ x ∈ args.take Ds.length, looseBelow k x = true) ∧
  (∀ ci ∈ S.consts, ci.name = m →
    ∀ x ∈ args.take (tfSpan ci.type), looseBelow k x = true) ∧
  (∀ v d, indOfHead S m = some (v, d) →
    ∀ x ∈ args.take (min v.numParams (tfSpan v.type)), looseBelow k x = true)

theorem findSome?_congr_map {α β γ : Type} {l : List α} {f : α → Option β} {f' : α → Option γ}
    {g : β → γ}
    (h : ∀ x ∈ l, f' x = (f x).map g) : l.findSome? f' = (l.findSome? f).map g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.findSome?_cons]
    rw [h x (by simp)]
    cases f x with
    | none => simp [ih fun y hy => h y (by simp [hy])]
    | some r => simp

theorem matchHead_ne {np : Nat} {lps : List Name} {n : Name} {ps : List XLevel} {Ds : List X}
    {m : Name} {ls : List XLevel} {args : List X} (h : n ≠ m) :
    matchHead np lps n ps Ds m ls args = none := by
  unfold matchHead; simp [h]

theorem map_sb_eq_self {a : X} {k : Nat} {As : List X} (h : ∀ A ∈ As, looseBelow k A = true) :
    As.map (sb a k) = As := by
  conv => rhs; rw [← List.map_id As]
  exact List.map_congr_left fun x hx => sb_of_looseBelow a k x (h x hx)

/-- A key rule after `matchHead`: the hit's subterms map. -/
theorem keyHit_sb {a : X} {k : Nat} {np : Nat} {lps : List Name} {n : Name} {ps : List XLevel}
    {Ds : List X} {m : Name} {ls : List XLevel} {args : List X} (mk : List XLevel → X)
    (hp : ∀ x ∈ args.take Ds.length, looseBelow k x = true) :
    ((matchHead np lps n ps Ds m ls (args.map (sb a k))).bind fun r =>
        some { head := mk r.1.2, subs := r.1.1 ++ r.2 }) =
      ((matchHead np lps n ps Ds m ls args).bind fun r =>
        some { head := mk r.1.2, subs := r.1.1 ++ r.2 }).map (Hit.mapSubs (sb a k)) := by
  rw [matchHead_sb a k hp]
  cases hm : matchHead np lps n ps Ds m ls args with
  | none => rfl
  | some r =>
    obtain ⟨⟨As, us⟩, rest⟩ := r
    simp only [Option.map_some, Option.bind_some, Hit.mapSubs, List.map_append,
      map_sb_eq_self (matchHead_lb hm hp)]

section RulesSb

variable (S : Spec) (a : X) (k : Nat)

theorem ruleType_sb {b : BlockInfo} (hb : b ∈ S.blocks) {m : Name} {ls : List XLevel}
    {args : List X} (hok : NodeArgsOK S k m args) :
    ruleType b m ls (args.map (sb a k)) = (ruleType b m ls args).map (Hit.mapSubs (sb a k)) := by
  unfold ruleType
  apply findSome?_congr_map
  intro ⟨K, x⟩ hp
  cases hk : BlockInfo.keyParts K with
  | none => simp [hk]
  | some q =>
    obtain ⟨J, usK, DsK⟩ := q
    by_cases hJ : J = m
    · have := keyHit_sb (a := a) (k := k) (np := b.np) (lps := b.lps) (n := J) (ps := usK)
        (Ds := DsK) (m := m) (ls := ls) (args := args) (fun us => .const x us)
        (hok.1 b hb _ hp J usK DsK hk (Or.inl hJ.symm))
      simpa [hk] using this
    · simp [hk, matchHead_ne hJ]

theorem ruleCtor_sb {b : BlockInfo} (hb : b ∈ S.blocks) {m : Name} {ls : List XLevel}
    {args : List X} (hok : NodeArgsOK S k m args) :
    ruleCtor b m ls (args.map (sb a k)) = (ruleCtor b m ls args).map (Hit.mapSubs (sb a k)) := by
  unfold ruleCtor
  apply findSome?_congr_map
  intro ⟨K, x⟩ hp
  cases hk : BlockInfo.keyParts K with
  | none => simp [hk]
  | some q =>
    obtain ⟨J, usK, DsK⟩ := q
    cases hJ : b.env.findInd J with
    | none => simp [hk, hJ]
    | some Jv =>
      cases hc : Jv.ctors.find? (· = m) with
      | none => simp [hk, hJ, hc]
      | some c =>
        have hcm : c = m := by simpa using List.find?_some hc
        have hcmem : m ∈ Jv.ctors := hcm ▸ List.mem_of_find?_eq_some hc
        have := keyHit_sb (a := a) (k := k) (np := b.np) (lps := b.lps) (n := c) (ps := usK)
          (Ds := DsK) (m := m) (ls := ls) (args := args) (fun us => .const (c.replacePrefix J x) us)
          (hok.1 b hb _ hp J usK DsK hk (Or.inr (Or.inr (by simp [hJ, hcmem]))))
        simpa [hk, hJ, hc] using this

theorem ruleRec_sb {b : BlockInfo} (hb : b ∈ S.blocks) {m : Name} {ls : List XLevel}
    {args : List X} (hok : NodeArgsOK S k m args) :
    ruleRec b m ls (args.map (sb a k)) = (ruleRec b m ls args).map (Hit.mapSubs (sb a k)) := by
  unfold ruleRec
  cases ls with
  | nil => rfl
  | cons v ls' =>
    simp only
    apply findSome?_congr_map
    intro ⟨K, x⟩ hp
    cases hk : BlockInfo.keyParts K with
    | none => simp [hk]
    | some q =>
      obtain ⟨J, usK, DsK⟩ := q
      by_cases hJ : m = Name.str J "rec"
      · subst hJ
        cases hR : b.recOf x with
        | none =>
          simp only [hk, hR]
          cases matchHead b.np b.lps (Name.str J "rec") usK DsK (Name.str J "rec") ls'
            (args.map (sb a k)) <;>
          cases matchHead b.np b.lps (Name.str J "rec") usK DsK (Name.str J "rec") ls' args <;>
          simp
        | some R =>
          have := keyHit_sb (a := a) (k := k) (np := b.np) (lps := b.lps) (n := Name.str J "rec")
            (ps := usK) (Ds := DsK) (m := Name.str J "rec") (ls := ls') (args := args)
            (fun us => .const (recPadName x) (v :: us))
            (hok.1 b hb _ hp J usK DsK hk (Or.inr (Or.inl rfl)))
          simpa [hk, hR] using this
      · simp [hk, hJ]

theorem ruleRecName_sb {b : BlockInfo} {m : Name} {ls : List XLevel} {args : List X} :
    ruleRecName b m ls (args.map (sb a k)) =
      (ruleRecName b m ls args).map (Hit.mapSubs (sb a k)) := by
  unfold ruleRecName
  cases b.out.rho.recMap.find? fun p => decide (p.2 = m) <;> rfl

/-- The translation of a clone-rule result's subterms. -/
def mapCloneRes (f : X → X) : Except CloneKey Hit → Except CloneKey Hit
  | .ok h => .ok (h.mapSubs f)
  | .error e => .error e

theorem ruleClone_sb {m : Name} {ws : List XLevel} {args : List X}
    (hok : NodeArgsOK S k m args) :
    ruleClone S m ws (args.map (sb a k)) = (ruleClone S m ws args).map (mapCloneRes (sb a k)) := by
  unfold ruleClone
  cases hci : S.consts.find? (·.name = m) with
  | none => rfl
  | some ci =>
    have hmem := List.mem_of_find?_eq_some hci
    have hname : ci.name = m := by simpa using List.find?_some hci
    have hp := hok.2.1 ci hmem hname
    have hpre : (args.map (sb a k)).take (tfSpan ci.type) =
        args.take (tfSpan ci.type) := by
      rw [← List.map_take]; exact map_sb_eq_self hp
    simp only [hpre]
    cases hb : cloneBlock S (args.take (tfSpan ci.type)) with
    | none => rfl
    | some q =>
      obtain ⟨bi, bl⟩ := q
      simp only
      cases hk : cloneKeyOf bi bl ci ws (args.take (tfSpan ci.type)) with
      | none => rfl
      | some r =>
        obtain ⟨key, As, us, extras, j⟩ := r
        simp only
        obtain ⟨x, hx, hfx⟩ := cloneKeyOf_from hk
        have hAs : ∀ A ∈ As, looseBelow k A = true :=
          findInst_lb (k := k) _ _ _ _ _ hfx (by rw [Nat.add_zero]; exact hp x hx)
        cases S.clones.find? (·.1 = key) with
        | none => rfl
        | some p =>
          simp only [Option.map_some, mapCloneRes, Hit.mapSubs, List.map_append,
            map_sb_eq_self hAs, List.map_drop, selectKept_map]

theorem ruleIndClone_sb {m : Name} {ls : List XLevel} {args : List X}
    (hok : NodeArgsOK S k m args) :
    ruleIndClone S m ls (args.map (sb a k)) =
      (ruleIndClone S m ls args).map (mapCloneRes (sb a k)) := by
  unfold ruleIndClone
  cases hv : indOfHead S m with
  | none => rfl
  | some q =>
    obtain ⟨v, d⟩ := q
    have hp := hok.2.2 v d hv
    have hpre : (args.map (sb a k)).take (min v.numParams (tfSpan v.type)) =
        args.take (min v.numParams (tfSpan v.type)) := by
      rw [← List.map_take]; exact map_sb_eq_self hp
    simp only [hpre]
    cases hb : cloneBlock S (args.take (min v.numParams (tfSpan v.type))) with
    | none => rfl
    | some q =>
      obtain ⟨bi, bl⟩ := q
      simp only
      split
      · rfl
      · cases hk : indCloneAt bi bl v (ctorTypes S v) (ls.drop d)
            (args.take (min v.numParams (tfSpan v.type))) with
        | none => rfl
        | some r =>
          obtain ⟨key, As, us, extras, j⟩ := r
          simp only
          obtain ⟨x, hx, hfx⟩ := indCloneAt_from hk
          have hAs : ∀ A ∈ As, looseBelow k A = true :=
            findInst_lb (k := k) _ _ _ _ _ hfx (by rw [Nat.add_zero]; exact hp x hx)
          cases S.clones.find? (·.1 = key) with
          | none => rfl
          | some p =>
            simp only [Option.map_some, mapCloneRes, Hit.mapSubs, List.map_append,
              map_sb_eq_self hAs, List.map_drop, selectKept_map]

/-- The rule result with translated subterms. -/
def mapRR (f : X → X) : RuleResult → RuleResult
  | .hit h => .hit (h.mapSubs f)
  | .miss ks => .miss ks

theorem or_map {β γ : Type} (x y : Option β) (g : β → γ) :
    (x.map g).or (y.map g) = (x.or y).map g := by
  cases x <;> rfl

/-- The rules at a constant head commute with a substitution that leaves the inspected
arguments unchanged. -/
theorem rules_sb {m : Name} {ls : List XLevel} {args : List X} (hok : NodeArgsOK S k m args) :
    rules S (.const m ls) (args.map (sb a k)) = mapRR (sb a k) (rules S (.const m ls) args) := by
  unfold rules
  simp only
  rw [ruleCases_map]
  cases hrc : ruleCases S m ls args with
  | some h => rfl
  | none =>
  simp only [Option.map_none]
  have hblk : (S.blocks.findSome? fun b =>
      (ruleRecName b m ls (args.map (sb a k))).or <| (ruleType b m ls (args.map (sb a k))).or <|
        (ruleCtor b m ls (args.map (sb a k))).or (ruleRec b m ls (args.map (sb a k)))) =
      (S.blocks.findSome? fun b =>
      (ruleRecName b m ls args).or <| (ruleType b m ls args).or <|
        (ruleCtor b m ls args).or (ruleRec b m ls args)).map (Hit.mapSubs (sb a k)) := by
    apply findSome?_congr_map
    intro b hb
    rw [ruleRecName_sb, ruleType_sb S a k hb hok, ruleCtor_sb S a k hb hok,
      ruleRec_sb S a k hb hok, or_map, or_map, or_map]
  rw [hblk]
  cases S.blocks.findSome? fun b =>
      (ruleRecName b m ls args).or <| (ruleType b m ls args).or <|
        (ruleCtor b m ls args).or (ruleRec b m ls args) with
  | some h => rfl
  | none =>
    simp only [Option.map_none]
    rw [ruleClone_sb S a k hok]
    cases ruleClone S m ls args with
    | none =>
      simp only [Option.map_none]
      rw [ruleIndClone_sb S a k hok]
      cases ruleIndClone S m ls args with
      | none => rfl
      | some r => cases r <;> rfl
    | some r => cases r <;> rfl

end RulesSb

/-! ## Hits: closed heads, matched values without loose indices `≥ k` -/

/-- The subterms of a hit are matched values without loose indices `≥ k`, followed by a suffix of
the arguments; the head is closed. -/
def HitLB (k : Nat) (args : List X) (h : Hit) : Prop :=
  (∃ As L, h.subs = As ++ L ∧ (∀ x ∈ L, x ∈ args) ∧ ∀ A ∈ As, looseBelow k A = true) ∧
    looseBelow 0 h.head = true

theorem matchHead_some_eq {np : Nat} {lps : List Name} {n : Name} {ps : List XLevel}
    {Ds : List X} {m : Name} {ls : List XLevel} {args : List X} {r : (List X × List XLevel) × List X}
    (h : matchHead np lps n ps Ds m ls args = some r) : n = m := by
  by_cases hne : n = m
  · exact hne
  · rw [matchHead_ne hne] at h; cases h

theorem keyRule_hitLB {k : Nat} {args : List X} {h : Hit} {np : Nat} {lps : List Name}
    {n : Name} {ps : List XLevel} {Ds : List X} {m : Name} {ls : List XLevel} (c : Name)
    (mkl : List XLevel → List XLevel) {r : (List X × List XLevel) × List X}
    (hm : matchHead np lps n ps Ds m ls args = some r)
    (hp : ∀ x ∈ args.take Ds.length, looseBelow k x = true)
    (hh : h = { head := .const c (mkl r.1.2), subs := r.1.1 ++ r.2 }) : HitLB k args h := by
  obtain ⟨⟨As, us⟩, rest⟩ := r
  obtain ⟨hr, _⟩ := matchHead_spec hm
  subst hh
  exact ⟨⟨As, args.drop Ds.length, by simp [hr], fun x hx => List.mem_of_mem_drop hx,
    matchHead_lb hm hp⟩, rfl⟩

section HitLBs

variable (S : Spec) (k : Nat)

theorem ruleType_hitLB {b : BlockInfo} (hb : b ∈ S.blocks) {m : Name} {ls : List XLevel}
    {args : List X} {h : Hit} (hok : NodeArgsOK S k m args)
    (hr : ruleType b m ls args = some h) : HitLB k args h := by
  unfold ruleType at hr
  obtain ⟨⟨K, a⟩, hp, hr⟩ := List.exists_of_findSome?_eq_some hr
  cases hk : BlockInfo.keyParts K with
  | none => simp [hk] at hr
  | some q =>
    obtain ⟨J, usK, DsK⟩ := q
    cases hm : matchHead b.np b.lps J usK DsK m ls args with
    | none => simp [hk, hm] at hr
    | some r =>
      simp [hk, hm] at hr
      subst hr
      exact keyRule_hitLB a id hm
        (hok.1 b hb _ hp J usK DsK hk (Or.inl (matchHead_some_eq hm).symm)) rfl

theorem ruleCtor_hitLB {b : BlockInfo} (hb : b ∈ S.blocks) {m : Name} {ls : List XLevel}
    {args : List X} {h : Hit} (hok : NodeArgsOK S k m args)
    (hr : ruleCtor b m ls args = some h) : HitLB k args h := by
  unfold ruleCtor at hr
  obtain ⟨⟨K, a⟩, hp, hr⟩ := List.exists_of_findSome?_eq_some hr
  cases hk : BlockInfo.keyParts K with
  | none => simp [hk] at hr
  | some q =>
    obtain ⟨J, usK, DsK⟩ := q
    cases hJ : b.env.findInd J with
    | none => simp [hk, hJ] at hr
    | some Jv =>
      cases hc : Jv.ctors.find? (· = m) with
      | none => simp [hk, hJ, hc] at hr
      | some c =>
        have hcm : c = m := by simpa using List.find?_some hc
        have hcmem : m ∈ Jv.ctors := hcm ▸ List.mem_of_find?_eq_some hc
        cases hm : matchHead b.np b.lps c usK DsK m ls args with
        | none => simp [hk, hJ, hc, hm] at hr
        | some r =>
          simp [hk, hJ, hc, hm] at hr
          subst hr
          exact keyRule_hitLB _ id hm
            (hok.1 b hb _ hp J usK DsK hk (Or.inr (Or.inr (by simp [hJ, hcmem])))) rfl

theorem ruleRec_hitLB {b : BlockInfo} (hb : b ∈ S.blocks) {m : Name} {ls : List XLevel}
    {args : List X} {h : Hit} (hok : NodeArgsOK S k m args)
    (hr : ruleRec b m ls args = some h) : HitLB k args h := by
  unfold ruleRec at hr
  cases ls with
  | nil => simp at hr
  | cons v ls' =>
    simp only at hr
    obtain ⟨⟨K, a⟩, hp, hr⟩ := List.exists_of_findSome?_eq_some hr
    cases hk : BlockInfo.keyParts K with
    | none => simp [hk] at hr
    | some q =>
      obtain ⟨J, usK, DsK⟩ := q
      by_cases hJ : m = Name.str J "rec"
      · subst hJ
        cases hm : matchHead b.np b.lps (Name.str J "rec") usK DsK (Name.str J "rec") ls' args with
        | none => simp [hk, hm] at hr
        | some r =>
          cases hR : b.recOf a with
          | none => simp [hk, hm, hR] at hr
          | some R =>
            simp [hk, hm, hR] at hr
            subst hr
            exact keyRule_hitLB _ (v :: ·) hm
              (hok.1 b hb _ hp J usK DsK hk (Or.inr (Or.inl rfl))) rfl
      · simp [hk, hJ] at hr

theorem ruleRecName_hitLB {b : BlockInfo} {m : Name} {ls : List XLevel} {args : List X}
    {h : Hit} (hr : ruleRecName b m ls args = some h) : HitLB k args h := by
  unfold ruleRecName at hr
  simp only [Option.map_eq_some_iff] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact ⟨⟨[], args, by simp, fun x hx => hx, by simp⟩, rfl⟩

theorem ruleClone_hitLB {m : Name} {ws : List XLevel} {args : List X} {h : Hit}
    (hok : NodeArgsOK S k m args) (hr : ruleClone S m ws args = some (.ok h)) :
    HitLB k args h := by
  unfold ruleClone at hr
  split at hr
  · cases hr
  · rename_i ci hci
    have hp := hok.2.1 ci (List.mem_of_find?_eq_some hci) (by simpa using List.find?_some hci)
    dsimp only at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · rename_i key As us extras j hk
        split at hr
        · simp only [Option.some.injEq, Except.ok.injEq] at hr
          subst hr
          obtain ⟨x, hx, hfx⟩ := cloneKeyOf_from hk
          refine ⟨⟨As, selectKept key.tmpl args ++ args.drop j, by simp, ?_,
            findInst_lb (k := k) _ _ _ _ _ hfx (by rw [Nat.add_zero]; exact hp x hx)⟩, rfl⟩
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact selectKept_sub _ _ y hy
          · exact List.mem_of_mem_drop hy
        · cases hr

theorem ruleIndClone_hitLB {m : Name} {ls : List XLevel} {args : List X} {h : Hit}
    (hok : NodeArgsOK S k m args) (hr : ruleIndClone S m ls args = some (.ok h)) :
    HitLB k args h := by
  unfold ruleIndClone at hr
  split at hr
  · cases hr
  · rename_i v d hv
    have hp := hok.2.2 v d hv
    dsimp only at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · split at hr
        · cases hr
        · rename_i key As us extras j hk
          split at hr
          · simp only [Option.some.injEq, Except.ok.injEq] at hr
            subst hr
            obtain ⟨x, hx, hfx⟩ := indCloneAt_from hk
            refine ⟨⟨As, selectKept key.tmpl args ++ args.drop j, by simp, ?_,
              findInst_lb (k := k) _ _ _ _ _ hfx (by rw [Nat.add_zero]; exact hp x hx)⟩,
              rfl⟩
            intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact selectKept_sub _ _ y hy
            · exact List.mem_of_mem_drop hy
          · cases hr

theorem rules_hitLB {m : Name} {ls : List XLevel} {args : List X} {h : Hit}
    (hok : NodeArgsOK S k m args) (hr : rules S (.const m ls) args = .hit h) :
    HitLB k args h := by
  unfold rules at hr
  simp only at hr
  split at hr
  · rename_i h' hc
    cases hr
    obtain ⟨hs, hh⟩ := ruleCases_spec hc
    exact ⟨⟨[], args, by simp [hs], fun x hx => hx, by simp⟩, hh⟩
  split at hr
  · rename_i h' hbh
    cases hr
    obtain ⟨b, hb, hbr⟩ := List.exists_of_findSome?_eq_some hbh
    rcases Option.or_eq_some_iff.mp hbr with hbr | ⟨_, hbr⟩
    · exact ruleRecName_hitLB k hbr
    rcases Option.or_eq_some_iff.mp hbr with hbr | ⟨_, hbr⟩
    · exact ruleType_hitLB S k hb hok hbr
    rcases Option.or_eq_some_iff.mp hbr with hbr | ⟨_, hbr⟩
    · exact ruleCtor_hitLB S k hb hok hbr
    · exact ruleRec_hitLB S k hb hok hbr
  · split at hr
    · rename_i h' hc
      cases hr
      exact ruleClone_hitLB S k hok hc
    · cases hr
    · split at hr
      · rename_i h' hc
        cases hr
        exact ruleIndClone_hitLB S k hok hc
      · cases hr
      · cases hr

end HitLBs

/-! ## `Rigid` and `sigma_inst` -/

section Inst

variable (S : Spec)

/-- The condition at an application node: its head is not the substituted index `k`, and a
constant head's inspected arguments have no loose index `≥ k`. -/
def NodeOK (k : Nat) (e : X) : Prop :=
  match getAppFn e with
  | .bvar i => i ≠ k
  | .const m _ => NodeArgsOK S k m (getAppArgs e)
  | _ => True

/-- The index `k` (shifted under binders) is rigid in a term: `NodeOK` at every application. -/
def Rigid : Nat → X → Prop
  | k, .app f a => NodeOK S k (.app f a) ∧ Rigid k f ∧ Rigid k a
  | k, .lam t b => Rigid k t ∧ Rigid (k + 1) b
  | k, .forallE t b => Rigid k t ∧ Rigid (k + 1) b
  | k, .letE t v b => Rigid k t ∧ Rigid k v ∧ Rigid (k + 1) b
  | k, .proj _ _ e => Rigid k e
  | _, _ => True

theorem rigid_spine (k : Nat) : ∀ (e : X), Rigid S k e →
    Rigid S k (getAppFn e) ∧ (∀ x ∈ getAppArgs e, Rigid S k x) ∧
      (getAppArgs e ≠ [] → NodeOK S k e)
  | .app f a, h => by
    obtain ⟨hn, hf, ha⟩ := h
    have ih := rigid_spine k f hf
    refine ⟨by simpa [getAppFn] using ih.1, ?_, fun _ => hn⟩
    intro x hx
    simp only [getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih.2.1 x hx
    · exact ha
  | .bvar _, h | .sort _, h | .const _ _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h
  | .proj _ _ _, h | .natLit _, h | .stringLit _, h => ⟨h, by simp [getAppArgs], by simp [getAppArgs]⟩

theorem nodeArgsOK_of_loose {k : Nat} {m : Name} {args : List X}
    (h : ∀ x ∈ args, looseBelow k x = true) : NodeArgsOK S k m args :=
  ⟨fun _ _ _ _ _ _ _ _ _ x hx => h x (List.mem_of_mem_take hx),
   fun _ _ _ x hx => h x (List.mem_of_mem_take hx),
   fun _ _ _ x hx => h x (List.mem_of_mem_take hx)⟩

theorem rigid_of_looseBelow : ∀ (k : Nat) (e : X), looseBelow k e = true → Rigid S k e
  | k, .app f a, h => by
    have hl := looseBelow_args k (.app f a) h
    simp only [looseBelow, Bool.and_eq_true] at h
    refine ⟨?_, rigid_of_looseBelow k f h.1, rigid_of_looseBelow k a h.2⟩
    unfold NodeOK
    split
    · rename_i i hi
      have := hl.1; rw [hi] at this; simp [looseBelow] at this; omega
    · exact nodeArgsOK_of_loose S hl.2
    · trivial
  | k, .lam t b, h | k, .forallE t b, h => by
    simp only [looseBelow, Bool.and_eq_true] at h
    exact ⟨rigid_of_looseBelow k t h.1, rigid_of_looseBelow (k + 1) b h.2⟩
  | k, .letE t v b, h => by
    simp only [looseBelow, Bool.and_eq_true] at h
    exact ⟨rigid_of_looseBelow k t h.1.1, rigid_of_looseBelow k v h.1.2,
      rigid_of_looseBelow (k + 1) b h.2⟩
  | k, .proj _ _ e, h => by
    simp only [looseBelow] at h; exact rigid_of_looseBelow k e h
  | _, .bvar _, _ | _, .sort _, _ | _, .const _ _, _ | _, .natLit _, _ | _, .stringLit _, _ =>
    trivial

theorem rules_nonconst {hd : X} {args : List X} (h : ∀ m ls, hd ≠ .const m ls) :
    rules S hd args = .miss [] := by
  unfold rules
  cases hd <;> simp_all

theorem tsig_struct {e : X} (h : ∀ m ls, getAppFn e ≠ .const m ls) :
    tsig S e = tsigStruct S e := by
  rw [tsig_eqn, rules_nonconst S h]

theorem tsig_bvar (i : Nat) : tsig S (.bvar i) = .bvar i := by
  rw [tsig_struct S (by intro m ls h; cases h)]; rfl
theorem tsig_sort (l : XLevel) : tsig S (.sort l) = .sort l := by
  rw [tsig_struct S (by intro m ls h; cases h)]; rfl
theorem tsig_natLit (l : Nat) : tsig S (.natLit l) = .natLit l := by
  rw [tsig_struct S (by intro m ls h; cases h)]; rfl
theorem tsig_stringLit (l : String) : tsig S (.stringLit l) = .stringLit l := by
  rw [tsig_struct S (by intro m ls h; cases h)]; rfl
theorem tsig_lam (t b : X) : tsig S (.lam t b) = .lam (tsig S t) (tsig S b) := by
  rw [tsig_struct S (by intro m ls h; cases h)]; rfl
theorem tsig_forallE (t b : X) : tsig S (.forallE t b) = .forallE (tsig S t) (tsig S b) := by
  rw [tsig_struct S (by intro m ls h; cases h)]; rfl
theorem tsig_letE (t v b : X) :
    tsig S (.letE t v b) = .letE (tsig S t) (tsig S v) (tsig S b) := by
  rw [tsig_struct S (by intro m ls h; cases h)]; rfl
theorem tsig_proj (s : Name) (i : Nat) (x : X) : tsig S (.proj s i x) = .proj s i (tsig S x) := by
  rw [tsig_struct S (by intro m ls h; cases h)]; rfl

theorem tsigStruct_app {e : X} (h : getAppArgs e ≠ []) :
    tsigStruct S e = mkApps (tsig S (getAppFn e)) ((getAppArgs e).map (tsig S)) := by
  unfold tsigStruct
  have : (getAppArgs e).isEmpty = false := by
    cases hh : getAppArgs e with
    | nil => exact absurd hh h
    | cons _ _ => rfl
  simp [this]

theorem sb_mkApps (a : X) (k : Nat) (f : X) (as : List X) :
    sb a k (mkApps f as) = mkApps (sb a k f) (as.map (sb a k)) := substTop_mkApps _ _ _ _ _

theorem sb_bvar_ne (a a' : X) {i k : Nat} (h : i ≠ k) : sb a k (.bvar i) = sb a' k (.bvar i) := by
  simp only [sb, substTop]
  split
  · rfl
  · split
    · omega
    · rfl

theorem sb_bvar_self (a : X) (k : Nat) (ha : Closed a) : sb a k (.bvar k) = a := by
  simp only [sb, substTop, Nat.lt_irrefl, ↓reduceIte, Nat.lt_add_one, Nat.sub_self,
    List.getD_cons_zero]
  exact liftB_of_looseBelow k a ha

/-- **σ commutes with substitution.** For a closed `a` whose translation is closed and a term `e`
in which the index `k` is `Rigid` (not the head of an application with arguments, not in the
arguments a rule inspects), `σ (e[a/k]) = (σ e)[σ a/k]`. -/
theorem sigma_inst (a : X) (ha : Closed a) (hσa : Closed (tsig S a)) :
    ∀ (n : Nat) (e : X) (k : Nat), xsize e ≤ n → Rigid S k e →
      tsig S (sb a k e) = sb (tsig S a) k (tsig S e) := by
  intro n
  induction n with
  | zero => intro e k h; have := xsize_pos e; omega
  | succ n ih =>
    intro e k hn hr
    obtain ⟨hrf, hra, hnode⟩ := rigid_spine S k e hr
    have hsz : ∀ x ∈ getAppArgs e, xsize x ≤ n := fun x hx => by
      have := xsize_args_lt e x hx; omega
    have hspine := mkApps_getApp e
    by_cases hx : getAppFn e = .bvar k
    · -- `e` is the substituted index
      have hargs : getAppArgs e = [] := by
        by_cases hne : getAppArgs e = []
        · exact hne
        · have := hnode hne
          unfold NodeOK at this; rw [hx] at this; exact absurd rfl this
      have he : e = .bvar k := by rw [← hspine, hx, hargs]; rfl
      subst he
      rw [sb_bvar_self a k ha, tsig_bvar S k, sb_bvar_self _ k hσa]
    · obtain ⟨hfn, hsargs⟩ := sb_spine a k e hx
      by_cases hne : getAppArgs e = []
      · -- a leaf: `e` is its own head
        have he : getAppFn e = e := by rw [hne] at hspine; exact hspine
        cases e with
        | bvar i =>
          have hik : i ≠ k := fun h => hx (by rw [he, h])
          rw [sb_bvar_ne a (tsig S a) hik, tsig_bvar S i]
          simp only [sb, substTop]
          split
          · exact tsig_bvar S i
          · split
            · omega
            · exact tsig_bvar S (i - 1)
        | lam t x =>
          simp only [Rigid] at hr
          simp only [xsize] at hn
          simp only [sb, substTop, tsig_lam]
          congr 1
          · exact ih t k (by omega) hr.1
          · exact ih x (k + 1) (by omega) hr.2
        | forallE t x =>
          simp only [Rigid] at hr
          simp only [xsize] at hn
          simp only [sb, substTop, tsig_forallE]
          congr 1
          · exact ih t k (by omega) hr.1
          · exact ih x (k + 1) (by omega) hr.2
        | letE t v x =>
          simp only [Rigid] at hr
          simp only [xsize] at hn
          simp only [sb, substTop, tsig_letE]
          congr 1
          · exact ih t k (by omega) hr.1
          · exact ih v k (by omega) hr.2.1
          · exact ih x (k + 1) (by omega) hr.2.2
        | proj s i x =>
          simp only [Rigid] at hr
          simp only [xsize] at hn
          simp only [sb, substTop, tsig_proj]
          congr 1
          exact ih x k (by omega) hr
        | app f x => simp [getAppArgs] at hne
        | sort l => simp only [sb, substTop, tsig_sort]
        | natLit l => simp only [sb, substTop, tsig_natLit]
        | stringLit l => simp only [sb, substTop, tsig_stringLit]
        | const m ls =>
          -- a constant alone: the rules with no arguments
          have hok : NodeArgsOK S k m [] := nodeArgsOK_of_loose S (by simp)
          have h0 : sb a k (.const m ls) = .const m ls := rfl
          rw [h0, tsig_eqn S (.const m ls)]
          simp only [getAppFn, getAppArgs]
          cases hR : rules S (.const m ls) [] with
          | hit h =>
            obtain ⟨⟨As, L, hsubs, hL, hAs⟩, hhead⟩ := rules_hitLB S k hok hR
            simp only
            rw [sb_mkApps, sb_of_looseBelow (tsig S a) k _ (looseBelow_mono _ (Nat.zero_le k) hhead),
              List.map_map]
            congr 1
            apply List.map_congr_left
            intro s hs
            have hsA : s ∈ As := by
              rw [hsubs] at hs
              rcases List.mem_append.mp hs with hs | hs
              · exact hs
              · exact absurd (hL s hs) (by simp)
            have h1 := ih s k (by
                have := rules_hit_bound S hR (B := 0) (by simp) s hs
                omega) (rigid_of_looseBelow S k s (hAs s hsA))
            rw [sb_of_looseBelow a k s (hAs s hsA)] at h1
            exact h1
          | miss ks =>
            have h1 : tsigStruct S (.const m ls) = .const m ls := rfl
            simp only [h1]
            rfl
      · have hne' : getAppArgs (sb a k e) ≠ [] := by rw [hsargs]; simpa using hne
        have hf := xsize_fn_lt e hne
        by_cases hc : ∃ m ls, getAppFn e = .const m ls
        · -- a constant head: the rules
          obtain ⟨m, ls, hH⟩ := hc
          have hok : NodeArgsOK S k m (getAppArgs e) := by
            have := hnode hne; unfold NodeOK at this; rw [hH] at this; exact this
          have hsbH : sb a k (getAppFn e) = .const m ls := by rw [hH]; rfl
          rw [tsig_eqn S (sb a k e), tsig_eqn S e, hfn, hsargs, hsbH, hH, rules_sb S a k hok]
          cases hR : rules S (.const m ls) (getAppArgs e) with
          | hit h =>
            obtain ⟨⟨As, L, hsubs, hL, hAs⟩, hhead⟩ := rules_hitLB S k hok hR
            simp only [mapRR, Hit.mapSubs]
            rw [sb_mkApps, sb_of_looseBelow (tsig S a) k _ (looseBelow_mono _ (Nat.zero_le k) hhead)]
            simp only [List.map_map]
            congr 1
            apply List.map_congr_left
            intro s hs
            have hss : xsize s ≤ n := rules_hit_bound S hR hsz s hs
            have hrs : Rigid S k s := by
              rw [hsubs] at hs
              rcases List.mem_append.mp hs with hs | hs
              · exact rigid_of_looseBelow S k s (hAs s hs)
              · exact hra s (hL s hs)
            exact ih s k hss hrs
          | miss ks =>
            simp only [mapRR]
            rw [tsigStruct_app S hne', tsigStruct_app S hne, hfn, hsargs, sb_mkApps,
              List.map_map, List.map_map]
            congr 1
            · exact ih _ k (by omega) hrf
            · apply List.map_congr_left
              intro x hxm
              exact ih x k (hsz x hxm) (hra x hxm)
        · -- a head that is not a constant: no rule applies
          have hnc : ∀ m ls, getAppFn e ≠ .const m ls := fun m ls h => hc ⟨m, ls, h⟩
          have hnc' : ∀ m ls, getAppFn (sb a k e) ≠ .const m ls := by
            rw [hfn]
            intro m ls h
            generalize hG : getAppFn e = G at h hnc hx
            cases G with
            | bvar i =>
              simp only [sb, substTop] at h
              split at h
              · cases h
              · split at h
                · exact hx (by congr; omega)
                · cases h
            | const m' ls' => exact hnc m' ls' rfl
            | _ => simp [sb, substTop] at h
          rw [tsig_struct S hnc', tsig_struct S hnc, tsigStruct_app S hne', tsigStruct_app S hne,
            hfn, hsargs, sb_mkApps, List.map_map, List.map_map]
          congr 1
          · exact ih _ k (by omega) hrf
          · apply List.map_congr_left
            intro x hxm
            exact ih x k (hsz x hxm) (hra x hxm)

/-- `sigma_inst` for β-reduction: the body of a λ under one binder. -/
theorem sigma_beta (a b : X) (ha : Closed a) (hσa : Closed (tsig S a)) (hr : Rigid S 0 b) :
    tsig S (substTop 1 [a] 0 b) = substTop 1 [tsig S a] 0 (tsig S b) :=
  sigma_inst S a ha hσa (xsize b) b 0 (Nat.le_refl _) hr

end Inst

/-! ## Without nested blocks σ is the identity -/

theorem cloneBlock_nil {S : Spec} (h : S.blocks = []) (pre : List X) : cloneBlock S pre = none := by
  unfold cloneBlock; rw [h]; rfl

theorem ruleClone_noBlocks {S : Spec} (h : S.blocks = []) (m : Name) (ws : List XLevel)
    (args : List X) : ruleClone S m ws args = none := by
  unfold ruleClone
  split
  · rfl
  · dsimp only; rw [cloneBlock_nil h]

theorem ruleIndClone_noBlocks {S : Spec} (h : S.blocks = []) (m : Name) (ls : List XLevel)
    (args : List X) : ruleIndClone S m ls args = none := by
  unfold ruleIndClone
  split
  · rfl
  · dsimp only; rw [cloneBlock_nil h]

theorem rules_noBlocks {S : Spec} (h : S.blocks = []) (hd : X) (args : List X) :
    rules S hd args = .miss [] := by
  unfold rules
  cases hd with
  | const m ls => simp only [ruleCases_noBlocks h, h, List.findSome?_nil, ruleClone_noBlocks h,
      ruleIndClone_noBlocks h]
  | _ => rfl

/-- σ is the identity when the closure has no nested block. -/
theorem tsig_noBlocks {S : Spec} (h : S.blocks = []) : ∀ (n : Nat) (e : X), xsize e ≤ n →
    tsig S e = e := by
  intro n
  induction n with
  | zero => intro e he; have := xsize_pos e; omega
  | succ n ih =>
    intro e he
    rw [tsig_eqn, rules_noBlocks h]
    simp only
    by_cases hne : getAppArgs e = []
    · have hfn : getAppFn e = e := by
        have := mkApps_getApp e; rw [hne] at this; exact this
      unfold tsigStruct
      simp only [hne, List.isEmpty_nil, ↓reduceIte]
      cases e with
      | lam t b =>
        simp only [xsize] at he
        simp only [ih t (by omega), ih b (by omega)]
      | forallE t b =>
        simp only [xsize] at he
        simp only [ih t (by omega), ih b (by omega)]
      | letE t v b =>
        simp only [xsize] at he
        simp only [ih t (by omega), ih v (by omega), ih b (by omega)]
      | proj s i x =>
        simp only [xsize] at he
        simp only [ih x (by omega)]
      | _ => rfl
    · rw [tsigStruct_app S hne]
      have hf := xsize_fn_lt e hne
      rw [ih _ (by omega)]
      conv => rhs; rw [← mkApps_getApp e]
      congr 1
      conv => rhs; rw [← List.map_id (getAppArgs e)]
      apply List.map_congr_left
      intro x hx
      have := xsize_args_lt e x hx
      exact ih x (by omega)

theorem sigmaConst_noBlocks {S : Spec} (h : S.blocks = []) (ci : XConst) :
    S.sigmaConst ci = ci := by
  have ht : ∀ e, tsig S e = e := fun e => tsig_noBlocks h (xsize e) e (Nat.le_refl _)
  unfold Spec.sigmaConst Spec.sigmaInd Spec.sigmaCtor Spec.sigmaRec
  cases ci with
  | mk name lps type value? kind =>
    simp only [ht]
    cases value? <;> cases kind <;> simp [ht]

end LeanToLambdaBox.Nested
