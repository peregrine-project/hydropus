import Middle.ComposeK.Word.Ops.NewBody

/-!
# A call of a function of the table, before and after the pass

`entry_call`: if the old body has a value on arguments, the new body has a related value on related arguments. The old body computes the
expression of the entry (`entryB`, by `symR_sound`), and the equation of the entry (`WEntry.OK`) says that the realised operation has the
same result.

* `ArgOK`: what is chosen for an argument: a number `x`, a term `d` with this number, and that the argument is the word of `d` if it is a
  word at all.

Counterpart: none.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS natOpOf)
open LcnfProof.KlSim (fmap fmap_mkApps spine iidEq iidEq_sound teq teq_sound)
open AsmNat (NatOp NatRes enc decT)
open Middle (mkApps_snoc')

namespace Middle.Word

open Middle.LBoxNat

variable {L L' : GlobalDeclarations} {Ss : List Shape} {Bd : LBTerm → LBTerm → Nat → Prop}

/-! ## The call of the old function -/

theorem apps_eval : ∀ (as : List LBTerm) {a f b m v : LBTerm} {na : BinderName}, Ev L f (.lambda na b) → lamB (as.length + 1) (.lambda na b) = true →
    (∀ x ∈ a :: as, Ev L x x) → papp (csubst a 0 b) as = some m → Ev L m v → Ev L (mkApps (.app f a) as) v
  | [], a, f, b, m, v, na, hf, hb, ha, hp, hm => by
    cases hp
    simp only [lamB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    exact .beta hf (encLit_of_isLimbs hb.1) (ha a List.mem_cons_self) hm
  | a' :: as, a, f, b, m, v, na, hf, hb, ha, hp, hm => by
    simp only [lamB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.length_cons] at hb
    have hl := lamB_csubst a _ 0 b hb.2
    cases e : csubst a 0 b with
    | lambda na' b' =>
      rw [e] at hl hp
      refine apps_eval as (.beta hf (encLit_of_isLimbs hb.1) (ha a List.mem_cons_self) (by rw [e]; exact .atom rfl)) hl
        (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hp hm
    | _ => rw [e] at hl; cases hl

theorem call_eval {c : Kername} {b m v : LBTerm} {as : List LBTerm} (hc : lookupConst L c = some ⟨some b⟩) (hb : lamB as.length b = true)
    (h0 : 0 < as.length) (ha : ∀ a ∈ as, Ev L a a) (hp : papp b as = some m) (hm : Ev L m v) : Ev L (mkApps (.const c) as) v := by
  cases as with
  | nil => cases h0
  | cons a as =>
    cases b with
    | lambda na b => exact apps_eval as (.delta hc rfl (.atom rfl)) hb ha hp hm
    | _ => cases hb

/-! ## The choice for an argument -/

/-- What is chosen for the argument `a` of the kind `k` that is related to `a'`. -/
structure ArgOK (L : GlobalDeclarations) (Ss : List Shape) (k : WK) (a a' d : LBTerm) (x : Nat) : Prop where
  num : decS d = some x
  lt : ∀ t, k = .word t → x < 2 ^ t.w
  word : ∀ t S, k = .word t → Ss.find? (·.t == t) = some S → (∀ c as np cd, a = mkApps (.construct S.T.ind c List.nil) as →
    ctorIsPropParsDecl L S.T.ind c = some (false, np, cd) → as.length = np + cd.nargs → a = S.T.at d) ∧
      (a = S.T.at d → ∃ d', NumTo x d d' ∧ a' = S.T.at d')
  nat : k = .nat → (∀ y, decS a = some y → a = d) ∧ (a = d → NumTo x d a')

theorem find_ty {t : WTy} {S : Shape} (h : Ss.find? (·.t == t) = some S) : S ∈ Ss ∧ S.t = t :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem argOK_exists (hS : ShapesOK L Ss) (k : WK) {a a' : LBTerm} (h : WR L Ss Bd a a') : ∃ d x, ArgOK L Ss k a a' d x := by
  have h0 : decS (enc 0) = some 0 := LcnfProof.PassB.N.decS_enc 0
  cases k with
  | dec => exact ⟨enc 0, 0, h0, fun _ e => (by cases e), fun _ _ e => (by cases e), fun e => (by cases e)⟩
  | nat =>
    cases ha : decS a with
    | some x => exact ⟨a, x, ha, fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ => ⟨fun _ _ => rfl, fun _ => wr_num_inv hS ha h⟩⟩
    | none =>
      exact ⟨enc 0, 0, h0, fun _ e => (by cases e), fun _ _ e => (by cases e),
        fun _ => ⟨fun _ e => (by rw [ha] at e; cases e), fun e => (by rw [e, h0] at ha; cases ha)⟩⟩
  | word t =>
    cases hf : Ss.find? (·.t == t) with
    | none =>
      refine ⟨enc 0, 0, h0, fun _ _ => Nat.two_pow_pos _, fun t' S e hS' => ?_, fun e => (by cases e)⟩
      cases e; rw [hf] at hS'; cases hS'
    | some S =>
      obtain ⟨hm, ht⟩ := find_ty hf
      by_cases hw : ∃ n d d', NumTo n d d' ∧ n < 2 ^ S.t.w ∧ a = S.T.at d ∧ a' = S.T.at d'
      · obtain ⟨n, d, d', hn, hlt, rfl, rfl⟩ := hw
        refine ⟨d, n, hn.1, fun t' e => ?_, fun t' S' e hS' => ?_, fun e => (by cases e)⟩
        · cases e; rw [← ht]; exact hlt
        · cases e; rw [hf] at hS'; cases hS'
          exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ => ⟨d', hn, rfl⟩⟩
      · -- a full application of the constructor is a word, so `a` is none
        have key : ∀ (c : Nat) (as : List LBTerm) m o cd, a = mkApps (.construct S.T.ind c List.nil) as → lookupCtor L S.T.ind c = some (m, o, cd) →
            as.length = m.npars + cd.nargs → False := by
          intro c as m o cd e hl hn
          subst e
          rcases wr_ctorApps_inv hS as h with ⟨hi, -⟩ | ⟨rfl, m', o', cd', hl', -, hW⟩
          · exact hi S hm rfl
          · rw [hl] at hl'
            simp only [Option.some.injEq, Prod.mk.injEq] at hl'
            obtain ⟨rfl, rfl, rfl⟩ := hl'
            obtain ⟨S', hm', n, d, d', hn', hlt, e, rfl⟩ := hW hn
            obtain ⟨ts, he, -⟩ := (hS.shape S' hm').at_eq (Bd := Bd)
            have hi := (Middle.PG.mkApps_ctor_inj (e.trans (he d))).1
            obtain rfl := hS.one S hm S' hm' hi
            exact hw ⟨n, d, d', hn', hlt, e, rfl⟩
        refine ⟨enc 0, 0, h0, fun _ _ => Nat.two_pow_pos _, fun t' S' e hS' => ?_, fun e => (by cases e)⟩
        cases e; rw [hf] at hS'; cases hS'
        refine ⟨fun c as np cd e hd hn => ?_, fun e => ?_⟩
        · simp only [ctorIsPropParsDecl, Option.map_eq_some_iff, Prod.mk.injEq] at hd
          obtain ⟨⟨m, o, cd'⟩, hl, -, rfl, rfl⟩ := hd
          exact (key c as m o _ e hl hn).elim
        · obtain ⟨ts, he, ⟨m, o, cd, hl, hn⟩, -⟩ := (hS.shape S hm).at_eq (Bd := Bd)
          exact (key 0 _ m o cd (e.trans (he _)) hl (by simpa using hn)).elim

/-! ## Terms without free variables -/

mutual
theorem noFV_spec (x : FVarId) : ∀ t : LBTerm, noFV t = true → hasFVar x t = false
  | .box, _ | .bvar _, _ | .const _, _ | .prim _, _ => rfl
  | .fvar _, h => by cases h
  | .lambda _ b, h => noFV_spec x b h
  | .letIn _ b c, h => by
    simp only [noFV, Bool.and_eq_true] at h
    simp only [hasFVar, noFV_spec x b h.1, noFV_spec x c h.2, Bool.or_self]
  | .app f a, h => by
    simp only [noFV, Bool.and_eq_true] at h
    simp only [hasFVar, noFV_spec x f h.1, noFV_spec x a h.2, Bool.or_self]
  | .construct _ _ as, h => noFVL_spec x as h
  | .case _ d bs, h => by
    simp only [noFV, Bool.and_eq_true] at h
    simp only [hasFVar, noFV_spec x d h.1, noFVB_spec x bs h.2, Bool.or_self]
  | .proj _ d, h => noFV_spec x d h
  | .fix ds _, h => noFVD_spec x ds h
theorem noFVL_spec (x : FVarId) : ∀ as : List LBTerm, noFVL as = true → hasFVarL x as = false
  | [], _ => rfl
  | a :: as, h => by
    simp only [noFVL, Bool.and_eq_true] at h
    simp only [hasFVarL, noFV_spec x a h.1, noFVL_spec x as h.2, Bool.or_self]
theorem noFVB_spec (x : FVarId) : ∀ bs : List (List BinderName × LBTerm), noFVB bs = true → hasFVarB x bs = false
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [noFVB, Bool.and_eq_true] at h
    simp only [hasFVarB, noFV_spec x b h.1, noFVB_spec x bs h.2, Bool.or_self]
theorem noFVD_spec (x : FVarId) : ∀ ds : List (@FixDef LBTerm), noFVD ds = true → hasFVarD x ds = false
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noFVD, Bool.and_eq_true] at h
    simp only [hasFVarD, noFV_spec x b h.1, noFVD_spec x ds h.2, Bool.or_self]
end

/-! ## The entry -/

theorem argsIn_of {x : Nat → Nat} : ∀ {ks : List WK} (j : Nat), (∀ i k, ks[i]? = some k → k ≠ .dec ∧ ∀ t, k = .word t → x (j + i) < 2 ^ t.w) →
    ArgsIn ks ((List.range ks.length).map fun i => x (j + i))
  | [], _, _ => trivial
  | k :: ks, j, h => by
    have h₁ := h 0 k rfl
    have h₂ := argsIn_of (ks := ks) (x := x) (j + 1) fun i k' hk => by
      have := h (i + 1) k' (by simpa using hk)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    have e : (List.range (k :: ks).length).map (fun i => x (j + i)) = x j :: (List.range ks.length).map fun i => x (j + 1 + i) := by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, List.cons.injEq, true_and]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp]
      congr 1; omega
    rw [e]
    cases k with
    | word t => exact ⟨by simpa using h₁.2 t rfl, h₂⟩
    | nat => exact h₂
    | dec => exact absurd rfl h₁.1

/-- What `kindsOf` gives for an argument. -/
theorem kindsOf_get {ks : List WK} {as : List AKind} (h : kindsOf Ss ks = some as) {i : Nat} {k : WK} (hk : ks[i]? = some k) :
    (∃ t S, k = .word t ∧ Ss.find? (·.t == t) = some S ∧ as[i]? = some (.word S.T)) ∨ (k = .nat ∧ as[i]? = some .nat) := by
  obtain ⟨b, hb, hf⟩ := mapM_get' h hk
  cases k with
  | word t =>
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨S, hS, rfl⟩ := hf
    exact .inl ⟨t, S, rfl, hS, hb⟩
  | nat => simp only [Option.some.injEq] at hf; subst hf; exact .inr ⟨rfl, hb⟩
  | dec => cases hf

/-- **The call.** -/
theorem entry_call {cp : Name → Name} (hS : ShapesOK L Ss) (hc : ∀ i c, lookupCtor L' i c = lookupCtor L i c)
    (hfv : ∀ c b, lookupConst L c = some ⟨some b⟩ → ∀ x, hasFVar x b = false) {E : WEntry} (hE : E.OK) (hB : entryB cp Ss L E = true)
    (h0 : 0 < E.args.length) {b b' : LBTerm} (hb : lookupConst L (toKername (cp E.fn)) = some ⟨some b⟩) (hlam : lamB E.args.length b = true)
    (hb' : newBody Ss E = some b') (hax : lookupConst L' (toKername E.op.name) = some ⟨none⟩) {as as' : List LBTerm} {m v : LBTerm}
    (hl : as.length = E.args.length) (hs : WRL L Ss Bd as as') (hcl : ∀ a ∈ as, closedn 0 a = true) (hv : ∀ a ∈ as, Ev L a a)
    (hp : papp b as = some m) (hm : Ev L m v) : ∃ m' v', papp b' as' = some m' ∧ Ev L' m' v' ∧ WR L Ss Bd v v' := by
  have hl' : as'.length = E.args.length := hs.length ▸ hl
  have hcl' : ∀ a ∈ as', closedn 0 a = true := by
    have := WRL.closedn hs 0
    have h : closednL 0 as = true := by
      clear this hs hv hp hl
      induction as with
      | nil => rfl
      | cons a as ih =>
        simp only [closednL, Bool.and_eq_true]
        exact ⟨hcl a List.mem_cons_self, ih fun x hx => hcl x (List.mem_cons_of_mem _ hx)⟩
    have h' := this h
    clear this hs hl' h
    induction as' with
    | nil => intro a ha; cases ha
    | cons a as' ih =>
      simp only [closednL, Bool.and_eq_true] at h'
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h'.1
      · exact ih h'.2 x hx
  have hcall := call_eval hb (by rw [hl]; exact hlam) (by omega) hv hp hm
  -- the choice for the arguments
  have hch : ∀ i, ∃ d x, ∀ k, E.args[i]? = some k → ArgOK L Ss k (as.getD i .box) (as'.getD i .box) d x := by
    intro i
    cases hk : E.args[i]? with
    | none => exact ⟨.box, 0, fun _ e => by cases e⟩
    | some k =>
      have hi : i < as.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp hk).1
      have ha := List.getElem?_eq_getElem hi
      obtain ⟨a', ha', hw⟩ := hs.get ha
      obtain ⟨d, x, h⟩ := argOK_exists hS k hw
      refine ⟨d, x, fun k' e => ?_⟩
      cases e
      simpa [List.getD, ha, ha'] using h
  choose D x hD using hch
  let n := E.args.length
  let X : List Nat := (List.range n).map x
  let A : Nat → LBTerm := fun i => as.getD i .box
  have hXl : X.length = n := by simp [X]
  have hX : ∀ {j : Nat} {y : Nat}, X[j]? = some y → j < n ∧ y = x j := by
    intro j y h
    have hj : j < X.length := (List.getElem?_eq_some_iff.mp h).1
    rw [List.getElem?_eq_getElem hj] at h
    simp only [X, List.getElem_map, List.getElem_range, Option.some.injEq] at h
    exact ⟨hXl ▸ hj, h.symm⟩
  have hargs : ∀ j < n, ∃ k, E.args[j]? = some k := fun j hj => ⟨_, List.getElem?_eq_getElem hj⟩
  unfold entryB at hB
  cases hks : kindsOf Ss E.args with
  | none => rw [hks] at hB; cases hB
  | some ks =>
  simp only [hks] at hB
  have hkl : ks.length = n := mapM_length hks
  have hin : ArgsIn E.args X := by
    have := argsIn_of (x := x) (ks := E.args) 0 fun i k hk => by
      refine ⟨?_, fun t e => ?_⟩
      · rintro rfl
        rcases kindsOf_get hks hk with ⟨_, _, e, _⟩ | ⟨e, _⟩ <;> cases e
      · rw [Nat.zero_add]; exact (hD i k hk).lt t e
    simpa only [Nat.zero_add] using this
  have heq := hE.eqn X hin
  -- the symbolic run
  have key : ∀ {bits : List Bool} {u : LBTerm} {s : St}, symCall L (toKername (cp E.fn)) ks bits = some (u, s) →
      (∀ p ∈ s.conds, (p.1.res X).bind resBool? = some p.2) → (∀ j < n, j ∈ s.forced) →
      (∀ i : Nat, s.nums[i]? = some E.e → ∀ y, E.e.eval X = some y → decS (sigma A D X s.nums (numV i)) = some y) ∧
      v = fmap (sigma A D X s.nums) u ∧ ∀ i k, E.args[i]? = some k → ArgV Ss k (as'.getD i .box) (x i) := by
    intro bits u s hsym hconds hforced
    have hR := symR_of_symE _ hsym
    have hF : ∀ j < n, s.nums[j]? = some (.arg j) := by
      intro j hj
      obtain ⟨r, hr⟩ := hR.le.1
      rw [← hr, List.getElem?_append_left (by simpa [hkl] using hj)]
      simp [hkl, hj]
    have H : SymCtx L ks A D X s.nums := by
      refine ⟨by rw [hkl, hXl], fun i => ?_, fun i => ?_, fun j y hy => ?_, fun j hj => hF j (hXl ▸ hj), fun j T c bs np cd hT e hd hn => ?_,
        fun j y hT hy => ?_, fun j T hT => ?_, hfv⟩
      · by_cases hi : i < as.length
        · simp only [A, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hcl _ (List.getElem_mem hi)
        · simp only [A, List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]; rfl
      · by_cases hi : i < as.length
        · simp only [A, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact ev_fixed (hv _ (List.getElem_mem hi))
        · simp only [A, List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]; exact fixedS_box
      · obtain ⟨hj, rfl⟩ := hX hy
        obtain ⟨k, hk⟩ := hargs j hj
        exact (hD j k hk).num
      · obtain ⟨k, hk⟩ := hargs j (hkl ▸ (List.getElem?_eq_some_iff.mp hT).1)
        rcases kindsOf_get hks hk with ⟨t, S, rfl, hf, hT'⟩ | ⟨-, hT'⟩
        · rw [hT] at hT'; cases hT'
          exact ((hD j _ hk).word t S rfl hf).1 c bs np cd e hd hn
        · rw [hT] at hT'; cases hT'
      · obtain ⟨k, hk⟩ := hargs j (hkl ▸ (List.getElem?_eq_some_iff.mp hT).1)
        rcases kindsOf_get hks hk with ⟨t, S, rfl, hf, hT'⟩ | ⟨rfl, hT'⟩
        · rw [hT] at hT'; cases hT'
        · exact ((hD j _ hk).nat rfl).1 y hy
      · obtain ⟨k, hk⟩ := hargs j (hkl ▸ (List.getElem?_eq_some_iff.mp hT).1)
        rcases kindsOf_get hks hk with ⟨t, S, rfl, hf, hT'⟩ | ⟨-, hT'⟩
        · rw [hT] at hT'; cases hT'
          exact fun y hy => tmK_onlyHole (hS.shape S (find_ty hf).1).tm hy
        · rw [hT] at hT'; cases hT'
    have hok : StOK ks A D X { nums := (List.range ks.length).map .arg, bits } := by
      refine ⟨by simp [hXl, hkl], fun e he => ?_, fun j hj => by cases hj⟩
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨i, hi, rfl⟩ := he
      refine ⟨x i, ?_⟩
      simp [SExp.eval, SExp.res, X, hkl ▸ hi, resNat?]
    have hterm : fmap (sigma A D X s.nums) (mkApps (.const (toKername (cp E.fn))) ((List.range ks.length).map fun i => .fvar (argV i))) =
        mkApps (.const (toKername (cp E.fn))) as := by
      rw [fmap_mkApps, List.map_map, hkl]
      show mkApps (.const _) _ = _
      congr 1
      rw [list_range .box as, hl]
      exact List.map_congr_left fun i _ => by simp only [Function.comp, fmap, sigma_arg]; rfl
    obtain ⟨hu, hok'⟩ := symR_sound H hR ⟨List.prefix_refl _, hconds⟩ hok (v := v) (by rw [hterm]; exact hcall)
    refine ⟨fun i hi y hy => H.num_ok hi hy, hu, fun i k hk => ?_⟩
    have hi : i < n := (List.getElem?_eq_some_iff.mp hk).1
    have hr := hok'.forced i (hforced i hi)
    rcases kindsOf_get hks hk with ⟨t, S, rfl, hf, hT⟩ | ⟨rfl, hT⟩
    · obtain ⟨d', hd', e⟩ := ((hD i _ hk).word t S rfl hf).2 (hr.1 S.T hT)
      exact ⟨S, d', hf, e, hd'.dec⟩
    · exact (((hD i _ hk).nat rfl).2 (hr.2 hT)).dec
  have new : (∀ i k, E.args[i]? = some k → ArgV Ss k (as'.getD i .box) (x i)) →
      ∃ m', papp b' as' = some m' ∧ Ev L' m' (resT Ss E.res (E.op.f X).toLB) := fun ha =>
    newBody_eval hc hS hb' hE.op hE.ar h0 hax hl' hcl' ha
  have hall : ∀ {s : St}, (List.range E.args.length).all s.forced.contains = true → ∀ j < n, j ∈ s.forced := by
    intro s h j hj
    have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    simpa using this
  have hno : ∀ {s : St}, s.conds.isEmpty = true → ∀ p ∈ s.conds, (p.1.res X).bind resBool? = some p.2 := by
    intro s h p hp
    rw [List.isEmpty_iff.mp h] at hp; cases hp
  cases hres : E.res with
  | word t =>
    rw [hres] at heq hB new
    dsimp only at hB
    split at hB
    · rename_i S u s hf hsym
      simp only [Bool.and_eq_true] at hB
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hB
      obtain ⟨hnum, hu, ha⟩ := key hsym (hno h₂) (hall h₁)
      obtain ⟨m', hpm, hev⟩ := new ha
      obtain ⟨i, -, h₃⟩ := List.any_eq_true.mp h₃
      simp only [Bool.and_eq_true, beq_iff_eq] at h₃
      obtain ⟨hi, ht⟩ := h₃
      obtain rfl := teq_sound ht
      obtain ⟨hm, rfl⟩ := find_ty hf
      have hs := hS.shape S hm
      -- the results
      cases hr : E.e.res X with
      | none => rw [hr] at heq; exact heq.elim
      | some r =>
        cases ho : E.op.f X with
        | bool | dec => rw [hr, ho] at heq; cases r <;> exact heq.elim
        | nat y =>
          rw [hr, ho] at heq
          cases r with
          | bool | dec => exact heq.elim
          | nat y' =>
            obtain ⟨rfl, hlt⟩ := heq
            have hd := hnum i hi y' (by unfold SExp.eval; rw [hr]; rfl)
            rw [ho] at hev
            simp only [resT, hf, NatRes.toLB] at hev
            refine ⟨m', _, hpm, hev, ?_⟩
            rw [hu, S.T.at_fmap fun y hy => tmK_onlyHole hs.tm hy]
            exact .word hm ⟨hd, .inr rfl⟩ hlt (hs.closed (decS_closed hd 0)) (hs.closed (AsmNat.enc_closed _ _))
    · cases hB
  | nat =>
    rw [hres] at heq hB new
    dsimp only at hB
    split at hB
    · rename_i u s hsym
      simp only [Bool.and_eq_true] at hB
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hB
      obtain ⟨hnum, hu, ha⟩ := key hsym (hno h₂) (hall h₁)
      obtain ⟨m', hpm, hev⟩ := new ha
      obtain ⟨i, -, h₃⟩ := List.any_eq_true.mp h₃
      simp only [Bool.and_eq_true, beq_iff_eq] at h₃
      obtain ⟨hi, ht⟩ := h₃
      obtain rfl := teq_sound ht
      cases hr : E.e.res X with
      | none => rw [hr] at heq; exact heq.elim
      | some r =>
        cases ho : E.op.f X with
        | bool | dec => rw [hr, ho] at heq; cases r <;> exact heq.elim
        | nat y =>
          rw [hr, ho] at heq
          cases r with
          | bool | dec => exact heq.elim
          | nat y' =>
            have heq : y' = y := heq
            subst heq
            have hd := hnum i hi y' (by unfold SExp.eval; rw [hr]; rfl)
            rw [ho] at hev
            refine ⟨m', _, hpm, hev, ?_⟩
            rw [hu]
            exact .num ⟨hd, .inr rfl⟩
    · cases hB
  | dec =>
    rw [hres] at heq hB new
    dsimp only at hB
    cases hr : E.e.res X with
    | none => rw [hr] at heq; cases E.op.f X <;> exact heq.elim
    | some r =>
      cases ho : E.op.f X with
      | nat | bool => rw [hr, ho] at heq; exact heq.elim
      | dec y =>
        rw [hr, ho] at heq
        have heq : resBool? r = some y := heq
        have hB := List.all_eq_true.mp hB y (by cases y <;> simp)
        split at hB
        · rename_i u s hsym
          simp only [Bool.and_eq_true, beq_iff_eq] at hB
          obtain ⟨⟨⟨h₁, -⟩, h₂⟩, h₃⟩ := hB
          obtain ⟨-, hu, ha⟩ := key hsym (fun p hp => by
            rw [h₂] at hp
            simp only [List.mem_singleton] at hp
            subst hp
            rw [hr]; exact heq) (hall h₁)
          obtain ⟨m', hpm, hev⟩ := new ha
          obtain rfl := teq_sound h₃
          rw [ho] at hev
          refine ⟨m', _, hpm, hev, ?_⟩
          rw [hu]
          have := toLB_fmap (sigma A D X s.nums) (.dec y)
          show WR L Ss Bd (fmap _ (NatRes.dec y).toLB) _
          rw [this]
          exact natRes_wr hS (.dec y)
        · cases hB

end Middle.Word
