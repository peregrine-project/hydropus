import LcnfProof.Nest.Stuck
import LcnfProof.Keq.Subst

/-!
# Kernel terms without a value

LCNF compiles an alternative that the kernel proves impossible to `⊥` (`Code.unreach`): the
alternative `false => absurd rfl h` of a `match` on `x : Bool` under `h : x ≠ false`, a
`False.elim`, a `noConfusion` on distinct constructors. Such a kernel term has no value under
`SrcEval`: its δ- and β-steps end at a saturated spine of a recursor without ι rule, a recursor
with indices (`Eq.rec`, under `Eq.ndrec` and `T.noConfusion`) or without minor premises
(`False.rec`, under `False.elim` and `absurd`).

* `srcEval_stuckRec`: a spine of such a recursor with at least its arity of arguments has no
  value (the rules of a recursor spine are `recIota`, `recIotaMut` and `recIotaNested`, which ask
  for no indices and pick a minor premise).
* `stuckC fuel g us n`, decided: `g.{us}` applied to `n` arguments is such a spine, or `g` is a
  definition whose unfolding is a λ-telescope over a spine of `g'` with `m` arguments, `n` at
  least the telescope's length and `stuckC` of `g'` with `m` arguments.
  `stuckC_sound`: then the application has no value, whatever the arguments.
* `noValB fuel e`: `stuckC` on the head of `e`, or on the term after a conversion step that the
  caller supplies.
-/

open Lean Erasure EraseProof EraseProof.Nest

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-! ## Recursors without ι -/

/-- The arity of a recursor `r` with indices or without minor premises (no ι rule applies to a
spine of it), which is not a recognized `casesOn`. -/
def stuckRecB (σ : EvalEnv) (r : Name) : Option Nat :=
  match findDecl σ.decls r with
  | some (.recInfo rv) =>
    if (rv.numIndices != 0 || rv.numMinors == 0) && (σ.casesOn? r).isNone then
      some (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)
    else none
  | _ => none

theorem stuckRecB_spec {r : Name} {ar : Nat} (h : stuckRecB σ r = some ar) :
    ∃ rv, findDecl σ.decls r = some (.recInfo rv) ∧ (rv.numIndices ≠ 0 ∨ rv.numMinors = 0) ∧
      σ.casesOn? r = none ∧ ar = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 := by
  unfold stuckRecB at h
  split at h
  · rename_i rv hr
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
        Option.isNone_iff_eq_none] at hc
      exact ⟨rv, hr, hc.1, hc.2, rfl⟩
    · cases h
  · cases h

theorem mkAppN_const_snoc (c : Name) (us : List Level) (L : List Expr) (a : Expr) :
    mkAppN (.const c us) (L ++ [a]).toArray = .app (mkAppN (.const c us) L.toArray) a := by
  rw [mkAppN_toArray, mkAppN_toArray, List.foldl_append]
  rfl

/-- **A spine of a recursor without ι, with at least its arity of arguments, has no value.** -/
theorem srcEval_stuckRec {r : Name} {ar : Nat} (h : stuckRecB σ r = some ar) {us : List Level} :
    ∀ {args : List Expr} {w : Expr}, ar ≤ args.length →
      ¬ SrcEval σ C (mkAppN (.const r us) args.toArray) w := by
  obtain ⟨rv, hr, hni, hc, rfl⟩ := stuckRecB_spec h
  intro args
  induction args using List.reverseRecOn with
  | nil => intro w hl; simp at hl
  | append_singleton L a ih =>
    intro w hl hev
    have happ := mkAppN_const_snoc r us L a
    -- the spine is short exactly when it has the recursor's arity of arguments
    have hlong : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ L.length →
        ∀ f', ¬ SrcEval σ C (mkAppN (.const r us) L.toArray) f' := fun h' f' => ih h'
    generalize hx : mkAppN (.const r us) (L ++ [a]).toArray = x at hev
    cases hev with
    | beta hs hf =>
      rw [happ] at hx; cases hx
      by_cases hL : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ L.length
      · exact hlong hL _ hf
      · refine hs ⟨r, us, rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1,
          ?_, ?_, ?_⟩
        · rw [← happ]; exact getAppFn_mkAppN_const' r us _
        · simp only [specialArity, hr]
        · rw [← happ, getAppNumArgs_eq, argsOf_mkAppN_const]; simp at hl ⊢; omega
    | appCong hs hf =>
      rw [happ] at hx; cases hx
      by_cases hL : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ L.length
      · exact hlong hL _ hf
      · refine hs ⟨r, us, rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1,
          ?_, ?_, ?_⟩
        · rw [← happ]; exact getAppFn_mkAppN_const' r us _
        · simp only [specialArity, hr]
        · rw [← happ, getAppNumArgs_eq, argsOf_mkAppN_const]; simp at hl ⊢; omega
    | zeta => rw [happ] at hx; cases hx
    | delta => rw [happ] at hx; cases hx
    | constAtom => rw [happ] at hx; cases hx
    | lit => rw [happ] at hx; cases hx
    | proj => rw [happ] at hx; cases hx
    | projProp => rw [happ] at hx; cases hx
    | mdata => rw [happ] at hx; cases hx
    | atom ha => subst hx; rw [happ] at ha; exact ha
    | deltaRec h1 h2 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
      rw [hr] at h1; cases h1; cases h2
    | eta he =>
      obtain ⟨rfl, rfl, rfl⟩ := mkAppN_const_inj' hx
      unfold EvalEnv.etaSpine? at he
      simp only [hr, specialArity] at he
      split at he
      · omega
      · cases he
    | ctor h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hr] at h1; cases h1
    | casesIota h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
    | casesLitZero h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
    | casesLitSucc h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
    | casesProof h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hc] at h1; cases h1
    | quotMk h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hr] at h1; cases h1
    | quotLift h1 => obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx; rw [hr] at h1; cases h1
    | recIota h1 _ _ _ h5 _ _ _ _ h10 h11 _ _ _ _ _ h16 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
      rw [hr] at h1; cases h1
      rcases hni with hi | hm
      · exact hi h5
      · rw [hm] at h10
        obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h16
        omega
    | recIotaMut h1 _ _ _ h5 _ _ _ _ _ _ _ _ _ h15 h16 _ _ _ _ h21 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
      rw [hr] at h1; cases h1
      rcases hni with hi | hm
      · exact hi h5
      · rw [hm] at h15
        obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h21
        omega
    | recIotaNested h1 _ _ _ _ _ _ _ h9 _ _ _ _ _ h15 h16 _ _ _ _ _ h22 =>
      obtain ⟨rfl, -, -⟩ := mkAppN_const_inj' hx
      rw [hr] at h1; cases h1
      rcases hni with hi | hm
      · exact hi h9
      · rw [hm] at h15
        obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h22
        omega

/-! ## λ-telescopes over spines -/

/-- `e` is `k` λs over a spine headed by `g.{us}` with `m` arguments. -/
def lamSpine : Nat → Expr → Option (Name × List Level × Nat)
  | 0, e => match e.getAppFn with
    | .const g us => some (g, us, (argsOf e).length)
    | _ => none
  | k + 1, .lam _ _ b _ => lamSpine k b
  | _ + 1, _ => none

theorem foldl_app_instantiate1' (a : Expr) (d : Nat) :
    ∀ (bs : List Expr) (f : Expr),
      (bs.foldl .app f).instantiate1' a d = (bs.map (·.instantiate1' a d)).foldl .app (f.instantiate1' a d)
  | [], _ => rfl
  | b :: bs, f => by
    rw [List.foldl_cons, foldl_app_instantiate1' a d bs, List.map_cons, List.foldl_cons]
    rfl

theorem instantiate1'_mkAppN_const (a : Expr) (d : Nat) (g : Name) (us : List Level)
    (bs : List Expr) :
    (mkAppN (.const g us) bs.toArray).instantiate1' a d =
      mkAppN (.const g us) (bs.map (·.instantiate1' a d)).toArray := by
  rw [mkAppN_toArray, mkAppN_toArray, foldl_app_instantiate1']
  rfl

theorem lamSpine_zero {e : Expr} {g : Name} {us : List Level} {m : Nat}
    (h : lamSpine 0 e = some (g, us, m)) :
    ∃ bs : List Expr, e = mkAppN (.const g us) bs.toArray ∧ bs.length = m := by
  unfold lamSpine at h
  split at h
  · rename_i g' us' hfn
    cases h
    refine ⟨argsOf e, ?_, rfl⟩
    have := mkAppN_argsOf e
    rw [hfn] at this
    exact this.symm
  · cases h

/-- The shape is kept by instantiation (the head of the spine is a constant). -/
theorem lamSpine_inst (a : Expr) : ∀ (k : Nat) (e : Expr) (d : Nat) {r : Name × List Level × Nat},
    lamSpine k e = some r → lamSpine k (e.instantiate1' a d) = some r
  | 0, e, d, r, h => by
    obtain ⟨g, us, m⟩ := r
    obtain ⟨bs, rfl, rfl⟩ := lamSpine_zero h
    rw [instantiate1'_mkAppN_const]
    simp only [lamSpine, getAppFn_mkAppN_const', argsOf_mkAppN_const, List.length_map]
  | k + 1, .lam n t b bi, d, r, h => by
    simp only [lamSpine] at h
    simp only [Expr.instantiate1', lamSpine]
    exact lamSpine_inst a k b (d + 1) h
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _, _, _, h | _ + 1, .mvar _, _, _, h
  | _ + 1, .sort _, _, _, h | _ + 1, .const .., _, _, h | _ + 1, .app .., _, _, h
  | _ + 1, .forallE .., _, _, h | _ + 1, .letE .., _, _, h | _ + 1, .lit _, _, _, h
  | _ + 1, .mdata .., _, _, h | _ + 1, .proj .., _, _, h => by simp [lamSpine] at h

theorem lamSpine_succ {k : Nat} {e : Expr} {r : Name × List Level × Nat}
    (h : lamSpine (k + 1) e = some r) : ∃ n A b bi, e = .lam n A b bi ∧ lamSpine k b = some r := by
  cases e with
  | lam n A b bi => exact ⟨n, A, b, bi, rfl, h⟩
  | _ => simp [lamSpine] at h

theorem specialArity_of_unfold {g : Name} {ci : ConstantInfo} {body : Expr}
    (hu : σ.unfold? g = some (ci, body)) : specialArity σ g = none := by
  obtain ⟨hf, hd, hc, -, -⟩ := unfold_some_facts hu
  unfold specialArity
  rw [hf, hc]
  cases ci <;> simp_all [ConstantInfo.isDefinition]

theorem take_succ_snoc {as : List Expr} {j : Nat} (h : j < as.length) :
    as.take (j + 1) = as.take j ++ [as[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  rfl

/-- **A δ-constant whose unfolding is a λ-telescope over a spine without value has no value**
when applied to at least the telescope's length of arguments. -/
theorem srcEval_def_stuck {g : Name} {us : List Level} {ci : ConstantInfo} {body : Expr} {k : Nat}
    {g' : Name} {us' : List Level} {m : Nat} (hu : σ.unfold? g = some (ci, body))
    (hk : lamSpine k (Pure.instLevels ci.levelParams us body) = some (g', us', m))
    (hstuck : ∀ (bs : List Expr) (w : Expr), bs.length = m →
      ¬ SrcEval σ C (mkAppN (.const g' us') bs.toArray) w) :
    ∀ (as : List Expr) (w : Expr), k ≤ as.length →
      ¬ SrcEval σ C (mkAppN (.const g us) as.toArray) w := by
  have ha := specialArity_of_unfold hu
  intro as
  -- the prefixes of the telescope's length evaluate to λs of the remaining telescope
  have hP : ∀ j, j ≤ k → j ≤ as.length → ∀ x,
      SrcEval σ C (mkAppN (.const g us) (as.take j).toArray) x →
        j < k ∧ lamSpine (k - j) x = some (g', us', m) := by
    intro j
    induction j with
    | zero =>
      intro _ _ x hx
      simp only [List.take_zero] at hx
      have hb := EraseProof.Nest.srcEval_delta_inv hu ha hx
      cases k with
      | zero =>
        obtain ⟨bs, hbe, hbl⟩ := lamSpine_zero hk
        rw [hbe] at hb
        exact (hstuck bs x hbl hb).elim
      | succ k =>
        obtain ⟨n, A, b, bi, hbe, -⟩ := lamSpine_succ hk
        have hx' := EraseProof.Nest.srcEval_lam_inv (by rw [hbe]; rfl) hb
        refine ⟨Nat.succ_pos _, ?_⟩
        rw [hx', Nat.sub_zero]
        exact hk
    | succ j ih =>
      intro hj hjl x hx
      have hlt : j < as.length := by omega
      rw [take_succ_snoc hlt, mkAppN_const_snoc] at hx
      have hfn : (Expr.app (mkAppN (.const g us) (as.take j).toArray) as[j]).getAppFn =
          .const g us := by
        rw [← mkAppN_const_snoc, ← take_succ_snoc hlt]; exact getAppFn_mkAppN_const' _ _ _
      rcases srcEval_app_def_inv hfn hu ha hx with
        ⟨n, A, b, bi, a', hf, -, hb⟩ | ⟨f', a', -, hf, hnb, -⟩
      · obtain ⟨-, hs⟩ := ih (by omega) (by omega) _ hf
        rw [show k - j = (k - (j + 1)) + 1 by omega] at hs
        obtain ⟨n', A', b', bi', hlam, hb'⟩ := lamSpine_succ hs
        have hb0 : lamSpine (k - (j + 1)) b = some (g', us', m) := by cases hlam; exact hb'
        have hi := lamSpine_inst a' _ b 0 hb0
        by_cases hjk : j + 1 < k
        · refine ⟨hjk, ?_⟩
          rw [show k - (j + 1) = (k - (j + 1) - 1) + 1 by omega] at hi
          obtain ⟨n2, A2, b2, bi2, hl2, -⟩ := lamSpine_succ hi
          have hx' := EraseProof.Nest.srcEval_lam_inv (by rw [hl2]; rfl) hb
          rw [show k - (j + 1) = (k - (j + 1) - 1) + 1 by omega, hx']
          exact hi
        · rw [show k - (j + 1) = 0 by omega] at hi
          obtain ⟨bs, hbe, hbl⟩ := lamSpine_zero hi
          rw [hbe] at hb
          exact (hstuck bs x hbl hb).elim
      · obtain ⟨-, hs⟩ := ih (by omega) (by omega) _ hf
        rw [show k - j = (k - j - 1) + 1 by omega] at hs
        obtain ⟨n', A', b', bi', hlam, -⟩ := lamSpine_succ hs
        rw [hlam] at hnb
        exact (hnb trivial).elim
  -- the prefix of the telescope's length has no value, nor has any longer prefix
  have hQ : ∀ j, k ≤ j → j ≤ as.length → ∀ x,
      ¬ SrcEval σ C (mkAppN (.const g us) (as.take j).toArray) x := by
    intro j
    induction j with
    | zero =>
      intro hk0 _ x hx
      exact absurd (hP 0 (Nat.zero_le _) (Nat.zero_le _) x hx).1 (by omega)
    | succ j ih =>
      intro hkj hjl x hx
      by_cases hkj' : k = j + 1
      · exact absurd (hP (j + 1) (by omega) hjl x hx).1 (by omega)
      · have hlt : j < as.length := by omega
        rw [take_succ_snoc hlt, mkAppN_const_snoc] at hx
        have hfn : (Expr.app (mkAppN (.const g us) (as.take j).toArray) as[j]).getAppFn =
            .const g us := by
          rw [← mkAppN_const_snoc, ← take_succ_snoc hlt]; exact getAppFn_mkAppN_const' _ _ _
        rcases srcEval_app_def_inv hfn hu ha hx with
          ⟨n, A, b, bi, a', hf, -, -⟩ | ⟨f', a', -, hf, -, -⟩
        · exact ih (by omega) (by omega) _ hf
        · exact ih (by omega) (by omega) _ hf
  intro w hkl hev
  exact hQ as.length hkl le_rfl w (by rw [List.take_length]; exact hev)

/-! ## The decision -/

/-- `g.{us}` applied to `n` arguments has no value: a recursor without ι with at least its
arity, or a definition whose unfolding is a λ-telescope over a spine without value, `n` at least
the telescope's length. -/
def stuckC (σ : EvalEnv) : Nat → Name → List Level → Nat → Bool
  | 0, g, _, n => match stuckRecB σ g with
    | some ar => decide (ar ≤ n)
    | none => false
  | fuel + 1, g, us, n =>
    (match stuckRecB σ g with
      | some ar => decide (ar ≤ n)
      | none => false) ||
    (match σ.unfold? g with
      | some (ci, body) =>
        match lamSpine (lamArity (Pure.instLevels ci.levelParams us body))
            (Pure.instLevels ci.levelParams us body) with
        | some (g', us', m) =>
          decide (lamArity (Pure.instLevels ci.levelParams us body) ≤ n) && stuckC σ fuel g' us' m
        | none => false
      | none => false)

theorem stuckC_rec {g : Name} {n : Nat} {us : List Level}
    (h : (match stuckRecB σ g with
      | some ar => decide (ar ≤ n)
      | none => false) = true) :
    ∀ (as : List Expr) (w : Expr), as.length = n → ¬ SrcEval σ C (mkAppN (.const g us) as.toArray) w := by
  intro as w hl
  split at h
  · rename_i ar har
    exact srcEval_stuckRec har (by simp at h; omega)
  · cases h

/-- **Soundness of `stuckC`.** -/
theorem stuckC_sound : ∀ (fuel : Nat) {g : Name} {us : List Level} {n : Nat},
    stuckC σ fuel g us n = true →
      ∀ (as : List Expr) (w : Expr), as.length = n → ¬ SrcEval σ C (mkAppN (.const g us) as.toArray) w
  | 0, g, us, n, h => by
    simp only [stuckC] at h
    exact stuckC_rec h
  | fuel + 1, g, us, n, h => by
    simp only [stuckC, Bool.or_eq_true] at h
    rcases h with h | h
    · exact stuckC_rec h
    · split at h
      · rename_i ci body hu
        split at h
        · rename_i g' us' m hk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          intro as w hl
          exact srcEval_def_stuck hu hk
            (fun bs w' hbl => stuckC_sound fuel h.2 bs w' hbl) as w (by omega)
        · cases h
      · cases h

/-- A kernel term headed by a constant on which `stuckC` holds. -/
def noValHead (σ : EvalEnv) (fuel : Nat) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const g us => stuckC σ fuel g us (argsOf e).length
  | _ => false

/-- **A term accepted by `noValHead` has no value under any substitution.** -/
theorem noValHead_sound {fuel : Nat} {e : Expr} (h : noValHead σ fuel e = true) :
    ∀ (θ : List (FVarId × Expr)) (v : Expr), ¬ SrcEval σ C (substF θ 0 e) v := by
  unfold noValHead at h
  split at h
  · rename_i g us hfn
    intro θ v hv
    rw [← mkAppN_argsOf e, hfn, substF_mkAppN, show substF θ 0 (.const g us) = .const g us from rfl]
      at hv
    exact stuckC_sound fuel h _ v (by simp) hv
  · cases h

end LcnfProof.Keq
