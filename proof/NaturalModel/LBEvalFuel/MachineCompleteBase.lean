import NaturalModel.LBEvalFuel.MachineSound
import NaturalModel.LBEvalFuel.MachineMono
import NaturalModel.LBEvalFuel.Complete
import NaturalModel.EraseSim2.StepEval
import EraseProof.Test.LBEval

/-!
# Lemmas for the completeness of the environment machine

Inversions of the read-back (`rb w = λ…`, `rb w = mkApps (fix …) …`, …), finality of read-back
values, fuel lifting for `mapp` and the application spine, and the facts about the unfolding of a
fixpoint closure shared with the soundness proof.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift

namespace NaturalModel.LBEvalFuel

/-! ## Read-back values -/

theorem OK.final {lenv : GlobalDeclarations} {w : Val} {v : LBTerm} (hw : OK lenv w)
    (h : LBEval defaultFlags lenv (rb w) v) : v = rb w :=
  EraseProof.Test.LBEval.deterministic h hw.self

theorem mkApps_inj {h1 h2 : LBTerm} {as1 as2 : List LBTerm} (n1 : decompApps h1 = (h1, []))
    (n2 : decompApps h2 = (h2, [])) (e : mkApps h1 as1 = mkApps h2 as2) : h1 = h2 ∧ as1 = as2 := by
  have := congrArg decompApps e
  rw [decompApps_mkApps, decompApps_mkApps, n1, n2] at this
  simpa using this

theorem rb_eq_box {w : Val} (h : rb w = .box) : w = .box := by
  cases w with
  | box => rfl
  | prim => simp [rb] at h
  | lam => simp [rb] at h
  | fix => simp only [rb] at h; exact absurd h (mkApps_ne_of_headOf (by simp [headOf]))
  | ctor => simp only [rb] at h; exact absurd h (mkApps_ne_of_headOf (by simp [headOf]))

theorem rb_eq_lambda {w : Val} {na : BinderName} {b' : LBTerm} (h : rb w = .lambda na b') :
    ∃ b env, w = .lam na b env ∧ b' = substlAt 1 (rbL env) b := by
  cases w with
  | lam na' b env =>
    simp only [rb, LBTerm.lambda.injEq] at h
    exact ⟨b, env, by rw [h.1], h.2.symm⟩
  | box => simp [rb] at h
  | prim => simp [rb] at h
  | fix => simp only [rb] at h; exact absurd h (mkApps_ne_of_headOf (by simp [headOf]))
  | ctor => simp only [rb] at h; exact absurd h (mkApps_ne_of_headOf (by simp [headOf]))

theorem rb_eq_fixApp {w : Val} {mfix : List (@FixDef LBTerm)} {idx : Nat} {argsv : List LBTerm}
    (h : rb w = mkApps (.fix mfix idx) argsv) :
    ∃ defs env args, w = .fix defs idx env args ∧
      mfix = substlAtD defs.length (rbL env) defs ∧ argsv = rbL args := by
  cases w with
  | fix defs idx' env args =>
    simp only [rb] at h
    obtain ⟨h1, h2⟩ := mkApps_inj rfl rfl h
    simp only [LBTerm.fix.injEq] at h1
    obtain ⟨h1, rfl⟩ := h1
    exact ⟨defs, env, args, rfl, h1.symm, h2.symm⟩
  | box => exact absurd h.symm (mkApps_ne_of_headOf (by simp [headOf, rb]))
  | prim => exact absurd h.symm (mkApps_ne_of_headOf (by simp [headOf, rb]))
  | lam => exact absurd h.symm (mkApps_ne_of_headOf (by simp [headOf, rb]))
  | ctor => simp only [rb] at h; exact absurd h (mkApps_ne_of_headOf (by simp [headOf, headOf_mkApps]))

theorem rb_eq_ctorApp {w : Val} {ind : InductiveId} {c : Nat} {args : List LBTerm}
    (h : rb w = mkApps (.construct ind c []) args) :
    ∃ args', w = .ctor ind c args' ∧ args = rbL args' := by
  cases w with
  | ctor ind' c' args' =>
    simp only [rb] at h
    obtain ⟨h1, h2⟩ := mkApps_inj rfl rfl h
    simp only [LBTerm.construct.injEq] at h1
    obtain ⟨rfl, rfl, -⟩ := h1
    exact ⟨args', rfl, h2.symm⟩
  | box => exact absurd h.symm (mkApps_ne_of_headOf (by simp [headOf, rb]))
  | prim => exact absurd h.symm (mkApps_ne_of_headOf (by simp [headOf, rb]))
  | lam => exact absurd h.symm (mkApps_ne_of_headOf (by simp [headOf, rb]))
  | fix => simp only [rb] at h; exact absurd h (mkApps_ne_of_headOf (by simp [headOf, headOf_mkApps]))

/-- Every read-back value is a λ, a fixpoint application, `□`, a constructor application or a
primitive value: the side condition of `appCong` fails on it. -/
theorem rb_classify (w : Val) :
    (isLambdaT (rb w) || isFixApp (rb w) || isBoxT (rb w) || isConstructApp (rb w) ||
      isPrimApp (rb w)) = true := by
  cases w with
  | box => rfl
  | prim => simp [rb, isPrimApp, headOf]
  | lam => rfl
  | fix => simp [rb, isFixApp, headOf_mkApps, headOf, isFixT]
  | ctor => simp [rb, isConstructApp, headOf_mkApps, headOf]

/-! ## Fuel -/

theorem mapp_mono {n m : Nat} {lenv : GlobalDeclarations} {vf va v : Val} (hnm : n ≤ m)
    (h : mapp n lenv vf va = some v) : mapp m lenv vf va = some v := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact (mev_mono_all _).2 _ _ _ _ ih

theorem foldl_mono_le {n m : Nat} {lenv : GlobalDeclarations} (hnm : n ≤ m) :
    ∀ (ws : List Val) (v0 v : Val), ws.foldlM (fun v w => mapp n lenv v w) v0 = some v →
      ws.foldlM (fun v w => mapp m lenv v w) v0 = some v
  | [], _, _, h => h
  | w :: ws, v0, v, h => by
    simp only [List.foldlM_cons] at h ⊢
    obtain ⟨v1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [mapp_mono hnm h1]
    exact foldl_mono_le hnm ws v1 v h2

/-! ## Fixpoint closures -/

theorem fixEnv_ok {lenv : GlobalDeclarations} {defs : List (@FixDef LBTerm)} {idx : Nat}
    {env args : List Val} (h : OK lenv (.fix defs idx env args)) :
    ∀ w ∈ fixEnv defs env, OK lenv w := by
  cases h with
  | fix hD henv hargs hc hself =>
  have hfixc : closedn 0 (.fix (substlAtD defs.length (rbL env) defs) idx) = true :=
    (closedn_mkApps'.mp hc).1
  intro w hw
  simp only [fixEnv, List.mem_append, List.mem_map] at hw
  rcases hw with ⟨i, _, rfl⟩ | hw
  · refine OK.fix hD henv (by simp) ?_ (.atom rfl)
    simpa [rb, rbL, mkApps, closedn] using hfixc
  · exact henv w hw

theorem fix_unfold_eq {lenv : GlobalDeclarations} {defs : List (@FixDef LBTerm)} {idx : Nat}
    {env args : List Val} (h : OK lenv (.fix defs idx env args)) (b : LBTerm) :
    substl (fixSubst (substlAtD defs.length (rbL env) defs)) (substlAt defs.length (rbL env) b) =
      substl (rbL (fixEnv defs env)) b := by
  cases h with
  | fix hD henv hargs hc hself =>
  have hts := allClosed_rbL henv
  have hfixc : closedn 0 (.fix (substlAtD defs.length (rbL env) defs) idx) = true :=
    (closedn_mkApps'.mp hc).1
  have hfs : AllClosed (fixSubst (substlAtD defs.length (rbL env) defs)) := by
    intro x hx
    simp only [fixSubst, List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    simpa [closedn] using hfixc
  rw [rbL_fixEnv]
  have := substl_substlAt hfs (rbL env) b hts
  have hl : (fixSubst (substlAtD defs.length (rbL env) defs)).length = defs.length := by
    simp [fixSubst, length_substlAtD]
  rw [hl] at this
  exact this

theorem cunfoldFix_substlAtD {defs : List (@FixDef LBTerm)} {k idx narg : Nat} {ts : List LBTerm}
    {fn : LBTerm} (h : cunfoldFix (substlAtD k ts defs) idx = some (narg, fn)) :
    ∃ d, defs[idx]? = some d ∧ d.principalArgIdx = narg ∧
      fn = substl (fixSubst (substlAtD k ts defs)) (substlAt k ts d.body) := by
  simp only [cunfoldFix, substlAtD, List.getElem?_map, Option.map_map] at h
  cases hd : defs[idx]? with
  | none => simp [hd] at h
  | some d =>
    simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq, Function.comp_apply] at h
    exact ⟨d, rfl, h.1, by rw [← h.2]; simp [substlAtD]⟩

/-! ## Derivations of applications -/

open NaturalModel.EraseSim2 in
theorem evN_app_inv {lenv : GlobalDeclarations} {s a v : LBTerm} {N : Nat}
    (h : LBEvalN defaultFlags lenv (.app s a) v N) :
    ∃ F n1 A n2, n1 < N ∧ n2 < N ∧ LBEvalN defaultFlags lenv s F n1 ∧
      LBEvalN defaultFlags lenv a A n2 := by
  cases h with
  | box h1 h2 => exact ⟨_, _, _, _, by omega, by omega, h1, h2⟩
  | beta h1 h2 _ => exact ⟨_, _, _, _, by omega, by omega, h1, h2⟩
  | fix _ h1 h2 _ _ => exact ⟨_, _, _, _, by omega, by omega, h1, h2⟩
  | fixValue _ h1 h2 _ _ => exact ⟨_, _, _, _, by omega, by omega, h1, h2⟩
  | fix' _ h1 _ h2 _ => exact ⟨_, _, _, _, by omega, by omega, h1, h2⟩
  | construct _ _ h1 _ h2 => exact ⟨_, _, _, _, by omega, by omega, h1, h2⟩
  | appCong h1 _ h2 => exact ⟨_, _, _, _, by omega, by omega, h1, h2⟩
  | atom h => simp [lbAtom] at h

theorem substlAt_fvar (k : Nat) (x : FVarId) :
    ∀ ts : List LBTerm, substlAt k ts (.fvar x) = .fvar x
  | [] => rfl
  | _ :: ts => substlAt_fvar k x ts

theorem csubstL_map (t : LBTerm) (k : Nat) :
    ∀ as : List LBTerm, csubstL t k as = as.map (csubst t k)
  | [] => rfl
  | a :: as => by simp [csubstL, csubstL_map t k as]

theorem substlAt_construct (k : Nat) (ind : InductiveId) (c : Nat) :
    ∀ (ts : List LBTerm) (args : List LBTerm),
      substlAt k ts (.construct ind c args) = .construct ind c (args.map (substlAt k ts))
  | [], args => by
    have : (substlAt k [] : LBTerm → LBTerm) = id := rfl
    rw [this, List.map_id]; rfl
  | t :: ts, args => by
    rw [substlAt_cons]
    simp only [csubst, csubstL_map]
    rw [substlAt_construct k ind c ts]
    simp [List.map_map, Function.comp_def, substlAt_cons]

end NaturalModel.LBEvalFuel
