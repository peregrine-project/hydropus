import LcnfProof.PassBN.EvalS
import LcnfProof.PassBN.Hub
import LcnfProof.PassB5.Guarded0

/-!
# λ□ to λ□env with realised `Nat` axioms

`lbox_env_correct_nat`: a closed λ□ term that evaluates by substitution to `v`
(`LBEvalS RNatS defaultFlags`) evaluates in λ□env (`PassB.N.EvalEnv`), from the empty environment, to
a value that denotes `v` (`ReprG`, `PassB5/GuardedRepr0.lean`). The hypotheses are syntactic
conditions on the term (`satT`, `wfix`) and on the environment (closed bodies, `LenvWfix`, `SatL`,
`AxNoBody`, `AxResOK`).

The proof is an induction on the evaluation by substitution, for open terms in an environment whose
values denote closed terms (`simG`). It proves two companion statements together with the main one:
for an application spine, and for the arguments of a partial application of a realised axiom, of any
arity.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.LBEvalFuel AsmNat
open LcnfProof.Sim LcnfProof.PassB.N

namespace LcnfProof.LBEnv.G0.N

/-- λ□env with realised `Nat` axioms (`LcnfProof.PassB.N.EvalEnv`). -/
abbrev EvalEnv := @LcnfProof.PassB.N.EvalEnv
/-- `LcnfProof.PassB.N.ApplyV`. -/
abbrev ApplyV := @LcnfProof.PassB.N.ApplyV

/-! ## Application of a value to a list of values -/

/-- `vf` applied to `ws` in order is `v`. -/
inductive ApplyChain (lenv : GlobalDeclarations) : EVal → List EVal → EVal → Prop
  | nil {v : EVal} : ApplyChain lenv v [] v
  | cons {vf w r v : EVal} {ws : List EVal} :
      ApplyV lenv vf w r → ApplyChain lenv r ws v → ApplyChain lenv vf (w :: ws) v

theorem ApplyChain.snoc {lenv : GlobalDeclarations} {vf r v w : EVal} :
    ∀ {ws : List EVal}, ApplyChain lenv vf ws r → ApplyV lenv r w v →
      ApplyChain lenv vf (ws ++ [w]) v
  | [], .nil, h => .cons h .nil
  | _ :: _, .cons h1 h2, h => .cons h1 (ApplyChain.snoc h2 h)

theorem ApplyChain.split {lenv : GlobalDeclarations} {w : EVal} :
    ∀ {vf v : EVal} {ws : List EVal}, ApplyChain lenv vf (ws ++ [w]) v →
      ∃ r, ApplyChain lenv vf ws r ∧ ApplyV lenv r w v
  | _, _, [], .cons h .nil => ⟨_, .nil, h⟩
  | _, _, _ :: _, .cons h1 h2 => by
    obtain ⟨r, hc, ha⟩ := ApplyChain.split h2
    exact ⟨r, .cons h1 hc, ha⟩

theorem evalEnv_inv_lambda {lenv : GlobalDeclarations} {ρ : List EVal} {na : BinderName}
    {b : LBTerm} {v : EVal} (h : EvalEnv lenv ρ (.lambda na b) v) : v = .clos ρ na b := by
  cases h; rfl

/-- A closure whose body begins with `ws.length` more λs, applied to `ws`: the closure of the body
after them, in the environment extended by `ws` (the last at index 0). -/
theorem chainLam {lenv : GlobalDeclarations} {na : BinderName} {B : LBTerm} :
    ∀ (ws E : List EVal) (x : BinderName) (b : LBTerm) (r : EVal), ws ≠ [] →
      LamPrefix ws.length (.lambda x b) na B → ApplyChain lenv (.clos E x b) ws r →
      r = .clos (ws.reverse ++ E) na B
  | [], _, _, _, _, hne, _, _ => absurd rfl hne
  | [w], E, x, b, r, _, hp, hc => by
    cases hp with
    | succ hp' =>
      cases hp'
      cases hc with
      | cons h1 h2 =>
        cases h2
        cases h1 with
        | clos _ d => rw [evalEnv_inv_lambda d]; rfl
  | w :: w2 :: rest, E, x, b, r, _, hp, hc => by
    cases hp with
    | succ hp' =>
      cases hp' with
      | succ hp'' =>
        rename_i x' b''
        cases hc with
        | cons h1 h2 =>
          cases h1 with
          | clos _ d =>
            rw [evalEnv_inv_lambda d] at h2
            have := chainLam (w2 :: rest) (w :: E) x' b'' r (by simp) (.succ hp'') h2
            rw [this]
            simp

/-! ## The representation -/


/-! ## Finality under `LBEval defaultFlags` -/

/-- `t` evaluates (guarded) only to itself. -/
def FinalG (lenv : GlobalDeclarations) (t : LBTerm) : Prop :=
  ∀ t', LBEvalS RNatS defaultFlags lenv t t' → t' = t

theorem headOf_mkApps_fix {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} :
    headOf (mkApps (.fix mfix idx) as) = .fix mfix idx := by
  rw [headOf_mkApps]; rfl

theorem mkApps_fix_ne {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} {t : LBTerm}
    (ht : headOf t ≠ .fix mfix idx) : mkApps (.fix mfix idx) as ≠ t := by
  intro e
  have := congrArg headOf e
  rw [headOf_mkApps_fix] at this
  exact ht this.symm

theorem finalG_app_ctor {lenv : GlobalDeclarations} {h a : LBTerm}
    (hh : isConstructApp h = true) (fh : FinalG lenv h) (fa : FinalG lenv a) :
    FinalG lenv (.app h a) := by
  intro t' hev
  cases hev with
  | box h1 _ => cases fh _ h1; simp [isConstructApp, headOf] at hh
  | beta h1 _ _ => cases fh _ h1; simp [isConstructApp, headOf] at hh
  | fix _ h1 =>
    have := fh _ h1
    rw [← this] at hh
    simp [isConstructApp, headOf_mkApps_fix] at hh
  | fixValue _ h1 =>
    have := fh _ h1
    rw [← this] at hh
    simp [isConstructApp, headOf_mkApps_fix] at hh
  | fix' h0 => simp [defaultFlags] at h0
  | construct _ _ h3 _ h5 => rw [fh _ h3, fa _ h5]
  | appCong h1 h2 h3 =>
    cases fh _ h1
    simp [hh] at h2
  | atom h0 => simp [lbAtom] at h0
  | axPartial h1 =>
    have e := fh _ h1
    rw [← e] at hh
    simp [isConstructApp, headOf_mkApps, headOf] at hh
  | axFull h1 =>
    have e := fh _ h1
    rw [← e] at hh
    simp [isConstructApp, headOf_mkApps, headOf] at hh

theorem finalG_mkApps_ctor {lenv : GlobalDeclarations} :
    ∀ {h : LBTerm} {ts : List LBTerm}, isConstructApp h = true → FinalG lenv h →
      (∀ t ∈ ts, FinalG lenv t) → FinalG lenv (mkApps h ts)
  | _, [], _, fh, _ => fh
  | _, a :: as, hh, fh, fa =>
    finalG_mkApps_ctor (h := .app _ a) (ts := as) hh
      (finalG_app_ctor hh fh (fa a List.mem_cons_self))
      (fun t ht => fa t (List.mem_cons_of_mem _ ht))

theorem finalG_mkApps_fix {lenv : GlobalDeclarations} {mfix : List (@FixDef LBTerm)} {idx narg : Nat}
    {fn : LBTerm} (hcu : cunfoldFix mfix idx = some (narg, fn)) :
    ∀ (as : List LBTerm), as.length ≤ narg → (∀ t ∈ as, FinalG lenv t) →
      FinalG lenv (mkApps (.fix mfix idx) as) := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro _ _ t' hev
    cases hev with
    | atom => rfl
  | append_singleton as a ih =>
    intro hlen hfa t' hev
    have fh := ih (by simp at hlen; omega) (fun t ht => hfa t (List.mem_append_left _ ht))
    have fa := hfa a (by simp)
    rw [mkApps_append_single] at hev ⊢
    cases hev with
    | box h1 _ => exact absurd (fh _ h1) (mkApps_fix_ne (by simp [headOf])).symm
    | beta h1 _ _ => exact absurd (fh _ h1) (mkApps_fix_ne (by simp [headOf])).symm
    | fix _ h1 _ h4 =>
      have e := fh _ h1
      obtain ⟨rfl, rfl, rfl⟩ := EraseProof.Test.LBEval.mkApps_fix_inj e
      rw [hcu] at h4
      simp only [Option.some.injEq, Prod.mk.injEq] at h4
      simp at hlen
      omega
    | fixValue _ h1 h2 =>
      rw [fh _ h1, fa _ h2]
    | fix' h0 => simp [defaultFlags] at h0
    | construct _ _ h3 =>
      exact absurd (fh _ h3) (mkApps_ctor_ne (by rw [headOf_mkApps_fix]; simp))
    | appCong h1 h2 =>
      cases fh _ h1
      simp [defaultFlags, isFixApp, headOf_mkApps_fix, isFixT] at h2
    | atom h0 => simp [lbAtom] at h0
    | axPartial h1 =>
      exact absurd (fh _ h1).symm (mkApps_fix_ne (by rw [headOf_mkApps]; simp [headOf]))
    | axFull h1 =>
      exact absurd (fh _ h1).symm (mkApps_fix_ne (by rw [headOf_mkApps]; simp [headOf]))

theorem cunfoldFix_substlAtD_of {k : Nat} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)}
    {idx : Nat} {d : @FixDef LBTerm} (hd : mfix[idx]? = some d) :
    ∃ fn, cunfoldFix (substlAtD k ts mfix) idx = some (d.principalArgIdx, fn) := by
  unfold cunfoldFix substlAtD
  rw [List.getElem?_map, hd]
  exact ⟨_, rfl⟩

/-- A represented term evaluates (guarded) only to itself. -/
theorem ReprG_finalD {lenv : GlobalDeclarations} {v : EVal} {t : LBTerm} (h : ReprG v t) :
    FinalG lenv t := by
  induction h using ReprG.ind with
  | box => intro t' hev; cases hev with
    | atom => rfl
  | prim => intro t' hev; cases hev with
    | prim => rfl
    | atom => rfl
  | clos => intro t' hev; cases hev with
    | atom => rfl
  | cfix => intro t' hev; cases hev with
    | atom => rfl
  | fixApp _ _ _ h₄ _ _ h₇ _ _ ih₈ =>
    obtain ⟨fn, hcu⟩ := cunfoldFix_substlAtD_of (k := _) (ts := _) h₄
    refine finalG_mkApps_fix hcu _ (by rw [← forall₂_length ih₈]; exact h₇) ?_
    intro t ht
    obtain ⟨_, _, _, h1⟩ := forall₂_mem_right ih₈ t ht
    exact h1
  | con h₁ ih =>
    refine finalG_mkApps_ctor (by simp [isConstructApp, headOf]) ?_ ?_
    · intro t' hev
      cases hev with
      | atom => rfl
    · intro t ht
      obtain ⟨_, _, _, h1⟩ := forall₂_mem_right ih t ht
      exact h1

/-! ## Inversions -/


theorem flagG_block {P : Prop} (h : defaultFlags.with_constructor_as_block = true) : P :=
  absurd h (by simp [defaultFlags])

theorem flagG_unguard {P : Prop} (h : defaultFlags.with_guarded_fix = false) : P :=
  absurd h (by simp [defaultFlags])

theorem list_nil_or_snoc {α : Type} (l : List α) : l = [] ∨ ∃ L b, l = L ++ [b] := by
  rcases l.eq_nil_or_concat with h | ⟨L, b, h⟩
  · exact .inl h
  · exact .inr ⟨L, b, by rw [h, List.concat_eq_append]⟩

theorem LamPrefix.succ_cases {k : Nat} {body B : LBTerm} {na : BinderName}
    (h : LamPrefix (k + 1) body na B) : ∃ x b, body = .lambda x b ∧ LamPrefix k b na B := by
  cases h with
  | succ h' => exact ⟨_, _, rfl, h'⟩

theorem LamPrefix.zero_cases {body B : LBTerm} {na : BinderName}
    (h : LamPrefix 0 body na B) : body = .lambda na B := by
  cases h; rfl

theorem forall₂_snoc_inv {α β : Type} {R : α → β → Prop} {b : β} :
    ∀ {bs : List β} {as : List α}, List.Forall₂ R as (bs ++ [b]) →
      ∃ as' a, as = as' ++ [a] ∧ List.Forall₂ R as' bs ∧ R a b
  | [], _, .cons h .nil => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, .cons h hs => by
    obtain ⟨as', a, rfl, h1, h2⟩ := forall₂_snoc_inv hs
    exact ⟨_ :: as', a, rfl, .cons h h1, h2⟩

/-! ## Near-spines under substitution -/

theorem encLit_substlAt {na : BinderName} {b : LBTerm} {x : Nat}
    (h : encLit? (.lambda na b) = some x) (ts : List LBTerm) :
    encLit? (.lambda na (substlAt 1 ts b)) = some x := by
  cases na with
  | anon => simp [encLit?] at h
  | named s =>
    simp only [encLit?] at h ⊢
    split at h
    · split at h
      · rename_i d ds hs
        rw [substlAt_spine hs]
        simp [hs, *]
      · cases h
    · cases h

theorem nearSpine_closed : ∀ {t : LBTerm}, nearSpine t = true → closedn 0 t = false
  | .bvar 0, _ => by simp [closedn]
  | .app f (.prim _), h => by
    simp only [nearSpine] at h
    simp [closedn, nearSpine_closed h]
  | .app f (.bvar (_ + 1)), h => by
    simp only [nearSpine] at h
    simp [closedn, nearSpine_closed h]

theorem spine_nearSpine : ∀ {t : LBTerm} {ds : List Nat}, spine t = some ds → nearSpine t = true
  | .bvar 0, _, _ => rfl
  | .app f a, ds, h => by
    simp only [spine] at h
    split at h
    · rename_i ds' d hf ha
      cases a <;> simp [primVal?] at ha
      simp [nearSpine, spine_nearSpine hf]
    · cases h

theorem nearSpine_csubst_back {u : LBTerm} {k : Nat} (hu : closedn 0 u = true) (hk : 1 ≤ k) :
    ∀ {b : LBTerm}, nearSpine (csubst u k b) = true → nearSpine b = true
  | .bvar n, h => by
    simp only [csubst] at h
    split at h
    · rw [nearSpine_closed h] at hu; cases hu
    · split at h
      · rename_i h1 h2
        cases hn : n - 1 with
        | zero => omega
        | succ m => rw [hn] at h; simp [nearSpine] at h
      · cases n with
        | zero => rfl
        | succ m => simp [nearSpine] at h
  | .app f a, h => by
    simp only [csubst] at h
    have key : ∀ {a' : LBTerm}, nearSpine (.app (csubst u k f) a') = true →
        nearSpine (csubst u k f) = true := by
      intro a' h'
      match a', h' with
      | .prim _, h' => simpa [nearSpine] using h'
      | .bvar (_ + 1), h' => simpa [nearSpine] using h'
    have hf := nearSpine_csubst_back hu hk (key h)
    cases a with
    | prim p => simp [nearSpine, hf]
    | bvar n =>
      cases n with
      | zero =>
        simp only [csubst] at h
        have : ¬ k = 0 := by omega
        simp [this, nearSpine] at h
      | succ m => simp [nearSpine, hf]
    | _ => simp [csubst, nearSpine] at h

theorem nearSpine_substlAt_back : ∀ (ts : List LBTerm) {b : LBTerm}, AllClosed ts →
    nearSpine (substlAt 1 ts b) = true → nearSpine b = true
  | [], _, _, h => h
  | t :: ts, b, hts, h => by
    simp only [substlAt, List.foldl_cons] at h
    have h1 := nearSpine_substlAt_back ts (fun x hx => hts x (List.mem_cons_of_mem _ hx)) h
    exact nearSpine_csubst_back (hts t List.mem_cons_self) (le_refl 1) h1


/-! ## Realised axioms in `LBEvalS RNatS` -/

/-- The constants of the operations have no body in `lenv`. -/
def AxNoBody (lenv : GlobalDeclarations) : Prop :=
  ∀ c, (natOpOf c).isSome = true → ∀ d, lookupConst lenv c = some d → d.cst_body = none

/-- The results of the realised axioms of `lenv` have their constructors (`ResOK`). -/
def AxResOK (lenv : GlobalDeclarations) : Prop :=
  ∀ c op, lookupConst lenv c = some ⟨none⟩ → natOpOf c = some op →
    ∀ xs : List Nat, xs.length = op.ar → ResOK lenv (op.f xs)

theorem RNatS_inv {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (h : RNatS c = some (ar, g)) : ∃ op, natOpOf c = some op ∧ op.ar = ar ∧ g = gS op := by
  unfold RNatS at h
  rw [show natOps.find? (fun op => toKername op.name == c) = natOpOf c from rfl] at h
  cases hf : natOpOf c with
  | none => rw [hf] at h; cases h
  | some op =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨op, rfl, h.1, h.2.symm⟩

theorem axAr_of {c : Kername} {op : NatOp} (h : natOpOf c = some op) : axAr c = op.ar := by
  simp [axAr, h]

/-- A realised axiom evaluates only to itself. -/
theorem evalS_const {fl : WcbvFlags} {lenv : GlobalDeclarations} (hax : AxNoBody lenv)
    {c : Kername} {v : LBTerm} (hn : (natOpOf c).isSome = true)
    (h : LBEvalS RNatS fl lenv (.const c) v) : v = .const c ∧ lookupConst lenv c = some ⟨none⟩ := by
  cases h with
  | delta h1 h2 _ => rw [hax c hn _ h1] at h2; cases h2
  | axConst h1 => exact ⟨rfl, h1⟩
  | atom h0 => simp [lbAtom] at h0

theorem natOpOf_isSome_of_RNatS {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (h : RNatS c = some (ar, g)) : (natOpOf c).isSome = true := by
  obtain ⟨op, hop, -⟩ := RNatS_inv h
  simp [hop]

theorem RNatS_of_natOpOf {c : Kername} {op : NatOp} (h : natOpOf c = some op) :
    RNatS c = some (op.ar, gS op) := by
  unfold RNatS
  rw [show natOps.find? (fun op => toKername op.name == c) = natOpOf c from rfl, h]
  rfl

/-- A realised axiom applied to fewer arguments than its arity evaluates to its application to
their values. -/
theorem evalS_partial {fl : WcbvFlags} {lenv : GlobalDeclarations} (hax : AxNoBody lenv)
    {c : Kername} {op : NatOp} (hop : natOpOf c = some op) (as : List LBTerm) :
    ∀ {v : LBTerm}, as.length < op.ar → LBEvalS RNatS fl lenv (mkApps (.const c) as) v →
      ∃ vs, v = mkApps (.const c) vs ∧ List.Forall₂ (LBEvalS RNatS fl lenv) as vs ∧
        lookupConst lenv c = some ⟨none⟩ := by
  have hn : (natOpOf c).isSome = true := by simp [hop]
  induction as using List.reverseRecOn with
  | nil =>
    intro v _ h
    obtain ⟨rfl, hl⟩ := evalS_const hax hn h
    exact ⟨[], rfl, .nil, hl⟩
  | append_singleton as a ih =>
    intro v hlt h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlt
    have ih' : ∀ {w : LBTerm}, LBEvalS RNatS fl lenv (mkApps (.const c) as) w →
        headOf w = .const c := fun hw => by
      obtain ⟨vs, rfl, -⟩ := ih (by omega) hw
      rw [headOf_mkApps]; rfl
    rw [mkApps_append_single] at h
    cases h with
    | box h1 _ => cases ih' h1
    | beta h1 => cases ih' h1
    | fix _ h1 => have := ih' h1; rw [headOf_mkApps] at this; cases this
    | fixValue _ h1 => have := ih' h1; rw [headOf_mkApps] at this; cases this
    | fix' _ h1 => cases ih' h1
    | construct _ _ h1 => have := ih' h1; rw [headOf_mkApps] at this; cases this
    | appCong h1 h2 _ =>
      obtain ⟨vs, rfl, -, hl⟩ := ih (by omega) h1
      have := AsmNat.isRAxApp_mkApps (vs := vs) hl (RNatS_of_natOpOf hop)
      simp [this] at h2
    | axPartial h1 hl' hR' hlt' ha =>
      obtain ⟨vs, e, hvs, hl⟩ := ih (by omega) h1
      obtain ⟨rfl, rfl⟩ := mkApps_const_inj e
      exact ⟨_, rfl, forall₂_append hvs (.cons ha .nil), hl⟩
    | axFull h1 hl' hR' hlen =>
      obtain ⟨vs, e, hvs, hl⟩ := ih (by omega) h1
      obtain ⟨rfl, rfl⟩ := mkApps_const_inj e
      have := forall₂_length hvs
      obtain ⟨op', hop', har', -⟩ := RNatS_inv hR'
      rw [hop] at hop'; cases hop'
      omega
    | atom h0 => simp [lbAtom] at h0

/-- Substitution in an application spine of a constant. -/
theorem substl_spine (ts : List LBTerm) (c : Kername) (as : List LBTerm) :
    substl ts (mkApps (.const c) as) = mkApps (.const c) (as.map (substl ts)) := by
  induction as using List.reverseRecOn with
  | nil => exact substl_const' _ _
  | append_singleton as a ih =>
    rw [mkApps_append_single, substl_app', ih, List.map_append, List.map_singleton,
      mkApps_append_single]

/-- `evalS_partial` on a substitution instance. -/
theorem evalS_partial_substl {fl : WcbvFlags} {lenv : GlobalDeclarations} (hax : AxNoBody lenv)
    {c : Kername} {op : NatOp} {ts as : List LBTerm} {v : LBTerm} (hop : natOpOf c = some op)
    (hlt : as.length < op.ar) (h : LBEvalS RNatS fl lenv (substl ts (mkApps (.const c) as)) v) :
    ∃ vs, v = mkApps (.const c) vs ∧ vs.length = as.length ∧
      lookupConst lenv c = some ⟨none⟩ := by
  rw [substl_spine] at h
  obtain ⟨vs, e, hvs, hl⟩ := evalS_partial hax hop _ (by simpa using hlt) h
  exact ⟨vs, e, by rw [← forall₂_length hvs, List.length_map], hl⟩

/-- A represented term is not headed by a constant. -/
theorem ReprG.not_const {v : EVal} {c : Kername} {vs : List LBTerm}
    (h : ReprG v (mkApps (.const c) vs)) : False := by
  generalize e : mkApps (.const c) vs = t at h
  have hh := congrArg headOf e
  rw [headOf_mkApps] at hh
  cases h with
  | box => simp [headOf] at hh
  | prim => simp [headOf] at hh
  | clos => simp [headOf] at hh
  | cfix => simp [headOf] at hh
  | fixApp => rw [headOf_mkApps] at hh; simp [headOf] at hh
  | con => rw [headOf_mkApps] at hh; simp [headOf] at hh

theorem satV_mem {ρ : List EVal} {i : Nat} {w : EVal} (h : ∀ v ∈ ρ, SatV v) (hw : ρ[i]? = some w) :
    SatV w :=
  h w (List.mem_of_getElem? hw)

theorem satV_con_inv {ind : InductiveId} {c : Nat} {vs : List EVal} (h : SatV (.con ind c vs)) :
    ∀ v ∈ vs, SatV v := by
  cases h with
  | con h => exact h

theorem satT_lamPrefix : ∀ {k : Nat} {b B : LBTerm} {na : BinderName}, LamPrefix k b na B →
    satT b = true → satT (.lambda na B) = true
  | _, _, _, _, .zero, h => h
  | _, _, _, _, .succ hp, h => by
    simp only [satT, Bool.and_eq_true] at h
    exact satT_lamPrefix hp h.2

theorem satV_fixEnv {ρ : List EVal} {mfix : List (@FixDef LBTerm)} (hρ : ∀ v ∈ ρ, SatV v)
    (hd : satD mfix = true) : ∀ v ∈ fixEnv mfix ρ, SatV v := by
  intro v hv
  unfold fixEnv at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact .cfix hρ hd
  · exact hρ v hv

/-- `decV` of a closure whose body is a `λ`. -/
theorem decV_clos_lambda {ρ : List EVal} {x na : BinderName} {b : LBTerm} :
    decV (.clos ρ x (.lambda na b)) = none := by
  cases x with
  | anon => simp [decV, encLit?]
  | named s =>
    simp only [decV, encLit?]
    split <;> simp [spine]

theorem decS_mkApps_ne {h : LBTerm} : ∀ {as : List LBTerm}, as ≠ [] → decS (mkApps h as) = none := by
  intro as hne
  rcases list_nil_or_snoc as with rfl | ⟨as', a, rfl⟩
  · exact absurd rfl hne
  · rw [mkApps_append_single]; rfl

theorem decS_ctor {i : InductiveId} {c : Nat} (ts : List LBTerm) :
    decS (mkApps (.construct i c []) ts) = none := by
  rcases list_nil_or_snoc ts with rfl | ⟨ts', a, rfl⟩
  · rfl
  · exact decS_mkApps_ne (by simp)

theorem encLit_back {ρ : List EVal} {ts : List LBTerm} {na : BinderName} {b : LBTerm} {x : Nat}
    (hρts : List.Forall₂ ReprG ρ ts) (hsat : satT (.lambda na b) = true)
    (hd : encLit? (.lambda na (substlAt 1 ts b)) = some x) : encLit? (.lambda na b) = some x := by
  simp only [satT, Bool.and_eq_true] at hsat
  cases na with
  | anon => simp [encLit?] at hd
  | named s =>
    by_cases hsl : s = "limbs"
    · subst hsl
      have hok := hsat.1
      simp only [encLit?, ↓reduceIte] at hd ⊢
      cases hsp : spine (substlAt 1 ts b) with
      | none => rw [hsp] at hd; simp at hd
      | some ds =>
        have hns := nearSpine_substlAt_back ts (allClosed_of_reprG hρts) (spine_nearSpine hsp)
        simp only [limbsOK, bne_self_eq_false, Bool.false_or, Bool.or_eq_true,
          Bool.not_eq_true'] at hok
        rcases hok with hok | hok
        · rw [hns] at hok; cases hok
        · obtain ⟨ds', hds'⟩ := Option.isSome_iff_exists.mp hok
          rw [substlAt_spine hds'] at hd
          exact hd
    · simp [encLit?, hsl] at hd

/-- The λ□env value of a strict encoding is that number. -/
theorem decV_of_decS {v : EVal} {t : LBTerm} {x : Nat} (hr : ReprG v t) (hs : SatV v)
    (hd : decS t = some x) : decV v = some x := by
  cases hr with
  | box => simp [decS] at hd
  | prim p =>
    obtain ⟨tg, b⟩ := p
    cases tg
    simpa [decS, decV] using hd
  | clos hρts _ _ =>
    cases hs with
    | clos _ hsat => exact encLit_back hρts hsat hd
  | cfix => simp [decS] at hd
  | fixApp _ _ _ _ _ hpos _ hws =>
    have hl := forall₂_length hws
    rw [decS_mkApps_ne (by intro h; rw [h] at hl; simp only [List.length_nil] at hl; omega)] at hd
    cases hd
  | con => rw [decS_ctor] at hd; cases hd

/-! ## The simulation statements -/

/-- The simulation for a guarded evaluation `t ⇓ v` from a term that satisfies `satT`, in an
environment of values that satisfy `SatV`. -/
def PG (lenv : GlobalDeclarations) (t v : LBTerm) : Prop :=
  ∀ (ρ : List EVal) (ts : List LBTerm) (e : LBTerm), List.Forall₂ ReprG ρ ts →
    (∀ w ∈ ρ, SatV w) → closedn ρ.length e = true → wfix e = true → satT e = true →
    t = substl ts e → ∃ rv, EvalEnv lenv ρ e rv ∧ ReprG rv v ∧ SatV rv

/-- The simulation for an application spine `mkApps s tas ⇓ v`. -/
def SG (lenv : GlobalDeclarations) (t v : LBTerm) : Prop :=
  ∀ (ρ : List EVal) (ts : List LBTerm) (e : LBTerm) (ws : List EVal) (tas : List LBTerm),
    List.Forall₂ ReprG ρ ts → (∀ w ∈ ρ, SatV w) → closedn ρ.length e = true → wfix e = true →
    satT e = true → List.Forall₂ ReprG ws tas → (∀ w ∈ ws, SatV w) → tas ≠ [] →
    t = mkApps (substl ts e) tas →
    ∃ vf rv, EvalEnv lenv ρ e vf ∧ ApplyChain lenv vf ws rv ∧ ReprG rv v ∧ SatV rv

/-- The arguments of a partial application of a realised axiom: they evaluate to values that denote
the arguments of the λ□ value. -/
def PH (lenv : GlobalDeclarations) (t v : LBTerm) : Prop :=
  ∀ (ρ : List EVal) (ts : List LBTerm) (c : Kername) (as : List LBTerm),
    (natOpOf c).isSome = true → as.length < axAr c → List.Forall₂ ReprG ρ ts →
    (∀ w ∈ ρ, SatV w) → closedn ρ.length (mkApps (.const c) as) = true →
    wfix (mkApps (.const c) as) = true → (∀ a ∈ as, satT a = true) →
    t = substl ts (mkApps (.const c) as) →
    ∃ vs ws, v = mkApps (.const c) vs ∧ List.Forall₂ (EvalEnv lenv ρ) as ws ∧
      List.Forall₂ ReprG ws vs ∧ ∀ w ∈ ws, SatV w

/-- `PH` holds of a term that is neither a constant nor an application. -/
theorem PH_of_ne {lenv : GlobalDeclarations} {t v : LBTerm} (h1 : ∀ c, t ≠ .const c)
    (h2 : ∀ f a, t ≠ .app f a) : PH lenv t v := by
  intro ρ ts c as _ _ _ _ _ _ _ heq
  rcases list_nil_or_snoc as with rfl | ⟨as', a, rfl⟩
  · exact absurd (heq.trans (substl_const' _ _)) (h1 c)
  · rw [mkApps_append_single, substl_app'] at heq
    exact absurd heq (h2 _ _)

/-- Arguments that evaluate to encodings of numbers give the judgement `NatArgs` of the spine. -/
theorem natArgs_mkApps {lenv : GlobalDeclarations} {ρ : List EVal} {c : Kername} {op : NatOp}
    (hl : lookupConst lenv c = some ⟨none⟩) (hop : natOpOf c = some op) (as : List LBTerm) :
    ∀ {ws : List EVal} {vs : List LBTerm} {xs : List Nat}, List.Forall₂ (EvalEnv lenv ρ) as ws →
      List.Forall₂ ReprG ws vs → (∀ w ∈ ws, SatV w) → vs.mapM decS = some xs →
      NatArgs lenv ρ (mkApps (.const c) as) op xs := by
  induction as using List.reverseRecOn with
  | nil =>
    intro ws vs xs h1 h2 _ hx
    cases h1; cases h2; cases hx
    exact .head hl hop
  | append_singleton as a ih =>
    intro ws vs xs h1 h2 hs hx
    obtain ⟨ws', w, rfl, h1', ha⟩ := forall₂_snoc_inv h1.flip
    obtain ⟨vs', v, rfl, h2', hr⟩ := forall₂_snoc_inv h2.flip
    simp only [List.mapM_append, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨ys, hys, zs, ⟨x, hx, _, rfl, rfl⟩, rfl⟩ := hx
    rw [mkApps_append_single]
    exact .arg (ih h1'.flip h2'.flip (fun u hu => hs u (by simp [hu])) hys) ha
      (decV_of_decS hr (hs w (by simp)) hx)

/-! ## The simulation steps -/

theorem bvar_caseG {lenv : GlobalDeclarations} {ρ : List EVal} {ts : List LBTerm} {i : Nat}
    {t v : LBTerm} (hr : List.Forall₂ ReprG ρ ts) (hsρ : ∀ w ∈ ρ, SatV w)
    (hc : closedn ρ.length (.bvar i) = true)
    (hev : LBEvalS RNatS defaultFlags lenv t v) (heq : t = substl ts (.bvar i)) :
    ∃ rv, EvalEnv lenv ρ (.bvar i) rv ∧ ReprG rv v ∧ SatV rv := by
  simp only [closedn, decide_eq_true_eq] at hc
  obtain ⟨w, hw⟩ : ∃ w, ρ[i]? = some w := ⟨ρ[i], List.getElem?_eq_getElem hc⟩
  obtain ⟨u, hu, hwu⟩ := forall₂_getElem? hr hw
  rw [substl_bvar ts i u (allClosed_of_reprG hr) hu] at heq
  subst heq
  rw [ReprG_finalD hwu _ hev]
  exact ⟨w, .bvar hw, hwu, satV_mem hsρ hw⟩

/-- The head of a rule whose head value is not a realised-axiom spine is not a realised axiom. -/
theorem head_not_ax {lenv : GlobalDeclarations} (hax : AxNoBody lenv) {ts : List LBTerm}
    {ef F f' : LBTerm} (hF : LBEvalS RNatS defaultFlags lenv F f')
    (hf' : AsmNat.isRAxApp RNatS lenv f' = false) (h1 : F = substl ts ef)
    {k : Nat} (hH : satS k ef = true) : satT ef = true := by
  rcases satS_cases hH with h | ⟨c, as, rfl, hn, hlt, -, -⟩
  · exact h
  · subst h1
    obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp hn
    rw [axAr_of hop] at hlt
    obtain ⟨vs, rfl, -, hl⟩ := evalS_partial_substl hax hop hlt hF
    rw [AsmNat.isRAxApp_mkApps hl (RNatS_of_natOpOf hop)] at hf'
    cases hf'

/-- A rule whose conclusion is an application `app F a ⇓ res`, with the premises `F ⇓ f'` (a value
that is not a realised-axiom spine) and `a ⇓ a'`, reduced to the application of the values. -/
theorem app_both {lenv : GlobalDeclarations} (hax : AxNoBody lenv) {F a f' a' res : LBTerm}
    (hder : LBEvalS RNatS defaultFlags lenv (.app F a) res)
    (hF : LBEvalS RNatS defaultFlags lenv F f') (hf' : AsmNat.isRAxApp RNatS lenv f' = false)
    (ha : LBEvalS RNatS defaultFlags lenv a a')
    (ihF : PG lenv F f' ∧ SG lenv F f') (iha : PG lenv a a')
    (step : ∀ rF wa, ReprG rF f' → SatV rF → ReprG wa a' → SatV wa →
      ∃ rv, ApplyV lenv rF wa rv ∧ ReprG rv res ∧ SatV rv) :
    PG lenv (.app F a) res ∧ SG lenv (.app F a) res ∧ PH lenv (.app F a) res := by
  refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
    fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
    fun ρ ts c as hn hlt hr hsρ hc hw hs heq => ?_⟩
  · cases e with
    | bvar i => exact bvar_caseG hr hsρ hc hder heq
    | app ef ea =>
      substl_shape at heq
      injection heq with h1 h2
      simp only [closedn, Bool.and_eq_true] at hc
      simp only [wfix, Bool.and_eq_true] at hw
      simp only [satT, Bool.and_eq_true] at hs
      have hsf := head_not_ax hax hF hf' h1 hs.1
      obtain ⟨rF, d1, r1, s1⟩ := ihF.1 ρ ts ef hr hsρ hc.1 hw.1 hsf h1
      obtain ⟨wa, d2, r2, s2⟩ := iha ρ ts ea hr hsρ hc.2 hw.2 hs.2 h2
      obtain ⟨rv, ap, r, s⟩ := step rF wa r1 s1 r2 s2
      exact ⟨rv, .app d1 d2 ap, r, s⟩
    | _ => substl_shape at heq; cases heq
  · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
    · exact absurd h hne
    obtain ⟨ws', wa, rfl, hws', hwa⟩ := forall₂_snoc_inv hws
    rw [mkApps_append_single] at heq
    injection heq with h1 h2
    subst h2
    have ha' := ReprG_finalD hwa _ ha
    subst ha'
    have hswa : SatV wa := hsws wa (by simp)
    have hsws' : ∀ w ∈ ws', SatV w := fun w hw' => hsws w (by simp [hw'])
    obtain ⟨vf, rF, d1, ch, r1, s1⟩ : ∃ vf rF, EvalEnv lenv ρ e vf ∧ ApplyChain lenv vf ws' rF ∧
        ReprG rF f' ∧ SatV rF := by
      rcases list_nil_or_snoc tas' with h' | ⟨tas'', ta', rfl⟩
      · subst h'
        cases hws'
        obtain ⟨rF, d1, r1, s1⟩ := ihF.1 ρ ts e hr hsρ hc hw hs h1
        exact ⟨rF, rF, d1, .nil, r1, s1⟩
      · exact ihF.2 ρ ts e ws' _ hr hsρ hc hw hs hws' hsws' (by simp) h1
    obtain ⟨rv, ap, r, s⟩ := step rF wa r1 s1 hwa hswa
    exact ⟨vf, rv, d1, ch.snoc ap, r, s⟩
  · rcases list_nil_or_snoc as with rfl | ⟨as', a1, rfl⟩
    · cases heq.trans (substl_const' _ _)
    rw [mkApps_append_single, substl_app'] at heq
    injection heq with h1 h2
    subst h1
    obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp hn
    rw [axAr_of hop, List.length_append, List.length_singleton] at hlt
    obtain ⟨vs, rfl, -, hl⟩ := evalS_partial_substl hax hop (Nat.lt_of_succ_lt hlt) hF
    rw [AsmNat.isRAxApp_mkApps hl (RNatS_of_natOpOf hop)] at hf'
    cases hf'

/-- β: the closure of the head applied to the value of the argument. -/
theorem apply_betaG {lenv : GlobalDeclarations} {vf wa : EVal} {na : BinderName}
    {b a' res : LBTerm} (hf : ReprG vf (.lambda na b)) (hsf : SatV vf) (ha : ReprG wa a')
    (hsa : SatV wa) (hne : encLit? (.lambda na b) = none) (ih : PG lenv (csubst a' 0 b) res) :
    ∃ rv, ApplyV lenv vf wa rv ∧ ReprG rv res ∧ SatV rv := by
  obtain ⟨ρ', ts', b0, rfl, hr', hb0, hw0, rfl⟩ := hf.inv_lambda
  cases hsf with
  | clos hsρ' hsat =>
    have hg : AllClosed [a'] := fun t ht => by
      rw [List.mem_singleton.mp ht]; exact ha.closed
    simp only [satT, Bool.and_eq_true] at hsat
    obtain ⟨rv, d, r, s⟩ := ih (wa :: ρ') (a' :: ts') b0 (.cons ha hr')
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hsa
        · exact hsρ' w hw)
      (by simpa using hb0) hw0 hsat.2
      (substl_substlAt hg ts' b0 (allClosed_of_reprG hr'))
    have hd : decV (.clos ρ' na b0) = none := by
      simp only [decV]
      cases hx : encLit? (.lambda na b0) with
      | none => rfl
      | some x =>
        rw [encLit_substlAt hx ts'] at hne
        cases hne
    exact ⟨rv, .clos hd d, r, s⟩

theorem fixEnv_reprG {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)}
    (hr : List.Forall₂ ReprG ρ ts) (hd : closednD (ρ.length + mfix.length) mfix = true)
    (hw : wfixD mfix = true) :
    List.Forall₂ ReprG (fixEnv mfix ρ) (fixSubst (substlAtD mfix.length ts mfix) ++ ts) := by
  unfold fixEnv fixSubst
  rw [length_substlAtD]
  exact forall₂_append (forall₂_map_same fun i _ => ReprG.cfix hr hd hw) hr

theorem allClosed_fixSubstG {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)}
    (hr : List.Forall₂ ReprG ρ ts) (hd : closednD (ρ.length + mfix.length) mfix = true)
    (hw : wfixD mfix = true) : AllClosed (fixSubst (substlAtD mfix.length ts mfix)) := by
  intro t ht
  unfold fixSubst at ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact (ReprG.cfix (idx := i) hr hd hw).closed

/-- The unfolding of a represented fixpoint: the definition, its unfolded body as a substitution
instance of the stored body under `fixEnv`. -/
theorem unfold_fixG {ρ' : List EVal} {ts' : List LBTerm} {mfix0 : List (@FixDef LBTerm)}
    {idx narg : Nat} {fn : LBTerm} (hr' : List.Forall₂ ReprG ρ' ts')
    (hd : closednD (ρ'.length + mfix0.length) mfix0 = true) (hwD : wfixD mfix0 = true)
    (hcu : cunfoldFix (substlAtD mfix0.length ts' mfix0) idx = some (narg, fn)) :
    ∃ d0, mfix0[idx]? = some d0 ∧ narg = d0.principalArgIdx ∧
      fn = substl (fixSubst (substlAtD mfix0.length ts' mfix0) ++ ts') d0.body ∧
      closedn (fixEnv mfix0 ρ').length d0.body = true ∧ wfix d0.body = true ∧
      (d0.principalArgIdx = 0 ∨ lamsAtLeast d0.principalArgIdx d0.body = true) := by
  unfold cunfoldFix at hcu
  cases hget : (substlAtD mfix0.length ts' mfix0)[idx]? with
  | none => simp [hget] at hcu
  | some d =>
    simp only [hget, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
    obtain ⟨rfl, rfl⟩ := hcu
    obtain ⟨d0, hd0, hpr, hbody⟩ := getElem?_substlAtD hget
    have hfs := allClosed_fixSubstG hr' hd hwD
    have hlen : (fixSubst (substlAtD mfix0.length ts' mfix0)).length = mfix0.length := by
      simp [fixSubst, length_substlAtD]
    refine ⟨d0, hd0, hpr, ?_, ?_, (wfixD_get hwD hd0).2, (wfixD_get hwD hd0).1⟩
    · rw [hbody]
      have := substl_substlAt hfs ts' d0.body (allClosed_of_reprG hr')
      rw [hlen] at this
      exact this
    · rw [length_fixEnv, Nat.add_comm]
      exact closednD_get hd hd0

theorem apply_fixG {lenv : GlobalDeclarations} {vf wa : EVal} {mfix : List (@FixDef LBTerm)}
    {idx : Nat} {argsv : List LBTerm} {fn av res : LBTerm}
    (hf : ReprG vf (mkApps (.fix mfix idx) argsv)) (hsf : SatV vf) (ha : ReprG wa av)
    (hsa : SatV wa) (hcu : cunfoldFix mfix idx = some (argsv.length, fn))
    (ih : SG lenv (.app (mkApps fn argsv) av) res) :
    ∃ rv, ApplyV lenv vf wa rv ∧ ReprG rv res ∧ SatV rv := by
  obtain ⟨ρ', ts', mfix0, hr', hd, hwD, rfl, hcase⟩ := hf.inv_fixApp
  obtain ⟨d0, hd0, hnarg, hfn, hcl, hwb, _⟩ := unfold_fixG hr' hd hwD hcu
  subst hfn
  rcases hcase with ⟨rfl, rfl⟩ | ⟨d0', ws, na, B, hd0', hlp, hpos, _, hws, rfl⟩
  · cases hsf with
    | cfix hsρ hsD =>
      obtain ⟨vf', rv, d1, ch, r, s⟩ := ih (fixEnv mfix0 ρ') _ d0.body [wa] [av]
        (fixEnv_reprG hr' hd hwD) (satV_fixEnv hsρ hsD) hcl hwb (satD_get hsD hd0)
        (.cons ha .nil) (by simp [hsa]) (by simp) rfl
      cases ch with
      | cons ap ch' =>
        cases ch'
        exact ⟨rv, .cfix hd0 d1 ap, r, s⟩
  · rw [hd0] at hd0'
    cases hd0'
    -- the closure of a partially applied fixpoint: its environment holds `ws` and `fixEnv`
    cases hsf with
    | clos hsE hsB =>
      have hsws : ∀ w ∈ ws, SatV w := fun w hw => hsE w (by simp [hw])
      have hlen : 0 < mfix0.length := by
        have := (List.getElem?_eq_some_iff.mp hd0).1; omega
      have hmem : EVal.cfix ρ' mfix0 0 ∈ fixEnv mfix0 ρ' := by
        unfold fixEnv
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨0, by simp [hlen], rfl⟩
      have hcf := hsE _ (List.mem_append_right _ hmem)
      obtain ⟨hsρ', hsD⟩ : (∀ w ∈ ρ', SatV w) ∧ satD mfix0 = true := by
        cases hcf with
        | cfix h1 h2 => exact ⟨h1, h2⟩
      obtain ⟨vf', rv, d1, ch, r, s⟩ := ih (fixEnv mfix0 ρ') _ d0.body (ws ++ [wa]) (argsv ++ [av])
        (fixEnv_reprG hr' hd hwD) (satV_fixEnv hsρ' hsD) hcl hwb (satD_get hsD hd0)
        (forall₂_append hws (.cons ha .nil))
        (fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact hsws w hw
          · simp at hw; subst hw; exact hsa)
        (by simp) (by rw [mkApps_append_single])
      obtain ⟨r1, ch1, ap⟩ := ch.split
      obtain ⟨k, hk⟩ : ∃ k, ws.length = k + 1 := ⟨ws.length - 1, by omega⟩
      have hlp2 := hlp
      rw [hk] at hlp2
      obtain ⟨x, b, hbody, hlp'⟩ := hlp2.succ_cases
      rw [hbody] at d1 hlp
      rw [evalEnv_inv_lambda d1] at ch1
      have hne : ws ≠ [] := by intro h; rw [h] at hpos; simp at hpos
      have := chainLam ws (fixEnv mfix0 ρ') x b r1 hne hlp ch1
      rw [this] at ap
      exact ⟨rv, ap, r, s⟩

theorem apply_fixValueG {lenv : GlobalDeclarations} {vf wa : EVal}
    {mfix : List (@FixDef LBTerm)} {idx narg : Nat} {argsv : List LBTerm} {fn av : LBTerm}
    (hf : ReprG vf (mkApps (.fix mfix idx) argsv)) (hsf : SatV vf) (ha : ReprG wa av)
    (hsa : SatV wa) (hcu : cunfoldFix mfix idx = some (narg, fn)) (hlt : argsv.length < narg) :
    ∃ rv, ApplyV lenv vf wa rv ∧ ReprG rv (.app (mkApps (.fix mfix idx) argsv) av) ∧ SatV rv := by
  obtain ⟨ρ', ts', mfix0, hr', hd, hwD, rfl, hcase⟩ := hf.inv_fixApp
  obtain ⟨d0, hd0, hnarg, _, _, _, hlams0⟩ := unfold_fixG hr' hd hwD hcu
  subst hnarg
  have hlams : lamsAtLeast d0.principalArgIdx d0.body = true := hlams0.resolve_left (by omega)
  rcases hcase with ⟨rfl, rfl⟩ | ⟨d0', ws, na, B, hd0', hlp, hpos, _, hws, rfl⟩
  · obtain ⟨na', B', hlp1⟩ := lamPrefix_of
      (lamsAtLeast_mono hlams (j := 1) (by simp at hlt; omega))
    obtain ⟨x, b, hbody, hlp0⟩ := hlp1.succ_cases
    have hb := hlp0.zero_cases
    subst hb
    have hlp1' : LamPrefix [wa].length d0.body na' B' := by rw [hbody]; exact .succ .zero
    cases hsf with
    | cfix hsρ hsD =>
      have hsb : satT d0.body = true := satD_get hsD hd0
      refine ⟨_, .cfix hd0 (by rw [hbody]; exact .lambda) (.clos decV_clos_lambda .lambda), ?_, ?_⟩
      · exact ReprG.fixApp (ws := [wa]) (as := [av]) hr' hd hwD hd0 hlp1' (by simp)
          (by simp at hlt ⊢; omega) (.cons ha .nil)
      · refine .clos ?_ (satT_lamPrefix hlp1' hsb)
        intro w hw
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hsa
        · exact satV_fixEnv hsρ hsD w hw
  · rw [hd0] at hd0'
    cases hd0'
    have hk : ws.length = argsv.length := forall₂_length hws
    obtain ⟨na', B', hlp'⟩ := lamPrefix_of
      (lamsAtLeast_mono hlams (j := ws.length + 1) (by omega))
    have hB := hlp.succ_inv hlp'
    subst hB
    cases hsf with
    | clos hsE hsB =>
      refine ⟨_, .clos decV_clos_lambda .lambda, ?_, ?_⟩
      · have e1 : wa :: (ws.reverse ++ fixEnv mfix0 ρ') =
            (ws ++ [wa]).reverse ++ fixEnv mfix0 ρ' := by simp
        rw [e1, ← mkApps_append_single]
        exact ReprG.fixApp hr' hd hwD hd0 (by simpa using hlp') (by simp) (by simp; omega)
          (forall₂_append hws (.cons ha .nil))
      · refine .clos ?_ ?_
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hsa
          · exact hsE w hw
        · have h' : satT (.lambda na' B') = true := by
            simp only [satT, Bool.and_eq_true] at hsB ⊢
            exact hsB.2
          exact h'

theorem apply_ctorG {lenv : GlobalDeclarations} {vf wa : EVal} {ind : InductiveId} {c : Nat}
    {args : List LBTerm} {a' : LBTerm} {mdecl : MutualInductiveBody} {idecl : OneInductiveBody}
    {cdecl : ConstructorBody} (hl : lookupCtor lenv ind c = some (mdecl, idecl, cdecl))
    (hlen : args.length < mdecl.npars + cdecl.nargs)
    (hf : ReprG vf (mkApps (.construct ind c []) args)) (hsf : SatV vf) (ha : ReprG wa a')
    (hsa : SatV wa) :
    ∃ rv, ApplyV lenv vf wa rv ∧ ReprG rv (.app (mkApps (.construct ind c []) args) a') ∧
      SatV rv := by
  obtain ⟨vs, rfl, hvs⟩ := hf.inv_ctor
  refine ⟨_, .con hl (by rw [forall₂_length hvs]; exact hlen), ?_, ?_⟩
  · rw [← mkApps_append_single]
    exact .con (forall₂_append hvs (.cons ha .nil))
  · refine .con fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact satV_con_inv hsf w hw
    · simp at hw; subst hw; exact hsa

/-! ## The simulation -/

theorem mapM_decS_length : ∀ {vs : List LBTerm} {xs : List Nat}, vs.mapM decS = some xs →
    xs.length = vs.length
  | [], _, h => by cases h; rfl
  | v :: vs, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, ys, hys, rfl⟩ := h
    simp [mapM_decS_length hys]

/-- A result of the strict realizer function of an operation: the arguments decode to as many
numbers as the arity, and the result is that of the operation on them. -/
theorem gS_inv {op : NatOp} {vs : List LBTerm} {r : LBTerm} (h : gS op vs = some r) :
    ∃ xs, vs.mapM decS = some xs ∧ vs.length = op.ar ∧ r = (op.f xs).toLB := by
  unfold gS at h
  split at h
  · rename_i hl
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨xs, hx, rfl⟩ := h
    exact ⟨xs, hx, hl, rfl⟩
  · cases h

/-- The simulation of `LBEvalS RNatS` in λ□env (`PG`), after CertiRocq's `wcbv_sim`,
with the companions `SG` (application spines) and `PH` (the arguments of a
partial application of a realised axiom). -/
theorem simG {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv) (hwl : LenvWfix lenv)
    (hsl : SatL lenv) (hax : AxNoBody lenv) (hres : AxResOK lenv)
    {t v : LBTerm} (h : LBEvalS RNatS defaultFlags lenv t v) :
    PG lenv t v ∧ SG lenv t v ∧ PH lenv t v := by
  induction h with
  | box h₁ h₂ ih₁ ih₂ =>
    exact app_both hax (.box h₁ h₂) h₁ (by simp [AsmNat.isRAxApp, headOf]) h₂ ⟨ih₁.1, ih₁.2.1⟩
      ih₂.1 fun rF wa r1 _ _ _ => by
        rw [r1.inv_box]; exact ⟨.box, .box, .box, .box⟩
  | beta h₁ hne h₂ h₃ ih₁ ih₂ ih₃ =>
    exact app_both hax (.beta h₁ hne h₂ h₃) h₁ (by simp [AsmNat.isRAxApp, headOf]) h₂
      ⟨ih₁.1, ih₁.2.1⟩ ih₂.1 fun rF wa r1 s1 r2 s2 => apply_betaG r1 s1 r2 s2 hne ih₃.1
  | zeta h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
      fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
      PH_of_ne (by simp) (by simp)⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hsρ hc (.zeta h₁ h₂) heq
      | letIn na eb0 eb1 =>
        substl_shape at heq
        injection heq with _ h1 h2
        subst h2
        simp only [closedn, Bool.and_eq_true] at hc
        simp only [wfix, Bool.and_eq_true] at hw
        simp only [satT, Bool.and_eq_true] at hs
        obtain ⟨rv0, d0, r0, s0⟩ := ih₁.1 ρ ts eb0 hr hsρ hc.1 hw.1 hs.1 h1
        have hg : AllClosed [_] := fun t ht => by
          rw [List.mem_singleton.mp ht]; exact r0.closed
        obtain ⟨rv, d, r, s⟩ := ih₂.1 (rv0 :: ρ) (_ :: ts) eb1 (.cons r0 hr)
          (fun w hw' => by
            rcases List.mem_cons.mp hw' with rfl | hw'
            · exact s0
            · exact hsρ w hw')
          (by simpa using hc.2) hw.2 hs.2 (substl_substlAt hg ts eb1 (allClosed_of_reprG hr))
        exact ⟨rv, .letIn d0 d, r, s⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | iota h₀ h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
      fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
      PH_of_ne (by simp) (by simp)⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hsρ hc (.iota h₀ h₁ h₂ h₃ h₄ h₅ h₆) heq
      | case ip ed ebrs =>
        substl_shape at heq
        injection heq with hip hd hbrs
        subst hip hbrs
        simp only [closedn, Bool.and_eq_true] at hc
        simp only [wfix, Bool.and_eq_true] at hw
        simp only [satT, Bool.and_eq_true] at hs
        obtain ⟨rv1, d1, r1, s1⟩ := ih₁.1 ρ ts ed hr hsρ hc.1 hw.1 hs.1 hd
        obtain ⟨vs, rfl, hvs⟩ := r1.inv_ctor
        rw [List.getElem?_map, Option.map_eq_some_iff] at h₃
        obtain ⟨ebr, hebr, rfl⟩ := h₃
        rename_i discr ind c args pars cdecl res
        have hvl : vs.length = args.length := forall₂_length hvs
        have hcl' : closedn ((List.drop pars vs).reverse ++ ρ).length ebr.2 = true := by
          rw [List.length_append, List.length_reverse, List.length_drop, hvl, ← List.length_drop,
            h₅, Nat.add_comm]
          exact closednB_get' hc.2 hebr
        have hargs := allClosed_of_reprG hvs
        have hgl : (List.drop pars args).reverse.length = ebr.1.length := by
          rw [List.length_reverse]; exact h₅
        have hsvs := satV_con_inv s1
        obtain ⟨rv, d2, r2, s2⟩ := ih₂.1 _ _ ebr.2
          (forall₂_append (forall₂_reverse (forall₂_drop _ hvs)) hr)
          (fun w hw' => by
            rcases List.mem_append.mp hw' with hw' | hw'
            · exact hsvs w (List.mem_of_mem_drop (List.mem_reverse.mp hw'))
            · exact hsρ w hw')
          hcl' (wfixB_get hw.2 hebr) (satB_get hs.2 hebr)
          (by
            unfold iotaRed
            rw [← hgl]
            exact substl_substlAt (allClosed_reverse_drop hargs _) ts ebr.2 (allClosed_of_reprG hr))
        exact ⟨rv, .caseCon d1 h₂ hebr (by rw [hvl]; exact h₄)
          (by rw [List.length_drop, hvl, ← List.length_drop]; exact h₅) d2, r2, s2⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | iotaSing h₀ h₁ h₂ h₃ h₄ ih₁ ih₂ =>
    refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
      fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
      PH_of_ne (by simp) (by simp)⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hsρ hc (.iotaSing h₀ h₁ h₂ h₃ h₄) heq
      | case ip ed ebrs =>
        substl_shape at heq
        injection heq with hip hd hbrs
        subst hip
        simp only [closedn, Bool.and_eq_true] at hc
        simp only [wfix, Bool.and_eq_true] at hw
        simp only [satT, Bool.and_eq_true] at hs
        obtain ⟨rv1, d1, r1, s1⟩ := ih₁.1 ρ ts ed hr hsρ hc.1 hw.1 hs.1 hd
        rw [r1.inv_box] at d1
        rw [hbrs] at h₃
        match ebrs, h₃, hc, hw, hs with
        | [(n', ef)], h₃, hc, hw, hs =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h₃
          obtain ⟨rfl, rfl⟩ := h₃
          simp only [closednB, Bool.and_true] at hc
          simp only [wfixB, Bool.and_true] at hw
          simp only [satB, Bool.and_true] at hs
          obtain ⟨rv, d2, r2, s2⟩ := ih₂.1 (List.replicate n'.length .box ++ ρ)
            (List.replicate n'.length .box ++ ts) ef
            (forall₂_append (forall₂_replicate ReprG.box _) hr)
            (fun w hw' => by
              rcases List.mem_append.mp hw' with hw' | hw'
              · rw [List.eq_of_mem_replicate hw']; exact .box
              · exact hsρ w hw')
            (by simpa [Nat.add_comm] using hc.2) hw.2 hs.2
            (by
              have := substl_substlAt (allClosed_replicate n'.length) ts ef (allClosed_of_reprG hr)
              rw [List.length_replicate] at this
              exact this)
          exact ⟨rv, .caseBox d1 h₂ rfl d2, r2, s2⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | fix h₁ h₂ h₃ h₄ h₅ ih₂ ih₃ ih₅ =>
    exact app_both hax (.fix h₁ h₂ h₃ h₄ h₅) h₂
      (by simp [AsmNat.isRAxApp, headOf_mkApps, headOf]) h₃ ⟨ih₂.1, ih₂.2.1⟩ ih₃.1
      fun rF wa r1 s1 r2 s2 => apply_fixG r1 s1 r2 s2 h₄ ih₅.2.1
  | fixValue h₁ h₂ h₃ h₄ h₅ ih₂ ih₃ =>
    exact app_both hax (.fixValue h₁ h₂ h₃ h₄ h₅) h₂
      (by simp [AsmNat.isRAxApp, headOf_mkApps, headOf]) h₃ ⟨ih₂.1, ih₂.2.1⟩ ih₃.1
      fun rF wa r1 s1 r2 s2 => apply_fixValueG r1 s1 r2 s2 h₄ h₅
  | fix' h₀ => exact flagG_unguard h₀
  | delta h₁ h₂ h₃ ih =>
    refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
      fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
      fun ρ ts c as hn hlt hr hsρ hc hw hs heq => by
        rcases list_nil_or_snoc as with rfl | ⟨as', a, rfl⟩
        · cases heq.trans (substl_const' _ _)
          rw [hax _ hn _ h₁] at h₂; cases h₂
        · rw [mkApps_append_single, substl_app'] at heq; cases heq⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hsρ hc (.delta h₁ h₂ h₃) heq
      | const kn =>
        substl_shape at heq
        cases heq
        obtain ⟨rv, d, r, s⟩ := ih.1 [] [] _ .nil (by simp) (hcl _ _ _ h₁ h₂) (hwl _ _ _ h₁ h₂)
          (hsl _ _ _ h₁ h₂) rfl
        exact ⟨rv, .const h₁ h₂ d, r, s⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | proj h₀ h₁ h₂ h₃ h₄ h₅ ih₁ _ =>
    refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
      fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
      PH_of_ne (by simp) (by simp)⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hsρ hc (.proj h₀ h₁ h₂ h₃ h₄ h₅) heq
      | proj p' ed =>
        substl_shape at heq
        injection heq with hp hd
        subst hp
        simp only [closedn] at hc
        simp only [wfix] at hw
        simp only [satT] at hs
        obtain ⟨rv1, d1, r1, s1⟩ := ih₁.1 ρ ts ed hr hsρ hc hw hs hd
        obtain ⟨vs, rfl, hvs⟩ := r1.inv_ctor
        obtain ⟨w, hw', hwa⟩ := forall₂_getElem?_right hvs h₄
        rw [ReprG_finalD hwa _ h₅]
        exact ⟨w, .projCon d1 h₂ (by rw [forall₂_length hvs]; exact h₃) hw', hwa,
          satV_con_inv s1 w (List.mem_of_getElem? hw')⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | projProp h₀ h₁ h₂ ih₁ =>
    refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
      fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
      PH_of_ne (by simp) (by simp)⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hsρ hc (.projProp h₀ h₁ h₂) heq
      | proj p' ed =>
        substl_shape at heq
        injection heq with hp hd
        subst hp
        simp only [closedn] at hc
        simp only [wfix] at hw
        simp only [satT] at hs
        obtain ⟨rv1, d1, r1, s1⟩ := ih₁.1 ρ ts ed hr hsρ hc hw hs hd
        rw [r1.inv_box] at d1
        exact ⟨.box, .projBox d1 h₂, .box, .box⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | construct h₀ h₁ h₂ h₃ h₄ ih₁ ih₂ =>
    exact app_both hax (.construct h₀ h₁ h₂ h₃ h₄) h₂
      (by simp [AsmNat.isRAxApp, headOf_mkApps, headOf]) h₄ ⟨ih₁.1, ih₁.2.1⟩ ih₂.1
      fun rF wa r1 s1 r2 s2 => apply_ctorG h₁ h₃ r1 s1 r2 s2
  | appCong h₁ h₂ h₃ ih₁ ih₃ =>
    have h₂' := h₂
    simp only [Bool.or_eq_false_iff] at h₂'
    exact app_both hax (.appCong h₁ h₂ h₃) h₁ h₂'.2 h₃ ⟨ih₁.1, ih₁.2.1⟩ ih₃.1
      fun rF wa r1 _ _ _ => by
        have hx := r1.not_appCong
        obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, -⟩ := h₂'
        rw [e1, e2, e3, e4, e5] at hx
        cases hx
  | prim =>
    refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
      fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
      PH_of_ne (by simp) (by simp)⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hsρ hc .prim heq
      | prim p' =>
        substl_shape at heq
        cases heq
        exact ⟨_, .prim, .prim _, .prim _⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | atom h =>
    refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
      fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
      PH_of_ne (fun c e => by subst e; simp [lbAtom] at h)
        (fun f a e => by subst e; simp [lbAtom] at h)⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hsρ hc (.atom h) heq
      | box => exact ⟨.box, .box, by substl_shape at heq; subst heq; exact .box, .box⟩
      | lambda na b0 =>
        substl_shape at heq
        subst heq
        simp only [closedn] at hc
        simp only [wfix] at hw
        exact ⟨_, .lambda, .clos hr (by rw [forall₂_length hr] at hc ⊢; exact hc) hw,
          .clos hsρ hs⟩
      | fix mfix0 idx =>
        substl_shape at heq
        subst heq
        simp only [closedn] at hc
        simp only [wfix] at hw
        simp only [satT] at hs
        exact ⟨_, .fix, .cfix hr hc hw, .cfix hsρ hs⟩
      | construct ind c args0 =>
        substl_shape at heq
        subst heq
        cases args0 with
        | nil =>
          simp only [lbAtom, defaultFlags, List.map_nil, Bool.not_false, Bool.true_and] at h
          exact ⟨_, .construct h, .con .nil, .con (by simp)⟩
        | cons _ _ => simp [lbAtom] at h
      | _ => substl_shape at heq; subst heq; simp [lbAtom] at h
    · rcases list_nil_or_snoc tas with h' | ⟨tas', ta, rfl⟩
      · exact absurd h' hne
      · rw [mkApps_append_single] at heq; subst heq; simp [lbAtom] at h
  | axConst h₁ h₂ h₃ =>
    refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
      fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
      fun ρ ts c as hn hlt hr hsρ hc hw hs heq => by
        rcases list_nil_or_snoc as with rfl | ⟨as', a, rfl⟩
        · cases heq.trans (substl_const' _ _)
          exact ⟨[], [], rfl, .nil, .nil, by simp⟩
        · rw [mkApps_append_single, substl_app'] at heq; cases heq⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hsρ hc (.axConst h₁ h₂ h₃) heq
      | const kn =>
        substl_shape at heq
        cases heq
        have := natOpOf_isSome_of_RNatS h₂
        simp only [satT] at hs
        rw [Option.isNone_iff_eq_none] at hs
        rw [hs] at this; cases this
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | axPartial h₁ h₂ h₃ h₄ h₅ ih₁ ih₅ =>
    rename_i f c vs ar g a v
    obtain ⟨op, hop, har, -⟩ := RNatS_inv h₃
    have hfail : ∀ (ρ : List EVal) (ts : List LBTerm) (ef : LBTerm), List.Forall₂ ReprG ρ ts →
        (∀ w ∈ ρ, SatV w) → closedn ρ.length ef = true → wfix ef = true → satS 1 ef = true →
        f = substl ts ef → False := by
      intro ρ ts ef hr hsρ hc hw hH h1
      rcases satS_cases hH with hs | ⟨c', as, rfl, hn, hlt, hle, -⟩
      · obtain ⟨rF, -, r1, -⟩ := ih₁.1 ρ ts ef hr hsρ hc hw hs h1
        exact ReprG.not_const r1
      · subst h1
        obtain ⟨op', hop'⟩ := Option.isSome_iff_exists.mp hn
        rw [axAr_of hop'] at hlt hle
        obtain ⟨vs', e, hvs', -⟩ := evalS_partial_substl hax hop' hlt h₁
        obtain ⟨rfl, rfl⟩ := mkApps_const_inj e
        rw [hop] at hop'; cases hop'
        omega
    refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
      fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
      fun ρ ts c' as hn hlt hr hsρ hc hw hs heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hsρ hc (.axPartial h₁ h₂ h₃ h₄ h₅) heq
      | app ef ea =>
        substl_shape at heq
        injection heq with h1 h2
        simp only [closedn, Bool.and_eq_true] at hc
        simp only [wfix, Bool.and_eq_true] at hw
        simp only [satT, Bool.and_eq_true] at hs
        exact (hfail ρ ts ef hr hsρ hc.1 hw.1 hs.1 h1).elim
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      rw [mkApps_append_single] at heq
      injection heq with h1 h2
      rcases list_nil_or_snoc tas' with h' | ⟨tas'', ta', rfl⟩
      · subst h'
        exact (hfail ρ ts e hr hsρ hc hw (satS_of_satT hs) h1).elim
      · obtain ⟨ws', wa, rfl, hws', -⟩ := forall₂_snoc_inv hws
        obtain ⟨-, rF, -, -, r1, -⟩ := ih₁.2.1 ρ ts e ws' _ hr hsρ hc hw hs hws'
          (fun w hw' => hsws w (by simp [hw'])) (by simp) h1
        exact (ReprG.not_const r1).elim
    · rcases list_nil_or_snoc as with rfl | ⟨as', a1, rfl⟩
      · cases heq.trans (substl_const' _ _)
      rw [mkApps_append_single, substl_app'] at heq
      injection heq with h1 h2
      rw [mkApps_append_single] at hc hw
      simp only [closedn, Bool.and_eq_true] at hc
      simp only [wfix, Bool.and_eq_true] at hw
      rw [List.length_append, List.length_singleton] at hlt
      obtain ⟨vs', ws, e, hws, hrs, hsws⟩ := ih₁.2.2 ρ ts c' as' hn (Nat.lt_of_succ_lt hlt) hr hsρ
        hc.1 hw.1 (fun b hb => hs b (by simp [hb])) h1
      obtain ⟨rfl, rfl⟩ := mkApps_const_inj e
      obtain ⟨w, d, r, s⟩ := ih₅.1 ρ ts a1 hr hsρ hc.2 hw.2 (hs a1 (by simp)) h2
      refine ⟨vs ++ [v], ws ++ [w], rfl,
        forall₂_append hws (.cons d .nil), forall₂_append hrs (.cons r .nil), fun u hu => ?_⟩
      rcases List.mem_append.mp hu with hu | hu
      · exact hsws u hu
      · rw [List.mem_singleton.mp hu]; exact s
  | axFull h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₅ =>
    rename_i f c vs ar g a v r
    obtain ⟨op, hop, har, rfl⟩ := RNatS_inv h₃
    refine ⟨fun ρ ts e hr hsρ hc hw hs heq => ?_,
      fun ρ ts e ws tas hr hsρ hc hw hs hws hsws hne heq => ?_,
      fun ρ ts c' as hn hlt hr hsρ hc hw hs heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hsρ hc (.axFull h₁ h₂ h₃ h₄ h₅ h₆) heq
      | app ef ea =>
        substl_shape at heq
        injection heq with h1 h2
        simp only [closedn, Bool.and_eq_true] at hc
        simp only [wfix, Bool.and_eq_true] at hw
        simp only [satT, Bool.and_eq_true] at hs
        obtain ⟨va, da, ra, sa⟩ := ih₅.1 ρ ts ea hr hsρ hc.2 hw.2 hs.2 h2
        rcases satS_cases hs.1 with hsf | ⟨c', as, rfl, hn, hlt, -, has⟩
        · obtain ⟨rF, -, r1, -⟩ := ih₁.1 ρ ts ef hr hsρ hc.1 hw.1 hsf h1
          exact (ReprG.not_const r1).elim
        · obtain ⟨vs', ws, e, hws, hrs, hsws⟩ := ih₁.2.2 ρ ts c' as hn hlt hr hsρ hc.1 hw.1 has h1
          obtain ⟨rfl, rfl⟩ := mkApps_const_inj e
          obtain ⟨xs, hxs, hlen, rfl⟩ := gS_inv h₆
          simp only [List.mapM_append, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
            Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hxs
          obtain ⟨ys, hys, zs, ⟨x, hx, _, rfl, rfl⟩, rfl⟩ := hxs
          have hyl := mapM_decS_length hys
          rw [List.length_append, List.length_singleton] at hlen
          exact ⟨_, .natOp (natArgs_mkApps h₂ hop as hws hrs hsws hys) da (decV_of_decS ra sa hx)
            (by omega) (hres c op h₂ hop _ (by simp; omega)), reprG_resV _, satV_resV _⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      rw [mkApps_append_single] at heq
      injection heq with h1 h2
      rcases list_nil_or_snoc tas' with h' | ⟨tas'', ta', rfl⟩
      · subst h'
        obtain ⟨rF, -, r1, -⟩ := ih₁.1 ρ ts e hr hsρ hc hw hs h1
        exact (ReprG.not_const r1).elim
      · obtain ⟨ws', wa, rfl, hws', -⟩ := forall₂_snoc_inv hws
        obtain ⟨-, rF, -, -, r1, -⟩ := ih₁.2.1 ρ ts e ws' _ hr hsρ hc hw hs hws'
          (fun w hw' => hsws w (by simp [hw'])) (by simp) h1
        exact (ReprG.not_const r1).elim
    · rcases list_nil_or_snoc as with rfl | ⟨as', a1, rfl⟩
      · cases heq.trans (substl_const' _ _)
      rw [mkApps_append_single, substl_app'] at heq
      injection heq with h1 h2
      subst h1
      obtain ⟨op', hop'⟩ := Option.isSome_iff_exists.mp hn
      rw [axAr_of hop', List.length_append, List.length_singleton] at hlt
      obtain ⟨vs', e, hvs', -⟩ := evalS_partial_substl hax hop' (Nat.lt_of_succ_lt hlt) h₁
      obtain ⟨rfl, rfl⟩ := mkApps_const_inj e
      rw [hop] at hop'; cases hop'
      omega

/-- **λ□ to λ□env with realised `Nat` axioms**: a closed term that satisfies `satT`, `wfix`,
evaluating in `LBEvalS RNatS defaultFlags` to `v`, evaluates in `PassB.N.EvalEnv` from the empty
environment to a value representing `v`. -/
theorem lbox_env_correct_nat {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv)
    (hwl : LenvWfix lenv) (hsl : SatL lenv) (hax : AxNoBody lenv) (hres : AxResOK lenv)
    {t v : LBTerm} (h : LBEvalS RNatS defaultFlags lenv t v) (hc : closedn 0 t = true)
    (hw : wfix t = true) (hs : satT t = true) :
    ∃ rv, EvalEnv lenv [] t rv ∧ ReprG rv v := by
  obtain ⟨rv, d, r, -⟩ := (simG hcl hwl hsl hax hres h).1 [] [] t .nil (by simp) hc hw hs
    (by simp [substl])
  exact ⟨rv, d, r⟩

end LcnfProof.LBEnv.G0.N
