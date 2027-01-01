import Middle.ComposeK.NestErase.Rel

/-!
# Facts on the strict evaluation of λ□

* Every value has a head that the rules of application know (`value_head`), so the rule `appCong` never applies.
* The parts of an application that has a value have values; the arguments of a constructor in a value are values.
* An application may be evaluated at the values of its function and its argument (`app_of_vals`).
* A constructor at its erased parameters is a value (`ctorB_self`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.NestErase

open Middle (mkApps_snoc')
open Middle.FrontProg (enc_shape)
open Middle.LBoxNat (RGood evalS_idem rNatS_res)

variable {una : Bool} {L : GlobalDeclarations}

/-- The evaluation of the programs of a front. -/
abbrev Ev (una : Bool) (L : GlobalDeclarations) : LBTerm → LBTerm → Prop := LBEvalS (RU una) defaultFlags L

theorem rU_res {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm} {ws : List LBTerm} {r : LBTerm} (hc : RU una c = some (ar, g))
    (hg : g ws = some r) : ∃ (op : NatOp) (xs : List Nat), ws.mapM decS = some xs ∧ r = (op.f xs).toLB := rNatS_res (RU_some hc).2 hg

theorem rU_closed : Middle.LBoxNat.RClosed (RU una) := fun c ar g ws r hc hg => Middle.LBoxNat.rNatS_closed c ar g ws r (RU_some hc).2 hg

theorem rgoodU (h : una = false → RGood RNatS L) : RGood (RU una) L := by
  cases una with
  | false => exact h rfl
  | true => intro c ar g vs r _ hc; cases hc

theorem Ev.det {t v w : LBTerm} (h1 : Ev una L t v) (h2 : Ev una L t w) : v = w := AsmNat.LBEvalD.deterministic h1.toD h2.toD

/-- The heads that the rules of application know. -/
def Known (una : Bool) (L : GlobalDeclarations) (w : LBTerm) : Prop :=
  (isLambdaT w || (if defaultFlags.with_guarded_fix then isFixApp w else isFixT w) || isBoxT w || isConstructApp w || isPrimApp w ||
    isRAxApp (RU una) L w) = true

theorem known_enc (n : Nat) : Known una L (enc n) := by
  rcases enc_shape n with e | ⟨b, e⟩ <;> rw [e] <;> simp [Known, isLambdaT, isPrimApp, primN, headOf]

theorem known_ctor (i : InductiveId) (c : Nat) (as xs : List LBTerm) : Known una L (mkApps (.construct i c as) xs) := by
  simp [Known, isConstructApp, headOf_mkApps, headOf]

/-- **Every value has a known head.** -/
theorem value_head {t w : LBTerm} (h : Ev una L t w) : Known una L w := by
  induction h with
  | box => simp [Known, isBoxT]
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue => simp [Known, defaultFlags, isFixApp, headOf, headOf_mkApps, isFixT]
  | fix' hfl => cases hfl
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => simp [Known, isBoxT]
  | construct => simp [Known, isConstructApp, headOf, headOf_mkApps]
  | appCong _ hs _ ihf _ => rw [Known, hs] at ihf; cases ihf
  | prim => simp [Known, isPrimApp, headOf]
  | atom ha =>
    rename_i t
    cases t with
    | box => simp [Known, isBoxT]
    | lambda => simp [Known, isLambdaT]
    | fix => simp [Known, defaultFlags, isFixApp, headOf, isFixT]
    | construct i c as => exact known_ctor i c as List.nil
    | _ => simp [lbAtom] at ha
  | axConst hl hR _ => simp [Known, isRAxApp, headOf, hl, hR]
  | axPartial _ hl hR _ _ _ _ => simp [Known, isRAxApp, headOf, headOf_mkApps, hl, hR]
  | axFull _ _ hR _ _ hg _ _ =>
    obtain ⟨op, xs, -, rfl⟩ := rU_res hR hg
    cases op.f xs with
    | nat n => exact known_enc n
    | bool b => exact known_ctor _ _ _ List.nil
    | dec b => exact known_ctor _ _ _ _

theorem Ev.app_inv {f a w : LBTerm} (h : Ev una L (.app f a) w) : (∃ f', Ev una L f f') ∧ ∃ a', Ev una L a a' := by
  cases h with
  | box h1 h2 => exact ⟨⟨_, h1⟩, _, h2⟩
  | beta h1 _ h2 _ => exact ⟨⟨_, h1⟩, _, h2⟩
  | fix _ h1 h2 _ _ => exact ⟨⟨_, h1⟩, _, h2⟩
  | fixValue _ h1 h2 _ _ => exact ⟨⟨_, h1⟩, _, h2⟩
  | fix' hfl => cases hfl
  | construct _ _ h1 _ h2 => exact ⟨⟨_, h1⟩, _, h2⟩
  | appCong h1 _ h2 => exact ⟨⟨_, h1⟩, _, h2⟩
  | axPartial h1 _ _ _ h2 => exact ⟨⟨_, h1⟩, _, h2⟩
  | axFull h1 _ _ _ h2 _ => exact ⟨⟨_, h1⟩, _, h2⟩
  | atom ha => simp [lbAtom] at ha

/-- **An application at the values of its parts has the value of the application.** -/
theorem app_of_vals {f a f' a' r : LBTerm} (hf : Ev una L f f') (ha : Ev una L a a') (hf' : Ev una L f' f') (ha' : Ev una L a' a')
    (h : Ev una L (.app f' a') r) : Ev una L (.app f a) r := by
  cases h with
  | box h1 h2 => cases Ev.det hf' h1; exact .box hf ha
  | beta h1 he h2 h3 => cases Ev.det hf' h1; cases Ev.det ha' h2; exact .beta hf he ha h3
  | fix hfl h1 h2 hu h3 =>
    have e := Ev.det hf' h1
    cases Ev.det ha' h2
    exact .fix hfl (e ▸ hf) ha hu h3
  | fixValue hfl h1 h2 hu hlt =>
    have e := Ev.det hf' h1
    cases Ev.det ha' h2
    exact .fixValue hfl (e ▸ hf) ha hu hlt
  | fix' hfl => cases hfl
  | construct hfl hl h1 hlt h2 =>
    have e := Ev.det hf' h1
    cases Ev.det ha' h2
    exact .construct hfl hl (e ▸ hf) hlt ha
  | appCong h1 hs h2 => have := value_head h1; rw [Known, hs] at this; cases this
  | axPartial h1 hl hR hlt h2 =>
    have e := Ev.det hf' h1
    cases Ev.det ha' h2
    exact .axPartial (e ▸ hf) hl hR hlt ha
  | axFull h1 hl hR heq h2 hg =>
    have e := Ev.det hf' h1
    cases Ev.det ha' h2
    exact .axFull (e ▸ hf) hl hR heq ha hg
  | atom ha => simp [lbAtom] at ha

theorem mkApps_ctor_inj' {i i' : InductiveId} {c c' : Nat} {xs ys : List LBTerm}
    (h : mkApps (.construct i c List.nil) xs = mkApps (.construct i' c' List.nil) ys) : i = i' ∧ c = c' ∧ xs = ys := by
  have h' := congrArg NaturalModel.LBEvalFuel.decompApps h
  rw [NaturalModel.LBEvalFuel.decompApps_mkApps, NaturalModel.LBEvalFuel.decompApps_mkApps] at h'
  simpa [NaturalModel.LBEvalFuel.decompApps, and_assoc] using h'

theorem mkApps_append' (f : LBTerm) (xs ys : List LBTerm) : mkApps f (xs ++ ys) = mkApps (mkApps f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

/-- **The arguments of a constructor in a value are values.** -/
theorem ctor_args_val (hG : RGood (RU una) L) {t w : LBTerm} (h : Ev una L t w) : ∀ (i : InductiveId) (c : Nat) (xs : List LBTerm),
    w = mkApps (.construct i c List.nil) xs → ∀ x ∈ xs, Ev una L x x := by
  have hhead : ∀ {u : LBTerm} (i : InductiveId) (c : Nat) (xs : List LBTerm), u = mkApps (.construct i c List.nil) xs →
      headOf u = .construct i c List.nil := fun i c xs e => by rw [e, headOf_mkApps]; rfl
  induction h with
  | box => intro i c xs e; have := hhead i c xs e; simp [headOf] at this
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue => intro i c xs e; have := hhead i c xs e; simp [headOf, headOf_mkApps] at this
  | fix' hfl => cases hfl
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => intro i c xs e; have := hhead i c xs e; simp [headOf] at this
  | @construct ind c f xargs mdecl idecl cdecl a a' _ _ _ _ ha ihf _ =>
    intro i c' xs e
    rw [← mkApps_snoc'] at e
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj' e
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ihf _ _ _ rfl x hx
    · rw [List.mem_singleton.1 hx]; exact evalS_idem hG ha
  | appCong h1 hs _ _ _ => have := value_head h1; rw [Known, hs] at this; cases this
  | prim => intro i c xs e; have := hhead i c xs e; simp [headOf] at this
  | atom ha =>
    rename_i t
    intro i c xs e
    have hh := hhead i c xs e
    cases t with
    | construct j k as =>
      simp only [headOf, LBTerm.construct.injEq] at hh
      obtain ⟨rfl, rfl, rfl⟩ := hh
      obtain ⟨-, -, rfl⟩ := mkApps_ctor_inj' (xs := List.nil) e
      intro x hx; cases hx
    | app => simp [lbAtom] at ha
    | _ => simp [headOf] at hh
  | axConst => intro i c xs e; have := hhead i c xs e; simp [headOf] at this
  | axPartial => intro i c xs e; have := hhead i c xs e; simp [headOf_mkApps, headOf] at this
  | axFull _ hl hR _ _ hg _ _ =>
    have hr := hG _ _ _ _ _ hl hR hg
    obtain ⟨op, ns, -, rfl⟩ := rU_res hR hg
    intro i c xs e
    cases hres : op.f ns with
    | nat n =>
      rw [hres] at e
      have := hhead i c xs e
      rcases enc_shape n with h' | ⟨b, h'⟩ <;> simp [NatRes.toLB, h', primN, headOf] at this
    | bool b =>
      rw [hres] at e
      obtain ⟨-, -, rfl⟩ := mkApps_ctor_inj' (xs := List.nil) e
      intro x hx; cases hx
    | dec b =>
      rw [hres] at e hr
      obtain ⟨-, -, rfl⟩ := mkApps_ctor_inj' e
      have h1 := (Ev.app_inv (Ev.app_inv (f := .app (.app (.construct decInd 0 List.nil) .box) (boolT b)) hr).1.choose_spec).2
      obtain ⟨b', hb'⟩ := h1
      have hb : b' = boolT b := by
        unfold boolT at hb'
        cases hb' with
        | atom => rfl
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact .atom rfl
      · rw [hb] at hb'; exact hb'
      · exact .atom rfl

/-! ## A constructor at some of its arguments -/

/-- A constructor at arguments with values, from a term whose value is the constructor at the arguments before. -/
theorem ctorSpine_from {i : InductiveId} {c : Nat} {m : MutualInductiveBody} {o : OneInductiveBody} {cb : ConstructorBody}
    (hl : lookupCtor L i c = some (m, o, cb)) : ∀ {ps vs : List LBTerm}, List.Forall₂ (Ev una L) ps vs → ∀ (f : LBTerm) (xs : List LBTerm),
    Ev una L f (mkApps (.construct i c List.nil) xs) → xs.length + ps.length ≤ m.npars + cb.nargs →
      Ev una L (mkApps f ps) (mkApps (.construct i c List.nil) (xs ++ vs))
  | _, _, .nil, f, xs, hf, _ => by rw [List.append_nil]; exact hf
  | _, _, .cons (a := a) (b := v) (l₁ := ps) (l₂ := vs) ha hr, f, xs, hf, hn => by
    rw [List.length_cons] at hn
    have h1 : Ev una L (.app f a) (mkApps (.construct i c List.nil) (xs ++ List.cons v List.nil)) := by
      rw [mkApps_snoc']; exact .construct rfl hl hf (by omega) ha
    have := ctorSpine_from hl hr (.app f a) (xs ++ List.cons v List.nil) h1 (by rw [List.length_append, List.length_singleton]; omega)
    rw [List.append_assoc] at this
    exact this

/-- **A declared constructor at some of its arguments has a value.** -/
theorem ctorSpine_eval {i : InductiveId} {c : Nat} {m : MutualInductiveBody} {o : OneInductiveBody} {cb : ConstructorBody}
    (hl : lookupCtor L i c = some (m, o, cb)) {ps vs : List LBTerm} (h : List.Forall₂ (Ev una L) ps vs) (hn : ps.length ≤ m.npars + cb.nargs) :
    Ev una L (mkApps (.construct i c List.nil) ps) (mkApps (.construct i c List.nil) vs) :=
  ctorSpine_from hl h _ List.nil (.atom (by simp [lbAtom, defaultFlags, hl, mkApps])) (by simpa using hn)

/-! ## A constructor at its erased parameters -/

theorem ctorB_succ (i : InductiveId) (c n : Nat) : ctorB i c (n + 1) = .app (ctorB i c n) .box := by
  unfold ctorB; rw [List.replicate_succ', mkApps_snoc']

theorem ctorB_closed (i : InductiveId) (c : Nat) : ∀ n k, closedn k (ctorB i c n) = true
  | 0, _ => rfl
  | n + 1, k => by rw [ctorB_succ]; simp [closedn, ctorB_closed i c n k]

theorem ctorB_self {i : InductiveId} {c : Nat} {m : MutualInductiveBody} {o : OneInductiveBody} {cb : ConstructorBody}
    (hl : lookupCtor L i c = some (m, o, cb)) : ∀ n, n ≤ m.npars → Ev una L (ctorB i c n) (ctorB i c n)
  | 0, _ => .atom (by simp [ctorB, lbAtom, defaultFlags, hl, mkApps])
  | n + 1, hn => by
    rw [ctorB_succ]
    exact .construct rfl hl (ctorB_self hl n (by omega)) (by rw [List.length_replicate]; omega) (.atom rfl)

/-- A constructor spine with a value is of a declared constructor. -/
theorem ctorB_declared {i : InductiveId} {c : Nat} : ∀ {n : Nat} {w : LBTerm}, Ev una L (ctorB i c n) w →
    ∃ r, lookupCtor L i c = some r
  | 0, _, h => by
    cases h with
    | atom ha =>
      have ha : (lookupCtor L i c).isSome = true := ha
      exact Option.isSome_iff_exists.1 ha
  | n + 1, _, h => by
    rw [ctorB_succ] at h
    obtain ⟨⟨f', hf⟩, -⟩ := h.app_inv
    exact ctorB_declared hf

end Middle.NestErase
