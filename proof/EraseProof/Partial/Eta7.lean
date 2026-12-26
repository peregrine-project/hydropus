import EraseProof.Partial.Ctor7

/-!
# Instantiation by a closed term

De Bruijn facts about instantiation by a closed term `x`: `lift_inst7` (lifting and instantiation
commute), `inst_inst7` (instantiations compose) and `instL_inst07` (the same for iterated
instantiation).

Counterpart: none.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

/-- Lifting and instantiation by a closed term commute. -/
theorem lift_inst7 {x : Lean.Expr} (hx : ClosedE6 x) :
    ∀ (a : Lean.Expr) (s k : Nat),
      (a.liftLooseBVars' s k).instantiate1' x (s + k) = (a.instantiate1' x s).liftLooseBVars' s k := by
  intro a
  induction a with
  | bvar i =>
    intro s k
    rcases Nat.lt_trichotomy i s with h | rfl | h
    · have h1 : i < s + k := by omega
      simp [Lean.Expr.liftLooseBVars', Lean.Expr.instantiate1', h, h1]
    · simp [Lean.Expr.liftLooseBVars', Lean.Expr.instantiate1', hx.2]
    · have h1 : ¬ i < s := by omega
      have h2 : ¬ i + k < s + k := by omega
      have h3 : i + k ≠ s + k := by omega
      have h4 : i ≠ s := by omega
      have h5 : ¬ i - 1 < s := by omega
      simp only [Lean.Expr.liftLooseBVars', Lean.Expr.instantiate1', h1, h2, h3, h4, h5,
        ite_false]
      congr 1; omega
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro s k; rfl
  | app f g ihf ihg =>
    intro s k; simp only [Lean.Expr.liftLooseBVars', Lean.Expr.instantiate1', ihf s k, ihg s k]
  | lam n t b bi iht ihb =>
    intro s k
    simp only [Lean.Expr.liftLooseBVars', Lean.Expr.instantiate1']
    rw [iht s k, show s + k + 1 = (s + 1) + k by omega, ihb (s + 1) k]
  | forallE n t b bi iht ihb =>
    intro s k
    simp only [Lean.Expr.liftLooseBVars', Lean.Expr.instantiate1']
    rw [iht s k, show s + k + 1 = (s + 1) + k by omega, ihb (s + 1) k]
  | letE n t v b nd iht ihv ihb =>
    intro s k
    simp only [Lean.Expr.liftLooseBVars', Lean.Expr.instantiate1']
    rw [iht s k, ihv s k, show s + k + 1 = (s + 1) + k by omega, ihb (s + 1) k]
  | mdata m e ih => intro s k; simp only [Lean.Expr.liftLooseBVars', Lean.Expr.instantiate1', ih s k]
  | proj S i e ih =>
    intro s k; simp only [Lean.Expr.liftLooseBVars', Lean.Expr.instantiate1', ih s k]

/-- Instantiations by an open term and by a closed term compose. -/
theorem inst_inst7 {x : Lean.Expr} (hx : ClosedE6 x) :
    ∀ (b a : Lean.Expr) (d : Nat),
      (b.instantiate1' a d).instantiate1' x d =
        (b.instantiate1' x (d + 1)).instantiate1' (a.instantiate1' x 0) d := by
  intro b
  induction b with
  | bvar i =>
    intro a d
    rcases Nat.lt_trichotomy i d with h | rfl | h
    · have h1 : i < d + 1 := by omega
      simp [Lean.Expr.instantiate1', h, h1]
    · have h1 : i < i + 1 := by omega
      simp only [Lean.Expr.instantiate1', Nat.lt_irrefl, ite_false, ite_true, h1]
      have := lift_inst7 hx a 0 i
      simpa using this
    · rcases Nat.lt_or_ge (d + 1) i with h' | h'
      · have h1 : ¬ i < d := by omega
        have h2 : i ≠ d := by omega
        have h3 : ¬ i - 1 < d := by omega
        have h4 : i - 1 ≠ d := by omega
        have h5 : ¬ i < d + 1 := by omega
        have h6 : i ≠ d + 1 := by omega
        simp [Lean.Expr.instantiate1', h1, h2, h3, h4, h5, h6]
      · obtain rfl : i = d + 1 := by omega
        simp [Lean.Expr.instantiate1', hx.1, hx.2, show ¬ (d + 1 < d) by omega]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro a d; rfl
  | app f g ihf ihg => intro a d; simp only [Lean.Expr.instantiate1', ihf a d, ihg a d]
  | lam n t b bi iht ihb =>
    intro a d; simp only [Lean.Expr.instantiate1', iht a d, ihb a (d + 1)]
  | forallE n t b bi iht ihb =>
    intro a d; simp only [Lean.Expr.instantiate1', iht a d, ihb a (d + 1)]
  | letE n t v b nd iht ihv ihb =>
    intro a d; simp only [Lean.Expr.instantiate1', iht a d, ihv a d, ihb a (d + 1)]
  | mdata m e ih => intro a d; simp only [Lean.Expr.instantiate1', ih a d]
  | proj S i e ih => intro a d; simp only [Lean.Expr.instantiate1', ih a d]

/-- Closed iterated instantiation of a depth-0 instance. -/
theorem instL_inst07 : ∀ (γ : List Lean.Expr), (∀ y ∈ γ, ClosedE6 y) → ∀ (b a : Lean.Expr),
    instL γ (b.instantiate1' a 0) = (instLd 1 γ b).instantiate1' (instL γ a) 0 := by
  intro γ
  induction γ with
  | nil => intro _ b a; rfl
  | cons x γ ih =>
    intro hγ b a
    show instL γ ((b.instantiate1' a 0).instantiate1' x 0) =
      (instLd 1 γ (b.instantiate1' x 1)).instantiate1' (instL γ (a.instantiate1' x 0)) 0
    rw [inst_inst7 (hγ x List.mem_cons_self) b a 0]
    exact ih (fun y hy => hγ y (List.mem_cons_of_mem _ hy)) _ _

theorem instLd_forallE7 {d : Nat} {n : Name} {bi : BinderInfo} :
    ∀ (γ : List Lean.Expr) (A b : Lean.Expr),
      instLd d γ (.forallE n A b bi) = .forallE n (instLd d γ A) (instLd (d + 1) γ b) bi
  | [], _, _ => rfl
  | a :: γ, A, b => instLd_forallE7 γ (A.instantiate1' a d) (b.instantiate1' a (d + 1))

/-- `piInst` commutes with the closed instantiation. -/
theorem piInst_instL7 (γ : List Lean.Expr) (hγ : ∀ y ∈ γ, ClosedE6 y) :
    ∀ (as : List Lean.Expr) (T ty : Lean.Expr), piInst as T = some ty →
      piInst (as.map (instL γ)) (instL γ T) = some (instL γ ty) := by
  intro as
  induction as with
  | nil =>
    intro T ty h
    simp only [piInst, Option.some.injEq] at h
    subst h; rfl
  | cons a as ih =>
    intro T ty h
    cases T with
    | forallE n d b bi =>
      simp only [piInst] at h
      have h2 := ih _ _ h
      have hT : instL γ (.forallE n d b bi) = .forallE n (instL γ d) (instLd 1 γ b) bi :=
        instLd_forallE7 (d := 0) γ d b
      rw [hT]
      simp only [List.map_cons, piInst]
      rw [← instL_inst07 γ hγ b a]
      exact h2
    | _ => simp [piInst] at h

/-- `lamsOf` commutes with the closed instantiation at depth. -/
theorem lamsOf_instLd7 (γ : List Lean.Expr) :
    ∀ (k : Nat) (ty body r : Lean.Expr), lamsOf k ty body = some r → ∀ d : Nat,
      lamsOf k (instLd d γ ty) (instLd (d + k) γ body) = some (instLd d γ r) := by
  intro k
  induction k with
  | zero =>
    intro ty body r h d
    simp only [lamsOf, Option.some.injEq] at h
    subst h
    simp [lamsOf]
  | succ k ih =>
    intro ty body r h d
    cases ty with
    | forallE n dom b bi =>
      simp only [lamsOf, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      rw [instLd_forallE7]
      simp only [lamsOf]
      rw [show d + (k + 1) = d + 1 + k by omega, ih b body r' hr' (d + 1)]
      simp [instLd_lam]
    | _ => simp [lamsOf] at h

/-- The closed instantiation at depth of a constant spine. -/
theorem instLd_mkAppN7 {c : Name} {us : List Level} (d : Nat) :
    ∀ (γ as : List Lean.Expr),
      instLd d γ (mkAppN (.const c us) as.toArray) =
        mkAppN (.const c us) (as.map (instLd d γ)).toArray := by
  intro γ
  induction γ with
  | nil =>
    intro as
    have h : as.map (instLd d []) = as := by
      induction as with
      | nil => rfl
      | cons a as ih => simp only [List.map_cons, ih]; rfl
    rw [h]; rfl
  | cons x γ ih =>
    intro as
    have h1 : (mkAppN (.const c us) as.toArray).instantiate1' x d =
        mkAppN (.const c us) (as.map (·.instantiate1' x d)).toArray := by
      rw [mkAppN_eq_foldl, instantiate1'_foldl, ← mkAppN_eq_foldl]; rfl
    show instLd d γ ((mkAppN (.const c us) as.toArray).instantiate1' x d) = _
    rw [h1, ih, List.map_map]
    rfl

/-- The closed instantiation at depth `k` of a term lifted by `k`. -/
theorem instLd_lift7 (k : Nat) : ∀ (γ : List Lean.Expr), (∀ y ∈ γ, ClosedE6 y) →
    ∀ a : Lean.Expr, instLd k γ (a.liftLooseBVars' 0 k) = (instL γ a).liftLooseBVars' 0 k := by
  intro γ
  induction γ with
  | nil => intro _ a; rfl
  | cons x γ ih =>
    intro hγ a
    show instLd k γ ((a.liftLooseBVars' 0 k).instantiate1' x k) =
      (instL γ (a.instantiate1' x 0)).liftLooseBVars' 0 k
    have := lift_inst7 (hγ x List.mem_cons_self) a 0 k
    rw [Nat.zero_add] at this
    rw [this]
    exact ih (fun y hy => hγ y (List.mem_cons_of_mem _ hy)) _

/-- A bound variable below the depth is left unchanged. -/
theorem instLd_bvar_lt7 {d i : Nat} (hi : i < d) :
    ∀ γ : List Lean.Expr, instLd d γ (.bvar i) = .bvar i
  | [] => rfl
  | x :: γ => by
    show instLd d γ ((Lean.Expr.bvar i).instantiate1' x d) = _
    simp only [Lean.Expr.instantiate1', hi, ite_true]
    exact instLd_bvar_lt7 hi γ

/-- **The η-expansion commutes with the instantiation by closed values.** -/
theorem etaSpine?_instL7 {σ : EvalEnv} {c : Name} {us : List Level} {as : List Lean.Expr}
    {e' : Lean.Expr} (γ : List Lean.Expr) (hγ : ∀ y ∈ γ, ClosedE6 y)
    (hT : ∀ ci, findDecl σ.decls c = some ci →
      ClosedE6 (Pure.instLevels ci.levelParams us ci.type))
    (he : σ.etaSpine? c us as = some e') :
    σ.etaSpine? c us (as.map (instL γ)) = some (instL γ e') := by
  unfold EvalEnv.etaSpine? at he ⊢
  split at he
  · rename_i ci ar hci har
    simp only [List.length_map]
    split at he
    · rename_i hlt
      simp only [hlt, ite_true]
      obtain ⟨ty, hpi, hl⟩ := Option.bind_eq_some_iff.1 he
      have hpi' := piInst_instL7 γ hγ as _ ty hpi
      rw [instL_closed (hT ci hci) γ] at hpi'
      rw [hpi', Option.bind_some]
      have h2 := lamsOf_instLd7 γ (ar - as.length) ty _ e' hl 0
      rw [Nat.zero_add, instLd_mkAppN7, List.map_append, List.map_map, List.map_map] at h2
      rw [← instL_eq_instLd, ← instL_eq_instLd] at h2
      refine Eq.trans ?_ h2
      congr 3
      rw [List.map_map]
      congr 1
      · apply List.map_congr_left
        intro a _
        exact (instLd_lift7 _ γ hγ a).symm
      · apply List.map_congr_left
        intro i hi
        simp only [List.mem_reverse, List.mem_range] at hi
        exact (instLd_bvar_lt7 hi γ).symm
    · cases he
  · cases he

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **Subject reduction for the η step** (the `eta` case of `SrcDefeq.sound_of`). -/
theorem etaSound7 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c : Name}
    {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr}
    (he : σ.etaSpine? c us as = some e') :
    SrcConv E B lps (mkAppN (.const c us) as.toArray) e' := by
  obtain ⟨ar, har⟩ := SrcDefeq.etaSpine?_special he
  rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, -⟩ |
    ⟨rv, hrv, -⟩
  · exact SrcDefeq.eta_ctor henv hE hsub hcv
      (henv.levelParams_nodup (findDecl_eq_some (SrcDefeq.findDecl_sub hsub hcv)).1) he
  · exact SrcDefeq.eta_casesOn henv hE hsub hiv he
  · exact SrcDefeq.eta_quot henv hE hsub hqv he
  · exact SrcDefeq.eta_recr henv hE hsub hrv he

/-- A constant with δ has no special arity. -/
theorem unfold?_specialArity7 {c : Name} {ci : ConstantInfo} {body : Lean.Expr}
    (hu : σ.unfold? c = some (ci, body)) : specialArity σ c = none := by
  unfold EvalEnv.unfold? at hu
  split at hu
  · rename_i d hd
    by_cases hc : σ.axiomatized (.defnInfo d) = true ∨ (σ.casesOn? c).isSome = true ∨
        (σ.recPre? (.defnInfo d)).isSome = true
    · rcases hc with h | h | h <;> simp [h] at hu
    · have hcs : σ.casesOn? c = none := by
        cases h : σ.casesOn? c with
        | none => rfl
        | some _ => exact absurd (.inr (.inl (by simp [h]))) hc
      unfold specialArity
      rw [hd]
      simp [hcs]
  · cases hu

/-- An atom constant has no special arity. -/
theorem isAtom_specialArity7 {c : Name} (ha : σ.isAtom c = true) : specialArity σ c = none := by
  unfold EvalEnv.isAtom at ha
  split at ha
  · rename_i ci hci
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
    obtain ⟨⟨⟨-, hcs⟩, hown⟩, -⟩ := ha
    unfold specialArity
    rw [hci]
    cases ci with
    | ctorInfo => simp [OwnRules] at hown
    | recInfo => simp [OwnRules] at hown
    | quotInfo q =>
      cases hk : q.kind <;> simp_all [OwnRules, quotEvalArity]
    | _ => simp_all
  · cases ha

/-- A definition that is no recognized `casesOn` has no special arity. -/
theorem specialArity_defn7 {c : Name} {ci : ConstantInfo} (hfd : findDecl σ.decls c = some ci)
    (hdef : ci.isDefinition = true) (hcs : σ.casesOn? c = none) : specialArity σ c = none := by
  unfold specialArity
  rw [hfd]
  cases ci <;> simp_all [ConstantInfo.isDefinition]

/-- **The runs of a spine below its head's special arity**: the `eta` rule and the head rule. -/
theorem srcEvalDC_short_inv7 {c : Name} {us : List Level} {as : List Lean.Expr} {ar m : Nat}
    {v : Lean.Expr} (har : specialArity σ c = some ar) (hlt : as.length < ar)
    (h : SrcEvalDC Rule σ C m (mkAppN (.const c us) as.toArray) v) :
    (σ.etaSpine? c us as = some v ∧ m = 1) ∨
    ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (mkAppN (.const c us) as.toArray) v prems ∧
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ m = (prems.map cs1).sum + 1 := by
  have hhead : ∀ {x : Lean.Expr}, mkAppN (.const c us) as.toArray = x →
      ∀ c' us', x.getAppFn = .const c' us' → c' = c := by
    intro x hx c' us' h1
    rw [← hx, SrcDefeq.getAppFn_mkAppN_const] at h1
    cases h1; rfl
  generalize hx : mkAppN (.const c us) as.toArray = x at h
  cases h with
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    exact .inl ⟨he, rfl⟩
  | head hr hp => subst hx; exact .inr ⟨_, _, hr, hp, rfl⟩
  | beta hns | appCong hns =>
    exfalso
    apply hns
    refine ⟨c, us, _, ?_, har, ?_⟩
    · rw [← hx]; exact SrcDefeq.getAppFn_mkAppN_const c us as
    · rw [← hx, SrcDefeq.getAppNumArgs_mkAppN_const]; omega
  | zeta | proj | projProp | lit | mdata =>
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    simp [Lean.Expr.getAppFn] at h1
  | atom ha => subst hx; exact absurd ha (mkAppN_const_not_atom6 _)
  | delta hu =>
    have h1 := hhead hx _ _ rfl
    subst h1
    rw [unfold?_specialArity7 hu] at har
    cases har
  | constAtom ha =>
    have h1 := hhead hx _ _ rfl
    subst h1
    rw [isAtom_specialArity7 ha] at har
    cases har
  | deltaRec hfd hdef hcs =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [specialArity_defn7 hfd hdef hcs] at har
    cases har
  | ctor hc hl =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    unfold specialArity at har
    rw [hc] at har
    cases har
    omega
  | casesIota hcs hl | casesLitZero hcs _ hl | casesLitSucc hcs _ hl | casesProof hcs hl =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
    unfold specialArity at har
    rw [hd, hcs] at har
    cases har
    omega
  | quotMk hq hk =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    unfold specialArity at har
    simp only [hq, hk, quotEvalArity, Option.some.injEq] at har
    subst har
    simp at hlt
  | quotLift hq hk =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    unfold specialArity at har
    simp only [hq, hk, quotEvalArity, Option.some.injEq] at har
    subst har
    simp at hlt
  | recIota hr _ _ _ hni _ _ hps hms hmins =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    unfold specialArity at har
    rw [hr] at har
    cases har
    simp at hlt
    omega
  | recIotaMut hr _ _ _ hni _ _ _ _ _ _ _ hps hms hmins =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    unfold specialArity at har
    rw [hr] at har
    cases har
    simp at hlt
    omega
  | recIotaNested hr _ _ _ _ _ _ _ hni _ _ _ hps hms hmins =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    unfold specialArity at har
    rw [hr] at har
    cases har
    simp at hlt
    omega

/-- **The `eta` case** (the erasure of a spine below its arity as the erasure of its η-expansion),
relative to the closedness of the head's declared type at the levels (`hT`) and to the head rule's
own case at this erasure (`hhead`). -/
theorem fundC7_eta (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {t : LBTerm}
    (heta : σ.etaSpine? c us as = some e')
    (hT : ∀ ci, findDecl σ.decls c = some ci →
      ClosedE6 (Pure.instLevels ci.levelParams us ci.type))
    (hhead : ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (instL γs (mkAppN (.const c us) as.toArray)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ (v : Lean.Expr) (prems : List (Lean.Expr × Lean.Expr))
        (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (instL γ (mkAppN (.const c us) as.toArray)) v prems →
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) → (prems.map cs1).sum + 1 ≤ k →
      ∃ vb, LBEval defaultFlags L (substl γb t) vb ∧
        ValRelC7 E B lps Rule σ C L (k - ((prems.map cs1).sum + 1)) T₀ v vb)
    (ih : FundC7 E B lps Rule σ C L K Γ Δ e' t) :
    FundC7 E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) as.toArray) t := by
  intro k hkK γs γ γb hTy hR t₀ T₀ ht hty v m hm hv
  obtain ⟨hl1, hl2, hRe⟩ := hR
  have mem_of {α : Type} {l : List α} {Q : α → Prop} (h : ∀ j y, l[j]? = some y → Q y) :
      ∀ y ∈ l, Q y := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact h j _ (List.getElem?_eq_getElem hj)
  have hclγ : ∀ y ∈ γ, ClosedE6 y := mem_of fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y₀ y yb hy₀ hy hyb).2.2.1
  have hclγs : ∀ y ∈ γs, ClosedE6 y := mem_of fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y y₁ yb hy hy₁ hyb).2.1
  have ht0 := ht
  rw [instL_mkAppN7] at ht hv
  obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt heta
  rcases srcEvalDC_short_inv7 har (by simpa using hlt) hv with ⟨he'', rfl⟩ |
    ⟨prems, cs1, hr, hp, rfl⟩
  · rw [etaSpine?_instL7 γ hclγ hT heta] at he''
    cases he''
    obtain ⟨t', ht', hd⟩ := etaSound7 henv hE hsub (etaSpine?_instL7 γs hclγs hT heta) ht hty
    obtain ⟨x, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam heta
    have hatom : SrcEvalDC Rule σ C 1 (instL γ (.lam x A b bi)) (instL γ (.lam x A b bi)) := by
      rw [instL_eq_instLd, instLd_lam]
      exact .atom trivial
    exact ih k hkK γs γ γb hTy ⟨hl1, hl2, hRe⟩ t' T₀ ht' hd.right _ 1 hm hatom
  · exact hhead k γs γ γb hTy ⟨hl1, hl2, hRe⟩ t₀ T₀ ht0 hty v prems cs1
      (by rw [instL_mkAppN7]; exact hr) hp hm

end

end EraseProof.Partial
