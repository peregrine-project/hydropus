import EraseProof.Partial.LogRelC7
import MetaleanExt.Compat.Typing.Inversion

/-!
# The `ctor` case of the fundamental lemma over `SrcEvalDC`

`fundC7_ctor`: an erasure by the `ctor` rule of a constructor spine satisfies `FundC7`. A spine with
more arguments than the constructor's arity has no typed image (`ctor_arity_of_typed7`), so the
spine is at the arity (its parameters and fields). The runs of the value instance are the `ctor` rule and
the head rule (`srcEvalDC_ctor_inv7`; `beta` and `appCong` need a spine longer than the special
arity, every other rule reads another kind of declaration or needs fewer arguments). A `ctor` run
evaluates the arguments; their runs are matched by the arguments' motives (`ih`), the λ□
constructor applied to the λ□ arguments runs to the constructor applied to their values
(the λ□ environment holding the constructor, `hL`), and the values are related
by the constructor clause of the value relation, with the static arguments typed by `satTr_ctor_typed`. The
head rule is the rule's own case (`hhead`).

Counterpart: the `eval_construct` case of MetaRocq's `erases_correct`
(`MR E/ErasureCorrectness.v`); CertiRocq's `preord_exp_constr_compat`.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

/-- Iterated instantiation of a constant spine instantiates its arguments. -/
theorem instL_mkAppN7 {c : Name} {us : List Level} : ∀ (γ as : List Lean.Expr),
    instL γ (mkAppN (.const c us) as.toArray) = mkAppN (.const c us) (as.map (instL γ)).toArray
  | [], as => by
    have h : as.map (instL []) = as := by
      induction as with
      | nil => rfl
      | cons a as ih => simp only [List.map_cons, ih]; rfl
    rw [h]; rfl
  | x :: γ, as => by
    have h1 : (mkAppN (.const c us) as.toArray).instantiate1' x =
        mkAppN (.const c us) (as.map (·.instantiate1' x)).toArray := by
      rw [mkAppN_eq_foldl, instantiate1'_foldl, ← mkAppN_eq_foldl]; rfl
    show instL γ ((mkAppN (.const c us) as.toArray).instantiate1' x) = _
    rw [h1, instL_mkAppN7 γ, List.map_map]
    rfl

/-- `substl` of a λ□ spine. -/
theorem substl_mkApps7 (ts : List LBTerm) : ∀ (as : List LBTerm) (f : LBTerm),
    substl ts (mkApps f as) = mkApps (substl ts f) (as.map (substl ts))
  | [], _ => rfl
  | a :: as, f => by
    simp only [mkApps, List.map_cons]
    rw [substl_mkApps7 ts as (.app f a), substl_app]

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **The runs of a saturated constructor spine**: the `ctor` rule and the head rule. -/
theorem srcEvalDC_ctor_inv7 {c : Name} {us : List Level} {cv : ConstructorVal}
    {as : List Lean.Expr} {m : Nat} {v : Lean.Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hlen : as.length = cv.numParams + cv.numFields)
    (h : SrcEvalDC Rule σ C m (mkAppN (.const c us) as.toArray) v) :
    (∃ (cs1 : Nat → Nat) (vs : List Lean.Expr), as.length = vs.length ∧
      (∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEvalDC Rule σ C (cs1 i) a w) ∧
      m = sumBelow cs1 as.length + 1 ∧ v = mkAppN (.const c us) vs.toArray) ∨
    ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (mkAppN (.const c us) as.toArray) v prems ∧
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ m = (prems.map cs1).sum + 1 := by
  have hsa : specialArity σ c = some (cv.numParams + cv.numFields) := by
    unfold specialArity; rw [hc]
  have hhead : ∀ {x : Lean.Expr}, mkAppN (.const c us) as.toArray = x →
      ∀ c' us', x.getAppFn = .const c' us' → c' = c := by
    intro x hx c' us' h1
    rw [← hx, SrcDefeq.getAppFn_mkAppN_const] at h1
    cases h1; rfl
  generalize hx : mkAppN (.const c us) as.toArray = x at h
  cases h with
  | ctor hc' hl1 hl2 hruns =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    exact .inl ⟨_, _, hl2, hruns, rfl, rfl⟩
  | head hr hp => subst hx; exact .inr ⟨_, _, hr, hp, rfl⟩
  | beta hns | appCong hns =>
    exfalso
    apply hns
    refine ⟨c, us, _, ?_, hsa, ?_⟩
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
    unfold EvalEnv.unfold? at hu
    rw [hc] at hu
    cases hu
  | constAtom ha =>
    have h1 := hhead hx _ _ rfl
    subst h1
    unfold EvalEnv.isAtom at ha
    rw [hc] at ha
    simp [OwnRules] at ha
  | deltaRec hfd hdef =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hfd
    cases hfd
    cases hdef
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt he
    rw [hsa] at har
    cases har
    omega
  | casesIota hcs' | casesLitZero hcs' | casesLitSucc hcs' | casesProof hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs'
    rw [hc] at hd
    cases hd
  | quotMk hq | quotLift hq =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq
    cases hq
  | recIota hq | recIotaMut hq | recIotaNested hq =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hq
    cases hq

/-- **The static type of a constructor spine at its arity is no Π-type**: the image is the
constructor node (`ctorSat` without extra arguments), typed at its inductive type
(`Defeq.ctor_inv`). -/
theorem ctor_ty_not_pi7 (hE : EnvWF E) {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {kk : Fin (ι.nctors s)} {o : List Nat} {us : List Level}
    {bs' : List (Metalean.Expr ζ lps.length 0)} {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (hsat : SatTr E lps (.ctor η s kk o) us bs' t₀)
    (hlen : bs'.length = ι.nparams + ((ι.ctors s kk).nfields + (ι.ctors s kk).nrecFields))
    (hty : E[.nil] ⊢ t₀ : T₀) {A : Metalean.Expr ζ lps.length 0}
    {Bd : Metalean.Expr ζ lps.length 1}
    (hc : T₀ = .forallE A Bd ∨ E[.nil] ⊢ T₀ ≡ .forallE A Bd typ) : False := by
  cases hsat with
  | ctorSat ps fs rest fds recFds hls hfs hord hperm =>
    have hr : rest = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_ofFn] at hlen
      omega
    subst hr
    simp only [Metalean.Expr.appList, List.foldl_nil] at hty
    obtain ⟨_, _, _, -, -, -, -, hT⟩ := Metalean.Defeq.ctor_inv hty
    rcases hc with rfl | h
    · exact EraseProof.TypeEq.forallE_ne_ind hE .nil hT
    · exact EraseProof.TypeEq.forallE_ne_ind hE .nil (h.symm.trans hT)
  | ctorEta _ hlt _ => omega

/-- **The static type of a constructor spine at its arity is no quotient type**
(`Defeq.ctor_inv`, `ind_ne_quot7`): the quotient clause is vacuous at a constructor value.
Counterpart: none (Rocq has no primitive quotients). -/
theorem ctor_ty_not_quot7 (hE : EnvWF E) {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {kk : Fin (ι.nctors s)} {o : List Nat} {us : List Level}
    {bs' : List (Metalean.Expr ζ lps.length 0)} {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (hsat : SatTr E lps (.ctor η s kk o) us bs' t₀)
    (hlen : bs'.length = ι.nparams + ((ι.ctors s kk).nfields + (ι.ctors s kk).nrecFields))
    (hty : E[.nil] ⊢ t₀ : T₀) {θ : Metalean.Head ζ .quot} {u : Metalean.Level lps.length}
    {α r : Metalean.Expr ζ lps.length 0} (hc : E[.nil] ⊢ T₀ ≡ .quot θ u α r typ) : False := by
  cases hsat with
  | ctorSat ps fs rest fds recFds hls hfs hord hperm =>
    have hr : rest = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_ofFn] at hlen
      omega
    subst hr
    simp only [Metalean.Expr.appList, List.foldl_nil] at hty
    obtain ⟨_, _, _, -, -, -, -, hT⟩ := Metalean.Defeq.ctor_inv hty
    exact ind_ne_quot7 hE .nil (hT.symm.trans hc)
  | ctorEta _ hlt _ => omega

/-- **The static type of a constructor spine at its arity is no inductive type of a `Prop`
block** when the constructor's block is not in `Prop` (`Defeq.ctor_inv`, `ind_head_eq7`): the
clause on `Prop` blocks is vacuous at a constructor value erased by the `ctor` rule. Counterpart:
the premise `~~ isPropositional` of MetaRocq's `erases_tConstruct` (`MR E/Extract.v`). -/
theorem ctor_ty_not_propInd7 (hE : EnvWF E) {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {kk : Fin (ι.nctors s)} {o : List Nat} {us : List Level}
    {bs' : List (Metalean.Expr ζ lps.length 0)} {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (hsat : SatTr E lps (.ctor η s kk o) us bs' t₀)
    (hlen : bs'.length = ι.nparams + ((ι.ctors s kk).nfields + (ι.ctors s kk).nrecFields))
    (hty : E[.nil] ⊢ t₀ : T₀) (hnz : (E.get η).block.level ≠ .zero)
    {ι' : Metalean.IndSig} {η' : Metalean.Head ζ (.inductive ι')} {s' : Fin ι'.nsorts}
    {ls' : Fin ι'.nlevels → Metalean.Level lps.length}
    {ps' : Fin ι'.nparams → Metalean.Expr ζ lps.length 0}
    {is' : Fin (ι'.nindices s') → Metalean.Expr ζ lps.length 0}
    (hc : E[.nil] ⊢ T₀ ≡ .ind η' s' ls' ps' is' typ)
    (hz : (E.get η').block.level = .zero) : False := by
  cases hsat with
  | ctorSat ps fs rest fds recFds hls hfs hord hperm =>
    have hr : rest = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_ofFn] at hlen
      omega
    subst hr
    simp only [Metalean.Expr.appList, List.foldl_nil] at hty
    obtain ⟨_, _, _, -, -, -, -, hT⟩ := Metalean.Defeq.ctor_inv hty
    have hh := ind_head_eq7 hE .nil (hT.symm.trans hc)
    cases hh
    exact hnz hz
  | ctorEta _ hlt _ => omega

/-- **A typed image of a constructor spine has at most the constructor's arity**: an extra
argument would apply the constructor node, typed at an inductive type, as a function. -/
theorem ctor_arity_of_typed7 (hE : EnvWF E) {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {kk : Fin (ι.nctors s)} {o : List Nat}
    {us : List Level} {bs' : List (Metalean.Expr ζ lps.length 0)}
    {t₀ T₀ : Metalean.Expr ζ lps.length 0} (hsat : SatTr E lps (.ctor η s kk o) us bs' t₀)
    (hty : E[.nil] ⊢ t₀ : T₀) :
    bs'.length ≤ ι.nparams + ((ι.ctors s kk).nfields + (ι.ctors s kk).nrecFields) := by
  cases hsat with
  | ctorSat ps fs rest fds recFds hls hfs hord hperm =>
    cases rest with
    | nil => simp [hfs]
    | cons r rest' =>
      exfalso
      obtain ⟨⟨F, hf⟩, -⟩ := InstPre.appList_inv (as := rest') hty
      obtain ⟨A, B', hc, -, -⟩ := hf.app_inv
      obtain ⟨_, _, _, -, -, -, -, hT⟩ := Metalean.Defeq.ctor_inv hc
      exact EraseProof.TypeEq.forallE_ne_ind hE .nil hT
  | ctorEta _ hlt _ => omega

/-- **The `ctor` case** (a spine of an over-applied constructor has no typed image,
`ctor_arity_of_typed7`), relative to the λ□ environment holding the
constructor (`hL`) and to the head rule's own case at this erasure (`hhead`). -/
theorem fundC7_ctor (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {cv : ConstructorVal} {iid : InductiveId} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {us : List Level}
    {as : List Lean.Expr} {as' : List LBTerm}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hnp : ¬ PropInductive E B cv.induct)
    (hid : IndIdOf σ cv.induct = some iid)
    (hle : cv.numParams + cv.numFields ≤ as.length) (hlen : as.length = as'.length)
    (hL : ∃ (mib : MutualInductiveBody) (ob : OneInductiveBody) (cb : ConstructorBody),
      lookupCtor L iid cv.cidx = some (mib, ob, cb) ∧
        cv.numParams + cv.numFields ≤ mib.npars + cb.nargs)
    (hhead : ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (instL γs (mkAppN (.const c us) as.toArray)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ (v : Lean.Expr) (prems : List (Lean.Expr × Lean.Expr))
        (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (instL γ (mkAppN (.const c us) as.toArray)) v prems →
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) → (prems.map cs1).sum + 1 ≤ k →
      ∃ vb, LBEval defaultFlags L (substl γb (mkApps (.construct iid cv.cidx []) as')) vb ∧
        ValRelC7 E B lps Rule σ C L (k - ((prems.map cs1).sum + 1)) T₀ v vb)
    (ih : ∀ (i : Nat) (a : Lean.Expr) (a' : LBTerm), as[i]? = some a → as'[i]? = some a' →
      FundC7 E B lps Rule σ C L K Γ Δ a a') :
    FundC7 E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) as.toArray)
      (mkApps (.construct iid cv.cidx []) as') := by
  intro k hkK γs γ γb hT hR t₀ T₀ ht hty v m hm hv
  have ht0 := ht
  rw [instL_mkAppN7] at ht hv
  obtain ⟨ι, η, s, kk, o, hB, -, hnp', hnf, hmo, hBi⟩ :=
    henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
  have hnz : (E.get η).block.level ≠ .zero := fun hz => hnp ⟨ι, η, s, hBi, hz⟩
  obtain ⟨bs', hlb, hargs, hsat⟩ := TrM.special_inv hB rfl ht
  have htyped := SrcDefeq.satTr_ctor_typed hmo hsat hty
  have hex : as.length = cv.numParams + cv.numFields := by
    have := ctor_arity_of_typed7 hE hsat hty
    simp only [List.length_map] at hlb
    omega
  have hlenM : (as.map (instL γ)).length = cv.numParams + cv.numFields := by simp [hex]
  rcases srcEvalDC_ctor_inv7 hc hlenM hv with ⟨cs1, vs, hlv, hruns, rfl, rfl⟩ |
    ⟨prems, cs1, hr, hp, rfl⟩
  · obtain ⟨mib, ob, cb, hlk, hle⟩ := hL
    obtain ⟨hl1, hl2, hRe⟩ := hR
    have hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
        StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x :=
        fun i x₀ x hx₀ hx => by
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact ⟨(hRe i x₀ x xb hx₀ hx hxb).1, (hRe i x₀ x xb hx₀ hx hxb).2.1,
        (hRe i x₀ x xb hx₀ hx hxb).2.2.1⟩
    simp only [List.length_map] at hlb hlv hm ⊢
    have hstep : ∀ i, i < as.length → ∃ y : LBTerm × Metalean.Expr ζ lps.length 0,
        ∀ (a : Lean.Expr) (a' : LBTerm) (b : Metalean.Expr ζ lps.length 0) (w : Lean.Expr),
          as[i]? = some a → as'[i]? = some a' → bs'[i]? = some b → vs[i]? = some w →
          LBEval defaultFlags L (substl γb a') y.1 ∧ E[.nil] ⊢ b : y.2 ∧
          ValRelC7 E B lps Rule σ C L (k - cs1 i) y.2 w y.1 := by
      intro i hi
      obtain ⟨a, ha⟩ : ∃ a, as[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨b, hb⟩ : ∃ b, bs'[i]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w, hw⟩ : ∃ w, vs[i]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨A, hA⟩ := htyped b (List.mem_of_getElem? hb)
      have hia : (List.map (instL γs) as)[i]? = some (instL γs a) := by simp [ha]
      have hib : (List.map (instL γ) as)[i]? = some (instL γ a) := by simp [ha]
      have hci : cs1 i ≤ k := by
        have := le_sumBelow (f := cs1) (n := as.length) (i := i) hi
        omega
      obtain ⟨y, hy1, hy2⟩ := ih i a a' ha ha' k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ b A
        (hargs i _ _ hia hb) hA w (cs1 i) hci (hruns i _ _ hib hw)
      refine ⟨(y, A), fun a₁ a₁' b₁ w₁ h1 h2 h3 h4 => ?_⟩
      rw [ha] at h1; rw [ha'] at h2; rw [hb] at h3; rw [hw] at h4
      cases h1; cases h2; cases h3; cases h4
      exact ⟨hy1, hA, hy2⟩
    obtain ⟨ys, hys, hysR⟩ := SimInd.choose_list hstep
    have hget : ∀ (i : Nat) (y : LBTerm × Metalean.Expr ζ lps.length 0), ys[i]? = some y →
        ∃ a a' b w, as[i]? = some a ∧ as'[i]? = some a' ∧ bs'[i]? = some b ∧ vs[i]? = some w ∧
          LBEval defaultFlags L (substl γb a') y.1 ∧ E[.nil] ⊢ b : y.2 ∧
          ValRelC7 E B lps Rule σ C L (k - cs1 i) y.2 w y.1 := by
      intro i y hy
      have hi : i < as.length := by rw [← hys]; exact (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨a, ha⟩ : ∃ a, as[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨b, hb⟩ : ∃ b, bs'[i]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w, hw⟩ : ∃ w, vs[i]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact ⟨a, a', b, w, ha, ha', hb, hw, hysR i y hy a a' b w ha ha' hb hw⟩
    refine ⟨mkApps (.construct iid cv.cidx []) (ys.map Prod.fst), ?_, ?_⟩
    · rw [substl_mkApps7, substl_closed0 (t := .construct iid cv.cidx []) rfl γb]
      refine SimInd.lbeval_construct hlk _ _ (by simp [hys, hlen]) (by simp; omega)
        fun i a y ha hy => ?_
      simp only [List.getElem?_map, Option.map_eq_some_iff] at ha hy
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨y', hy', rfl⟩ := hy
      obtain ⟨_, a'', _, _, _, ha'', _, _, hev, -, -⟩ := hget i y' hy'
      rw [ha'] at ha''; cases ha''
      exact hev
    · obtain ⟨j, hj⟩ : ∃ j, j = k - (sumBelow cs1 as.length + 1) := ⟨_, rfl⟩
      rw [← hj]
      cases j with
      | zero => exact valRelC7_zero
      | succ j =>
        rw [ValRelC7]
        refine .inr ⟨fun A Bd hcd => (ctor_ty_not_pi7 hE hsat (by omega) hty hcd).elim,
          fun _ ι' η' s' ls ps is _ => .inr ⟨c, us, cv, iid, as.map (instL γs), vs,
            ys.map Prod.fst, hc, hid, rfl, rfl, by simp; omega, by simp [hys]; omega,
            ⟨t₀, ht, hty⟩, fun n x₀ x xb h1 h2 h3 => ?_⟩,
          fun θ u α r _ _ _ hq => (ctor_ty_not_quot7 hE hsat (by omega) hty hq).elim,
          fun ι' η' s' ls' ps' is' hc' hz =>
            (ctor_ty_not_propInd7 hE hsat (by omega) hty hnz hc' hz).elim⟩
        simp only [List.getElem?_map, Option.map_eq_some_iff] at h1 h3
        obtain ⟨a, ha, rfl⟩ := h1
        obtain ⟨y, hy, rfl⟩ := h3
        obtain ⟨a₂, a', b, w, ha₂, -, hb, hw, -, hbA, hrel⟩ := hget n y hy
        rw [ha] at ha₂; cases ha₂
        rw [h2] at hw; cases hw
        have hn : n < as.length := (List.getElem?_eq_some_iff.mp ha).1
        have hsn := le_sumBelow (f := cs1) (n := as.length) (i := n) hn
        refine ⟨StaticOfC8.mk' (e := a) (hruns n _ _ (by simp [ha]) h2).toD hl1 hlink, b, y.2,
          hargs n _ _ (by simp [ha]) hb, hbA, valRelC7_mono (by omega) hrel⟩
  · obtain ⟨vb, h1, h2⟩ := hhead k γs γ γb hT hR t₀ T₀ ht0 hty v prems cs1
      (by rw [instL_mkAppN7]; exact hr) hp hm
    exact ⟨vb, h1, h2⟩

end

end EraseProof.Partial
