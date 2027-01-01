import NaturalModel.Er.Gen.WalkAlt
import NaturalModel.Er.Gen.WalkCtor
import NaturalModel.Er.Gen.CasesParts
import NaturalModel.Er.Gen.SelfTag
import EraseProof.Core.Route6.Card6K

/-!
# Terms that are equal to a variable by what the matches say

Below `match m with | n + 2 => …` the term `n + 1` is equal to a field of `m`, so a recursive call at `n + 1` is a call at
a smaller argument. `FactOK.branch`: in the branch of a constructor the fact of the match holds. `eqVar_snd`: a term
for which `eqVar` finds a position is equal to the variable at this position, under the guards of the context.
`isLt_snd`: a term that `isLt` accepts is structurally smaller.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4

variable {ζ : Sigs} {E : Env ζ}

/-! ## The fact of a branch -/

theorem withFact_get {f : Option Fact} {gs : List Tag} {q : Nat} {g : SlotTag} (h : (withFact f gs)[q]? = some g) :
    gs[q]? = some g.tag ∧ (g.fact = none ∨ g.fact = f ∧ q + 1 = gs.length) := by
  unfold withFact at h
  rw [List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨g₀, h1, rfl⟩ := h
  refine ⟨h1, ?_⟩
  by_cases hq : q + 1 = gs.length
  · exact .inr ⟨by simp [hq], hq⟩
  · exact .inl (by simp [hq])

theorem withFact_length (f : Option Fact) (gs : List Tag) : (withFact f gs).length = gs.length := by simp [withFact]

section branch

variable {B : Binds ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {m n : Nat}
  {C : Cx ζ (Lab ζ) m n} {ls : Fin ι.nlevels → Metalean.Level 0} {ps : Fin ι.nparams → Metalean.Expr ζ 0 n}

/-- **In the branch of a constructor the major premise is equal to the constructor at the fields.** -/
theorem FactOK.branch (hE : EnvWF E) (hΓ : E[C.Γ] ⊢ ok) {maj : Metalean.Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Metalean.Expr ζ 0 n} (hmaj : E[C.Γ] ⊢ maj : .ind η s ls ps is) {vy : Fin m}
    (hvy : E[C.Γ] ⊢ maj ≡ C.s vy : .ind η s ls ps is) {cn : Name} {o ord : List Nat} (hB : B cn = some (.ctor η s c o))
    (hperm : CasesWhred.FieldsPerm o (List.ofFn (fieldArg (n := n) (ζ := ζ) s c ord)) (ι.ctors s c).fieldOrdinary
      (ι.ctors s c).fieldRecursive) (G : Guards ζ _) (i : Nat) (hi : i ≤ ord.length) (hio : i = ord.length) :
    FactOK E B (Cx.first { C.over (((E.get η).block.ctors s c).fieldTele η ls ps) (wkF s c) with
      eqs := (wkF s c maj, fieldNode η s c ls ps) :: G } (fieldArg s c ord) i hi) ⟨vy.val, m, i, cn⟩ := by
  subst hio
  have hB' : Metalean.InductiveWF E (E.get η).block := (hE.entryWF η).block
  obtain ⟨_, hr⟩ := hmaj.regular
  obtain ⟨hps, -⟩ := Defeq.ind_typed hE hr
  have hnode := Defeq.ctor_congr hB' (fun p => Metalean.CtorWF.fieldParams ((E.get η).block.ctors s c) p hps)
    (fun f => (hB'.ctors s c).fieldOrdinary (η := η) (Γ := C.Γ) (ls := ls) f hps)
    (fun f => (hB'.ctors s c).fieldRecursive (η := η) (ls := ls) f hΓ hps)
  have e : wkF s c (.ind η s ls ps is) = .ind η s ls (fun p => wkF s c (ps p)) fun p => wkF s c (is p) := by
    rw [wkF_eq]
    show Metalean.Expr.ind η s ls (fun p => (ps p).subst _) (fun p => (is p).subst _) = _
    congr 1 <;> funext p <;> exact (wkF_eq _).symm
  have hv : E[C.Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ wkF s c maj ≡ wkF s c (C.s vy) :
      wkF s c (.ind η s ls ps is) := wk2_typed hvy
  have es : Fin.append (fun v => wkF s c (C.s v)) (fun a : Fin ord.length => fieldArg s c ord (a.castLE hi)) (Fin.castAdd _ vy) =
      wkF s c (C.s vy) := Fin.append_left _ _ vy
  refine ⟨Fin.castAdd _ vy, ι, η, s, c, o, ls, _, fun p => wkF s c (is p), _, _, List.ofFn (fieldArg s c ord), rfl, hB, ?_, ⟨_, hnode⟩, ?_,
    by simp, fun j z hz => ?_, hperm⟩
  · rw [e] at hv
    exact Eq.mpr (congrArg (fun x => E[_] ⊢ x : _) es) hv.right
  · refine Eq.mpr (congrArg (fun x => CvG E _ _ x _) es) ?_
    exact .trans (.defeq hv.symm) (.guard List.mem_cons_self ⟨_, hv.left⟩ ⟨_, hnode⟩)
  · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hz
    have hj' : j < ord.length := by simpa using hj
    refine ⟨Fin.natAdd m ⟨j, hj'⟩, rfl, ?_⟩
    refine (Fin.append_right _ _ (⟨j, hj'⟩ : Fin ord.length)).trans ?_
    simp

end branch

/-! ## Literals -/

section lit

variable {P : List ConstantInfo} {B : Binds ζ} {lps : List Name}

/-- The order of the fields of a constructor of `Nat` is that of the declaration. -/
theorem natCtor_order (henv : ProgEnv P ζ E B) {η : Head ζ (.inductive natSig)} {c : Name} {k : Fin (natSig.nctors 0)}
    {o : List Nat} (h : B c = some (.ctor η 0 k o)) :
    MetaOrderOK o (natSig.ctors 0 k).nfields (natSig.ctors 0 k).nrecFields := by
  obtain ⟨lps, Is, Cs, Rs, orders, hb⟩ := CasesWhred.ProgEnv.block henv η
  obtain ⟨⟨_, _, _, _, hIB⟩, -, -, -, -, ho⟩ := hb
  obtain rfl := ho _ _ _ _ h
  exact (hIB.ctor 0 k).2.2.2.2.2.2.2

/-- **A literal is the numeral** written with the constructors of `Nat`. -/
theorem trM_go (henv : ProgEnv P ζ E B) {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {η : Head ζ (.inductive natSig)} {o₀ o₁ : List Nat} (h₀ : B ``Nat.zero = some (.ctor η 0 0 o₀))
    (h₁ : B ``Nat.succ = some (.ctor η 0 1 o₁)) : ∀ k, TrM E B lps Γ Δ (unLit.go k) (natLitM η k) := by
  have hls : TrLevels lps List.nil 0 = some Fin.elim0 := by
    simp only [TrLevels, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      List.length_nil, ↓reduceDIte, Option.some.injEq]
    funext x; exact x.elim0
  have e0 : ∀ {α : Type} (f g : Fin 0 → α), f = g := fun f g => funext fun x => x.elim0
  intro k
  induction k with
  | zero =>
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := natCtor_order henv h₀
    obtain rfl : o₀ = List.nil := List.length_eq_zero_iff.1 (by rw [hp.length_eq]; rfl)
    have hz : natLitM η 0 = ((Metalean.Expr.ctor η 0 0 Fin.elim0 Fin.elim0 Fin.elim0
        Fin.elim0).appList List.nil : Metalean.Expr ζ lps.length n) := by
      simp only [natLitM, Metalean.Expr.appList]
      congr 1 <;> exact e0 _ _
    rw [hz]
    exact TrM.special (as := List.nil) (as' := List.nil) h₀ rfl rfl (fun _ _ _ h => nomatch h)
      (SatTr.ctorSat (ι := natSig) (η := η) (s := 0) (c := 0) Fin.elim0 List.nil List.nil Fin.elim0
        Fin.elim0 hls rfl rfl fun o => o.elim0)
  | succ k ih =>
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := natCtor_order henv h₁
    obtain rfl : o₁ = 0 :: List.nil := List.perm_singleton.mp hp
    have hs : natLitM η (k + 1) = ((Metalean.Expr.ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0
        ![natLitM η k]).appList List.nil : Metalean.Expr ζ lps.length n) := by
      simp only [natLitM, Metalean.Expr.appList]
      congr 1 <;> exact e0 _ _
    rw [hs]
    refine TrM.special (as := unLit.go k :: List.nil) (as' := natLitM η k :: List.nil) h₁ rfl rfl ?_
      (SatTr.ctorSat (ι := natSig) (η := η) (s := 0) (c := 1) Fin.elim0 (natLitM η k :: List.nil) List.nil
        Fin.elim0 ![natLitM η k] hls rfl rfl fun o => ⟨0, natLitM η k, ?_⟩)
    · intro j a a' h1 h2
      rcases j with _ | j <;> simp at h1 h2
      subst h1 h2
      exact ih
    · obtain ⟨o, ho'⟩ := o
      obtain rfl : o = 0 := by change o < 0 + 1 at ho'; omega
      exact ⟨rfl, rfl, CasesWhred.append_elim0 _ _⟩

theorem unLit_getAppFn : ∀ e : Expr, (unLit true e).getAppFn = e.getAppFn
  | .app f a => by simp only [unLit, Expr.getAppFn]; exact unLit_getAppFn f
  | .lit (.natVal _) => by simp [unLit]
  | .lit (.strVal _) => rfl
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .lam .. | .forallE .. | .letE .. | .mdata .. | .proj .. => rfl

theorem unLit_mkAppN (c : Name) (us : List Level) (hd : Bool) (as : List Expr) :
    unLit hd (mkAppN (.const c us) as.toArray) = mkAppN (.const c us) (as.map (unLit false)).toArray := by
  rw [mkAppN_toArray, mkAppN_toArray]
  induction as using List.reverseRecOn generalizing hd with
  | nil => rfl
  | append_singleton as a ih => simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.map_cons, List.map_nil, unLit, ih]

/-- `unLit` keeps the translation. -/
theorem trM_unLit (henv : ProgEnv P ζ E B) {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {T : Metalean.Expr ζ lps.length n} {e : Expr} (h : TrM E B lps Γ Δ e T) : ∀ hd, TrM E B lps Γ Δ (unLit hd e) T := by
  induction h with
  | bvar h => exact fun _ => .bvar h
  | fvar h => exact fun _ => .fvar h
  | sort h => exact fun _ => .sort h
  | const h h' => exact fun _ => .const h h'
  | lit h h₀ h₁ =>
    intro hd
    unfold unLit
    split
    · exact trM_go henv h₀ h₁ _
    · exact .lit h h₀ h₁
  | special hc hb hlen _ hs ih =>
    intro hd
    rw [unLit_mkAppN]
    refine .special hc hb (by simpa using hlen) (fun i a a' ha ha' => ?_) hs
    rw [List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    exact ih i a₀ a' ha₀ ha' false
  | app hn _ _ ihf iha =>
    exact fun _ => .app (fun ⟨c, us, b, hc, hb⟩ => hn ⟨c, us, b, by rw [← unLit_getAppFn]; exact hc, hb⟩)
      (ihf true) (iha false)
  | lam hA hb _ _ => exact fun _ => .lam hA hb
  | forallE hA hb _ _ => exact fun _ => .forallE hA hb
  | letE hT hv hb _ _ _ => exact fun _ => .letE hT hv hb
  | mdata h _ => exact fun _ => .mdata h
  | projStruct hst hi hS he hT _ => exact fun _ => .projStruct hst hi hS he hT
  | projProof hi hS h₁ h₂ h₃ h₄ h₅ he hT _ => exact fun _ => .projProof hi hS h₁ h₂ h₃ h₄ h₅ he hT

end lit

/-! ## Positions -/

section

variable {R : Option (Rc ζ)} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {w : WCtx}
  {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}
  {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

/-- The variable at a position. -/
theorem slot_snd (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {i : Nat} (hi : i < m) {x : FVarId} {g : SlotTag}
    (hx : xs[xs.length - 1 - i]? = some (some (x, g))) : ∃ (v : Fin m) (t : Metalean.Expr ζ w.lps.length n₀), v.val = i ∧
      Δ₀.findF x = some t ∧ C.s v = tm us τ t ∧ TagOK E B R C g (tm us τ t) := by
  obtain ⟨v, t, hv, ht, hs, -, hg⟩ := h.scope _ x g hx
  have := h.len
  exact ⟨v, t, by omega, ht, hs, hg⟩

theorem posOf_snd (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {x : FVarId} {i : Nat} (hp : posOf xs x = some i) :
    ∃ (v : Fin m) (t : Metalean.Expr ζ w.lps.length n₀), v.val = i ∧ Δ₀.findF x = some t ∧ C.s v = tm us τ t := by
  unfold posOf at hp
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨hj1, hj2, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
  have hl := h.len
  split at hj2
  · rename_i y g hy
    obtain rfl := (fvarId_beq_iff _ _).1 hj2
    obtain ⟨v, t, hv, ht, hs, -⟩ := h.scope j y g (by rw [List.getElem?_eq_getElem hj1, hy])
    exact ⟨v, t, by omega, ht, hs⟩
  · cases hj2

/-- The fact that the walk writes down speaks of the major premise and the constructor. -/
theorem factOf_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr}
    {t T : Metalean.Expr ζ w.lps.length n₀} (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : E[Γ₀] ⊢ t : T) {iv : InductiveVal}
    {c nf : Nat} {f : Fact} (hf : factOf w.decls w.self ls xs e iv c nf = some f) :
    ∃ v : Fin m, f = ⟨v.val, m, nf, f.c⟩ ∧ iv.ctors[c]? = some f.c ∧ E[C.Γ] ⊢ tm us τ t ≡ C.s v : tm us τ T := by
  unfold factOf at hf
  split at hf
  · rename_i x _ hx
    split at hf
    · rename_i y cn hy hcn
      cases hf
      obtain ⟨t', ht', hd⟩ := Pure.whnf_sound W.prog W.wf W.sub h.ok₀ h.loc he ht hx
      obtain ⟨v, t₁, hv, ht₁, hs⟩ := posOf_snd h hy
      have := NaturalModel.EraseSim.trM_fvar_inv ht'
      rw [ht₁] at this
      cases this
      exact ⟨v, by rw [hv, h.len], hcn, hs ▸ h.defeq hd⟩
    · cases hf
  · cases hf

theorem eqVars_get {rec : Expr → Option Nat} : ∀ {as : List Expr} {is : List Nat}, eqVars rec as = some is →
    as.length = is.length ∧ ∀ (j : Nat) a, as[j]? = some a → ∃ i, is[j]? = some i ∧ rec a = some i
  | [], is, h => by cases h; exact ⟨rfl, fun j a h => by simp at h⟩
  | a :: as, is, h => by
    unfold eqVars at h
    split at h
    · rename_i i is' h1 h2
      cases h
      obtain ⟨hl, hg⟩ := eqVars_get h2
      refine ⟨by simp [hl], fun j b hb => ?_⟩
      cases j with
      | zero => cases hb; exact ⟨i, rfl, h1⟩
      | succ j => exact hg j b (by simpa using hb)
    · cases h

theorem exprsEq_sound : ∀ {as bs : List Expr}, exprsEq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [exprsEq, Bool.and_eq_true] at h
    rw [Middle.Feat.BrecOn.exprEqE_sound h.1, exprsEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [exprsEq] at h

omit R us in
/-- `TrM.ctor_inv` with the levels. -/
theorem trM_ctor_inv {lps : List Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {D : Name}
    {vs : List Level} {as : List Expr} {t : Metalean.Expr ζ lps.length n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {o : List Nat} (hB : B D = some (.ctor η s c o))
    (hlen : as.length = ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
    (h : TrM E B lps Γ Δ (mkAppN (.const D vs) as.toArray) t) :
    ∃ (l : Fin ι.nlevels → Metalean.Level lps.length) (ps : Fin ι.nparams → Metalean.Expr ζ lps.length n)
      (fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ lps.length n)
      (rs : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ lps.length n) (fs : List (Metalean.Expr ζ lps.length n)),
      TrLevels lps vs ι.nlevels = some l ∧ t = .ctor η s c l ps fds rs ∧
      (∀ (i : Nat) a a', as[i]? = some a → (List.ofFn ps ++ fs)[i]? = some a' → TrM E B lps Γ Δ a a') ∧
      CasesWhred.FieldsPerm o fs fds rs := by
  obtain ⟨bs', hl, hget, hsat⟩ := TrM.special_inv hB rfl h
  cases hsat with
  | ctorEta _ hlt => omega
  | ctorSat ps fs rest fds rs hls hfs _ hperm =>
    have hrest : rest = List.nil := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_ofFn] at hl
      omega
    subst hrest
    exact ⟨_, ps, fds, rs, fs, hls, Metalean.Expr.appList_nil _, fun i a a' h1 h2 => hget i a a' h1 (by simpa using h2), hperm⟩

/-- What the check of the type of a variable says: the type has no indices, the levels `vs` and the parameters `qs`. -/
theorem tyArgs_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {y : FVarId}
    {t : Metalean.Expr ζ w.lps.length n₀} (hy : Δ₀.findF y = some t) {vs : List Level} {qs : List Expr}
    (hc : eqVar.tyArgs w.decls ls y vs qs = true) : ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (l : Fin ι.nlevels → Metalean.Level w.lps.length) (ps : Fin ι.nparams → Metalean.Expr ζ w.lps.length n₀)
      (is : Fin (ι.nindices s) → Metalean.Expr ζ w.lps.length n₀), ι.nindices s = 0 ∧ TrLevels w.lps vs ι.nlevels = some l ∧
      E[Γ₀] ⊢ t : .ind η s l ps is ∧ ∀ p : Fin ι.nparams, ∃ q, qs[p.val]? = some q ∧ TrM E B w.lps Γ₀ Δ₀ q (ps p) := by
  unfold eqVar.tyArgs at hc
  split at hc
  case h_2 => cases hc
  rename_i T₁ hT₁
  split at hc
  case h_2 => cases hc
  rename_i T₂ hT₂
  split at hc
  case h_2 => cases hc
  rename_i I vs' qs' hsp
  split at hc
  case h_2 => cases hc
  rename_i iv hiv
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨h0, hl⟩, hvs⟩, hqs⟩ := hc
  obtain rfl := Middle.Feat.BrecOn.levelsEqE_sound hvs
  obtain rfl := exprsEq_sound hqs
  have ⟨_, ht⟩ : ∃ T, E[Γ₀] ⊢ t : T := by
    simp only [oracleFuel, Pure.inferType] at hT₁
    split at hT₁
    · rename_i l hl
      unfold Pure.findLocal at hl
      have hx := (fvarId_beq_iff _ _).mp (by simpa using List.find?_some hl)
      obtain ⟨A', t', -, hF, ht', -⟩ := h.loc l (List.mem_of_find?_eq_some hl)
      rw [hx, hy] at hF
      cases hF
      exact ⟨A', ht'⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hT₁
  obtain ⟨A₁, hA₁, htA⟩ := Pure.inferType_sound W.prog W.wf W.sub h.ok₀ h.loc h.nobv (.fvar hy) ⟨_, ht⟩ hT₁
  obtain ⟨_, hreg⟩ := htA.regular
  obtain ⟨A₂, hA₂, heq⟩ := Pure.whnf_sound W.prog W.wf W.sub h.ok₀ h.loc hA₁ hreg hT₂
  obtain ⟨ι, η, s, hB, hnp, hni, -⟩ := W.prog.lookup_ind (OracleWhnf.findConst_sub W.sub hiv)
  have hA₂' := CasesShape.spine_mkAppN T₂
  rw [hsp] at hA₂'
  rw [← hA₂'] at hA₂
  dsimp only at hA₂
  obtain ⟨bs', hlen, hget, hsat⟩ := TrM.special_inv hB rfl hA₂
  cases hsat with
  | indEta _ hlt => omega
  | indSat ps is rest hls =>
    have hr : rest = List.nil := by
      refine List.length_eq_zero_iff.1 ?_
      simp only [List.length_append, List.length_ofFn] at hlen
      omega
    subst hr
    refine ⟨ι, η, s, _, ps, is, by omega, hls, (TypeEq.ofDefEq heq).conv htA, fun p => ?_⟩
    have hp : p.val < qs'.length := by have := p.isLt; omega
    refine ⟨qs'[p.val], List.getElem?_eq_getElem hp, hget p.val _ _ (List.getElem?_eq_getElem hp) ?_⟩
    rw [List.append_nil, List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos p.isLt]

/-- **A term for which `eqVar` finds a position is equal to the variable at this position**, and both have one type. -/
theorem eqVar_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) : ∀ (f : Nat) {e : Expr}
    {t T : Metalean.Expr ζ w.lps.length n₀} {i : Nat}, TrM E B w.lps Γ₀ Δ₀ e t → E[Γ₀] ⊢ t : T →
    eqVar w.decls ls xs f e = some i → ∃ v : Fin m, v.val = i ∧ CvG E C.Γ C.eqs (tm us τ t) (C.s v) ∧
      ∃ A, (E[C.Γ] ⊢ tm us τ t : A) ∧ E[C.Γ] ⊢ C.s v : A
  | 0, e, t, T, i, _, _, hv => by simp [eqVar] at hv
  | f + 1, e, t, T, i, he, ht, hv => by
    unfold eqVar at hv
    split at hv
    case h_2 => cases hv
    rename_i e₁ hw
    obtain ⟨t₁, ht₁, hd⟩ := Pure.whnf_sound W.prog W.wf W.sub h.ok₀ h.loc (trM_unLit W.prog he false) ht hw
    have hdC := h.defeq hd
    have hsp := CasesShape.spine_mkAppN e₁
    split at hv
    · -- a variable
      rename_i x hx
      rw [hx] at hsp
      obtain rfl : Expr.fvar x = e₁ := hsp
      obtain ⟨v, t', hvi, ht', hs⟩ := posOf_snd h hv
      have := NaturalModel.EraseSim.trM_fvar_inv ht₁
      rw [ht'] at this
      cases this
      exact ⟨v, hvi, hs ▸ .defeq hdC, _, hdC.left, hs ▸ hdC.right⟩
    · -- a constructor
      rename_i c vs as hx
      rw [hx] at hsp
      split at hv
      case h_2 => cases hv
      rename_i cv hcv
      split at hv
      case isFalse => cases hv
      rename_i hl
      split at hv
      case h_2 => cases hv
      rename_i is his
      obtain ⟨sl, hsl, hv'⟩ := List.exists_of_findSome?_eq_some hv
      clear hv
      rename' hv' => hv
      split at hv
      case h_2 => cases hv
      rename_i x tg fa
      split at hv
      case isFalse => cases hv
      rename_i hfa
      obtain ⟨rfl, rfl⟩ := hfa
      split at hv
      case h_2 => cases hv
      rename_i y gy hy
      split at hv
      case isFalse => cases hv
      rename_i hty
      cases hv
      -- the fact of the match
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hsl
      obtain ⟨_, _, _, _, _, _, hg⟩ := h.scope j x _ hj
      obtain ⟨vy, ι, η, s, c', o, l₂, ps₂, is₂, fds₂, rs₂, zs, hvy, hB, hTy, ⟨T₂, hT₂⟩, hcv₂, hzl, hzs, hperm₂⟩ := hg.2 fa rfl
      obtain ⟨vy', ty, hvy', hfy, hsy, -⟩ := slot_snd h (hvy ▸ vy.isLt) hy
      obtain rfl : vy = vy' := Fin.ext (hvy.trans hvy'.symm)
      -- the constructor
      obtain ⟨ι', η', s', c'', o', hB', -, hnp, hnf, -, -⟩ := W.prog.lookup_ctor (OracleWhnf.findConst_sub W.sub hcv)
      rw [hB] at hB'
      simp only [Option.some.injEq, MBinding.ctor.injEq] at hB'
      obtain ⟨rfl, e1, e2, e3, rfl⟩ := hB'
      cases e1; cases e2; cases e3
      rw [← hsp] at ht₁
      dsimp only at ht₁
      obtain ⟨l, ps, fds, rs, fs, hlv, rfl, hargs, hperm⟩ := trM_ctor_inv hB (by omega) ht₁
      obtain ⟨hps, hfds, hrs⟩ := Metalean.Defeq.ctor_typed W.wf hd.right
      -- the type of the variable
      obtain ⟨ι₁, η₁, s₁, l₁, ps₁, is₁, hn0, hlv₁, hty₁, hqs⟩ := tyArgs_snd W h hfy hty
      have hty₁' : E[C.Γ] ⊢ C.s vy : .ind η₁ s₁ (fun i => (l₁ i).inst us) (fun p => tm us τ (ps₁ p)) (fun p => tm us τ (is₁ p)) :=
        hsy ▸ h.defeq hty₁
      obtain ⟨e1, e2, e3⟩ := EraseProof.CtorInv.TypeEq.ind_model_head_eq W.wf h.wfC (Defeq.uniqTy W.wf h.wfC hTy hty₁')
      cases e1; cases e2; cases e3
      obtain rfl := TrDet.TrLevels.det hlv hlv₁
      obtain ⟨rfl, hpp⟩ := DCong.ind_type_inj W.wf h.wfC hTy hty₁'
      obtain ⟨_, hreg⟩ := hty₁.regular
      obtain ⟨hps₁, -⟩ := Defeq.ind_typed W.wf hreg
      have hpar : ∀ p, ∃ X, E[Γ₀] ⊢ ps p ≡ ps₁ p : X := fun p => by
        obtain ⟨q, hq, hqt⟩ := hqs p
        have hq' : as[p.val]? = some q := by rw [← hq, List.getElem?_take_of_lt (by have := p.isLt; omega)]
        have h1 := hargs p.val q (ps p) hq' (by
          rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos p.isLt])
        exact ⟨_, DCong.defeq₂ W.wf (h1.dcong hqt (LocCong.refl _)) h.ok₀ h.ok₀ (DCong.CtxConv.refl h.ok₀) ⟨_, hps₁ p⟩ (hps p)⟩
      -- the fields
      obtain ⟨hisl, hisg⟩ := eqVars_get his
      have hall : ∀ i : Fin ((ι.ctors s c').nfields + (ι.ctors s c').nrecFields), (∃ X, E[Γ₀] ⊢ Fin.append fds rs i : X) →
          CvG E C.Γ C.eqs (tm us τ (Fin.append fds rs i)) (Fin.append fds₂ rs₂ i) := by
        rintro i ⟨X, hX⟩
        obtain ⟨j, a, hj, ha, hai⟩ := hperm i
        obtain ⟨j', a', hj', ha', hai'⟩ := hperm₂ i
        rw [hj] at hj'
        cases hj'
        have hjn : j < fa.n := hzl ▸ (List.getElem?_eq_some_iff.1 ha').1
        have hjl : j < (as.drop cv.numParams).length := by rw [hisl]; simpa using hjn
        have hda : (as.drop cv.numParams)[j]? = some (as.drop cv.numParams)[j] := List.getElem?_eq_getElem hjl
        obtain ⟨i', hi', hrec⟩ := hisg j _ hda
        obtain rfl : fa.q + j = i' := by
          rw [List.getElem?_range' hjn] at hi'
          simpa using hi'
        have htr := hargs (cv.numParams + j) _ a (by rw [← List.getElem?_drop]; exact hda) (by
          rw [List.getElem?_append_right (by simp; omega)]
          simpa [hnp] using ha)
        rw [← hai] at htr
        obtain ⟨v, hv, hcv, -⟩ := eqVar_snd W h f htr hX hrec
        obtain ⟨v', hv', hsv⟩ := hzs j a' ha'
        obtain rfl : v = v' := Fin.ext (hv.trans hv'.symm)
        rw [hai', ← hsv]
        exact hcv
      have hB' : Metalean.InductiveWF E (E.get η).block := (W.wf.entryWF η).block
      have hK := h.defeq (Defeq.ctor_congr hB' hps hfds hrs)
      have hK' := hdC.right
      refine ⟨vy, hvy, .trans (.defeq hdC) (.trans ?_ (.symm hcv₂)), _, ?_, hTy⟩
      · refine .ctor η s c' _ _ _ _ _ _ _ ⟨_, hK'⟩ ⟨_, hT₂⟩ (fun p => ?_) (fun q => ?_) fun q => ?_
        · exact .trans (.defeq (h.defeq (hpar p).choose_spec)) (.symm (.defeq (hpp p).choose_spec))
        · have := hall (Fin.castAdd _ q) ⟨_, by rw [Fin.append_left]; exact hfds q⟩
          rw [Fin.append_left, Fin.append_left] at this
          exact this
        · have := hall (Fin.natAdd _ q) ⟨_, by rw [Fin.append_right]; exact hrs q⟩
          rw [Fin.append_right, Fin.append_right] at this
          exact this
      · -- the types
        obtain ⟨hps₂, his₂⟩ := Defeq.ind_typed W.wf hTy.regular.choose_spec
        have hty₃ := TypeEq.ofDefEq (Defeq.indDF (η := η) (s := s) (is₁ := is₂) (is₂ := is₂) (fun p =>
          Defeq.retype W.wf h.wfC ((hpp p).choose_spec.trans (Defeq.retype W.wf h.wfC (h.defeq (hpar p).choose_spec).symm
            (hpp p).choose_spec.right)) (hps₂ p)) his₂)
        refine hty₃.symm.conv ?_
        have := (Defeq.uniqTy W.wf h.wfC hdC.right hK).conv hdC.left
        refine Eq.mp ?_ this
        congr 1
        show Metalean.Expr.ind η s _ _ _ = _
        congr 1
        funext i
        exact absurd i.isLt (by omega)
    · cases hv

/-- **A term that `isLt` accepts is structurally smaller.** -/
theorem isLt_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr}
    {t T : Metalean.Expr ζ w.lps.length n₀} (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : E[Γ₀] ⊢ t : T)
    (hl : isLt w.decls ls xs e = true) : BaseOK E R C .lt (tm us τ t) := by
  unfold isLt at hl
  rcases Bool.or_eq_true _ _ ▸ hl with hl | hl
  · exact (beq_iff_eq.1 hl) ▸ tagOf_snd h he
  · split at hl
    case h_2 => cases hl
    rename_i i hi
    split at hl
    case h_2 => cases hl
    rename_i x g hx
    obtain ⟨v, rfl, hc, A, hA, hA'⟩ := eqVar_snd W h _ he ht hi
    obtain ⟨v', t', hv', ht', hs, hg⟩ := slot_snd h v.isLt hx
    obtain rfl : v' = v := Fin.ext hv'
    have hb := hg.1
    rw [beq_iff_eq.1 hl, ← hs] at hb
    rcases hb with hb | ⟨r, hr, u, cur, hu, hmk, hsm⟩
    · cases hb
    · refine .inr ⟨r, hr, u, cur, hu, hmk, fun p Δ σ G' hΔ hσ hG => ?_⟩
      obtain ⟨s, is, hty, hsub⟩ := hsm p Δ σ G' hΔ hσ hG
      have hcσ := (hc.substitution hσ).mono (G' := G') fun q hq => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        exact hG q' hq'
      refine ⟨s, is, ?_, hsub.conv (fun _ => .defeq (Defeq.ind_typed W.wf hty.regular.choose_spec |>.2 _)) hcσ⟩
      exact (Defeq.uniqTy W.wf hΔ (hA'.substitution hσ) hty).conv (hA.substitution hσ)

end

end NaturalModel.E4.Gen
