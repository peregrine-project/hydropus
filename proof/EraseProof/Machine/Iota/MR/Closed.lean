import EraseProof.Machine.DepsEval
import EraseProof.Machine.Closed
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval

/-! Port to the corrected erasure: the declarations of `EraseProof.Machine.Closed` that
mention the `ErasesM` family and that the simulation over `SrcEvalMA` uses, in the namespace
`EraseProof.MachineMR`, with `ErasesM`, `ErasesAltM`, `ErasesDepsM`, `ErasesDeclM` replaced by
`ErasesMR`, `ErasesAltMR`, `ErasesDepsMR`, `ErasesDeclMR` (`NatRecSat.lean`, `Base.lean`); the
module docstring below is the original's. -/

/-!
# Erasures of translated terms are closed

`ErasesMR.closed`: `ErasesM.closed` through `ErasesMR.toM`. Counterpart: MetaRocq's `erases_closed`
(`erasure/theories/ErasureProperties.v:428`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.MachineMR
open EraseProof.Machine

/-! ## Application spines -/

/-- The head of a left fold of applications is the head of its start. -/
private theorem getAppFn_foldl (f : Lean.Expr) : ∀ as : List Lean.Expr, (as.foldl .app f).getAppFn = f.getAppFn
  | [] => rfl
  | a :: as => by rw [List.foldl_cons, getAppFn_foldl _ as]; rfl

/-- The arguments of an application spine, outermost last. -/
private def appArgs : Lean.Expr → List Lean.Expr
  | .app f a => appArgs f ++ [a]
  | _ => []

private theorem appArgs_foldl (f : Lean.Expr) : ∀ as : List Lean.Expr, appArgs (as.foldl .app f) = appArgs f ++ as
  | [] => (List.append_nil _).symm
  | a :: as => by
    rw [List.foldl_cons, appArgs_foldl _ as, appArgs, List.append_assoc, List.singleton_append]

/-- The head of a constant spine is the constant. -/
private theorem getAppFn_mkAppN_const (c : Name) (us : List Level) (as : List Lean.Expr) :
    (mkAppN (.const c us) as.toArray).getAppFn = .const c us := by
  rw [mkAppN_toArray, getAppFn_foldl]; rfl

/-- Constant spines are equal only with the same constant, levels and arguments. -/
private theorem mkAppN_const_inj {c c' : Name} {us us' : List Level} {as as' : List Lean.Expr}
    (h : mkAppN (.const c us) as.toArray = mkAppN (.const c' us') as'.toArray) :
    c = c' ∧ us = us' ∧ as = as' := by
  have h1 := congrArg Lean.Expr.getAppFn h
  have h2 := congrArg appArgs h
  rw [getAppFn_mkAppN_const, getAppFn_mkAppN_const] at h1
  rw [mkAppN_toArray, mkAppN_toArray, appArgs_foldl, appArgs_foldl] at h2
  cases h1
  exact ⟨rfl, rfl, by simpa [appArgs] using h2⟩

/-- A constant spine that is a constant has no arguments. -/
private theorem mkAppN_const_nil {c c' : Name} {us us' : List Level} {as : List Lean.Expr}
    (h : mkAppN (.const c us) as.toArray = .const c' us') : as = [] :=
  (mkAppN_const_inj (as' := []) h).2.2

/-! ## Facts about the evaluation environment -/

/-- A recognized `casesOn` constant is a definition. -/
private theorem casesOn?_defn {σ : EvalEnv} {c : Name} {iv : InductiveVal}
    (h : σ.casesOn? c = some iv) : ∃ d, findDecl σ.decls c = some (.defnInfo d) := by
  unfold EvalEnv.casesOn? at h
  split at h
  · rename_i ci hci
    unfold casesInfo? at hci
    split at hci
    · split at hci
      · rename_i d _ _ hd _ _
        exact ⟨d, hd⟩
      · cases hci
    · cases hci
  · cases h

/-- The heads of special spines: constructors, recognized `casesOn` constants, erased quotient
constants and recursors. -/
private def SpecialC (σ : EvalEnv) (c : Name) : Prop :=
  (∃ cv, findDecl σ.decls c = some (.ctorInfo cv)) ∨ (∃ iv, σ.casesOn? c = some iv) ∨
    (∃ qv, findDecl σ.decls c = some (.quotInfo qv) ∧ (quotEvalArity qv.kind).isSome) ∨
    ∃ rv, findDecl σ.decls c = some (.recInfo rv)

/-- A constant with an arity is a constructor, a recognized `casesOn`, an erased quotient constant
or a recursor. -/
private theorem specialArity_some {σ : EvalEnv} {c : Name} {ar : Nat} (h : specialArity σ c = some ar) :
    SpecialC σ c := by
  unfold specialArity at h
  split at h
  · exact .inl ⟨_, by assumption⟩
  · exact .inr (.inr (.inl ⟨_, by assumption, by rw [h]; rfl⟩))
  · exact .inr (.inr (.inr ⟨_, by assumption⟩))
  · obtain ⟨iv, hiv, -⟩ := Option.map_eq_some_iff.1 h
    exact .inr (.inl ⟨iv, hiv⟩)

/-- Only spines with an arity are η-expanded, with fewer arguments than the arity. -/
private theorem etaSpine?_some {σ : EvalEnv} {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr}
    (h : σ.etaSpine? c us as = some e') :
    ∃ ar, specialArity σ c = some ar ∧ as.length < ar := by
  unfold EvalEnv.etaSpine? at h
  split at h
  · rename_i ar _ har
    split at h
    · exact ⟨ar, har, by assumption⟩
    · cases h
  · cases h

/-- A constant spine of a constructor, recognized `casesOn` or erased quotient constant is
special. -/
private theorem specialSpine_of {σ : EvalEnv} {c : Name} {us : List Level} {e : Lean.Expr}
    (he : e.getAppFn = .const c us) (h : SpecialC σ c) : SpecialSpine σ e := by
  refine ⟨c, us, he, ?_⟩
  rcases h with h | ⟨iv, hiv⟩ | h | h
  · exact .inl h
  · exact .inr (.inl (by rw [hiv]; rfl))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- A constructor's arity is its number of parameters and fields. -/
private theorem specialArity_ctor {σ : EvalEnv} {c : Name} {cv : ConstructorVal}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) :
    specialArity σ c = some (cv.numParams + cv.numFields) := by
  unfold specialArity; rw [hc]

/-- An atom constant is neither a constructor nor a recognized `casesOn` nor a quotient constant. -/
private theorem isAtom_not_special {σ : EvalEnv} {c : Name} (h : σ.isAtom c = true) :
    ¬ SpecialC σ c := by
  unfold EvalEnv.isAtom at h
  rintro (⟨cv, hc⟩ | ⟨iv, hiv⟩ | ⟨qv, hc, hq⟩ | ⟨rv, hc⟩)
  · rw [hc] at h
    simp [OwnRules] at h
  · split at h
    · rw [hiv] at h
      simp at h
    · cases h
  · rw [hc] at h
    cases hk : qv.kind <;> simp [OwnRules, quotEvalArity, hk] at h hq
  · rw [hc] at h
    simp [OwnRules] at h

/-- The head of an atom spine is an atom constant. -/
private theorem AtomSpine.head {σ : EvalEnv} {e : Lean.Expr} (h : AtomSpine σ e) :
    ∃ c us, e.getAppFn = .const c us ∧ σ.isAtom c = true := by
  induction h with
  | const ha => exact ⟨_, _, rfl, ha⟩
  | app _ ih => exact ih

/-- The head of a non-application is itself. -/
private theorem getAppFn_ne_const {e : Lean.Expr} {c : Name} {us : List Level}
    (he : ∀ f a, e ≠ .app f a) (hc : ∀ c' us', e ≠ .const c' us') : e.getAppFn ≠ .const c us := by
  cases e with
  | app f a => exact absurd rfl (he f a)
  | const c' us' => exact absurd rfl (hc c' us')
  | _ => intro h; cases h

/-! ## Closedness -/

/-- Every loose bound variable outside binder domains and Π-types is below `k`: the parts of a
term that its erasure keeps. -/
private def BBound : Nat → Lean.Expr → Prop
  | k, .bvar i => i < k
  | k, .app f a => BBound k f ∧ BBound k a
  | k, .lam _ _ b _ => BBound (k + 1) b
  | k, .letE _ _ v b _ => BBound k v ∧ BBound (k + 1) b
  | k, .mdata _ e => BBound k e
  | k, .proj _ _ e => BBound k e
  | _, _ => True

private theorem BBound_foldl {k : Nat} : ∀ {f : Lean.Expr} {as : List Lean.Expr},
    BBound k (as.foldl .app f) ↔ BBound k f ∧ ∀ a ∈ as, BBound k a
  | _, [] => by simp
  | f, a :: as => by
    rw [List.foldl_cons, BBound_foldl]
    simp only [BBound, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem BBound_mkAppN {k : Nat} {f : Lean.Expr} {as : List Lean.Expr} :
    BBound k (mkAppN f as.toArray) ↔ BBound k f ∧ ∀ a ∈ as, BBound k a := by
  rw [mkAppN_toArray, BBound_foldl]

private theorem BBound_lift {e : Lean.Expr} : ∀ {k s d : Nat}, BBound k e →
    BBound (k + d) (e.liftLooseBVars' s d) := by
  induction e with
  | bvar i =>
    intro k s d h
    simp only [BBound, Lean.Expr.liftLooseBVars'] at h ⊢
    split <;> omega
  | app f a ihf iha => intro k s d h; exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ b _ _ ihb =>
    intro k s d h
    have := ihb (k := k + 1) (s := s + 1) (d := d) h
    simp only [BBound, Lean.Expr.liftLooseBVars']
    rwa [Nat.add_right_comm] at this
  | letE _ _ v b _ _ ihv ihb =>
    intro k s d h
    have := ihb (k := k + 1) (s := s + 1) (d := d) h.2
    simp only [BBound, Lean.Expr.liftLooseBVars']
    exact ⟨ihv h.1, by rwa [Nat.add_right_comm] at this⟩
  | mdata _ _ ih => intro k s d h; exact ih h
  | proj _ _ _ ih => intro k s d h; exact ih h
  | _ => intros; trivial

/-- `lamsOf` adds `m` binders. -/
private theorem BBound_lamsOf : ∀ {m k : Nat} {ty body e : Lean.Expr}, lamsOf m ty body = some e →
    BBound (k + m) body → BBound k e
  | 0, _, _, _, _, h, hb => by cases h; exact hb
  | m + 1, k, .forallE _ _ b _, body, e, h, hb => by
    simp only [lamsOf, Option.map_eq_some_iff] at h
    obtain ⟨e', h', rfl⟩ := h
    exact BBound_lamsOf (k := k + 1) h' (by rwa [Nat.add_right_comm, Nat.add_assoc])
  | _ + 1, _, .bvar _, _, _, h, _ | _ + 1, _, .fvar _, _, _, h, _ | _ + 1, _, .mvar _, _, _, h, _
  | _ + 1, _, .sort _, _, _, h, _ | _ + 1, _, .const .., _, _, h, _ | _ + 1, _, .app .., _, _, h, _
  | _ + 1, _, .lam .., _, _, h, _ | _ + 1, _, .letE .., _, _, h, _ | _ + 1, _, .lit _, _, _, h, _
  | _ + 1, _, .mdata .., _, _, h, _ | _ + 1, _, .proj .., _, _, h, _ => by cases h

/-- The η-expansion of a spine keeps the bound. -/
private theorem BBound_etaSpine {σ : EvalEnv} {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr}
    {k : Nat} (h : σ.etaSpine? c us as = some e') (hb : BBound k (mkAppN (.const c us) as.toArray)) :
    BBound k e' := by
  unfold EvalEnv.etaSpine? at h
  split at h
  · split at h
    · obtain ⟨ty, -, h⟩ := Option.bind_eq_some_iff.1 h
      refine BBound_lamsOf h (BBound_mkAppN.2 ⟨trivial, fun a ha => ?_⟩)
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
        exact BBound_lift ((BBound_mkAppN.1 hb).2 a₀ ha₀)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        simp only [List.mem_reverse, List.mem_range] at hj
        show j < _
        omega
    · cases h
  · cases h

/-- Bound variables found in the locals are below the number of bound locals. -/
private theorem findB_lt {ζ : Metalean.Sigs} {ℓ n : Nat} :
    ∀ {Δ : MLCtx ζ ℓ n} {i : Nat} {t : Metalean.Expr ζ ℓ n}, Δ.findB i = some t →
      i < Δ.countP (·.1.isNone)
  | [], _, _, h => nomatch h
  | (none, _) :: _, 0, _, _ => by simp
  | (none, _) :: Δ, i + 1, _, h => by
    simp only [MLCtx.findB] at h
    have := findB_lt h
    simp only [List.countP_cons, Option.isNone_none, ite_true]
    omega
  | (some _, _) :: Δ, _, _, h => by
    simp only [MLCtx.findB] at h
    have := findB_lt h
    simpa [List.countP_cons] using this

private theorem countP_pushLam {ζ : Metalean.Sigs} {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) :
    (Δ.pushLam none).countP (·.1.isNone) = Δ.countP (·.1.isNone) + 1 := by
  simp only [MLCtx.pushLam, List.countP_cons, Option.isNone_none, ite_true, List.countP_map]
  rfl


section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {lps : List Name}
  {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}

/-- A translated term has no loose index beyond the bound locals. -/
private theorem TrM.bbound {e : Lean.Expr} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ e t) : BBound (Δ.countP (·.1.isNone)) e := by
  induction h with
  | bvar h => exact findB_lt h
  | special _ _ hlen _ _ ih =>
    refine BBound_mkAppN.2 ⟨trivial, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ih i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (hlen ▸ hi))
  | app _ _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ _ ihb => rw [countP_pushLam] at ihb; exact ihb
  | letE _ _ _ _ ihv ihb => exact ⟨ihv, by simpa [List.countP_cons] using ihb⟩
  | mdata _ ih => exact ih
  | projStruct _ _ _ _ _ ih => exact ih
  | projProof _ _ _ _ _ _ _ _ _ ih => exact ih
  | _ => trivial

/-- `closedn` of an application spine. -/
private theorem closedn_mkApps {k : Nat} : ∀ {f : LBTerm} {as : List LBTerm},
    closedn k (mkApps f as) = true ↔ closedn k f = true ∧ ∀ a ∈ as, closedn k a = true
  | _, [] => by simp [mkApps]
  | _, a :: as => by
    rw [mkApps, closedn_mkApps]
    simp only [closedn, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

/-- The pointwise premise of a list rule gives the property on every element of the target list. -/
private theorem forall_mem_of_getElem {α β : Type} {as : List α} {bs : List β} {R : α → β → Prop}
    {Q : β → Prop} (hlen : as.length = bs.length)
    (h : ∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → R a b)
    (hq : ∀ a b, a ∈ as → R a b → Q b) : ∀ b ∈ bs, Q b := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  exact hq _ _ (List.getElem_mem (hlen ▸ hi))
    (h i _ _ (List.getElem?_eq_getElem (hlen ▸ hi)) (List.getElem?_eq_getElem hi))

/-- Erasures of terms bounded by `k` (outside binder domains) are closed below `k`. -/
private theorem _root_.EraseProof.Machine.ErasesMR.closedn_of_bbound {e : Lean.Expr} {tb : LBTerm}
    (h : ErasesMR E B lps σ Γ Δ e tb) : ∀ k, BBound k e → closedn k tb = true := by
  refine ErasesMR.rec (motive_1 := fun _ _ e tb _ => ∀ k, BBound k e → closedn k tb = true)
    (motive_2 := fun _ _ _ e br _ => ∀ k, BBound k e → closedn (k + br.1.length) br.2 = true)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litSmall ?litBig ?litVal ?natZero ?natSucc ?casesNat ?natRec ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h
  case bvar => intro _ _ _ _ k hk; simpa [closedn, BBound] using hk
  case fvar | const | fixVar | box | litSmall | natZero => intros; rfl
  case constFix =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcl _ _ k _
    simp only [closedn, closednD, List.length_singleton, Bool.and_true]
    exact TargetLift.closedn_mono _ 1 _ hcl (by omega)
  case lam => intro _ _ _ _ _ _ _ _ _ _ _ _ ih k hk; exact ih (k + 1) hk
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihv ihb k hk
    simp only [closedn, Bool.and_eq_true]
    exact ⟨ihv k hk.1, ihb (k + 1) hk.2⟩
  case app =>
    intro _ _ _ _ _ _ _ _ _ _ ihf iha k hk
    simp only [closedn, Bool.and_eq_true]
    exact ⟨ihf k hk.1, iha k hk.2⟩
  case ctor =>
    intro _ _ _ _ _ _ _ as as' _ _ _ _ _ hlen _ ih k hk
    refine closedn_mkApps.2 ⟨rfl, forall_mem_of_getElem hlen
      (R := fun a a' => ∀ k, BBound k a → closedn k a' = true) ih fun a a' ha h => ?_⟩
    exact h k ((BBound_mkAppN.1 hk).2 a ha)
  case cases =>
    intro _ iv _ _ _ _ _ maj _ pre alts extra brs _ _ _ _ _ _ _ hlalts _ hlbrs hcf _ hlex _ ihm iha ihe
      k hk
    have hb := (BBound_mkAppN.1 hk).2
    refine closedn_mkApps.2 ⟨?_, forall_mem_of_getElem hlex
      (R := fun a a' => ∀ k, BBound k a → closedn k a' = true) ihe
      fun a a' ha h => h k (hb a (by simp [ha]))⟩
    simp only [closedn, Bool.and_eq_true]
    refine ⟨ihm k (hb maj (by simp)), ?_⟩
    have key : ∀ brs' : List (List BinderName × LBTerm),
        (∀ br ∈ brs', closedn (k + br.1.length) br.2 = true) → closednB k brs' = true := by
      intro brs' h
      induction brs' with
      | nil => rfl
      | cons br brs' ih =>
        obtain ⟨ns, b⟩ := br
        simp only [closednB, Bool.and_eq_true]
        exact ⟨h _ List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
    refine key brs fun br hbr => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbr
    have hia : i < alts.length := hlbrs ▸ hi
    have hic : i < iv.ctors.length := hlalts ▸ hia
    obtain ⟨kf, hkf⟩ := Option.isSome_iff_exists.1 (hcf i _ (List.getElem?_eq_getElem hic))
    exact iha i _ _ _ kf (List.getElem?_eq_getElem hic) (List.getElem?_eq_getElem hia)
      (List.getElem?_eq_getElem hi) hkf k (hb _ (by simp [List.getElem_mem hia]))
  case casesReduced =>
    intro _ _ _ _ _ _ _ alt _ _ _ _ extra extra' _ _ _ _ _ _ _ hlex _ iha ihe k hk
    have hb := (BBound_mkAppN.1 hk).2
    refine closedn_mkApps.2 ⟨iha k (hb alt (by simp)), fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · rw [List.eq_of_mem_replicate ha]; rfl
    · exact forall_mem_of_getElem hlex (R := fun a a' => ∀ k, BBound k a → closedn k a' = true)
        ihe (fun a a' ha h => h k (hb a (by simp [ha]))) a ha
  case eta => intro _ _ _ _ _ _ _ _ heta _ ih k hk; exact ih k (BBound_etaSpine heta hk)
  case quotMk =>
    intros; rename_i hlex _ iha ihe k hk
    have hb := (BBound_mkAppN.1 hk).2
    exact closedn_mkApps.2 ⟨iha k (hb _ (by simp)), forall_mem_of_getElem hlex
      (R := fun a a' => ∀ k, BBound k a → closedn k a' = true) ihe
      fun a a' ha h => h k (hb a (by simp [ha]))⟩
  case quotLift =>
    intros; rename_i hlex _ ihf ihq ihe k hk
    have hb := (BBound_mkAppN.1 hk).2
    refine closedn_mkApps.2 ⟨ihf k (hb _ (by simp)), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ihq k (hb _ (by simp))
    · exact forall_mem_of_getElem hlex
        (R := fun a a' => ∀ k, BBound k a → closedn k a' = true) ihe
        (fun a a' ha h => h k (hb a (by simp [ha]))) x hx
  case recLet =>
    intro _ rv _ minors F _ _ _ maj maj' _ _ _ _ _ mins' is' _ _ _ hF _ _ hmins _ hlm _ hli _ _ hle _
      ihmin ihis ihmaj ihext k hk
    have hb := (BBound_mkAppN.1 hk).2
    obtain ⟨hml, hFc, -⟩ := RecLam.RecFixOf.closed hF
    have hz : (mins'.zip minors).length = rv.numMinors := by
      simp only [List.length_zip]; omega
    refine closedn_mkApps.2 ⟨?_, forall_mem_of_getElem hle
      (R := fun a a' => ∀ k, BBound k a → closedn k a' = true) ihext
      fun a a' ha h => h k (hb a (by simp [ha]))⟩
    have key := RecLam.closedn_recLets (mins'.zip minors) 0 k
      (mkApps F (List.map (lbLift rv.numMinors 0) (is' ++ [maj']))) (fun p hp => ?_) ?_
    · simpa using key
    · exact forall_mem_of_getElem hlm (R := fun a a' => ∀ k, BBound k a → closedn k a' = true)
        ihmin (fun a a' ha h => h k (hb a (by simp [ha]))) p.1 (List.of_mem_zip hp).1
    · rw [Nat.add_zero, hz]
      refine closedn_mkApps.2 ⟨TargetLift.closedn_mono F _ _ hFc (by omega), fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
      refine TargetLift.closedn_lbLift _ a₀ k 0 ?_ (Nat.zero_le _)
      rcases List.mem_append.1 ha₀ with h | h
      · exact forall_mem_of_getElem hli (R := fun a a' => ∀ k, BBound k a → closedn k a' = true)
          ihis (fun a a' ha hh => hh k (hb a (by simp [ha]))) a₀ h
      · rw [List.mem_singleton.1 h]; exact ihmaj k (hb maj (by simp))
  case recFix =>
    intro _ rv _ minors F _ _ _ maj _ _ _ _ _ _ ws _ _ _ _ hF _ _ hmins _ hlw _ hws hli _ _ hle _
      ihmin ihis ihmaj ihext k hk
    have hb := (BBound_mkAppN.1 hk).2
    obtain ⟨hml, hFc, hFx⟩ := RecLam.RecFixOf.closed hF
    have hws' := RecLam.substl_fix (ws := ws) (by rw [← hlw, hmins]; exact hFc) hFx
      fun w hw => ⟨(hws w hw).1, (hws w hw).2.1⟩
    refine closedn_mkApps.2 ⟨TargetLift.closedn_mono _ 0 k hws'.1 (Nat.zero_le _), fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact forall_mem_of_getElem hli (R := fun a a' => ∀ k, BBound k a → closedn k a' = true)
          ihis (fun a a' ha hh => hh k (hb a (by simp [ha]))) a ha
      · rw [List.mem_singleton.1 ha]; exact ihmaj k (hb maj (by simp))
    · exact forall_mem_of_getElem hle (R := fun a a' => ∀ k, BBound k a → closedn k a' = true)
        ihext (fun a a' ha hh => hh k (hb a (by simp [ha]))) a ha
  case proj => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih k hk; exact ih k hk
  case litBig => intro _ _ _ _ _ _ _ ih k _; exact ih k (by simp [natLimbSplit, BBound, mkApp2])
  case litVal => intro _ _ _ n k _; exact enc_closed n k
  case natSucc =>
    intro _ _ _ _ _ _ _ ih k hk
    simp only [app2K, closedn, Bool.and_eq_true]
    refine ⟨⟨?_, ih k hk.2⟩, ?_⟩ <;> simp [closedn, primN]
  case casesNat =>
    intros; rename_i hlex _ ihd ihz ihs ihe k hk
    have hb := (BBound_mkAppN.1 hk).2
    refine closedn_mkApps.2 ⟨?_, forall_mem_of_getElem hlex
      (R := fun a a' => ∀ k, BBound k a → closedn k a' = true) ihe
      fun a a' ha h => h k (hb a (by simp [ha]))⟩
    simp only [casesNatT, app2K, closedn, closednB, Bool.and_eq_true, List.length_nil,
      Nat.add_zero, Bool.and_true]
    refine ⟨ihd k (hb _ (by simp)), ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?hs, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?hz⟩⟩⟩
    case hs => exact TargetLift.closedn_lbLift 1 _ k 0 (ihs k (hb _ (by simp))) (Nat.zero_le _)
    case hz => exact TargetLift.closedn_lbLift 1 _ k 0 (ihz k (hb _ (by simp))) (Nat.zero_le _)
    all_goals simp [closedn, primN]
  case natRec =>
    intro _ _ _ _ _ _ as as' _ _ _ hlen _ hmot ih k hk
    refine closedn_mkApps.2 ⟨rfl, forall_mem_of_getElem hlen
      (R := fun a a' => ∀ k, BBound k a → closedn k a' = true) ih fun a a' ha h => ?_⟩
    exact h k ((BBound_mkAppN.1 hk).2 a ha)
  case mdata => intros; rename_i ih k hk; exact ih k hk
  case done => intros; rename_i ih k hk; exact ih k hk
  case alam =>
    intros; rename_i ih k hk
    have := ih (k + 1) hk
    simp only [List.length_cons] at this ⊢
    rwa [show ∀ m, k + (m + 1) = k + 1 + m from fun m => by omega]
  case intro =>
    intros; rename_i ih k hk
    have := ih (k + 1) ⟨BBound_lift hk, Nat.zero_lt_succ _⟩
    simp only [List.length_cons] at this ⊢
    rwa [show ∀ m, k + (m + 1) = k + 1 + m from fun m => by omega]

/-- The erasure of a translated term is closed under its bound locals. Reference: MetaRocq's `erases_closed`
(`MR E/ErasureProperties.v:428`). -/
theorem _root_.EraseProof.Machine.ErasesMR.closed {e : Lean.Expr} {t : Metalean.Expr ζ lps.length n} {tb : LBTerm}
    (he : TrM E B lps Γ Δ e t) (h : ErasesMR E B lps σ Γ Δ e tb) :
    closedn (Δ.countP (·.1.isNone)) tb = true :=
  ErasesMR.closedn_of_bbound h _ (TrM.bbound he)

end

/-- The erasure of a closed translated term is closed. -/
theorem closed0M {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {lps : List Name} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0} {tb : LBTerm}
    (he : TrM E B lps .nil List.nil e t) (h : ErasesMR E B lps σ .nil List.nil e tb) :
    closedn 0 tb = true := by
  simpa using ErasesMR.closed he h

end EraseProof.MachineMR
