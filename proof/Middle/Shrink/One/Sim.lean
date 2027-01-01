import Middle.Shrink.One.Rel
import Middle.LBoxNat.Realizer

/-!
# The simulation of the pass for types with one kept field

`of_eval`: a closed term that is related by `OF T` to `t'` evaluates to `v` only if `t'` evaluates to a value related to `v`.

A value can lose its constructor, so the head of the value is not an invariant as in the other λ□ passes. It is not needed: `evalS_shape`
says that every value of the strict semantics has a head of a known shape, so the rule `appCong` never applies.

The rule `ctorU` replaces an application by one of its arguments, which is not the last one in general. Therefore the induction also gives, for a
constructor application, the simulations of all its arguments (`Spine`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS encLit? decS)
open AsmNat (isRAxApp isRAxApp_mkApps)

namespace Middle.One

open Middle (BodiesClosed mkApps_snoc' closednB_get)
open Middle.LBoxNat

variable {R : Realizer} {K : Keep} {T : Tab} {lenv lenv' : GlobalDeclarations}

/-- Closes a goal from an equation between a constructor application and a term with another head. -/
local macro "headNe" h:ident : tactic =>
  `(tactic| (exfalso; have h' := congrArg EraseProof.headOf $h; simp [headOf_mkApps, EraseProof.headOf] at h'))

/-! ## The target environment -/

/-- Related constant bodies, the same inductives, the same axioms, and what `tableOK` checks. -/
structure EnvOF (K : Keep) (T : Tab) (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ OF T b b'
  ind : ∀ i, lookupInd lenv' i = lookupInd lenv i
  ax : AxSame lenv lenv'
  keep : ∀ {i n k}, T.get i = some (n, k) → K i.mutualBlockName = false
  noProp : ∀ {i n k}, T.get i = some (n, k) → ∀ m, EraseProof.indIsPropAndPars lenv i ≠ some (true, m)
  nargs : ∀ {i n k}, T.get i = some (n, k) → ∀ {c m o cb}, lookupCtor lenv i c = some (m, o, cb) → m.npars + cb.nargs = n

theorem EnvOF.ctor (hE : EnvOF K T lenv lenv') (i : InductiveId) (c : Nat) : lookupCtor lenv' i c = lookupCtor lenv i c := by
  simp only [lookupCtor, hE.ind i]

theorem EnvOF.ctorIsPropParsDecl (hE : EnvOF K T lenv lenv') (i : InductiveId) (c : Nat) :
    EraseProof.ctorIsPropParsDecl lenv' i c = EraseProof.ctorIsPropParsDecl lenv i c := by
  simp only [EraseProof.ctorIsPropParsDecl, hE.ctor i c]

theorem EnvOF.indIsPropAndPars (hE : EnvOF K T lenv lenv') (i : InductiveId) :
    EraseProof.indIsPropAndPars lenv' i = EraseProof.indIsPropAndPars lenv i := by
  simp only [EraseProof.indIsPropAndPars, hE.ind i]

theorem ctorDecl_some {i : InductiveId} {c pars : Nat} {b : Bool} {cb : ConstructorBody}
    (h : EraseProof.ctorIsPropParsDecl lenv i c = some (b, pars, cb)) : ∃ m o, lookupCtor lenv i c = some (m, o, cb) ∧ m.npars = pars := by
  simp only [EraseProof.ctorIsPropParsDecl, Option.map_eq_some_iff] at h
  obtain ⟨⟨m, o, cb'⟩, h1, h2⟩ := h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨-, h2, rfl⟩ := h2
  exact ⟨m, o, h1, h2⟩

theorem EnvOF.nargs' (hE : EnvOF K T lenv lenv') {i : InductiveId} {n k c pars : Nat} {b : Bool} {cb : ConstructorBody}
    (hi : T.get i = some (n, k)) (h : EraseProof.ctorIsPropParsDecl lenv i c = some (b, pars, cb)) : pars + cb.nargs = n := by
  obtain ⟨m, o, h1, rfl⟩ := ctorDecl_some h
  exact hE.nargs hi h1

/-! ## Inversions of `OF` -/

theorem of_box_inv {x : LBTerm} (h : OF T .box x) : x = .box := by
  generalize e : LBTerm.box = t at h
  cases h with
  | box => rfl
  | ctorU => headNe e
  | _ => cases e

theorem of_prim_inv {p : PrimVal} {x : LBTerm} (h : OF T (.prim p) x) : x = .prim p := by
  generalize e : LBTerm.prim p = t at h
  cases h with
  | prim => cases e; rfl
  | ctorU => headNe e
  | _ => cases e

theorem of_const_inv {c : Kername} {x : LBTerm} (h : OF T (.const c) x) : x = .const c := by
  generalize e : LBTerm.const c = t at h
  cases h with
  | const => cases e; rfl
  | ctorU => headNe e
  | _ => cases e

theorem of_lambda_inv {na : BinderName} {b x : LBTerm} (h : OF T (.lambda na b) x) :
    (∃ b', x = .lambda na b' ∧ OF T b b' ∧ isLimbs na = false) ∨
      (x = .lambda na b ∧ encLit? (.lambda na b) ≠ none ∧ closedn 0 (.lambda na b) = true) := by
  generalize e : LBTerm.lambda na b = t at h
  cases h with
  | lambda hb hn => cases e; exact .inl ⟨_, rfl, hb, hn⟩
  | enc he hc => cases e; exact .inr ⟨rfl, he, hc⟩
  | ctorU => headNe e
  | _ => cases e

theorem of_fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm} (h : OF T (.fix ds i) x) :
    ∃ ds', x = .fix ds' i ∧ OFD T ds ds' := by
  generalize e : LBTerm.fix ds i = t at h
  cases h with
  | fix hd => cases e; exact ⟨_, rfl, hd⟩
  | ctorU => headNe e
  | _ => cases e

theorem of_letIn_inv {na : BinderName} {b c x : LBTerm} (h : OF T (.letIn na b c) x) :
    ∃ b' c', x = .letIn na b' c' ∧ OF T b b' ∧ OF T c c' := by
  generalize e : LBTerm.letIn na b c = t at h
  cases h with
  | letIn hb hc => cases e; exact ⟨_, _, rfl, hb, hc⟩
  | ctorU => headNe e
  | _ => cases e

/-- The rule `ctorU`, as a statement on the application. -/
def CtorU (T : Tab) (t x : LBTerm) : Prop :=
  ∃ i n k xs xs', t = mkApps (.construct i 0 .nil) xs ∧ T.get i = some (n, k) ∧ OFL T xs xs' ∧ xs'.length = n ∧
    xs'[k]? = some x ∧ OthersBox k xs'

theorem of_app_inv {f a x : LBTerm} (h : OF T (.app f a) x) :
    (∃ f' a', x = .app f' a' ∧ OF T f f' ∧ OF T a a') ∨ CtorU T (.app f a) x := by
  generalize e : LBTerm.app f a = t at h
  cases h with
  | app hf ha => cases e; exact .inl ⟨_, _, rfl, hf, ha⟩
  | ctorU hi hxs hl hk ho => exact .inr ⟨_, _, _, _, _, rfl, hi, hxs, hl, hk, ho⟩
  | _ => cases e

theorem of_ctor0_inv {i : InductiveId} {c : Nat} {x : LBTerm} (h : OF T (.construct i c .nil) x) :
    x = .construct i c .nil ∧ T.get i = none := by
  generalize e : LBTerm.construct i c .nil = t at h
  cases h with
  | construct hi => cases e; exact ⟨rfl, hi⟩
  | @ctorU _ _ _ xs xs' _ hi hxs hl hk =>
    exfalso
    cases xs using List.reverseRecOn with
    | nil => cases hxs; simp at hk
    | append_singleton init y _ => rw [mkApps_snoc'] at e; cases e
  | _ => cases e

theorem of_case_inv {i : InductiveId} {p : Nat} {d x : LBTerm} {bs : List (List BinderName × LBTerm)} (h : OF T (.case (i, p) d bs) x) :
    (∃ d' bs', x = .case (i, p) d' bs' ∧ T.get i = none ∧ OF T d d' ∧ OFB T bs bs') ∨
      ∃ n k na d' ns b b', x = .letIn na d' (boxSub n k b') ∧ p = 0 ∧ bs = (ns, b) :: .nil ∧ T.get i = some (n, k) ∧ ns.length = n ∧
        OF T d d' ∧ OF T b b' := by
  generalize e : LBTerm.case (i, p) d bs = t at h
  cases h with
  | case hi hd hbs => cases e; exact .inl ⟨_, _, rfl, hi, hd, hbs⟩
  | caseU hi hn _ hd hb => cases e; exact .inr ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, hi, hn, hd, hb⟩
  | ctorU => headNe e
  | _ => cases e

theorem of_proj_inv {p : ProjectionInfo} {d x : LBTerm} (h : OF T (.proj p d) x) :
    (∃ d', x = .proj p d' ∧ T.get p.indType = none ∧ OF T d d') ∨
      (∃ n, T.get p.indType = some (n, p.fieldIdx) ∧ p.paramCount = 0 ∧ OF T d x) ∨
      ∃ n k na d', x = .letIn na d' .box ∧ T.get p.indType = some (n, k) ∧ p.paramCount = 0 ∧ p.fieldIdx ≠ k ∧ OF T d d' := by
  generalize e : LBTerm.proj p d = t at h
  cases h with
  | proj hi hd => cases e; exact .inl ⟨_, rfl, hi, hd⟩
  | projU hi hp hd => cases e; exact .inr (.inl ⟨_, hi, hp, hd⟩)
  | projB hi hp hk hd => cases e; exact .inr (.inr ⟨_, _, _, _, rfl, hi, hp, hk, hd⟩)
  | ctorU => headNe e
  | _ => cases e

/-- Inversion on a spine whose head is not a constructor. -/
theorem of_mkApps_inv {h : LBTerm} (hh : ∀ i c, EraseProof.headOf h ≠ .construct i c .nil) :
    ∀ (as : List LBTerm) {x : LBTerm}, OF T (mkApps h as) x → ∃ h' as', x = mkApps h' as' ∧ OF T h h' ∧ OFL T as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro x hx; exact ⟨x, .nil, rfl, hx, .nil⟩
  | append_singleton init a ih =>
    intro x hx
    rw [mkApps_snoc'] at hx
    rcases of_app_inv hx with ⟨f', a', rfl, hf, ha⟩ | ⟨i, _, _, xs, _, e, _⟩
    · obtain ⟨h', as', rfl, hh', hs⟩ := ih hf
      exact ⟨h', as' ++ [a'], by rw [mkApps_snoc'], hh', hs.append (.cons ha .nil)⟩
    · exfalso
      have := congrArg EraseProof.headOf e
      rw [← mkApps_snoc', headOf_mkApps, headOf_mkApps] at this
      exact hh _ _ this

theorem of_fixApps_inv {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} {x : LBTerm}
    (h : OF T (mkApps (.fix mfix idx) as) x) : ∃ mfix' as', x = mkApps (.fix mfix' idx) as' ∧ OFD T mfix mfix' ∧ OFL T as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := of_mkApps_inv (fun _ _ e => by cases e) as h
  obtain ⟨ds', rfl, hd⟩ := of_fix_inv hh
  exact ⟨ds', as', rfl, hd, hs⟩

theorem of_constApps_inv {c : Kername} {as : List LBTerm} {x : LBTerm} (h : OF T (mkApps (.const c) as) x) :
    ∃ as', x = mkApps (.const c) as' ∧ OFL T as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := of_mkApps_inv (fun _ _ e => by cases e) as h
  rw [of_const_inv hh]
  exact ⟨as', rfl, hs⟩

/-- **Inversion on a constructor application** with at most the arguments of the table: the type is not in the table and the spines are related, or it is
and the target is the kept field. -/
theorem of_ctorApps_inv {i : InductiveId} {c : Nat} : ∀ (as : List LBTerm) {x : LBTerm}, (∀ n k, T.get i = some (n, k) → as.length ≤ n) →
    OF T (mkApps (.construct i c .nil) as) x →
    (T.get i = none ∧ ∃ as', x = mkApps (.construct i c .nil) as' ∧ OFL T as as') ∨
      ∃ n k as', T.get i = some (n, k) ∧ OFL T as as' ∧ as'.length = n ∧ as'[k]? = some x ∧ OthersBox k as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro x _ hx
    obtain ⟨rfl, hi⟩ := of_ctor0_inv hx
    exact .inl ⟨hi, .nil, rfl, .nil⟩
  | append_singleton init a ih =>
    intro x hn hx
    rw [mkApps_snoc'] at hx
    simp only [List.length_append, List.length_singleton] at hn
    rcases of_app_inv hx with ⟨f', a', rfl, hf, ha⟩ | ⟨i', n, k, xs, xs', e, hi, hxs, hl, hk, ho⟩
    · rcases ih (fun n k h => by have := hn n k h; omega) hf with ⟨hi, as', rfl, hs⟩ | ⟨n, k, as', hi, hs, hl, hk, ho⟩
      · exact .inl ⟨hi, as' ++ [a'], by rw [mkApps_snoc'], hs.append (.cons ha .nil)⟩
      · have := hn n k hi
        have := hs.length
        omega
    · rw [← mkApps_snoc'] at e
      obtain ⟨rfl, -, rfl⟩ := Middle.PG.mkApps_ctor_inj e
      exact .inr ⟨n, k, xs', hi, hxs, hl, hk, ho⟩

/-! ## Fixpoint unfolding -/

theorem ofL_fixSubst {mfix mfix' : List (@FixDef LBTerm)} (hd : OFD T mfix mfix') :
    ∀ l : List Nat, OFL T (l.map fun i => LBTerm.fix mfix i) (l.map fun i => LBTerm.fix mfix' i)
  | [] => .nil
  | _ :: l => .cons (.fix hd) (ofL_fixSubst hd l)

theorem cunfoldFix_of {mfix mfix' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : OFD T mfix mfix') (hc : closednD (0 + mfix.length) mfix = true) (h : cunfoldFix mfix idx = some (n, fn)) :
    ∃ fn', cunfoldFix mfix' idx = some (n, fn') ∧ OF T fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  have hc' : closednD (0 + mfix'.length) mfix' = true := by
    rw [← OFD.length hd]; exact OFD.closedn hd _ hc
  refine ⟨substl (fixSubst mfix') b', by simp [cunfoldFix, hb'], ?_⟩
  refine OF.substl ?_ ?_ hs
  · simp only [fixSubst, ← OFD.length hd]; exact ofL_fixSubst hd _
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc'

theorem ofL_replicate_box : ∀ n : Nat, OFL T (List.replicate n LBTerm.box) (List.replicate n LBTerm.box)
  | 0 => .nil
  | n + 1 => .cons .box (ofL_replicate_box n)

/-! ## The realizer -/

theorem OF.decS_eq {w w' : LBTerm} {x : Nat} (h : OF T w w') (hx : decS w = some x) : w' = w := by
  rcases decS_some hx with ⟨b, rfl⟩ | ⟨na, b, rfl, he⟩
  · exact of_prim_inv h
  · rcases of_lambda_inv h with ⟨b', -, -, hl⟩ | ⟨rfl, -, -⟩
    · rw [encLit_isLimbs (by rw [he]; simp)] at hl; cases hl
    · rfl

theorem OFL.eq_of : ∀ {xs xs' : List LBTerm}, OFL T xs xs' → (∀ x ∈ xs, ∀ x', OF T x x' → x' = x) → xs' = xs
  | [], [], .nil, _ => rfl
  | _ :: _, _ :: _, .cons ha h, hx => by
    rw [hx _ (by simp) _ ha, OFL.eq_of h fun y hy => hx y (by simp [hy])]

/-- **`OF` relates an argument value only to itself**, if its types are not in the table. So the relation says equality at the results of commands. -/
theorem rarg_of_eq {I : InductiveId → Bool} (hI : ∀ i, I i = true → T.get i = none) {w : LBTerm} (h : RArg I w) :
    ∀ {w' : LBTerm}, OF T w w' → w' = w := by
  induction h with
  | dec hx => exact fun hw => OF.decS_eq hw hx
  | box => exact fun hw => of_box_inv hw
  | prim p => exact fun hw => of_prim_inv hw
  | @ctor i c xs hi _ ih =>
    intro w' hw
    rcases of_ctorApps_inv xs (fun n k h => by rw [hI i hi] at h; cases h) hw with ⟨-, as', rfl, hl⟩ | ⟨n, k, as', h, -⟩
    · rw [OFL.eq_of hl fun x hx _ hx' => ih x hx hx']
    · rw [hI i hi] at h; cases h

theorem enc_of (n : Nat) : OF T (AsmNat.enc n) (AsmNat.enc n) := by
  simp only [AsmNat.enc]
  split
  · exact .prim _
  · rename_i hn
    refine .enc ?_ (AsmNat.enc_closed n 0 |> fun h => by simpa [AsmNat.enc, hn, AsmNat.limbVal] using h)
    have := LcnfProof.PassB.N.decS_enc n
    simp only [AsmNat.enc, hn, ↓reduceIte] at this
    simp only [AsmNat.limbVal] at this ⊢
    intro e; simp [decS, e] at this

theorem rval_of {I : InductiveId → Bool} (hI : ∀ i, I i = true → T.get i = none) {t : LBTerm} (h : RVal I t) : OF T t t := by
  induction h with
  | prim p => exact .prim p
  | enc n => exact enc_of n
  | box => exact .box
  | @ctor i c xs hi hx ih =>
    have hL : OFL T xs xs := by
      clear hx
      induction xs with
      | nil => exact .nil
      | cons x xs ih' => exact .cons (ih x (by simp)) (ih' fun y hy => ih y (by simp [hy]))
    exact OF.mkApps hL (.construct (hI i hi))

/-- The realizer gives the same result on related arguments. -/
theorem real_of [W : RealizerWF R] (hK : KeepsRes R K) (hE : EnvOF K T lenv lenv') {c : Kername} {ar : Nat}
    {g : List LBTerm → Option LBTerm} {ws ws' : List LBTerm} {r : LBTerm} (hc : R c = some (ar, g))
    (hg : g ws = some r) (hws : OFL T ws ws') : g ws' = some r ∧ OF T r r := by
  have hI : ∀ i, (W.resInd i || W.argInd i) = true → T.get i = none := fun i hi => by
    cases h : T.get i with
    | none => rfl
    | some e => have := hE.keep (n := e.1) (k := e.2) h; rw [hK i hi] at this; cases this
  have e : ws' = ws := OFL.eq_of hws fun x hx _ hx' =>
    rarg_of_eq (fun i h => hI i (by simp [h])) (W.args hc hg x hx) hx'
  rw [e]
  exact ⟨hg, rval_of (fun i h => hI i (by simp [h])) (W.res hc hg)⟩

/-! ## The heads of values -/

/-- **Every value of the strict semantics has a head of a known shape.** So the rule `appCong` never applies. -/
theorem evalS_shape [W : RealizerWF R] {L : GlobalDeclarations} {t v : LBTerm} (h : LBEvalS R defaultFlags L t v) :
    (isLambdaT v || isFixApp v || isBoxT v || isConstructApp v || isPrimApp v || isRAxApp R L v) = true := by
  induction h with
  | box | projProp => rfl
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fix' h => cases h
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | fixValue => simp [isFixApp, isFixT, headOf_mkApps, EraseProof.headOf]
  | construct => simp [isConstructApp, headOf_mkApps, EraseProof.headOf]
  | appCong _ h₂ _ ih => simp only [defaultFlags, ite_true] at h₂; rw [ih] at h₂; cases h₂
  | prim => simp [isPrimApp, EraseProof.headOf]
  | atom ha =>
    rename_i t
    cases t with
    | box | lambda => rfl
    | fix => simp [isFixApp, isFixT, EraseProof.headOf]
    | construct => simp [isConstructApp, EraseProof.headOf]
    | _ => simp [lbAtom] at ha
  | axConst h₁ h₂ => simp [show isRAxApp R L (.const _) = true from isRAxApp_mkApps (vs := .nil) h₁ h₂]
  | axPartial _ h₂ h₃ => simp [isRAxApp_mkApps h₂ h₃]
  | axFull _ _ h₃ _ _ h₆ =>
    cases W.res h₃ h₆ with
    | prim => simp [isPrimApp, EraseProof.headOf]
    | enc n => simp only [AsmNat.enc]; split <;> simp [isPrimApp, isLambdaT, EraseProof.headOf, AsmNat.primN, AsmNat.limbVal]
    | box => rfl
    | ctor => simp [isConstructApp, headOf_mkApps, EraseProof.headOf]

/-! ## The simulation -/

/-- The simulation of an evaluation. -/
def Sim (R : Realizer) (T : Tab) (lenv' : GlobalDeclarations) (t v : LBTerm) : Prop :=
  closedn 0 t = true → ∀ {t' : LBTerm}, OF T t t' → ∃ v', LBEvalS R defaultFlags lenv' t' v' ∧ OF T v v'

/-- The simulations of the arguments of a constructor application. -/
inductive SimL (R : Realizer) (T : Tab) (lenv' : GlobalDeclarations) : List LBTerm → List LBTerm → Prop
  | nil : SimL R T lenv' .nil .nil
  | snoc {xs ys : List LBTerm} {x y : LBTerm} : SimL R T lenv' xs ys → Sim R T lenv' x y → SimL R T lenv' (xs ++ [x]) (ys ++ [y])

/-- If `t` is a constructor application, `v` is one, and the arguments are simulated. -/
def Spine (R : Realizer) (T : Tab) (lenv' : GlobalDeclarations) (t v : LBTerm) : Prop :=
  ∀ i c xs, t = mkApps (.construct i c .nil) xs → ∃ ys, v = mkApps (.construct i c .nil) ys ∧ SimL R T lenv' xs ys

theorem OFL.split_last {xs : List LBTerm} {x : LBTerm} {zs : List LBTerm} (h : OFL T (xs ++ [x]) zs) :
    ∃ xs' x', zs = xs' ++ [x'] ∧ OFL T xs xs' ∧ OF T x x' := by
  induction xs generalizing zs with
  | nil => cases h with | cons hx hn => cases hn; exact ⟨.nil, _, rfl, .nil, hx⟩
  | cons y ys ih =>
    cases h with
    | cons hy hs =>
      obtain ⟨xs', x', rfl, h1, h2⟩ := ih hs
      exact ⟨_ :: xs', x', rfl, .cons hy h1, h2⟩

/-- The values of simulated arguments. -/
theorem SimL.run {xs ys : List LBTerm} (h : SimL R T lenv' xs ys) : ∀ {xs' : List LBTerm}, (∀ x ∈ xs, closedn 0 x = true) → OFL T xs xs' →
    ∃ ys', OFL T ys ys' ∧ ys'.length = xs'.length ∧
      ∀ (j : Nat) (x : LBTerm), xs'[j]? = some x → ∃ y, ys'[j]? = some y ∧ LBEvalS R defaultFlags lenv' x y := by
  induction h with
  | nil => intro xs' _ hs; cases hs; exact ⟨.nil, .nil, rfl, fun j x h => by simp at h⟩
  | @snoc xs ys x y _ hx ih =>
    intro xs' hc hs
    obtain ⟨zs, z, rfl, h1, h2⟩ := hs.split_last
    obtain ⟨ys', g1, g2, g3⟩ := ih (fun a ha => hc a (by simp [ha])) h1
    obtain ⟨y', e1, e2⟩ := hx (hc x (by simp)) h2
    refine ⟨ys' ++ [y'], g1.append (.cons e2 .nil), by simp [g2], fun j a hj => ?_⟩
    rcases Nat.lt_trichotomy j zs.length with hlt | rfl | hgt
    · rw [List.getElem?_append_left hlt] at hj
      rw [List.getElem?_append_left (by omega)]
      exact g3 j a hj
    · simp only [List.getElem?_concat_length, Option.some.injEq] at hj
      subst hj
      exact ⟨y', by rw [← g2]; simp, e1⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj

/-- **The simulation at the rule `ctorU`.** -/
theorem ctorU_sim {t v t' : LBTerm} (h : Spine R T lenv' t v) (hc : closedn 0 t = true) (hu : CtorU T t t') :
    ∃ v', LBEvalS R defaultFlags lenv' t' v' ∧ OF T v v' := by
  obtain ⟨i, n, k, xs, xs', rfl, hi, hxs, hl, hk, ho⟩ := hu
  obtain ⟨ys, rfl, hs⟩ := h _ _ _ rfl
  obtain ⟨ys', g1, g2, g3⟩ := hs.run (cl_mkApps.mp hc).2 hxs
  obtain ⟨y, hy, he⟩ := g3 k t' hk
  refine ⟨y, he, .ctorU hi g1 (by omega) hy fun j z hz hj => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, xs'[j]? = some x := by
    have := (List.getElem?_eq_some_iff.mp hz).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨z', hz', hev⟩ := g3 j x hx
  rw [ho j x hx hj] at hev
  rw [hz] at hz'
  cases hz'
  exact fixedS_box _ hev

/-- An application whose function has a value that is no constructor application is no constructor application. -/
theorem spine_absurd {f a g v : LBTerm} (hf : Spine R T lenv' f g) (hn : ∀ i c ys, g ≠ mkApps (.construct i c .nil) ys) :
    Spine R T lenv' (.app f a) v := by
  intro i c xs e
  obtain ⟨init, -, rfl⟩ := Middle.PG.app_eq_ctorSpine e
  obtain ⟨ys, rfl, -⟩ := hf i c init rfl
  exact absurd rfl (hn i c ys)

/-- A term with another head is no constructor application. -/
theorem spine_head {t v : LBTerm} (h : ∀ i c, EraseProof.headOf t ≠ .construct i c .nil) : Spine R T lenv' t v := by
  intro i c xs e
  exact absurd (by rw [e, headOf_mkApps]; rfl) (h i c)

/-- **Forward simulation of `OF` for the strict binary semantics.** -/
theorem of_eval' [RealizerWF R] (hK : KeepsRes R K) (hcl : BodiesClosed lenv) (hE : EnvOF K T lenv lenv') {t v : LBTerm}
    (h : LBEvalS R defaultFlags lenv t v) : Sim R T lenv' t v ∧ Spine R T lenv' t v := by
  have hRc : RClosed R := RealizerWF.closed
  have hRf : RFixed R lenv' := RealizerWF.fixed
  induction h with
  | @box f a a' h₁ h₂ ih₁ ih₂ =>
    have sp := spine_absurd (a := a) (v := .box) ih₁.2 fun i c ys e => by headNe e
    refine ⟨fun hc t' hs => ?_, sp⟩
    rcases of_app_inv hs with ⟨f', a', rfl, hf, ha⟩ | hu
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨f'', ef, sf⟩ := ih₁.1 hc.1 hf
      obtain ⟨a'', ea, -⟩ := ih₂.1 hc.2 ha
      rw [of_box_inv sf] at ef
      exact ⟨.box, .box ef ea, .box⟩
    · exact ctorU_sim sp hc hu
  | @beta f na b a a' res h₁ hnl h₂ h₃ ih₁ ih₂ ih₃ =>
    have sp := spine_absurd (a := a) (v := res) ih₁.2 fun i c ys e => by headNe e
    refine ⟨fun hc t' hs => ?_, sp⟩
    rcases of_app_inv hs with ⟨f', a', rfl, hf, ha⟩ | hu
    · simp only [closedn, Bool.and_eq_true] at hc
      have hac := evalS_closed hcl hRc h₂ hc.2
      have hfc := evalS_closed hcl hRc h₁ hc.1
      simp only [closedn] at hfc
      have hbc := closedn_csubst hac _ 0 0 hfc (Nat.le_refl _)
      obtain ⟨f'', ef, sf⟩ := ih₁.1 hc.1 hf
      rcases of_lambda_inv sf with ⟨b'', rfl, sb, hl⟩ | ⟨-, he, -⟩
      · obtain ⟨a'', ea, sa⟩ := ih₂.1 hc.2 ha
        obtain ⟨r, er, sr⟩ := ih₃.1 hbc (OF.csubst (OF.closedn sa 0 hac) sa sb 0)
        exact ⟨r, .beta ef (encLit_none_of hl) ea er, sr⟩
      · exact absurd hnl he
    · exact ctorU_sim sp hc hu
  | zeta h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun hc t' hs => ?_, spine_head fun i c e => by cases e⟩
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := evalS_closed hcl hRc h₁ hc.1
    have hsc := closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _)
    obtain ⟨b', c', rfl, hb, hc'⟩ := of_letIn_inv hs
    obtain ⟨b'', eb, sb⟩ := ih₁.1 hc.1 hb
    obtain ⟨r, er, sr⟩ := ih₂.1 hsc (OF.csubst (OF.closedn sb 0 hbc) sb hc' 0)
    exact ⟨r, .zeta eb er, sr⟩
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    refine ⟨fun hc t' hs => ?_, spine_head fun i c e => by cases e⟩
    simp only [closedn, Bool.and_eq_true] at hc
    have hdc := evalS_closed hcl hRc h₂ hc.1
    have hd := cl_mkApps.mp hdc
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl
      · intro t ht
        exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
      · rw [List.length_reverse, h₆, Nat.zero_add]
        simpa using cl_getB hc.2 h₄
    have hle : ∀ n k, T.get ind = some (n, k) → args.length ≤ n := fun n k h => by
      rw [h₅, hE.nargs' h h₃]
    rcases of_case_inv hs with ⟨d', bs', rfl, hi, hd', hbs⟩ | ⟨n, k, na, d', ns, b, b', rfl, rfl, rfl, hi, hn, hd', hb⟩
    · obtain ⟨v'', ev, sv⟩ := ih₁.1 hc.1 hd'
      rcases of_ctorApps_inv args hle sv with ⟨-, as', rfl, sas⟩ | ⟨n, k, _, hi', -⟩
      · obtain ⟨b', hb', sb'⟩ := hbs.get h₄
        have hd'' := cl_mkApps.mp (OF.closedn sv 0 hdc)
        have hsi : OF T (iotaRed pars args br) (iotaRed pars as' (br.1, b')) :=
          OF.substl (sas.drop _).reverse (fun t ht => hd''.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))) sb'
        obtain ⟨r, er, sr⟩ := ih₂.1 hic hsi
        exact ⟨r, .iota h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃) hb'
          (by rw [← OFL.length sas]; exact h₅) (by rw [← OFL.length (sas.drop _)]; exact h₆) er, sr⟩
      · rw [hi] at hi'; cases hi'
    · obtain ⟨v'', ev, sv⟩ := ih₁.1 hc.1 hd'
      rcases of_ctorApps_inv args hle sv with ⟨hi', -⟩ | ⟨n', k', as', hi', sas, hl, hk, ho⟩
      · rw [hi] at hi'; cases hi'
      · rw [hi] at hi'
        cases hi'
        have hbr : br = (ns, b) := by
          cases c with
          | zero => simpa using h₄.symm
          | succ c => simp at h₄
        subst hbr
        have has := OFL.closedn sas 0 hd.2
        have hvc : closedn 0 v'' = true := has _ (List.mem_of_getElem? hk)
        have hsi : OF T (iotaRed 0 args (ns, b)) (csubst v'' 0 (boxSub n k b')) := by
          rw [← hl, ← substl_others hvc hk ho]
          simp only [iotaRed, List.drop_zero]
          exact OF.substl sas.reverse (fun t ht => has t (List.mem_reverse.mp ht)) hb
        obtain ⟨r, er, sr⟩ := ih₂.1 hic hsi
        exact ⟨r, .zeta ev er, sr⟩
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    refine ⟨fun hc t' hs => ?_, spine_head fun i c e => by cases e⟩
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    rcases of_case_inv hs with ⟨d', bs', rfl, hi, hd', hbs⟩ | ⟨n, k, na, d', ns, b, b', rfl, rfl, -, hi, -⟩
    · obtain ⟨v'', ev, sv⟩ := ih₁.1 hc.1 hd'
      rw [of_box_inv sv] at ev
      cases hbs with
      | cons hb hnil =>
        cases hnil
        obtain ⟨r, er, sr⟩ := ih₂.1 hsc (OF.substl (ofL_replicate_box _) (cl_replicate_box _) hb)
        exact ⟨r, .iotaSing h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃) rfl er, sr⟩
    · exact absurd h₃ (hE.noProp hi _)
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    have sp := spine_absurd (a := a) (v := res) ih₁.2 fun i c ys e => by headNe e
    refine ⟨fun hc t' hs => ?_, sp⟩
    rcases of_app_inv hs with ⟨f', a', rfl, hf', ha'⟩ | hu
    · simp only [closedn, Bool.and_eq_true] at hc
      have hfc := evalS_closed hcl hRc h₂ hc.1
      have hf := cl_mkApps.mp hfc
      have hfn := cl_cunfoldFix hf.1 h₄
      have hac := evalS_closed hcl hRc h₃ hc.2
      have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
        simp only [closedn, Bool.and_eq_true]
        exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, hac⟩
      obtain ⟨f'', ef, sf⟩ := ih₁.1 hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := of_fixApps_inv sf
      obtain ⟨a'', ea, sa⟩ := ih₂.1 hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_of sd hfx h₄
      obtain ⟨r, er, sr⟩ := ih₃.1 h5c (.app (OF.mkApps sas sfn) sa)
      rw [OFL.length sas] at hfn'
      exact ⟨r, .fix h₁ ef ea hfn' er, sr⟩
    · exact ctorU_sim sp hc hu
  | @fixValue f mfix idx argsv a av narg fn h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    have sp := spine_absurd (a := a) (v := .app (mkApps (.fix mfix idx) argsv) av) ih₁.2 fun i c ys e => by headNe e
    refine ⟨fun hc t' hs => ?_, sp⟩
    rcases of_app_inv hs with ⟨f', a', rfl, hf', ha'⟩ | hu
    · simp only [closedn, Bool.and_eq_true] at hc
      have hf := cl_mkApps.mp (evalS_closed hcl hRc h₂ hc.1)
      obtain ⟨f'', ef, sf⟩ := ih₁.1 hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := of_fixApps_inv sf
      obtain ⟨a'', ea, sa⟩ := ih₂.1 hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', -⟩ := cunfoldFix_of sd hfx h₄
      exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← OFL.length sas]; exact h₅), .app (OF.mkApps sas (.fix sd)) sa⟩
    · exact ctorU_sim sp hc hu
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    refine ⟨fun hc t' hs => ?_, spine_head fun i c e => by cases e⟩
    rw [of_const_inv hs]
    obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ h₁ h₂
    obtain ⟨r, er, sr⟩ := ih.1 (hcl _ _ _ h₁ h₂) sb
    exact ⟨r, .delta hl' hb' er, sr⟩
  | @proj discr args cdecl a res p h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    refine ⟨fun hc t' hs => ?_, spine_head fun i c e => by cases e⟩
    simp only [closedn] at hc
    have hdc := evalS_closed hcl hRc h₂ hc
    have hac := (cl_mkApps.mp hdc).2 _ (List.mem_of_getElem? h₅)
    have hle : ∀ n k, T.get p.indType = some (n, k) → args.length ≤ n := fun n k h => by
      rw [h₄, hE.nargs' h h₃]
    rcases of_proj_inv hs with ⟨d', rfl, hi, hd'⟩ | ⟨n, hi, hp, hd'⟩ | ⟨n, k, na, d', rfl, hi, hp, hne, hd'⟩
    · obtain ⟨v'', ev, sv⟩ := ih₁.1 hc hd'
      rcases of_ctorApps_inv args hle sv with ⟨-, as', rfl, sas⟩ | ⟨_, _, _, hi', -⟩
      · obtain ⟨a', ha', sa⟩ := sas.get h₅
        obtain ⟨r, er, sr⟩ := ih₂.1 hac sa
        exact ⟨r, .proj h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃) (by rw [← OFL.length sas]; exact h₄) ha' er, sr⟩
      · rw [hi] at hi'; cases hi'
    · obtain ⟨v'', ev, sv⟩ := ih₁.1 hc hd'
      rcases of_ctorApps_inv args hle sv with ⟨hi', -⟩ | ⟨_, _, as', hi', sas, -, hk, -⟩
      · rw [hi] at hi'; cases hi'
      · rw [hi] at hi'
        cases hi'
        rw [hp, Nat.zero_add] at h₅
        obtain ⟨a', ha', sa⟩ := sas.get h₅
        rw [hk] at ha'
        cases ha'
        obtain ⟨r, er, sr⟩ := ih₂.1 hac sa
        rw [evalS_fixed hRf ev _ er] at sr
        exact ⟨_, ev, sr⟩
    · obtain ⟨v'', ev, sv⟩ := ih₁.1 hc hd'
      rcases of_ctorApps_inv args hle sv with ⟨hi', -⟩ | ⟨_, _, as', hi', sas, -, -, ho⟩
      · rw [hi] at hi'; cases hi'
      · rw [hi] at hi'
        cases hi'
        rw [hp, Nat.zero_add] at h₅
        obtain ⟨a', ha', sa⟩ := sas.get h₅
        rw [ho _ _ ha' hne] at sa
        obtain ⟨r, er, sr⟩ := ih₂.1 hac sa
        rw [fixedS_box _ er] at sr
        exact ⟨.box, .zeta ev (.atom rfl), sr⟩
  | projProp h₁ h₂ h₃ ih₁ =>
    refine ⟨fun hc t' hs => ?_, spine_head fun i c e => by cases e⟩
    simp only [closedn] at hc
    rcases of_proj_inv hs with ⟨d', rfl, hi, hd'⟩ | ⟨n, hi, -⟩ | ⟨n, k, na, d', rfl, hi, -⟩
    · obtain ⟨v'', ev, sv⟩ := ih₁.1 hc hd'
      rw [of_box_inv sv] at ev
      exact ⟨.box, .projProp h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃), .box⟩
    · exact absurd h₃ (hE.noProp hi _)
    · exact absurd h₃ (hE.noProp hi _)
  | @construct ind c mdecl idecl cdecl f args a av h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    have sp : Spine R T lenv' (.app f a) (.app (mkApps (.construct ind c .nil) args) av) := by
      intro i c' xs e
      obtain ⟨init, rfl, rfl⟩ := Middle.PG.app_eq_ctorSpine e
      obtain ⟨ys, e', hs⟩ := ih₁.2 _ _ _ rfl
      obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e'
      exact ⟨args ++ [av], by rw [mkApps_snoc'], .snoc hs ih₂.1⟩
    refine ⟨fun hc t' hs => ?_, sp⟩
    rcases of_app_inv hs with ⟨f', a', rfl, hf', ha'⟩ | hu
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨f'', ef, sf⟩ := ih₁.1 hc.1 hf'
      obtain ⟨a'', ea, sa⟩ := ih₂.1 hc.2 ha'
      have hlt : ∀ n k, T.get ind = some (n, k) → args.length < n := fun n k h => by rw [← hE.nargs h h₂]; exact h₄
      rcases of_ctorApps_inv args (fun n k h => Nat.le_of_lt (hlt n k h)) sf with ⟨hi, as', rfl, sas⟩ | ⟨n, k, as', hi, sas, hl, -⟩
      · exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← OFL.length sas]; exact h₄) ea,
          .app (OF.mkApps sas (.construct hi)) sa⟩
      · have := hlt n k hi
        have := sas.length
        omega
    · exact ctorU_sim sp hc hu
  | appCong h₁ h₂ =>
    have := evalS_shape h₁
    simp only [defaultFlags, ite_true] at h₂
    rw [this] at h₂; cases h₂
  | prim =>
    refine ⟨fun _ t' hs => ?_, spine_head fun i c e => by cases e⟩
    rw [of_prim_inv hs]
    exact ⟨_, .prim, .prim _⟩
  | atom ha =>
    rename_i t
    cases t with
    | box =>
      refine ⟨fun _ t' hs => ?_, spine_head fun i c e => by cases e⟩
      rw [of_box_inv hs]; exact ⟨_, .atom rfl, .box⟩
    | lambda na b =>
      refine ⟨fun _ t' hs => ?_, spine_head fun i c e => by cases e⟩
      rcases of_lambda_inv hs with ⟨b', rfl, sb, hl⟩ | ⟨rfl, he, hcl'⟩
      · exact ⟨_, .atom rfl, .lambda sb hl⟩
      · exact ⟨_, .atom rfl, .enc he hcl'⟩
    | fix ds i =>
      refine ⟨fun _ t' hs => ?_, spine_head fun i c e => by cases e⟩
      obtain ⟨ds', rfl, sd⟩ := of_fix_inv hs
      exact ⟨_, .atom rfl, .fix sd⟩
    | construct ind c args =>
      cases args with
      | nil =>
        refine ⟨fun _ t' hs => ?_, fun i c' xs e => ?_⟩
        · obtain ⟨rfl, hi⟩ := of_ctor0_inv hs
          exact ⟨_, .atom (by simpa only [lbAtom, hE.ctor] using ha), .construct hi⟩
        · cases xs using List.reverseRecOn with
          | nil => exact ⟨.nil, e, .nil⟩
          | append_singleton init y _ => rw [mkApps_snoc'] at e; cases e
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha
  | @axConst c ar g h₁ h₂ h₃ =>
    refine ⟨fun _ t' hs => ?_, spine_head fun i c e => by cases e⟩
    rw [of_const_inv hs]
    exact ⟨_, .axConst (hE.ax.none h₁) h₂ h₃, .const c⟩
  | @axPartial f c vs ar g a v h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    have sp := spine_absurd (a := a) (v := mkApps (.const c) (vs ++ [v])) ih₁.2 fun i c ys e => by headNe e
    refine ⟨fun hc t' hs => ?_, sp⟩
    rcases of_app_inv hs with ⟨f', a', rfl, hf', ha'⟩ | hu
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨f'', ef, sf⟩ := ih₁.1 hc.1 hf'
      obtain ⟨vs', rfl, svs⟩ := of_constApps_inv sf
      obtain ⟨a'', ea, sa⟩ := ih₂.1 hc.2 ha'
      exact ⟨_, .axPartial ef (hE.ax.none h₂) h₃ (by rw [← OFL.length svs]; exact h₄) ea,
        OF.mkApps (svs.append (.cons sa .nil)) (.const c)⟩
    · exact ctorU_sim sp hc hu
  | @axFull f c vs ar g a v r h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    have sp := spine_absurd (a := a) (v := r) ih₁.2 fun i c ys e => by headNe e
    refine ⟨fun hc t' hs => ?_, sp⟩
    rcases of_app_inv hs with ⟨f', a', rfl, hf', ha'⟩ | hu
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨f'', ef, sf⟩ := ih₁.1 hc.1 hf'
      obtain ⟨vs', rfl, svs⟩ := of_constApps_inv sf
      obtain ⟨a'', ea, sa⟩ := ih₂.1 hc.2 ha'
      obtain ⟨hr', sr⟩ := real_of hK hE h₃ h₆ (svs.append (.cons sa .nil))
      exact ⟨r, .axFull ef (hE.ax.none h₂) h₃ (by rw [← OFL.length svs]; exact h₄) ea hr', sr⟩
    · exact ctorU_sim sp hc hu

/-- **Forward simulation of `OF`**: the first part of `of_eval'`. -/
theorem of_eval [RealizerWF R] (hK : KeepsRes R K) (hcl : BodiesClosed lenv) (hE : EnvOF K T lenv lenv') {t v : LBTerm}
    (h : LBEvalS R defaultFlags lenv t v) (hc : closedn 0 t = true) {t' : LBTerm} (hs : OF T t t') :
    ∃ v', LBEvalS R defaultFlags lenv' t' v' ∧ OF T v v' :=
  (of_eval' hK hcl hE h).1 hc hs

end Middle.One
