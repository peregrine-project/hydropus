import Middle.FrontProg.Inv

/-!
# Lemmas of the simulation of `Sim.lean`

* The environments (`EnvR`): related constant bodies, the same inductives other than `natIndP`,
  the unary `Nat` declared with its two constructors, the binary `Nat.add`, `Nat.sub`, `Nat.beq`
  declared as axioms, closed bodies.
* Inversions of the binary evaluation on the pieces of the patterns; the results of `RNatS` on
  `Nat.add`, `Nat.sub`, `Nat.beq`.
* `evalS_appHead`: a binary result that is an application is not headed by a `λ`.
* `NR.sideP_false`: the side condition of `appCong` transfers from the binary to the unary side.
* `cunfoldFix_NR`: related fixpoints unfold to related bodies.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg

open Middle (mkApps_snoc' BodiesClosed mkApps_eq_ctor0 mkApps_fix_ne_lambda mkApps_ctor_ne_lambda)
open Middle.LBoxNat (rNatS_closed evalS_closed closedn_mkApps_args)

/-! ## The environments -/

/-- The kernames of the three realised axioms of the patterns. -/
abbrev addK : Kername := kNat ``Nat.add
abbrev subK : Kername := kNat ``Nat.sub
abbrev beqK : Kername := kNat ``Nat.beq

/-- `c` is an axiom of `L` or not declared (no constant body). -/
def NoBody (L : GlobalDeclarations) (c : Kername) : Prop :=
  ∀ d, lookupConst L c = some d → d.cst_body = none

/-- **The unary environment `LP` and the binary environment `LM`** of one program. -/
structure EnvR (LP LM : GlobalDeclarations) : Prop where
  body : ∀ c d b, lookupConst LM c = some d → d.cst_body = some b →
    ∃ d' b', lookupConst LP c = some d' ∧ d'.cst_body = some b' ∧ NR b' b
  ind : ∀ i, i.mutualBlockName ≠ natK → lookupInd LP i = lookupInd LM i
  zero : ∃ mb ob cb, lookupCtor LP natIndP 0 = some (mb, ob, cb) ∧ mb.npars = 0 ∧
    ob.propositional = false ∧ cb.nargs = 0
  succ : ∃ mb ob cb, lookupCtor LP natIndP 1 = some (mb, ob, cb) ∧ mb.npars = 0 ∧
    ob.propositional = false ∧ cb.nargs = 1
  addAx : NoBody LM addK
  subAx : NoBody LM subK
  beqAx : NoBody LM beqK
  closedP : BodiesClosed LP
  closedM : BodiesClosed LM

variable {LP LM : GlobalDeclarations}

theorem EnvR.ctor (E : EnvR LP LM) {i : InductiveId} (hi : i.mutualBlockName ≠ natK) (c : Nat) :
    lookupCtor LP i c = lookupCtor LM i c := by
  simp only [lookupCtor, E.ind i hi]

theorem EnvR.cpp (E : EnvR LP LM) {i : InductiveId} (hi : i.mutualBlockName ≠ natK) (c : Nat) :
    ctorIsPropParsDecl LP i c = ctorIsPropParsDecl LM i c := by
  simp only [ctorIsPropParsDecl, E.ctor hi c]

theorem EnvR.ipp (E : EnvR LP LM) {i : InductiveId} (hi : i.mutualBlockName ≠ natK) :
    indIsPropAndPars LP i = indIsPropAndPars LM i := by
  simp only [indIsPropAndPars, E.ind i hi]

theorem EnvR.cppZ (E : EnvR LP LM) : ∃ cb, ctorIsPropParsDecl LP natIndP 0 = some (false, 0, cb) ∧
    cb.nargs = 0 := by
  obtain ⟨mb, ob, cb, h, h1, h2, h3⟩ := E.zero
  exact ⟨cb, by simp [ctorIsPropParsDecl, h, h1, h2], h3⟩

theorem EnvR.cppS (E : EnvR LP LM) : ∃ cb, ctorIsPropParsDecl LP natIndP 1 = some (false, 0, cb) ∧
    cb.nargs = 1 := by
  obtain ⟨mb, ob, cb, h, h1, h2, h3⟩ := E.succ
  exact ⟨cb, by simp [ctorIsPropParsDecl, h, h1, h2], h3⟩

/-- The unary numeral evaluates to itself. -/
theorem numP_eval (E : EnvR LP LM) : ∀ n, LBEval defaultFlags LP (numP n) (numP n)
  | 0 => by
    obtain ⟨mb, ob, cb, h, -⟩ := E.zero
    exact .atom (by simp [numP, lbAtom, defaultFlags, h])
  | n + 1 => by
    obtain ⟨mb, ob, cb, h, h1, -, h3⟩ := E.succ
    exact LBEval.construct (args := List.nil) rfl h (.atom (by simp [lbAtom, defaultFlags, h]))
      (by simp [h1, h3]) (numP_eval E n)

/-- The unary successor of an evaluated numeral. -/
theorem succP_eval (E : EnvR LP LM) {pm : LBTerm} {x : Nat}
    (h : LBEval defaultFlags LP pm (numP x)) :
    LBEval defaultFlags LP (.app (.construct natIndP 1 List.nil) pm) (numP (x + 1)) := by
  obtain ⟨mb, ob, cb, hc, h1, -, h3⟩ := E.succ
  exact LBEval.construct (args := List.nil) rfl hc (.atom (by simp [lbAtom, defaultFlags, hc]))
    (by simp [h1, h3]) h

/-! ## The realised operations of the patterns -/

theorem rnatS_add : RNatS addK = some (2, gS opAdd) := rfl
theorem rnatS_sub : RNatS subK = some (2, gS opSub) := rfl
theorem rnatS_beq : RNatS beqK = some (2, gS opBeq) := rfl

theorem rnatS_ar {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (h : RNatS c = some (ar, g)) : ar ≤ 2 := by
  unfold RNatS at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨op, hop, rfl, -⟩ := h
  have hm := List.mem_of_find?_eq_some hop
  rcases natOps_mem hm with hm | hm
  · simp only [natOpsN, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases uintOps_shape hm with ⟨n, g, rfl, -⟩ | ⟨n, g, rfl, -⟩ | ⟨n, g, rfl, -⟩ <;>
      simp [opU2_ar, opU1_ar, opUD_ar]

theorem gS_two {op : NatOp} (h2 : op.ar = 2) {a b r : LBTerm} (h : gS op (List.cons a (List.cons b List.nil)) = some r) :
    ∃ x y, decS a = some x ∧ decS b = some y ∧ r = (op.f (List.cons x (List.cons y List.nil))).toLB := by
  unfold gS at h
  rw [if_pos (by simp [h2])] at h
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.map_eq_some_iff] at h
  obtain ⟨xs, hxs, rfl⟩ := h
  cases ha : decS a with
  | none => simp [ha] at hxs
  | some x =>
    cases hb : decS b with
    | none => simp [ha, hb] at hxs
    | some y =>
      simp [ha, hb] at hxs
      subst hxs
      exact ⟨x, y, rfl, rfl, rfl⟩

theorem decS_primN {n : Nat} (h : n ≤ smallMax) : decS (primN n) = some n := by
  have := decS_enc n
  unfold enc at this
  rwa [if_pos h] at this

/-! ## The binary evaluation of the patterns' pieces -/

variable {R : LcnfProof.Sim.Realizer}

theorem evS_lam {na : BinderName} {b X : LBTerm}
    (h : LBEvalS RNatS defaultFlags LM (.lambda na b) X) : X = .lambda na b := by
  cases h with
  | atom => rfl

theorem evS_prim {pr : PrimVal} {X : LBTerm} (h : LBEvalS RNatS defaultFlags LM (.prim pr) X) :
    X = .prim pr := by
  cases h with
  | prim => rfl
  | atom ha => simp [lbAtom] at ha

theorem evS_enc {n : Nat} {X : LBTerm} (h : LBEvalS RNatS defaultFlags LM (enc n) X) :
    X = enc n := by
  rcases enc_shape n with e | ⟨b, e⟩ <;> rw [e] at h ⊢
  · exact evS_prim h
  · exact evS_lam h

theorem evS_constAx {c : Kername} (hc : NoBody LM c) {X : LBTerm}
    (h : LBEvalS RNatS defaultFlags LM (.const c) X) : X = .const c := by
  cases h with
  | delta hl hb _ => rw [hc _ hl] at hb; cases hb
  | atom ha => simp [lbAtom] at ha
  | axConst => rfl

theorem evS_constAx' {c : Kername} (hc : NoBody LM c) {X : LBTerm}
    (h : LBEvalS RNatS defaultFlags LM (.const c) X) : lookupConst LM c = some ⟨none⟩ := by
  cases h with
  | delta hl hb _ => rw [hc _ hl] at hb; cases hb
  | atom ha => simp [lbAtom] at ha
  | axConst hl _ _ => exact hl

theorem evS_app_constAx {c : Kername} {g : List LBTerm → Option LBTerm}
    (hc : NoBody LM c) (hR : RNatS c = some (2, g)) {a X : LBTerm}
    (h : LBEvalS RNatS defaultFlags LM (.app (.const c) a) X) :
    ∃ va, LBEvalS RNatS defaultFlags LM a va ∧ X = .app (.const c) va ∧
      lookupConst LM c = some ⟨none⟩ := by
  cases h with
  | box hf _ => cases evS_constAx hc hf
  | beta hf _ _ _ => cases evS_constAx hc hf
  | fix _ hf _ _ _ =>
    have := congrArg headOf (evS_constAx hc hf); rw [headOf_mkApps] at this; cases this
  | fixValue _ hf _ _ _ =>
    have := congrArg headOf (evS_constAx hc hf); rw [headOf_mkApps] at this; cases this
  | fix' hfl => cases hfl
  | construct _ _ hf _ _ =>
    have := congrArg headOf (evS_constAx hc hf); rw [headOf_mkApps] at this; cases this
  | appCong hf hs _ =>
    have hl := evS_constAx' hc hf
    cases evS_constAx hc hf
    simp [isRAxApp, headOf, hl, hR] at hs
  | axPartial hf hl hR' hlt ha =>
    have e := evS_constAx hc hf
    obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.nil) e
    rw [hR] at hR'
    cases hR'
    exact ⟨_, ha, rfl, hl⟩
  | axFull hf hl hR' heq ha hg =>
    have e := evS_constAx hc hf
    obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.nil) e
    rw [hR] at hR'
    cases hR'
    simp at heq
  | atom ha => simp [lbAtom] at ha

theorem evS_app2Ax {c : Kername} {g : List LBTerm → Option LBTerm}
    (hc : NoBody LM c) (hR : RNatS c = some (2, g)) {a b X : LBTerm}
    (h : LBEvalS RNatS defaultFlags LM (.app (.app (.const c) a) b) X) :
    ∃ va vb, LBEvalS RNatS defaultFlags LM a va ∧ LBEvalS RNatS defaultFlags LM b vb ∧
      g (List.cons va (List.cons vb List.nil)) = some X := by
  cases h with
  | box hf _ => obtain ⟨va, -, e, -⟩ := evS_app_constAx hc hR hf; cases e
  | beta hf _ _ _ => obtain ⟨va, -, e, -⟩ := evS_app_constAx hc hR hf; cases e
  | fix _ hf _ _ _ =>
    obtain ⟨va, -, e, -⟩ := evS_app_constAx hc hR hf
    have := congrArg headOf e; rw [headOf_mkApps] at this; cases this
  | fixValue _ hf _ _ _ =>
    obtain ⟨va, -, e, -⟩ := evS_app_constAx hc hR hf
    have := congrArg headOf e; rw [headOf_mkApps] at this; cases this
  | fix' hfl => cases hfl
  | construct _ _ hf _ _ =>
    obtain ⟨va, -, e, -⟩ := evS_app_constAx hc hR hf
    have := congrArg headOf e; rw [headOf_mkApps] at this; cases this
  | appCong hf hs _ =>
    obtain ⟨va, -, rfl, hl⟩ := evS_app_constAx hc hR hf
    simp [isRAxApp, headOf, hl, hR] at hs
  | axPartial hf hl hR' hlt _ =>
    obtain ⟨va, -, e, -⟩ := evS_app_constAx hc hR hf
    obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.cons va List.nil) e
    rw [hR] at hR'
    cases hR'
    simp at hlt
  | axFull hf hl hR' heq hb hg =>
    obtain ⟨va, ha, e, -⟩ := evS_app_constAx hc hR hf
    obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.cons va List.nil) e
    rw [hR] at hR'
    cases hR'
    exact ⟨va, _, ha, hb, hg⟩
  | atom ha => simp [lbAtom] at ha

/-- A binary result headed by a constant is headed by an axiom. -/
theorem evalS_constHead {L : GlobalDeclarations} {t r : LBTerm}
    (h : LBEvalS RNatS defaultFlags L t r) : ∀ c, headOf r = .const c →
      lookupConst L c = some ⟨none⟩ := by
  induction h with
  | box => intro c e; cases e
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue => intro c e; simp [headOf, headOf_mkApps] at e
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => intro c e; cases e
  | construct => intro c e; simp [headOf, headOf_mkApps] at e
  | appCong _ _ _ ihf _ => intro c e; exact ihf c e
  | prim => intro c e; cases e
  | atom ha =>
    intro c e
    rename_i t'
    cases t' <;> simp [lbAtom, headOf] at ha e
  | axConst hl _ _ => intro c e; cases e; exact hl
  | axPartial _ hl _ _ _ _ _ =>
    intro c e
    rw [headOf_mkApps] at e
    cases e
    exact hl
  | axFull _ _ hR _ _ hg _ _ =>
    intro c e
    obtain ⟨op, xs, -, rfl⟩ := Middle.LBoxNat.rNatS_res hR hg
    cases hres : op.f xs with
    | nat n =>
      rw [hres] at e
      rcases enc_shape n with h' | ⟨b, h'⟩ <;> simp [NatRes.toLB, h', primN, headOf] at e
    | bool b => rw [hres] at e; simp [NatRes.toLB, boolT, headOf] at e
    | dec b => rw [hres] at e; simp [NatRes.toLB, decT, headOf_mkApps, headOf] at e

/-- `u` evaluates to `u'` and to itself: `u' = u`. -/
theorem evS_self {u u' : LBTerm} (h1 : LBEvalS RNatS defaultFlags LM u u)
    (h2 : LBEvalS RNatS defaultFlags LM u u') : u' = u :=
  AsmNat.LBEvalD.deterministic h2.toD h1.toD

/-! ## Binary results are not headed by a `λ` -/

theorem evalS_appHead {t r : LBTerm} (h : LBEvalS RNatS defaultFlags LM t r) :
    ∀ g x, r = .app g x → isLambdaT (headOf r) = false := by
  induction h with
  | box => intro g x e; cases e
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue => intro g x _; simp [headOf, headOf_mkApps, isLambdaT]
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => intro g x e; cases e
  | construct => intro g x _; simp [headOf, headOf_mkApps, isLambdaT]
  | @appCong f f' a a' _ hs _ ihf _ =>
    intro g x _
    show isLambdaT (headOf f') = false
    cases f' with
    | app g' x' => exact ihf g' x' rfl
    | _ => simp only [Bool.or_eq_false_iff] at hs; simp [headOf, hs.1.1.1.1.1]
  | prim => intro g x e; cases e
  | atom ha =>
    intro g x e
    subst e
    simp [lbAtom] at ha
  | axConst => intro g x e; cases e
  | axPartial =>
    intro g x _
    simp [headOf_mkApps, headOf, isLambdaT]
  | axFull _ _ hR _ _ hg _ _ =>
    intro g x e
    obtain ⟨op, xs, -, rfl⟩ := Middle.LBoxNat.rNatS_res hR hg
    cases hres : op.f xs with
    | nat n => rw [hres] at e; exact absurd e (enc_ne_app _ _ _)
    | bool b => rw [hres] at e; simp [NatRes.toLB, boolT] at e
    | dec b => simp [NatRes.toLB, decT, mkApps, headOf, isLambdaT]

/-! ## The side condition of `appCong` -/

theorem NR.peano_lam {v w : LBTerm} {na : BinderName} {b : LBTerm} (h : NR v w)
    (hv : v = .lambda na b) : ∃ na' b', w = .lambda na' b' := by
  cases h with
  | lam _ _ => exact ⟨_, _, rfl⟩
  | num n => exact absurd hv (numP_ne_lambda _ _ _)
  | _ => cases hv

theorem NR.peano_box {v w : LBTerm} (h : NR v w) (hv : v = .box) : w = .box := by
  cases h with
  | box => rfl
  | num n => exact absurd hv (numP_ne_box _)
  | _ => cases hv

theorem closednD_get {k : Nat} : ∀ {defs : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    closednD k defs = true → defs[i]? = some d → closedn k d.body = true
  | List.nil, _, _, _, h => by simp at h
  | ⟨_, b, _⟩ :: _, 0, _, h, hd => by
    simp only [closednD, Bool.and_eq_true] at h
    simp at hd; subst hd; exact h.1
  | ⟨_, b, _⟩ :: _, i + 1, _, h, hd => by
    simp only [closednD, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hd
    exact closednD_get h.2 hd

/-- The unary side condition of `eval_app_cong` under `defaultFlags`. -/
def sideP (v : LBTerm) : Bool :=
  isLambdaT v || isFixApp v || isBoxT v || isConstructApp v || isPrimApp v

theorem NR.sideP_false (E : EnvR LP LM) {v w : LBTerm} (h : NR v w)
    (hs : (isLambdaT w || (if defaultFlags.with_guarded_fix then isFixApp w else isFixT w) ||
      isBoxT w || isConstructApp w || isPrimApp w || isRAxApp RNatS LM w) = false)
    (hw : ∀ g x, w = .app g x → isLambdaT (headOf w) = false)
    (hwc : ∀ c, headOf w = .const c → lookupConst LM c = some ⟨none⟩) :
    (isLambdaT v || (if defaultFlags.with_guarded_fix then isFixApp v else isFixT v) ||
      isBoxT v || isConstructApp v || isPrimApp v) = false := by
  simp only [defaultFlags, if_true, Bool.or_eq_false_iff] at hs ⊢
  obtain ⟨⟨⟨⟨⟨hl, hf⟩, hb⟩, hc⟩, hp⟩, hr⟩ := hs
  obtain ⟨Hf, Hc, Hp⟩ := h.head
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases v with
    | lambda na b =>
      obtain ⟨na', b', rfl⟩ := h.peano_lam rfl
      simp [isLambdaT] at hl
    | _ => rfl
  · unfold isFixApp at hf ⊢
    cases e : isFixT (headOf v)
    · rfl
    · rw [Hf e] at hf; cases hf
  · cases v with
    | box => rw [h.peano_box rfl] at hb; cases hb
    | _ => rfl
  · unfold isConstructApp at hc ⊢
    cases e : headOf v with
    | construct ind c as =>
      rcases Hc ind c as e with ⟨ind', c', as', e'⟩ | ⟨pr, e'⟩ | ⟨na, b, e'⟩ | e'
      · rw [e'] at hc; cases hc
      · simp [isPrimApp, e'] at hp
      · cases w with
        | lambda na' b' => simp [isLambdaT] at hl
        | app g x => have := hw g x rfl; rw [e'] at this; cases this
        | _ => simp [headOf] at e'
      · simp [isRAxApp, e', hwc _ e', rnatS_add] at hr
    | _ => rfl
  · unfold isPrimApp
    cases e : headOf v with
    | prim pr => exact absurd e (Hp pr)
    | _ => rfl

/-! ## Spines and fixpoints -/

theorem NR.mkApps {f f' : LBTerm} (hf : NR f f') :
    ∀ {as as' : List LBTerm}, List.Forall₂ NR as as' → NR (mkApps f as) (mkApps f' as') := by
  intro as as' h
  induction h generalizing f f' with
  | nil => exact hf
  | cons ha _ ih => exact ih (.app hf ha)

theorem forall₂_getElem? {α β : Type} {Rr : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rr l₁ l₂ → ∀ {i : Nat} {b : β},
      l₂[i]? = some b → ∃ a, l₁[i]? = some a ∧ Rr a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hab _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, hab⟩
  | _, _, .cons _ hr, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact forall₂_getElem? hr h

theorem forall₂_replicate_box (n : Nat) :
    List.Forall₂ NR (List.replicate n .box) (List.replicate n .box) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons .box ih

theorem fixSubst_NR {pfix mfix : List (@FixDef LBTerm)} (hl : pfix.length = mfix.length)
    (hf : ∀ i, NR (.fix pfix i) (.fix mfix i)) :
    List.Forall₂ NR (fixSubst pfix) (fixSubst mfix) := by
  unfold fixSubst
  rw [hl]
  induction (List.range mfix.length).reverse with
  | nil => exact .nil
  | cons i is ih => exact .cons (hf i) ih

theorem fixSubst_closed {defs : List (@FixDef LBTerm)} (h : ∀ i, closedn 0 (.fix defs i) = true) :
    ∀ t ∈ fixSubst defs, closedn 0 t = true := by
  intro t ht
  simp only [fixSubst, List.mem_map] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact h i

theorem NR.fix_inv {v w : LBTerm} {pfix mfix : List (@FixDef LBTerm)} {idx : Nat} (h : NR v w)
    (hv : v = .fix pfix idx) (hw : w = .fix mfix idx) :
    pfix.length = mfix.length ∧
      (∀ (j : Nat) (x x' : @FixDef LBTerm), pfix[j]? = some x → mfix[j]? = some x' →
        x.principalArgIdx = x'.principalArgIdx) ∧
      (∀ (j : Nat) (x x' : @FixDef LBTerm), pfix[j]? = some x → mfix[j]? = some x' →
        NR x.body x'.body) := by
  cases h with
  | fix hl hra hb => cases hv; cases hw; exact ⟨hl, hra, hb⟩
  | num n => cases n <;> simp [numP] at hv
  | _ => cases hv

/-- **Related fixpoints unfold to related bodies.** -/
theorem cunfoldFix_NR {pfix mfix : List (@FixDef LBTerm)} {idx : Nat}
    (h : NR (.fix pfix idx) (.fix mfix idx)) (hcp : closedn 0 (.fix pfix idx) = true)
    (hcm : closedn 0 (.fix mfix idx) = true) {r : Nat} {fn : LBTerm}
    (hu : cunfoldFix mfix idx = some (r, fn)) :
    ∃ pfn, cunfoldFix pfix idx = some (r, pfn) ∧ NR pfn fn ∧ closedn 0 pfn = true ∧
      closedn 0 fn = true := by
  obtain ⟨hl, hra, hb⟩ := h.fix_inv rfl rfl
  · unfold cunfoldFix at hu ⊢
    obtain ⟨d', hd', e⟩ := Option.map_eq_some_iff.mp hu
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hi : idx < pfix.length := by
      rw [hl]; exact (List.getElem?_eq_some_iff.mp hd').1
    obtain ⟨d, hd⟩ : ∃ d, pfix[idx]? = some d := ⟨_, List.getElem?_eq_getElem hi⟩
    have hfi : ∀ i, NR (.fix pfix i) (.fix mfix i) := fun i => .fix hl hra hb
    have hcp' : ∀ i, closedn 0 (.fix pfix i) = true := fun i => hcp
    have hcm' : ∀ i, closedn 0 (.fix mfix i) = true := fun i => hcm
    refine ⟨substl (fixSubst pfix) d.body, by rw [hd]; simp [hra idx d d' hd hd'], ?_, ?_, ?_⟩
    · exact NR.substl (fixSubst_NR hl hfi) (fixSubst_closed hcp') (fixSubst_closed hcm')
        (hb idx d d' hd hd')
    · refine closedn_substl _ _ 0 (fixSubst_closed hcp') ?_
      simp only [closedn] at hcp
      have := closednD_get hcp hd
      simpa [fixSubst] using this
    · refine closedn_substl _ _ 0 (fixSubst_closed hcm') ?_
      simp only [closedn] at hcm
      have := closednD_get hcm hd'
      simpa [fixSubst] using this

end Middle.FrontProg
