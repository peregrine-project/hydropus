import Middle.LBoxNat.PSS

/-!
# Well-formed realizers

The λ□ simulations of the λ□ passes with `Nat` were stated for one realizer, `RNatS`. A pass treats a realised
constant as opaque (`AxSame`), so its simulation uses only the following of the realizer.

* `RealizerWF.args`: the realizer reads only argument values `RArg argInd`: values that the
  strict realizer decodes (`decS`: a `primInt` or a limb λ), `□`, primitives, and constructor
  spines of the inductives `argInd` over such values (the arguments of `Int` or `Array`
  builtins). The relations of the passes relate such a value only to itself (`RArg.dpk_eq` when
  `K` keeps the blocks of `argInd`, `RArg.ss_eq`, `RArg.pss_eq` when the target is a strict
  value), so the realizer is applied to the same arguments in source and target and returns the
  same result.
* `RealizerWF.res`: every result is an `RVal resInd`: a primitive, an encoding `enc n`, `□`, or a
  constructor spine of the inductives `resInd` over such values. These are closed (`RClosed`),
  fixed in every environment (`RFixed`, `RFixedC`), and related to themselves by `DPK K` when `K`
  keeps the blocks of `resInd` (`RVal.dpk`), by `SS` (`RVal.ss`) and by `PSS` (`RVal.pss`).
  The only limb λs are encodings of numbers (`enc n`).

Determinism needs no field: `LBEvalD R` is deterministic for every `R`
(`AsmNat.LBEvalD.deterministic`).

`RealizerCheck R` adds a decidable check `good` of the environment that gives `RGood R L` (the
realizer's results of the realised axioms of `L` evaluate to themselves in `L`, which the rule
`cseArg` of `PSS` needs) and depends only on the inductives and the axioms of `L`
(`good_congr`, which every pass preserves).

`RNatS` is an instance (`instRealizerWFRNatS` here; `RealizerCheck RNatS` with `rgoodB` in
`PSPasses.lean`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS gS)
open AsmNat (isRAxApp)

namespace Middle.LBoxNat

open Middle (HSame HSame.refl BodiesClosed mkApps_snoc')

/-! ## Realised values -/

/-- The values that a realizer may return: primitives, encodings of numbers, `□`, and
constructor spines of the inductives `I` over such values. -/
inductive RVal (I : InductiveId → Bool) : LBTerm → Prop
  | prim (p : PrimVal) : RVal I (.prim p)
  | enc (n : Nat) : RVal I (AsmNat.enc n)
  | box : RVal I .box
  | ctor {i : InductiveId} {c : Nat} {xs : List LBTerm} : I i = true → (∀ x ∈ xs, RVal I x) →
      RVal I (mkApps (.construct i c []) xs)

/-- The arguments that a realizer may read: values that the strict realizer decodes (`decS`: a
`primInt` or a limb λ), `□`, primitives, and constructor spines of the inductives `I` over such
arguments. -/
inductive RArg (I : InductiveId → Bool) : LBTerm → Prop
  | dec {t : LBTerm} {x : Nat} : decS t = some x → RArg I t
  | box : RArg I .box
  | prim (p : PrimVal) : RArg I (.prim p)
  | ctor {i : InductiveId} {c : Nat} {xs : List LBTerm} : I i = true → (∀ x ∈ xs, RArg I x) →
      RArg I (mkApps (.construct i c []) xs)

/-- **A well-formed realizer** (see the module docstring). -/
class RealizerWF (R : Realizer) where
  /-- The inductives of the constructor spines among the results. -/
  resInd : InductiveId → Bool
  /-- The inductives of the constructor spines among the arguments. -/
  argInd : InductiveId → Bool
  /-- The realizer reads only arguments of the shape `RArg argInd`. -/
  args : ∀ {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm} {ws : List LBTerm}
    {r : LBTerm}, R c = some (ar, g) → g ws = some r → ∀ w ∈ ws, RArg argInd w
  /-- The results are realised values. -/
  res : ∀ {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm} {ws : List LBTerm}
    {r : LBTerm}, R c = some (ar, g) → g ws = some r → RVal resInd r

/-- The results of the realised axioms of `L` evaluate to themselves in `L`. -/
def RGood (R : Realizer) (L : GlobalDeclarations) : Prop :=
  ∀ c ar g vs r, lookupConst L c = some ⟨none⟩ → R c = some (ar, g) → g vs = some r →
    LBEvalS R defaultFlags L r r

/-- **A well-formed realizer with a check of `RGood`** that depends only on the inductives and on
which constants are axioms. -/
class RealizerCheck (R : Realizer) extends RealizerWF R where
  /-- The check of the environment. -/
  good : GlobalDeclarations → Bool
  good_sound : ∀ {L : GlobalDeclarations}, good L = true → RGood R L
  good_congr : ∀ {L L' : GlobalDeclarations}, (∀ i, lookupInd L' i = lookupInd L i) →
    AxSame L L' → good L' = good L

/-- `K` keeps the parameters of the blocks of the realizer's result and argument inductives. -/
def KeepsRes (R : Realizer) [RealizerWF R] (K : Keep) : Prop :=
  ∀ i, (RealizerWF.resInd R i || RealizerWF.argInd R i) = true → K i.mutualBlockName = true

variable {R : Realizer} {I : InductiveId → Bool} {K : Keep} {lenv lenv' L : GlobalDeclarations}

/-! ## Properties of realised values -/

theorem RVal.closed {t : LBTerm} (h : RVal I t) (k : Nat) : closedn k t = true := by
  induction h with
  | prim _ => rfl
  | enc n => exact AsmNat.enc_closed n k
  | box => rfl
  | ctor _ _ ih => exact cl_mkApps.mpr ⟨rfl, fun x h => ih x h⟩

theorem RVal.fixed {t : LBTerm} (h : RVal I t) : FixedS R L t := by
  induction h with
  | prim p => exact fixedS_prim p
  | enc n =>
    simp only [AsmNat.enc]
    split
    · exact fixedS_prim _
    · exact fixedS_lambda _ _
  | box => exact fixedS_box
  | @ctor i c xs _ _ ih => exact fixedS_ctorSpine xs fun x h => ih x h

/-- The arguments of a realised constructor spine are realised values. -/
theorem RVal.ctor_args {i : InductiveId} {c : Nat} {xs : List LBTerm}
    (h : RVal I (mkApps (.construct i c []) xs)) : ∀ x ∈ xs, RVal I x := by
  generalize e : mkApps (.construct i c []) xs = t at h
  cases h with
  | prim p =>
    cases xs using List.reverseRecOn with
    | nil => cases e
    | append_singleton _ _ _ => rw [mkApps_snoc'] at e; cases e
  | enc n =>
    simp only [AsmNat.enc] at e
    split at e
    · cases xs using List.reverseRecOn with
      | nil => cases e
      | append_singleton _ _ _ => rw [mkApps_snoc'] at e; cases e
    · cases xs using List.reverseRecOn with
      | nil => cases e
      | append_singleton _ _ _ => rw [mkApps_snoc'] at e; cases e
  | box =>
    cases xs using List.reverseRecOn with
    | nil => cases e
    | append_singleton _ _ _ => rw [mkApps_snoc'] at e; cases e
  | ctor _ hx =>
    obtain ⟨-, -, rfl⟩ := Middle.PG.mkApps_ctor_inj e
    exact hx

theorem DPK.spine_refl : ∀ {t : LBTerm}, (AsmNat.spine t).isSome = true → DPK K lenv lenv' t t
  | .bvar 0, _ => .bvar 0
  | .app f a, h => by
    obtain ⟨h1, h2⟩ := spine_app_some h
    obtain ⟨p, rfl⟩ := primVal_some h2
    exact .app (DPK.spine_refl h1) (.prim p)
  | .bvar (_ + 1), h | .box, h | .fvar _, h | .lambda _ _, h | .letIn _ _ _, h | .const _, h
  | .construct _ _ _, h | .case _ _ _, h | .proj _ _, h | .fix _ _, h | .prim _, h => by
    simp [AsmNat.spine] at h

/-- A realised value is related to itself by `DPK K` when `K` keeps the blocks of `I`. -/
theorem RVal.dpk (hK : ∀ i, I i = true → K i.mutualBlockName = true) {t : LBTerm}
    (h : RVal I t) : DPK K lenv lenv' t t := by
  induction h with
  | prim p => exact .prim p
  | enc n =>
    simp only [AsmNat.enc]
    split
    · exact .prim _
    · exact .lambda (DPK.mkApps (DPKL.primN _) (.bvar 0))
  | box => exact .box
  | @ctor i c xs hi hx ih =>
    have hL : DPKL K lenv lenv' xs xs := by
      clear hi hx
      induction xs with
      | nil => exact .nil
      | cons x xs ih' => exact .cons (ih x (by simp)) (ih' fun y hy => ih y (by simp [hy]))
    show DPK K lenv lenv' (mkApps (.construct i _ []) ([] ++ xs)) (mkApps (.construct i _ []) xs)
    exact .ctorApp (by simp [rmOf, hK i hi]) hL

theorem enc_ss (n : Nat) : SS R lenv lenv' (AsmNat.enc n) (AsmNat.enc n) := by
  simp only [AsmNat.enc]
  split
  · exact .prim _
  · rename_i hn
    refine .enc ?_ (AsmNat.enc_closed n 0 |> fun h => by simpa [AsmNat.enc, hn, AsmNat.limbVal] using h)
    have := LcnfProof.PassB.N.decS_enc n
    simp only [AsmNat.enc, hn, ↓reduceIte] at this
    simp only [AsmNat.limbVal] at this ⊢
    intro e; simp [decS, e] at this

theorem enc_pss (n : Nat) : PSS R lenv lenv' (AsmNat.enc n) (AsmNat.enc n) := by
  simp only [AsmNat.enc]
  split
  · exact .prim _
  · rename_i hn
    refine .enc ?_ (AsmNat.enc_closed n 0 |> fun h => by simpa [AsmNat.enc, hn, AsmNat.limbVal] using h)
    have := LcnfProof.PassB.N.decS_enc n
    simp only [AsmNat.enc, hn, ↓reduceIte] at this
    simp only [AsmNat.limbVal] at this ⊢
    intro e; simp [decS, e] at this

/-- A realised value is related to itself by `SS`. -/
theorem RVal.ss {t : LBTerm} (h : RVal I t) : SS R lenv lenv' t t := by
  induction h with
  | prim p => exact .prim p
  | enc n => exact enc_ss n
  | box => exact .box
  | @ctor i c xs _ hx ih =>
    have hL : SSL R lenv lenv' xs xs := by
      clear hx
      induction xs with
      | nil => exact .nil
      | cons x xs ih' => exact .cons (ih x (by simp)) (ih' fun y hy => ih y (by simp [hy]))
    exact SS.mkApps hL (.construct .nil)

/-- A realised value is related to itself by `PSS`. -/
theorem RVal.pss {t : LBTerm} (h : RVal I t) : PSS R lenv lenv' t t := by
  induction h with
  | prim p => exact .prim p
  | enc n => exact enc_pss n
  | box => exact .box
  | @ctor i c xs _ hx ih =>
    have hL : PSSL R lenv lenv' xs xs := by
      clear hx
      induction xs with
      | nil => exact .nil
      | cons x xs ih' => exact .cons (ih x (by simp)) (ih' fun y hy => ih y (by simp [hy]))
    exact PSS.mkApps hL (.construct .nil)

/-! ## Arguments are related only to themselves -/

theorem mapM_decS_rarg : ∀ {ws : List LBTerm} {xs : List Nat}, ws.mapM decS = some xs →
    ∀ w ∈ ws, RArg I w
  | [], _, _, _, hw => by cases hw
  | w :: ws, xs, h, v, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, xs', hxs, -⟩ := h
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .dec hx
    · exact mapM_decS_rarg hxs v hv

theorem RArg.mono {J : InductiveId → Bool} (hIJ : ∀ i, I i = true → J i = true) {t : LBTerm}
    (h : RArg I t) : RArg J t := by
  induction h with
  | dec hx => exact .dec hx
  | box => exact .box
  | prim p => exact .prim p
  | ctor hi _ ih => exact .ctor (hIJ _ hi) ih

theorem DPKL.eq_of : ∀ {xs xs' : List LBTerm}, DPKL K lenv lenv' xs xs' →
    (∀ x ∈ xs, ∀ x', DPK K lenv lenv' x x' → x' = x) → xs' = xs
  | [], [], .nil, _ => rfl
  | _ :: _, _ :: _, .cons ha h, hx => by
    rw [hx _ (by simp) _ ha, DPKL.eq_of h fun y hy => hx y (by simp [hy])]

theorem SSL.eq_of : ∀ {xs xs' : List LBTerm}, SSL R lenv lenv' xs xs' →
    (∀ x ∈ xs, ∀ x', SS R lenv lenv' x x' → x' = x) → xs' = xs
  | [], [], .nil, _ => rfl
  | _ :: _, _ :: _, .cons ha h, hx => by
    rw [hx _ (by simp) _ ha, SSL.eq_of h fun y hy => hx y (by simp [hy])]

/-- **`DPK K` relates an argument only to itself**, when `K` keeps the blocks of `I`. -/
theorem RArg.dpk_eq (hK : ∀ i, I i = true → K i.mutualBlockName = true) {w : LBTerm}
    (h : RArg I w) : ∀ {w' : LBTerm}, DPK K lenv lenv' w w' → w' = w := by
  induction h with
  | dec hx => exact fun hw => DPK.decS_eq hw hx
  | box => exact fun hw => dp_box_inv hw
  | prim p => exact fun hw => dp_prim_inv hw
  | @ctor i c xs hi _ ih =>
    intro w' hw
    obtain ⟨as', rfl, -, hl⟩ := dp_ctor_inv hw xs rfl
    have h0 : rmOf K lenv i = 0 := by simp [rmOf, hK i hi]
    rw [h0, List.drop_zero] at hl
    rw [DPKL.eq_of hl fun x hx _ hx' => ih x hx hx']

/-- **`SS` relates an argument only to itself.** -/
theorem RArg.ss_eq {w : LBTerm} (h : RArg I w) : ∀ {w' : LBTerm}, SS R lenv lenv' w w' → w' = w := by
  induction h with
  | dec hx => exact fun hw => SS.decS_eq hw hx
  | box => exact fun hw => ss_box_inv hw
  | prim p => exact fun hw => ss_prim_inv hw
  | @ctor i c xs _ _ ih =>
    intro w' hw
    obtain ⟨as', rfl, hl⟩ := ss_ctorApps_inv hw
    rw [SSL.eq_of hl fun x hx _ hx' => ih x hx hx']

theorem rargs_dpk (hK : ∀ i, I i = true → K i.mutualBlockName = true) {ws ws' : List LBTerm}
    (hw : ∀ w ∈ ws, RArg I w) (h : DPKL K lenv lenv' ws ws') : ws' = ws :=
  DPKL.eq_of h fun x hx _ hx' => (hw x hx).dpk_eq hK hx'

theorem rargs_ss {ws ws' : List LBTerm} (hw : ∀ w ∈ ws, RArg I w) (h : SSL R lenv lenv' ws ws') :
    ws' = ws :=
  SSL.eq_of h fun x hx _ hx' => (hw x hx).ss_eq hx'

/-! ## The conditions of the simulations from `RealizerWF` -/

namespace RealizerWF

variable [W : RealizerWF R]

theorem closed : RClosed R := fun _ _ _ _ _ hc hg => (W.res hc hg).closed 0

theorem fixed : RFixed R L := fun _ _ _ _ _ hc hg => (W.res hc hg).fixed

theorem fixedC : RFixedC R L := by
  intro c ar g ws r hc hg i k xs e x hx
  subst e
  exact (RVal.ctor_args (W.res hc hg) x hx).fixed

/-- The realizer gives the same result on `DPK`-related arguments. -/
theorem realOK (hK : KeepsRes R K) : RealOK R K lenv lenv' := by
  intro c ar g ws ws' r hc hg hws
  rw [rargs_dpk (fun i h => hK i (by simp [h])) (W.args hc hg) hws]
  exact ⟨r, hg, (W.res hc hg).dpk fun i h => hK i (by simp [h]), HSame.refl _⟩

/-- The realizer gives the same result on `SS`-related arguments. -/
theorem realSS (hA : AxSame lenv lenv') : RealSS R lenv lenv' := by
  intro c ar g ws ws' r hc hg hws
  rw [rargs_ss (W.args hc hg) hws]
  exact ⟨r, hg, (W.res hc hg).ss, HSameS.refl hA _⟩

end RealizerWF

/-! ## The simulations of the removal of parameters and of the shrinking -/

/-- **`dpK_evalS` for a well-formed realizer** whose result blocks `K` keeps. -/
theorem dpK_evalR [RealizerWF R] (hK : KeepsRes R K) (hcl : BodiesClosed lenv)
    (hE : DPKEnv K lenv lenv') (hA : AxSame lenv lenv') {t v : LBTerm}
    (h : LBEvalS R defaultFlags lenv t v) : closedn 0 t = true → ∀ {t' : LBTerm},
      DPK K lenv lenv' t t' →
      ∃ v', LBEvalS R defaultFlags lenv' t' v' ∧ DPK K lenv lenv' v v' ∧ HSame v v' :=
  dpK_evalS hcl RealizerWF.closed hE hA (RealizerWF.realOK hK) h

/-- **`ss_eval` for a well-formed realizer.** -/
theorem ss_evalR [RealizerWF R] (hcl : BodiesClosed lenv) (hE : EnvSS R lenv lenv')
    {t v : LBTerm} (h : LBEvalS R defaultFlags lenv t v) : closedn 0 t = true → ∀ {t' : LBTerm},
      SS R lenv lenv' t t' →
      ∃ v', LBEvalS R defaultFlags lenv' t' v' ∧ SS R lenv lenv' v v' ∧ HSameS R lenv lenv' v v' :=
  ss_eval hcl RealizerWF.closed RealizerWF.fixed RealizerWF.fixedC hE (RealizerWF.realSS hE.ax) h

/-! ## The instance `RNatS` -/

/-- The result inductives of `RNatS`: `Bool` and `Decidable` (their blocks). -/
def natRInd (i : InductiveId) : Bool :=
  i.mutualBlockName == AsmNat.boolInd.mutualBlockName ||
    i.mutualBlockName == AsmNat.decInd.mutualBlockName

theorem natRes_rval (r : AsmNat.NatRes) : RVal natRInd r.toLB := by
  cases r with
  | nat n => exact .enc n
  | bool b =>
    show RVal natRInd (mkApps (.construct AsmNat.boolInd _ []) [])
    exact .ctor (by simp [natRInd]) (by simp)
  | dec b =>
    show RVal natRInd (mkApps (.construct AsmNat.decInd 0 []) [.box, AsmNat.boolT b, .box])
    refine .ctor (by simp [natRInd]) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact .box
    · show RVal natRInd (mkApps (.construct AsmNat.boolInd _ []) [])
      exact .ctor (by simp [natRInd]) (by simp)
    · exact .box

/-- **`RNatS` is well-formed.** -/
instance instRealizerWFRNatS : RealizerWF RNatS where
  resInd := natRInd
  argInd _ := false
  args hc hg := by
    obtain ⟨op, xs, hxs, -⟩ := rNatS_res hc hg
    exact mapM_decS_rarg hxs
  res hc hg := by
    obtain ⟨op, xs, -, rfl⟩ := rNatS_res hc hg
    exact natRes_rval _

end Middle.LBoxNat
