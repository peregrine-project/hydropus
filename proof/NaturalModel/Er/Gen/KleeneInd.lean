import NaturalModel.Er.Gen.KleeneData

/-!
# Inductive types with first-order fields are types of data

`IndSrc` is an inductive type of the source without indices, whose fields are of types of data or of the type itself; `IndSrc.ok` proves
`Data.OK` for it. `Bool`, structures without proofs, lists and trees are instances (`KleeneList.lean`).

**Not covered**: empty types (`dflt`), mutual and nested types, dependent fields, fields that are functions, and fields that are proofs (`Fin k`,
`Subtype`).
-/

set_option autoImplicit false

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon (an anL an_mkApps)
open NaturalModel.SetModel.Real (RParams Ev)

namespace KleeneReal
universe u

/-! ## Emitted constructors -/

section terms

theorem size_mkApps : ∀ (as : List LBTerm) (h : LBTerm), sizeOf h ≤ sizeOf (mkApps h as) ∧ ∀ a ∈ as, sizeOf a < sizeOf (mkApps h as)
  | .nil, h => ⟨Nat.le_refl _, by simp⟩
  | b :: as, h => by
    obtain ⟨h1, h2⟩ := size_mkApps as (.app h b)
    simp only [LBTerm.app.sizeOf_spec] at h1
    refine ⟨by show _ ≤ sizeOf (mkApps (.app h b) as); omega, fun a ha => ?_⟩
    show _ < sizeOf (mkApps (.app h b) as)
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · exact h2 a ha

theorem mkApps_head : ∀ (as : List LBTerm) (h h' : LBTerm), mkApps h as = mkApps h' as → h = h'
  | .nil, _, _, e => e
  | b :: as, h, h', e => by
    have := mkApps_head as (.app h b) (.app h' b) e
    injection this

theorem getD_l {p q : ℕ} (ws : Fin p → LBTerm) (rs : Fin q → LBTerm) (f : Fin p) : (List.ofFn ws ++ List.ofFn rs).getD f.val .box = ws f := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp)]
  simp

theorem getD_r {p q : ℕ} (ws : Fin p → LBTerm) (rs : Fin q → LBTerm) (f : Fin q) :
    (List.ofFn ws ++ List.ofFn rs).getD (p + f.val) .box = rs f := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

/-- The arguments of an emitted constructor. -/
abbrev cArgs (nm : CtorName) (tps args : List LBTerm) : List LBTerm := tps ++ nm.order.map fun i => args.getD i .box

theorem fld_mem {nm : CtorName} {p q : ℕ} (hp : nm.order.Perm (List.range (p + q))) (tps : List LBTerm) (ws : Fin p → LBTerm) (rs : Fin q → LBTerm) :
    (∀ f, ws f ∈ cArgs nm tps (List.ofFn ws ++ List.ofFn rs)) ∧ ∀ f, rs f ∈ cArgs nm tps (List.ofFn ws ++ List.ofFn rs) := by
  refine ⟨fun f => List.mem_append_right _ (List.mem_map.2 ⟨f.val, hp.mem_iff.2 (List.mem_range.2 (by omega)), getD_l ws rs f⟩),
    fun f => List.mem_append_right _ (List.mem_map.2 ⟨p + f.val, hp.mem_iff.2 (List.mem_range.2 (by omega)), getD_r ws rs f⟩)⟩

/-- An emitted constructor determines its tag and its fields. -/
theorem ctorTerm_inj {nm nm' : CtorName} {tps tps' as as' : List LBTerm} (h : ctorTerm nm tps as = ctorTerm nm' tps' as') :
    nm.tag = nm'.tag ∧ cArgs nm tps as = cArgs nm' tps' as' := by
  have e : cArgs nm tps as = cArgs nm' tps' as' := mkApps_ctor_inj h
  refine ⟨?_, e⟩
  unfold ctorTerm at h
  change mkApps _ (cArgs nm tps as) = mkApps _ (cArgs nm' tps' as') at h
  rw [e] at h
  have := mkApps_head _ _ _ h
  injection this

theorem fields_eq {nm : CtorName} {p q : ℕ} (hp : nm.order.Perm (List.range (p + q))) {tps tps' : List LBTerm} (hl : tps.length = tps'.length)
    {ws ws' : Fin p → LBTerm} {rs rs' : Fin q → LBTerm}
    (h : cArgs nm tps (List.ofFn ws ++ List.ofFn rs) = cArgs nm tps' (List.ofFn ws' ++ List.ofFn rs')) : ws = ws' ∧ rs = rs' := by
  have h2 := List.map_inj_left.1 (List.append_inj h hl).2
  refine ⟨funext fun f => ?_, funext fun f => ?_⟩
  · have := h2 f.val (hp.mem_iff.2 (List.mem_range.2 (by omega)))
    rwa [getD_l, getD_l] at this
  · have := h2 (p + f.val) (hp.mem_iff.2 (List.mem_range.2 (by omega)))
    rwa [getD_r, getD_r] at this

theorem an_ctor_inv {i : InductiveId} {c : ℕ} : ∀ (bs : List LBTerm) (t : LBTerm), an t = mkApps (.construct i c .nil) bs →
    ∃ as, t = mkApps (.construct i c .nil) as ∧ as.map an = bs := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil =>
    intro t h
    change an t = .construct i c .nil at h
    cases t <;> simp only [an, reduceCtorEq, LBTerm.construct.injEq] at h
    rename_i as
    obtain ⟨rfl, rfl, h⟩ := h
    cases as with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | cons a as => simp [anL] at h
  | append_singleton bs b ih =>
    intro t h
    rw [mkApps_concat] at h
    cases t <;> simp only [an, reduceCtorEq, LBTerm.app.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨as, rfl, h3⟩ := ih _ h1
    exact ⟨as ++ [_], (mkApps_concat _ _ _).symm, by simp [h3, h2]⟩

/-- A term equal to an emitted constructor up to binder names is one, with fields equal up to binder names. -/
theorem ctorTerm_an {nm : CtorName} {p q : ℕ} (hp : nm.order.Perm (List.range (p + q))) {tps : List LBTerm} (hl : tps.length = nm.npars)
    {ws : Fin p → LBTerm} {rs : Fin q → LBTerm} {w' : LBTerm} (h : an w' = an (ctorTerm nm tps (List.ofFn ws ++ List.ofFn rs))) :
    ∃ tps' ws' rs', tps'.length = nm.npars ∧ w' = ctorTerm nm tps' (List.ofFn ws' ++ List.ofFn rs') ∧ (∀ f : Fin p, an (ws' f) = an (ws f)) ∧
      ∀ f : Fin q, an (rs' f) = an (rs f) := by
  unfold ctorTerm at h
  rw [an_mkApps] at h
  obtain ⟨as, rfl, e⟩ := an_ctor_inv _ _ h
  have hnd : nm.order.Nodup := hp.nodup_iff.2 List.nodup_range
  have hle : as.length = nm.npars + nm.order.length := by
    have := congrArg List.length e
    simpa [hl] using this
  let g : ℕ → LBTerm := fun i => as.getD (nm.npars + nm.order.idxOf i) .box
  have hg : ∀ i ∈ nm.order, an (g i) = an ((List.ofFn ws ++ List.ofFn rs).getD i .box) := by
    intro i hi
    have hj := List.idxOf_lt_length_iff.2 hi
    have := congrArg (fun l => l[nm.npars + nm.order.idxOf i]?) e
    simp only [List.getElem?_map] at this
    rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem_idxOf hj,
      List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.map_some, Option.some.injEq] at this
    show an (as.getD _ _) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact this
  refine ⟨as.take nm.npars, fun f => g f.val, fun f => g (p + f.val), by simp [hle], ?_, fun f => ?_, fun f => ?_⟩
  · unfold ctorTerm
    congr 1
    refine (List.take_append_drop nm.npars as).symm.trans (congrArg _ ?_)
    refine List.ext_getElem (by simp [hle]) fun j h1 h2 => ?_
    have hj : j < nm.order.length := by simpa using h2
    have hr := List.mem_range.1 (hp.mem_iff.1 (List.getElem_mem hj))
    rw [List.getElem_map, List.getElem_drop]
    have hgi : (List.ofFn (fun f : Fin p => g f.val) ++ List.ofFn fun f : Fin q => g (p + f.val)).getD nm.order[j] .box = g nm.order[j] := by
      rcases Nat.lt_or_ge nm.order[j] p with h | h
      · exact getD_l (fun f : Fin p => g f.val) _ ⟨_, h⟩
      · have := getD_r (fun f : Fin p => g f.val) (fun f : Fin q => g (p + f.val)) ⟨nm.order[j] - p, by omega⟩
        simp only [Nat.add_sub_cancel' h] at this
        exact this
    rw [hgi]
    show _ = as.getD _ _
    rw [hnd.idxOf_getElem j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [hg _ (hp.mem_iff.2 (List.mem_range.2 (by omega))), getD_l]
  · rw [hg _ (hp.mem_iff.2 (List.mem_range.2 (by omega))), getD_r]

end terms

/-! ## The types -/

section ind
variable {ζ : Sigs}

/-- **An inductive type of the source as a Lean type `X`**: the sort `si` of the block `η`, at the levels `ls` and the parameters `ps`, without
indices. The ordinary fields are of data types that are already treated, the recursive ones of the same sort, and they are no functions.
**Not covered: a field that is a proof** (`Fin k`, `Subtype`). A proposition is realised by each term (`AsmStruct.rel_zero`), so its slot is open, as
those of the parameters; and the literal needs a proof term for each element. -/
structure IndSrc (E : Env ζ) (N : Names ζ) {K : Type} {Y : K → Type} (fd : ∀ k, Data ζ (Y k)) (X : Type) where
  sig : IndSig
  η : Head ζ (.inductive sig)
  si : Fin sig.nsorts
  ls : Fin sig.nlevels → Level 0
  ps : Fin sig.nparams → Expr ζ 0 0
  is : Fin (sig.nindices si) → Expr ζ 0 0
  noIdx : sig.nindices si = 0
  noFn : ∀ c f, (sig.ctors si c).recursiveArity f = 0
  ty : E[.nil] ⊢ .ind η si ls ps is : .sort (.succ .zero)
  ord : ∀ c, Fin (sig.ctors si c).nfields → K
  /-- The types of the fields, a computed check: on the variables of the branch of a `case`, and on closed fields. -/
  ordTy : ∀ c f, E[(Ctx.nil : Ctx ζ 0 0 0) ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢
    (sig.ctors si c).fieldOrdinary f : (fd (ord c f)).T.wkClosed
  recTy : ∀ c f, E[(Ctx.nil : Ctx ζ 0 0 0) ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢
    (sig.ctors si c).fieldRecursive f : (Expr.ind η si ls ps is).wkClosed
  ordTy₀ : ∀ c f fds, (((E.get η).block.ctors si c).ordinary f).type{ls}.subst (Fin.append ps fds) = (fd (ord c f)).T
  recTy₀ : ∀ c f fds, (((E.get η).block.ctors si c).recursive f).instantiatedType η ls ps (Fin.append ps fds) = .ind η si ls ps is
  /-- The constructors of the Lean type: free, and each element is one with smaller ones. -/
  con : ∀ c, (∀ f, Y (ord c f)) → (Fin (sig.ctors si c).nrecFields → X) → X
  rank : X → ℕ
  dflt : X
  rank_lt : ∀ c a r f, rank (r f) < rank (con c a r)
  con_surj : ∀ x, ∃ c a r, x = con c a r
  lit : X → Expr ζ 0 0
  lit_con : ∀ c a r, lit (con c a r) = .ctor η si c ls ps (fun f => (fd (ord c f)).lit (a f)) (fun f => lit (r f))
  /-- The realizers. **The parameters `tps` are open**: the model does not say what they are. -/
  re : X → LBTerm → Prop
  re_con : ∀ c a r w, re (con c a r) w ↔ ∃ tps ws rs, tps.length = (N.ctor η si c).npars ∧
    w = ctorTerm (N.ctor η si c) tps (List.ofFn ws ++ List.ofFn rs) ∧ (∀ f, (fd (ord c f)).re (a f) (ws f)) ∧ ∀ f, re (r f) (rs f)

variable {E : Env ζ} {N : Names ζ} {A : AllowG ζ} {K : Type} {Y : K → Type} {fd : ∀ k, Data ζ (Y k)} {X : Type}

abbrev IndSrc.T (I : IndSrc E N fd X) : Expr ζ 0 0 := .ind I.η I.si I.ls I.ps I.is

def IndSrc.data (I : IndSrc E N fd X) : Data ζ X := ⟨I.T, I.lit, I.re⟩

theorem IndSrc.rec' (I : IndSrc E N fd X) {P : X → Prop} (h : ∀ c a r, (∀ f, P (r f)) → P (I.con c a r)) (x : X) : P x := by
  induction hn : I.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨c, a, r, rfl⟩ := I.con_surj x
    exact h c a r fun f => ih _ (hn ▸ I.rank_lt c a r f) _ rfl

theorem IndSrc.lit_ty (hE : EnvWF E) (I : IndSrc E N fd X) (hfd : ∀ k y, E[.nil] ⊢ (fd k).lit y : (fd k).T) (x : X) : E[.nil] ⊢ I.lit x : I.T := by
  induction x using I.rec' with
  | h c a r ih =>
    have hB : InductiveWF E (E.get I.η).block := (hE.entryWF I.η).block
    rw [I.lit_con]
    have h := Defeq.ctor_congr (E := E) (Γ := .nil) (η := I.η) (s := I.si) (c := c) (ls := I.ls) hB (Defeq.ind_typed hE I.ty).1
      (fds₁ := fun f => (fd (I.ord c f)).lit (a f)) (fds₂ := fun f => (fd (I.ord c f)).lit (a f))
      (recFds₁ := fun f => I.lit (r f)) (recFds₂ := fun f => I.lit (r f))
      (fun f => by
        have := hfd (I.ord c f) (a f)
        rw [← I.ordTy₀ c f] at this
        exact this)
      (fun f => by
        have := ih f
        unfold IndSrc.T at this
        rw [← I.recTy₀ c f] at this
        exact this)
    convert h using 2
    funext i
    exact (Fin.cast I.noIdx i).elim0

theorem IndSrc.alpha (I : IndSrc E N fd X) (hfd : ∀ k y w w', (fd k).re y w → an w' = an w → (fd k).re y w')
    (hord : ∀ c : Fin (I.sig.nctors I.si), (N.ctor I.η I.si c).order.Perm (List.range ((I.sig.ctors I.si c).nfields + (I.sig.ctors I.si c).nrecFields)))
    (x : X) : ∀ w w', I.re x w → an w' = an w → I.re x w' := by
  induction x using I.rec' with
  | h c a r ih =>
    intro w w' h e
    obtain ⟨tps, ws, rs, h1, rfl, h2, h3⟩ := (I.re_con c a r w).1 h
    obtain ⟨tps', ws', rs', g1, rfl, g2, g3⟩ := ctorTerm_an (hord c) h1 e
    exact (I.re_con c a r _).2 ⟨tps', ws', rs', g1, rfl, fun f => hfd _ _ _ _ (h2 f) (g2 f), fun f => ih f _ _ (h3 f) (g3 f)⟩

section sem
variable {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)} (I : IndSrc E N fd X)
  (D : ∀ k, DataM S (M.decode (den E M H ν0 .nil (fd k).T Fin.elim0)) (Y k))
  (hD : ∀ k, (D k).re = (fd k).re ∧ ∀ y, (D k).val y = den E M H ν0 .nil ((fd k).lit y) Fin.elim0)
include hD

/-- **A realizer of an element of the type is a realizer of an element of `X`**, by induction on its size. -/
theorem IndSrc.canon (hE : EnvWF E) (hT : ∀ k, E[.nil] ⊢ (fd k).T : .sort (.succ .zero)) (HB : BlockLaws E H S N A) (hA : ∀ z, A.cas I.η z)
    (hord : ∀ c : Fin (I.sig.nctors I.si), (N.ctor I.η I.si c).order.Perm (List.range ((I.sig.ctors I.si c).nfields + (I.sig.ctors I.si c).nrecFields))) :
    ∀ (s : ℕ) (w : LBTerm) (o : M.Obj), sizeOf w ≤ s → Val ρ w → S.RelO (M.decode (den E M H ν0 .nil I.T Fin.elim0)) o w →
      ∃ x, I.re x w ∧ o = den E M H ν0 .nil (I.lit x) Fin.elim0 := by
  intro s
  induction s with
  | zero => intro w o hs; cases w <;> simp at hs
  | succ s ih =>
    intro w o hs hv hr
    obtain ⟨c, tps, ws, rs, fv, rv, htl, rfl, hγ, ho, -, hws, hrs⟩ :=
      HB.caseInv (Γ := .nil) (γ := Fin.elim0) .nil (by exact trivial) I.η I.si I.ls I.ps I.is (.succ .zero) (hA _) I.ty (by simp) o w hv hr
    have hB : InductiveWF E (E.get I.η).block := (hE.entryWF I.η).block
    have hps := (Defeq.ind_typed hE I.ty).1
    have hok : E[(Ctx.nil : Ctx ζ 0 0 0) ++ ((E.get I.η).block.ctors I.si c).fieldTele I.η I.ls I.ps] ⊢ ok :=
      TeleWF.appendCtxWF ((hB.ctors I.si c).fieldTele rfl .nil hps) .nil
    have h1 : ∀ f, ∃ y, (fd (I.ord c f)).re y (ws f) ∧ fv f = den E M H ν0 .nil ((fd (I.ord c f)).lit y) Fin.elim0 := by
      intro f
      obtain ⟨hv', hr'⟩ := hws f _ (I.ordTy c f)
      rw [den_wkClosed hE (hT _) hok] at hr'
      obtain ⟨y, h1, h2⟩ := (D (I.ord c f)).canon _ _ hv' hr'
      exact ⟨y, (hD _).1 ▸ h1, h2.trans ((hD _).2 y)⟩
    have h2 : ∀ f, ∃ x, I.re x (rs f) ∧ rv f = den E M H ν0 .nil (I.lit x) Fin.elim0 := by
      intro f
      obtain ⟨hv', hr'⟩ := hrs f _ (I.recTy c f)
      rw [den_wkClosed hE I.ty hok] at hr'
      refine ih _ _ ?_ hv' hr'
      have := (size_mkApps _ (.construct (N.ctor I.η I.si c).ind (N.ctor I.η I.si c).tag .nil)).2 _ ((fld_mem (hord c) tps ws rs).2 f)
      exact Nat.lt_succ_iff.1 (Nat.lt_of_lt_of_le this hs)
    choose a ha ha' using h1
    choose r hr1 hr2 using h2
    refine ⟨I.con c a r, (I.re_con c a r _).2 ⟨tps, ws, rs, htl, rfl, ha, hr1⟩, ho.trans ?_⟩
    rw [I.lit_con, fieldNode, den_ctor, den_ctor]
    congr 1
    · funext p
      have := (wk2 (M := M) (H := H) hE hok (hps p)).2 Fin.elim0 fv rv
      exact this
    · funext f
      unfold CtorSig.fieldOrdinary
      rw [wkN_var, den_var, Fin.append_left, Fin.append_right]
      exact ha' f
    · funext f
      unfold CtorSig.fieldRecursive
      rw [den_var, Fin.append_right]
      exact hr2 f

/-- **A value of the form `re x` realises the literal of `x`.** The parameters may be any values. -/
theorem IndSrc.real (hE : EnvWF E) (HS : HeadSound E M H ν0) (hfd : ∀ k y, E[.nil] ⊢ (fd k).lit y : (fd k).T) (HB : BlockLaws E H S N A)
    (hA' : ∀ z, A.ctor I.η z)
    (hord : ∀ c : Fin (I.sig.nctors I.si), (N.ctor I.η I.si c).order.Perm (List.range ((I.sig.ctors I.si c).nfields + (I.sig.ctors I.si c).nrecFields))) (x : X) :
    ∀ w, Val ρ w → I.re x w → S.RelO (M.decode (den E M H ν0 .nil I.T Fin.elim0)) (den E M H ν0 .nil (I.lit x) Fin.elim0) w := by
  induction x using I.rec' with
  | h c a r ih =>
    intro w hv h
    obtain ⟨tps, ws, rs, h1, rfl, h2, h3⟩ := (I.re_con c a r w).1 h
    obtain ⟨b, cd, d1, d2, -⟩ := HB.decl.ctor I.η I.si c (zpat I.ls) (.inl (hA' _))
    have hva := val_ctor_args HB.decl.fl hv.1.1 hv.2 d1 (by simp [h1, d2])
    have hm := fld_mem (hord c) tps ws rs
    have ht := I.lit_ty hE hfd (I.con c a r)
    rw [I.lit_con] at ht ⊢
    refine HB.ctor .nil (by exact trivial) I.η I.si c I.ls I.ps _ _ I.T tps ws rs (hA' _) ht h1 (fun t ht => hva t (List.mem_append_left _ ht)) ?_ ?_
    · intro f T' hT'
      have hvw := hva _ (hm.1 f)
      refine ⟨hvw, ?_⟩
      rw [← den_of_typeEq hE HS .nil (Defeq.uniqTy hE .nil (hfd _ _) hT') (γ := Fin.elim0) trivial, ← (hD _).2]
      exact (D _).real _ _ hvw ((hD _).1 ▸ h2 f)
    · intro f T' hT'
      have hvw := hva _ (hm.2 f)
      refine ⟨hvw, ?_⟩
      rw [← den_of_typeEq hE HS .nil (Defeq.uniqTy hE .nil (I.lit_ty hE hfd (r f)) hT') (γ := Fin.elim0) trivial]
      exact ih f _ hvw (h3 f)

theorem IndSrc.has (HB : BlockLaws E H S N A) (hA' : ∀ z, A.ctor I.η z) (x : X) : ∃ w, Val ρ w ∧ I.re x w := by
  induction x using I.rec' with
  | h c a r ih =>
    choose rs h1 h2 using ih
    choose ws g1 g2 using fun f => (D (I.ord c f)).has (a f)
    obtain ⟨b, cd, d1, d2, -⟩ := HB.decl.ctor I.η I.si c (zpat I.ls) (.inl (hA' _))
    have hs : ∀ {l : List LBTerm}, (∀ w ∈ l, Val ρ w) → List.Forall₂ (fun a v => Ev ρ a v) l l := fun hl =>
      List.forall₂_same.2 fun w hw => (hl w hw).1.1
    have hp : ∀ w ∈ List.replicate (N.ctor I.η I.si c).npars LBTerm.box, Val ρ w := fun w hw => by
      rw [List.eq_of_mem_replicate hw]; exact val_box ρ
    have ha : ∀ w ∈ List.ofFn ws ++ List.ofFn rs, Val ρ w := fun w hw => by
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hw; exact g1 f
      · obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hw; exact h1 f
    refine ⟨_, (ev_ctorTerm HB.decl.fl d1 d2 (hs hp) hp (by simp) (hs ha) ha).2, (I.re_con c a r _).2 ⟨_, ws, rs, by simp, rfl, fun f => ?_, h2⟩⟩
    exact (hD _).1 ▸ g2 f

theorem IndSrc.re_inj
    (hord : ∀ c : Fin (I.sig.nctors I.si), (N.ctor I.η I.si c).order.Perm (List.range ((I.sig.ctors I.si c).nfields + (I.sig.ctors I.si c).nrecFields)))
    (htag : ∀ c c' : Fin (I.sig.nctors I.si), (N.ctor I.η I.si c).tag = (N.ctor I.η I.si c').tag → c = c') (x : X) :
    ∀ y w, I.re x w → I.re y w → x = y := by
  induction x using I.rec' with
  | h c a r ih =>
    intro y w h h'
    obtain ⟨c', a', r', rfl⟩ := I.con_surj y
    obtain ⟨tps, ws, rs, h1, rfl, h2, h3⟩ := (I.re_con c a r w).1 h
    obtain ⟨tps', ws', rs', g1, e, g2, g3⟩ := (I.re_con c' a' r' _).1 h'
    obtain ⟨e1, e2⟩ := ctorTerm_inj e
    obtain rfl := htag _ _ e1
    obtain ⟨rfl, rfl⟩ := fields_eq (hord c) (h1.trans g1.symm) e2
    have ea : a = a' := funext fun f => (D _).re_inj _ _ (ws f) ((hD _).1 ▸ h2 f) ((hD _).1 ▸ g2 f)
    have er : r = r' := funext fun f => ih f _ _ (h3 f) (g3 f)
    rw [ea, er]

end sem

/-- **Different elements have different values**, by the law `CtorFree`. -/
theorem IndSrc.free (hE : EnvWF E) (I : IndSrc E N fd X) (hfd : ∀ k y, E[.nil] ⊢ (fd k).lit y : (fd k).T)
    {M : StructModel.{u}} {H : HeadSem ζ M} (HS : HeadSound E M H ν0) (hF : CtorFree E H)
    (hfree : ∀ k y y', den E M H ν0 .nil ((fd k).lit y) Fin.elim0 = den E M H ν0 .nil ((fd k).lit y') Fin.elim0 → y = y') (x : X) :
    ∀ y, den E M H ν0 .nil (I.lit x) Fin.elim0 = den E M H ν0 .nil (I.lit y) Fin.elim0 → x = y := by
  have hd := decode_of_typ hE HS .nil I.ty (γ := Fin.elim0) trivial
  induction x using I.rec' with
  | h c a r ih =>
    intro y h
    obtain ⟨c', a', r', rfl⟩ := I.con_surj y
    have h1 := I.lit_ty hE hfd (I.con c a r)
    have h2 := I.lit_ty hE hfd (I.con c' a' r')
    rw [I.lit_con] at h1 h2
    rw [I.lit_con, I.lit_con] at h
    have e := hF I.η I.si I.noIdx I.noFn I.ls I.ps I.T (by rw [hd]; simp) c c' _ _ _ _ h1 h2 h
    obtain rfl : c = c' := congrArg Sigma.fst e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
    have ea : a = a' := funext fun f => hfree _ _ _ (congrFun e1 f)
    have er : r = r' := funext fun f => ih f _ (congrFun e2 f)
    rw [ea, er]

/-- **Each such type is a type of data**: `Bool`, structures without proofs, lists, trees. -/
theorem IndSrc.ok (hE : EnvWF E) (I : IndSrc E N fd X) (hfd : ∀ k, (fd k).OK.{u} E N A) (hA : ∀ z, A.cas I.η z) (hA' : ∀ z, A.ctor I.η z)
    (hord : ∀ c : Fin (I.sig.nctors I.si), (N.ctor I.η I.si c).order.Perm (List.range ((I.sig.ctors I.si c).nfields + (I.sig.ctors I.si c).nrecFields)))
    (htag : ∀ c c' : Fin (I.sig.nctors I.si), (N.ctor I.η I.si c).tag = (N.ctor I.η I.si c').tag → c = c') : I.data.OK.{u} E N A where
  ty := I.ty
  lit := I.lit_ty hE fun k => (hfd k).lit
  alpha := I.alpha (fun k => (hfd k).alpha) hord
  sem {M H ρ} S Q J hM HS HB hF := by
    choose D hD using fun k => (hfd k).sem S Q J hM HS HB hF
    have hl := fun k => (hfd k).lit
    have hd := decode_of_typ hE HS .nil I.ty (γ := Fin.elim0) trivial
    exact ⟨⟨I.re, fun x => den E M H ν0 .nil (I.lit x) Fin.elim0, I.dflt, by rw [IndSrc.data, hd]; simp,
      fun x => by
        obtain ⟨w, hw, hx⟩ := I.has D hD HB hA' x
        exact S.relO_mem (I.real D hD hE HS hl HB hA' hord x w hw hx),
      fun x w => I.real D hD hE HS hl HB hA' hord x w,
      fun o w hw h => I.canon D hD hE (fun k => (hfd k).ty) HB hA hord _ w o (Nat.le_refl _) hw h,
      I.free hE hl HS hF fun k y y' h => (D k).val_inj y y' (by rw [(hD k).2, (hD k).2]; exact h),
      I.has D hD HB hA',
      fun x y w => I.re_inj D hD hord htag x y w⟩, rfl, fun _ => rfl⟩

end ind
end KleeneReal
