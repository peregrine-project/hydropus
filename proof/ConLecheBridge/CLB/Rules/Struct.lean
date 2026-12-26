import CLB.Rules.NatRec

open Metalean.OldSet

/-!
# Rules of the set model:a structure with two fields, its type former and its constructor

`pairSig`: a structure with no parameter and two ordinary fields. `StructHyp`: the two models'
interpretation of such a structure at the head `ηS`, whose fields have closed types `T 0`, `T 1`
(the second not depending on the first): both interpret it as the image of their constructor
(`StructModel`, with projections), in `Sort`; the displayed atom is the fieldwise relation
(`structRel`) of the fields' relations, which are correspondences.

* `valid_structInd` (`indDF`): the two interpretations are related codes, decoding to the fieldwise
  correspondence (`Corr.struct`).
* `valid_structCtor` (`ctorDF`): the constructor of related fields is related (`structRel_mk`).

The projections (`IsStructure.projTerm`, a recursor at a constant motive whose definition goes
through `subst`) and `etaStruct` are related by `structRel_proj₁`, `structRel_proj₂` and
`struct_eta` (`CLB/Rel.lean`) on the semantic side; their syntactic rules are not in the pilot.
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u v

attribute [local instance 2000] Classical.allZFSetDefinable

variable {V : Type v} [ConLeche.SetTheory V] {ζ : Sigs}
  (ε : Atom ζ 0 → ZFSet.{u}) (A : CAtoms V ζ) (D : DAtoms.{u} V ζ)
  (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop)

/-- A structure with no parameter and two ordinary fields. -/
abbrev pairSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := { nfields := 2, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }

/-- Metalean's constructor value. -/
noncomputable def mkm (ηS : Head ζ (.inductive pairSig)) (x y : ZFSet.{u}) : ZFSet.{u} :=
  ε (.ctor ηS 0 0 Fin.elim0 Fin.elim0 ![x, y] Fin.elim0)

/-- con-leche's constructor value. -/
noncomputable def mkc (ηS : Head ζ (.inductive pairSig)) (x y : V) : V :=
  A.ctor ηS 0 0 Fin.elim0 Fin.elim0 ![x, y] Fin.elim0

/-- **The two models' structure** at the head `ηS`, with closed field types `T` and the two
models' projections. -/
structure StructHyp (E : Env ζ) (ηS : Head ζ (.inductive pairSig)) (T : Fin 2 → Expr ζ 0 0) where
  p₁m : ZFSet.{u} → ZFSet.{u}
  p₂m : ZFSet.{u} → ZFSet.{u}
  p₁c : V → V
  p₂c : V → V
  hfield : ∀ {n : Nat} (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n) (f : Fin 2)
    (prev : Fin f.val → Expr ζ 0 n),
    (((E.get ηS).block.ctors 0 0).ordinary f).type{ls}.subst (Fin.append ps prev) = (T f).wkClosed
  hD : ∀ lv ps is, D.ind ηS 0 lv ps is =
    structRel (mkm ε ηS) (mkc A ηS) (rel ε A D Fin.elim0 (T 0)) (rel ε A D Fin.elim0 (T 1))
  hX : ∀ ls vps vis lv cps cis, StructModel
    (Expr.denote ε ν₀ ![] (T 0)) (Expr.denote ε ν₀ ![] (T 1)) (ε (.ind ηS 0 ls vps vis))
    (cden A ![] (T 0)) (cden A ![] (T 1)) (A.ind ηS 0 lv cps cis) (mkm ε ηS) p₁m p₂m (mkc A ηS)
    p₁c p₂c
  hcorr : ∀ f, Corr (Expr.denote ε ν₀ ![] (T f)) (cden A ![] (T f)) (rel ε A D Fin.elim0 (T f))
  hsortm : ∀ ls vps vis, ε (.ind ηS 0 ls vps vis) ∈ ZFSet.sort (lev ((E.get ηS).block.level{ls}))
  hsortc : ∀ (ls : Fin 0 → Level 0) lv cps cis,
    A.ind ηS 0 lv cps cis ∈ˢ (univ (lev ((E.get ηS).block.level{ls})) : V)

variable {ε A D si}

theorem StructHyp.rel_ind {E : Env ζ} {ηS : Head ζ (.inductive pairSig)} {T : Fin 2 → Expr ζ 0 0}
    (h : StructHyp ε A D E ηS T) {n : Nat} (δ : Fin n → Slot.{u} V) (ls ps is) :
    rel ε A D δ (.ind ηS 0 ls ps is) = fun a b =>
      a ∈ ε (.ind ηS 0 ls (fun i => Expr.denote ε ν₀ (mlEnv δ) (ps i))
        fun i => Expr.denote ε ν₀ (mlEnv δ) (is i)) ∧
      b ∈ˢ A.ind ηS 0 (fun i => lev (ls i)) (fun i => cden A (clEnv δ) (ps i))
        (fun i => cden A (clEnv δ) (is i)) ∧
      structRel (mkm ε ηS) (mkc A ηS) (rel ε A D Fin.elim0 (T 0)) (rel ε A D Fin.elim0 (T 1)) a b := by
  funext a b
  simp only [rel, h.hD]
  rfl

theorem StructHyp.corr {E : Env ζ} {ηS : Head ζ (.inductive pairSig)} {T : Fin 2 → Expr ζ 0 0}
    (h : StructHyp ε A D E ηS T) {n : Nat} (δ : Fin n → Slot.{u} V) (ls ps is) :
    Corr (dml ε δ (.ind ηS 0 ls ps is)) (dcl A δ (.ind ηS 0 ls ps is))
      (rel ε A D δ (.ind ηS 0 ls ps is)) := by
  rw [h.rel_ind]
  exact (Corr.struct (h.hX _ _ _ _ _ _) (h.hcorr 0) (h.hcorr 1)).restrict

variable (ε A D si)

/-- **The structure's type former.** -/
theorem valid_structInd {E : Env ζ} {ηS : Head ζ (.inductive pairSig)} {T : Fin 2 → Expr ζ 0 0}
    (h : StructHyp ε A D E ηS T) {n : Nat} {Γ : Ctx ζ 0 0 n} {ls ps₁ ps₂ is₁ is₂} :
    Valid ε A D si Γ (.ind ηS 0 ls ps₁ is₁) (.ind ηS 0 ls ps₂ is₂)
      (.sort ((E.get ηS).block.level{ls})) := by
  have hps : ps₁ = ps₂ := Subsingleton.elim _ _
  have his : is₁ = is₂ := Subsingleton.elim _ _
  subst hps his
  intro δ _
  exact ⟨rfl, rfl, ⟨h.hsortm _ _ _, h.hsortc ls _ _ _⟩,
    fun _ _ => ⟨rfl, fun _ => h.corr δ ls ps₁ is₁⟩⟩

/-- **The structure's constructor**: related fields give related values. -/
theorem valid_structCtor {E : Env ζ} {ηS : Head ζ (.inductive pairSig)} {T : Fin 2 → Expr ζ 0 0}
    (h : StructHyp ε A D E ηS T) {n : Nat} {Γ : Ctx ζ 0 0 n} {ls : Fin 0 → Level 0}
    {ps₁ ps₂ : Fin 0 → Expr ζ 0 n} {fds₁ fds₂ : Fin 2 → Expr ζ 0 n}
    {recFds₁ recFds₂ : Fin 0 → Expr ζ 0 n}
    (hfds : ∀ f, Valid ε A D si Γ (fds₁ f) (fds₂ f)
      ((((E.get ηS).block.ctors 0 0).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) :
    Valid ε A D si Γ (.ctor ηS 0 0 ls ps₁ fds₁ recFds₁) (.ctor ηS 0 0 ls ps₂ fds₂ recFds₂)
      (.ind ηS 0 ls ps₁ (((E.get ηS).block.ctors 0 0).targetIndex ls ps₁ fds₁)) := by
  intro δ hδ
  have hps : ps₁ = ps₂ := Subsingleton.elim _ _
  have hrf : recFds₁ = recFds₂ := Subsingleton.elim _ _
  subst hps hrf
  have hf := fun f => hfds f δ hδ
  have hrel : ∀ f, rel ε A D Fin.elim0 (T f) (dml ε δ (fds₁ f)) (dcl A δ (fds₁ f)) := fun f => by
    have := (hf f).2.2.1
    rwa [h.hfield, rel_wkClosed] at this
  have hval : ∀ (fds : Fin 2 → Expr ζ 0 n),
      dml ε δ (.ctor ηS 0 0 ls ps₁ fds recFds₁) = mkm ε ηS (dml ε δ (fds 0)) (dml ε δ (fds 1)) ∧
      dcl A δ (.ctor ηS 0 0 ls ps₁ fds recFds₁) = mkc A ηS (dcl A δ (fds 0)) (dcl A δ (fds 1)) := by
    intro fds
    refine ⟨?_, ?_⟩
    · simp only [mkm, dml, Expr.denote]
      congr 1; congr 1
      · exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _
      · funext i; fin_cases i <;> rfl
      · exact Subsingleton.elim _ _
    · simp only [mkc, dcl, cden]
      congr 1
      · exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _
      · funext i; fin_cases i <;> rfl
      · exact Subsingleton.elim _ _
  have hX := h.hX ls (fun i => Expr.denote ε ν₀ (mlEnv δ) (ps₁ i))
    (fun i => Expr.denote ε ν₀ (mlEnv δ)
      ((((E.get ηS).block.ctors 0 0).targetIndex ls ps₁ fds₁) i))
    (fun i => lev (ls i)) (fun i => cden A (clEnv δ) (ps₁ i))
    (fun i => cden A (clEnv δ) ((((E.get ηS).block.ctors 0 0).targetIndex ls ps₁ fds₁) i))
  have h1 : mlEnv (Fin.elim0 : Fin 0 → Slot.{u} V) = ![] := funext fun v => v.elim0
  have h2 : clEnv (Fin.elim0 : Fin 0 → Slot.{u} V) = ![] := funext fun v => v.elim0
  have hm : ∀ f, dml ε δ (fds₁ f) ∈ Expr.denote ε ν₀ ![] (T f) ∧
      dcl A δ (fds₁ f) ∈ˢ cden A ![] (T f) := fun f => by
    have := rel_mem ε A D (hrel f)
    rwa [h1, h2] at this
  refine ⟨?_, ?_, ?_, fun k hk => absurd (hk ▸ h.corr δ ls ps₁ _) (not_corr_univRel k)⟩
  · rw [(hval fds₁).1, (hval fds₂).1, (hf 0).1, (hf 1).1]
  · rw [(hval fds₁).2, (hval fds₂).2, (hf 0).2.1, (hf 1).2.1]
  · rw [h.rel_ind, (hval fds₁).1, (hval fds₁).2]
    refine ⟨(hX.memm _).mpr ⟨_, (hm 0).1, _, (hm 1).1, rfl⟩,
      (hX.memc _).mpr ⟨_, (hm 0).2, _, (hm 1).2, rfl⟩, structRel_mk (hrel 0) (hrel 1)⟩

/-! ## The structure's recursor at a constant motive -/

/-- **A two-field structure block** with closed field types `T` (the second not depending on the
first). -/
@[reducible] def pairBlock (T : Fin 2 → Expr ζ 0 0) (l0 l1 lv : Level 0) :
    Inductive ζ pairSig where
  params := .nil
  indices _ := .nil
  level := lv
  ctors _ _ := { ordinary := fun f => match f with
                   | ⟨0, _⟩ => ⟨T 0, l0⟩
                   | ⟨1, _⟩ => ⟨(T 1).wk, l1⟩,
                 recursive := fun f => f.elim0, targetIndices := fun i => i.elim0 }

/-- The minor premise and the motive of a structure recursion at a constant motive are typed in
both models. -/
def PairRecTyped (E : Env ζ) (ηS : Head ζ (.inductive pairSig)) {n : Nat}
    (δ : Fin n → Slot.{u} V) (ls : Fin 0 → Level 0) (l : Level 0) (ps : Fin 0 → Expr ζ 0 n)
    (C : Expr ζ 0 n)
    (mins : (s : Fin pairSig.nsorts) → Fin (pairSig.nctors s) → Expr ζ 0 n) : Prop :=
  (∀ s c, dml ε δ (mins s c) ∈ dml ε δ ((E.get ηS).block.caseFnType ηS ls ps
      (fun _ => .lam (.ind ηS 0 Fin.elim0 Fin.elim0 Fin.elim0) C.wk) s c) ∧
    dcl A δ (mins s c) ∈ˢ dcl A δ ((E.get ηS).block.caseFnType ηS ls ps
      (fun _ => .lam (.ind ηS 0 Fin.elim0 Fin.elim0 Fin.elim0) C.wk) s c)) ∧
  dml ε δ (.lam (.ind ηS 0 Fin.elim0 Fin.elim0 Fin.elim0) C.wk) ∈
    dml ε δ ((E.get ηS).block.motiveType ηS ls ps l 0) ∧
  dcl A δ (.lam (.ind ηS 0 Fin.elim0 Fin.elim0 Fin.elim0) C.wk) ∈ˢ
    dcl A δ ((E.get ηS).block.motiveType ηS ls ps l 0)

/-- **The two models' recursors at the structure compute on the constructor** (the ι rule), at a
typed minor premise and motive and typed fields. -/
structure StructRecHyp (E : Env ζ) (ηS : Head ζ (.inductive pairSig)) (T : Fin 2 → Expr ζ 0 0) :
    Prop where
  hb : ∃ l0 l1 lv, (E.get ηS).block = pairBlock T l0 l1 lv
  recm : ∀ {n : Nat} (δ : Fin n → Slot.{u} V) ls l ps C mins (is : Fin 0 → Expr ζ 0 n) x y,
    PairRecTyped ε A E ηS δ ls l ps C mins →
    x ∈ Expr.denote ε ν₀ ![] (T 0) → y ∈ Expr.denote ε ν₀ ![] (T 1) →
    ε (.recr ηS 0 ls l (fun i => dml ε δ (ps i))
      (fun _ => dml ε δ (.lam (.ind ηS 0 Fin.elim0 Fin.elim0 Fin.elim0) C.wk))
      (fun s c => dml ε δ (mins s c)) (fun i => dml ε δ (is i)) (mkm ε ηS x y)) =
      ZFSet.Aczel.app (ZFSet.Aczel.app (dml ε δ (mins 0 0)) x) y
  recc : ∀ {n : Nat} (δ : Fin n → Slot.{u} V) ls l ps C mins (is : Fin 0 → Expr ζ 0 n) x y,
    PairRecTyped ε A E ηS δ ls l ps C mins →
    x ∈ˢ cden A ![] (T 0) → y ∈ˢ cden A ![] (T 1) →
    A.recr ηS 0 (fun i => lev (ls i)) (lev l) (fun i => dcl A δ (ps i))
      (fun _ => dcl A δ (.lam (.ind ηS 0 Fin.elim0 Fin.elim0 Fin.elim0) C.wk))
      (fun s c => dcl A δ (mins s c)) (fun i => dcl A δ (is i)) (mkc A ηS x y) =
      SetTheory.app (SetTheory.app (dcl A δ (mins 0 0)) x) y

omit [ConLeche.SetTheory V] in
theorem instL_fin0 {m : Nat} (e : Expr ζ 0 m) (ls : Fin 0 → Level 0) : Expr.instL ls e = e := by
  rw [show ls = Metalean.Level.param from Subsingleton.elim _ _]
  exact Expr.instL_param e

omit [ConLeche.SetTheory V] in
theorem wk_eq_wkClosed (e : Expr ζ 0 0) : e.wk = e.wkClosed (n := 1) := rfl

/-- `S` at the head `ηS`, in any context. -/
abbrev pairTy {n : Nat} (ηS : Head ζ (.inductive pairSig)) : Expr ζ 0 n :=
  .ind ηS 0 Fin.elim0 Fin.elim0 Fin.elim0

variable {ε A D}

/-- **The constructor case**: a value related at the case's type sends related fields to a value
related at `C`. -/
theorem pair_minor_rel {E : Env ζ} {ηS : Head ζ (.inductive pairSig)} {T : Fin 2 → Expr ζ 0 0}
    (hS : StructHyp ε A D E ηS T) {l0 l1 lv : Level 0}
    (hb : (E.get ηS).block = pairBlock T l0 l1 lv) {n : Nat}
    (δ : Fin n → Slot.{u} V) (C : Expr ζ 0 n)
    (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n) {f : ZFSet.{u}} {g : V}
    (h : rel ε A D δ ((E.get ηS).block.caseFnType ηS ls ps (fun _ => motC (pairTy ηS) C) 0 0) f g)
    {a b : ZFSet.{u}} {a' b' : V} (ha : rel ε A D Fin.elim0 (T 0) a a')
    (hb' : rel ε A D Fin.elim0 (T 1) b b') :
    rel ε A D δ C (ZFSet.Aczel.app (ZFSet.Aczel.app f a) b)
      (SetTheory.app (SetTheory.app g a') b') := by
  obtain rfl : ls = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : ps = Fin.elim0 := Subsingleton.elim _ _
  rw [hb] at h
  simp [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
    Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.recursiveFieldTeleAux,
    Ctor.ordinaryFieldTeleAux, Expr.wkN, Expr.apps_zero, motC_wk, Ctx.ofTypes, Ctx.substN,
    Ctor.ordinaryTeleAux, InstLevel.inst, Ctx.instL, instL_fin0, Expr.subst_closed,
    wk_eq_wkClosed, Expr.wkClosed_subst] at h
  obtain ⟨-, -, h3⟩ := h
  have hA : rel ε A D δ ((T 0).wkClosed) a a' := by rw [rel_wkClosed]; exact ha
  obtain ⟨-, -, h5⟩ := h3 a a' hA noRel (by rw [rel_wkClosed]; exact slotOK_of_corr (hS.hcorr 0) _)
  have hB : rel ε A D (Fin.snoc δ (Slot.of a a' noRel)) ((T 1).wkClosed) b b' := by
    rw [rel_wkClosed]; exact hb'
  have h6 := h5 b b' hB noRel (by rw [rel_wkClosed]; exact slotOK_of_corr (hS.hcorr 1) _)
  rw [rel_app_motC_id] at h6
  simpa only [rel_wk] using h6.2.2

variable (ε A D)

/-- **The structure's recursor at a constant motive `fun _ => C`.** -/
theorem valid_structRec {E : Env ζ} {ηS : Head ζ (.inductive pairSig)} {T : Fin 2 → Expr ζ 0 0}
    (hS : StructHyp ε A D E ηS T) (hR : StructRecHyp ε A E ηS T) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {ls : Fin 0 → Level 0} {l : Level 0} {ps₁ ps₂ : Fin 0 → Expr ζ 0 n}
    {mins₁ mins₂ : (s : Fin pairSig.nsorts) → Fin (pairSig.nctors s) → Expr ζ 0 n}
    {is₁ is₂ : Fin 0 → Expr ζ 0 n} {maj₁ maj₂ C : Expr ζ 0 n}
    (hms : Valid ε A D si Γ (motC (pairTy ηS) C) (motC (pairTy ηS) C)
      ((E.get ηS).block.motiveType ηS ls ps₁ l 0))
    (hmaj : Valid ε A D si Γ maj₁ maj₂ (.ind ηS 0 ls ps₁ is₁))
    (hmins : ∀ s c, Valid ε A D si Γ (mins₁ s c) (mins₂ s c)
      ((E.get ηS).block.caseFnType ηS ls ps₁ (fun _ => motC (pairTy ηS) C) s c)) :
    Valid ε A D si Γ (.recr ηS 0 ls l ps₁ (fun _ => motC (pairTy ηS) C) mins₁ is₁ maj₁)
      (.recr ηS 0 ls l ps₂ (fun _ => motC (pairTy ηS) C) mins₂ is₂ maj₂)
      (Inductive.motiveResult (motC (pairTy ηS) C) is₁ maj₁) := by
  intro δ hδ
  have hps : ps₁ = ps₂ := Subsingleton.elim _ _
  have his : is₁ = is₂ := Subsingleton.elim _ _
  subst hps his
  obtain ⟨l0, l1, lv, hb⟩ := hR.hb
  obtain ⟨mml, mcl, mrel, -⟩ := hmaj δ hδ
  rw [hS.rel_ind] at mrel
  obtain ⟨a, a', b, b', ha, hb', hk1, hk2⟩ := mrel.2.2
  have hml : dml ε δ (.recr ηS 0 ls l ps₁ (fun _ => motC (pairTy ηS) C) mins₁ is₁ maj₁) =
      dml ε δ (.recr ηS 0 ls l ps₁ (fun _ => motC (pairTy ηS) C) mins₂ is₁ maj₂) := by
    show ε _ = ε _
    congr 2
    funext s c; exact (hmins s c δ hδ).1
  have hcl : dcl A δ (.recr ηS 0 ls l ps₁ (fun _ => motC (pairTy ηS) C) mins₁ is₁ maj₁) =
      dcl A δ (.recr ηS 0 ls l ps₁ (fun _ => motC (pairTy ηS) C) mins₂ is₁ maj₂) := by
    show A.recr _ _ _ _ _ _ _ _ _ = A.recr _ _ _ _ _ _ _ _ _
    congr 1
    funext s c; exact (hmins s c δ hδ).2.1
  refine ⟨hml, hcl, ?_, fun _ _ => ⟨rfl, False.elim⟩⟩
  have hma := rel_mem ε A D ha
  have hmb := rel_mem ε A D hb'
  have h1 : mlEnv (Fin.elim0 : Fin 0 → Slot.{u} V) = ![] := funext fun v => v.elim0
  have h2 : clEnv (Fin.elim0 : Fin 0 → Slot.{u} V) = ![] := funext fun v => v.elim0
  rw [h1, h2] at hma hmb
  have htyped : PairRecTyped ε A E ηS δ ls l ps₁ C mins₁ :=
    ⟨fun s c => rel_mem ε A D (hmins s c δ hδ).2.2.1, rel_mem ε A D (hms δ hδ).2.2.1⟩
  have hres := pair_minor_rel hS hb δ C ls ps₁ (hmins 0 0 δ hδ).2.2.1 ha hb'
  have hval : dml ε δ (.recr ηS 0 ls l ps₁ (fun _ => motC (pairTy ηS) C) mins₁ is₁ maj₁) =
      ZFSet.Aczel.app (ZFSet.Aczel.app (dml ε δ (mins₁ 0 0)) a) b := by
    show ε _ = _
    rw [show Expr.denote ε ν₀ (mlEnv δ) maj₁ = dml ε δ maj₁ from rfl, hk1]
    exact hR.recm δ ls l ps₁ C mins₁ is₁ a b htyped hma.1 hmb.1
  have hvalc : dcl A δ (.recr ηS 0 ls l ps₁ (fun _ => motC (pairTy ηS) C) mins₁ is₁ maj₁) =
      SetTheory.app (SetTheory.app (dcl A δ (mins₁ 0 0)) a') b' := by
    show A.recr _ _ _ _ _ _ _ _ _ = _
    rw [show cden A (clEnv δ) maj₁ = dcl A δ maj₁ from rfl, hk2]
    exact hR.recc δ ls l ps₁ C mins₁ is₁ a' b' htyped hma.2 hmb.2
  have hX := hS.hX Fin.elim0 (fun i => Expr.denote ε ν₀ (mlEnv δ) (Fin.elim0 i : Expr ζ 0 n))
    (fun i => Expr.denote ε ν₀ (mlEnv δ) (Fin.elim0 i : Expr ζ 0 n)) (fun i => lev (Fin.elim0 i))
    (fun i => cden A (clEnv δ) (Fin.elim0 i : Expr ζ 0 n))
    (fun i => cden A (clEnv δ) (Fin.elim0 i : Expr ζ 0 n))
  have hmaj_mem : dml ε δ maj₁ ∈ dml ε δ (pairTy ηS) ∧ dcl A δ maj₁ ∈ˢ dcl A δ (pairTy ηS) :=
    ⟨hk1 ▸ (hX.memm _).mpr ⟨a, hma.1, b, hmb.1, rfl⟩,
      hk2 ▸ (hX.memc _).mpr ⟨a', hma.2, b', hmb.2, rfl⟩⟩
  have hm := rel_mem ε A D hres
  simp only [Inductive.motiveResult, Expr.apps_zero]
  rw [rel_app_motC_id, show Expr.denote ε ν₀ (mlEnv δ) (.app (motC (pairTy ηS) C) maj₁) =
      dml ε δ (.app (motC (pairTy ηS) C) maj₁) from rfl,
    dml_app_motC_id δ _ C maj₁ hmaj_mem.1,
    show cden A (clEnv δ) (.app (motC (pairTy ηS) C) maj₁) =
      dcl A δ (.app (motC (pairTy ηS) C) maj₁) from rfl,
    dcl_app_motC_id δ _ C maj₁ hmaj_mem.2, hval, hvalc]
  exact ⟨hm.1, hm.2, hres⟩

/-! ## η for the structure -/

/-- **The two models' projections** (Metalean's `projTerm`, a recursor at a constant motive):
on a constructor value they give its fields. -/
structure StructProjHyp (E : Env ζ) (ηS : Head ζ (.inductive pairSig)) (T : Fin 2 → Expr ζ 0 0) :
    Prop where
  projm : ∀ (h : (E.get ηS).block.IsStructure 0 0) {n : Nat} (δ : Fin n → Slot.{u} V) ls ps f maj x y,
    x ∈ Expr.denote ε ν₀ ![] (T 0) → y ∈ Expr.denote ε ν₀ ![] (T 1) →
    dml ε δ maj = mkm ε ηS x y → dml ε δ (h.projTerm ηS ls ps f maj) = ![x, y] f
  projc : ∀ (h : (E.get ηS).block.IsStructure 0 0) {n : Nat} (δ : Fin n → Slot.{u} V) ls ps f maj x y,
    x ∈ˢ cden A ![] (T 0) → y ∈ˢ cden A ![] (T 1) →
    dcl A δ maj = mkc A ηS x y → dcl A δ (h.projTerm ηS ls ps f maj) = ![x, y] f

variable {ε A D}

/-- **η for the structure.** -/
theorem valid_etaStruct {E : Env ζ} {ηS : Head ζ (.inductive pairSig)} {T : Fin 2 → Expr ζ 0 0}
    (hS : StructHyp ε A D E ηS T) (hP : StructProjHyp ε A E ηS T) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (h : (E.get ηS).block.IsStructure 0 0) {ls : Fin 0 → Level 0} {ps : Fin 0 → Expr ζ 0 n}
    {is : Fin 0 → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hmaj : Valid ε A D si Γ maj maj (.ind ηS 0 ls ps is)) :
    Valid ε A D si Γ (h.rebuildTerm ηS ls ps maj) maj (.ind ηS 0 ls ps is) := by
  intro δ hδ
  obtain ⟨-, -, mrel, -⟩ := hmaj δ hδ
  have hm := mrel
  rw [hS.rel_ind] at hm
  obtain ⟨a, a', b, b', ha, hb', hk1, hk2⟩ := hm.2.2
  have hma := rel_mem ε A D ha
  have hmb := rel_mem ε A D hb'
  have h1 : mlEnv (Fin.elim0 : Fin 0 → Slot.{u} V) = ![] := funext fun v => v.elim0
  have h2 : clEnv (Fin.elim0 : Fin 0 → Slot.{u} V) = ![] := funext fun v => v.elim0
  rw [h1, h2] at hma hmb
  have hml : dml ε δ (h.rebuildTerm ηS ls ps maj) = dml ε δ maj := by
    show ε _ = _
    rw [hk1]
    simp only [mkm]
    congr 1; congr 1
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · funext f
      rw [show Expr.denote ε ν₀ (mlEnv δ) (h.projTerm ηS ls ps f maj) =
        dml ε δ (h.projTerm ηS ls ps f maj) from rfl, hP.projm h δ ls ps f maj a b hma.1 hmb.1 hk1]
    · exact Subsingleton.elim _ _
  have hcl : dcl A δ (h.rebuildTerm ηS ls ps maj) = dcl A δ maj := by
    show A.ctor _ _ _ _ _ _ _ = _
    rw [hk2]
    simp only [mkc]
    congr 1
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · funext f
      rw [show cden A (clEnv δ) (h.projTerm ηS ls ps f maj) =
        dcl A δ (h.projTerm ηS ls ps f maj) from rfl, hP.projc h δ ls ps f maj a' b' hma.2 hmb.2 hk2]
    · exact Subsingleton.elim _ _
  refine ⟨hml, hcl, hml ▸ hcl ▸ mrel, fun k hk => ?_⟩
  exact absurd (hk ▸ hS.corr δ ls ps is) (not_corr_univRel k)

variable (ε A D)

/-- **The inductive heads of the pilot**: every small inductive head of `Nat`'s shape is the
standard `Nat` in both models, with its recursor; every small head of `pairSig`'s shape is a
two-field structure with closed small field types in both models. -/
structure IndHeads (E : Env ζ) (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop) : Prop where
  nat : ∀ ηN : Head ζ (.inductive EraseProof.natSig), si ηN → NatHyp ε A D E ηN
  recr : ∀ ηN : Head ζ (.inductive EraseProof.natSig), si ηN → NatRecHyp ε A E ηN
  struct : ∀ ηS : Head ζ (.inductive pairSig), si ηS →
    ∃ T : Fin 2 → Expr ζ 0 0, Nonempty (StructHyp ε A D E ηS T) ∧ StructRecHyp ε A E ηS T ∧
      StructProjHyp ε A E ηS T

end CLB
