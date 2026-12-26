module

public import MetaleanExt.StructSemantics.Consistency
import Mathlib.Tactic.FinCases

/-!
# The built-in axioms

`Quot.sound` and `propext` are propositions; they are valid when their values are true
propositions (`IsTrue`), with the value `none`. `Classical.choice` takes as value the function that
chooses an element of a nonempty type. The facts used about the inductive heads are
`EqValid` (equality of values), `IffValid` and `NonemptyValid`.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

open QuotModel

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat}

variable (M) in
/-- A value is a true proposition. -/
def IsTrue (o : M.Obj) : Prop := ∃ c : M.U 0, o = M.tyVal ⟨0, c⟩ ∧ Nonempty (M.El c)

theorem IsTrue.mem_none {o : M.Obj} (h : IsTrue M o) : M.Mem none (M.decode o) := by
  obtain ⟨c, rfl, hc⟩ := h
  rw [M.decode_tyVal, M.mem_zero]
  exact ⟨rfl, hc⟩

theorem isTrue_tyVal {A : M.Ty} (h : A.1 = 0) (hn : Nonempty (M.El A.2)) :
    IsTrue M (M.tyVal A) := by
  obtain ⟨a, c⟩ := A
  dsimp only at h
  subst h
  exact ⟨c, rfl, hn⟩

/-- A `Π`-type into propositions whose body is true at every argument is true. -/
theorem isTrue_forallE (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n}
    {t' : Expr ζ ℓ (n + 1)} {k : Level ℓ} (hΓt : E[Γ.snoc t] ⊢ ok)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort k) (hk : k.eval ν = 0) (γ : Fin n → M.Obj)
    (h : ∀ x : M.Elt (M.decode (den E M H ν Γ t γ)),
      IsTrue M (den E M H ν (Γ.snoc t) t'
        (Fin.snoc (α := fun _ => M.Obj) γ (M.enc (M.decode (den E M H ν Γ t γ)) x)))) :
    IsTrue M (den E M H ν Γ (.forallE t t') γ) := by
  rw [den_forallE_eq hE hΓt ht']
  generalize hK : k.eval ν = K at *
  subst hk
  refine isTrue_tyVal (by simp [ModelCore.piTy, Nat.imax])
    ⟨(M.piEquiv _ _).symm fun x => Classical.choice ?_⟩
  obtain ⟨c, hc, hy⟩ := h x
  rw [hc, M.decodeAt_tyVal']
  exact hy

/-- The value of a variable of type `Sort u`. -/
theorem decode_enc_univ (u : Nat) (x : M.El (M.univ u)) :
    M.decode (M.enc ⟨u + 1, M.univ u⟩ x) = ⟨u, M.univEquiv u x⟩ := by
  have : M.enc ⟨u + 1, M.univ u⟩ x = M.tyVal ⟨u, M.univEquiv u x⟩ := by
    simp only [ModelCore.tyVal, Equiv.symm_apply_apply]
  rw [this, M.decode_tyVal]

/-- An element of a sort is a code. -/
theorem enc_sort_eq {n : Nat} {Γ : Ctx ζ ℓ 0 n} {l : Level ℓ} {γ : Fin n → M.Obj}
    (x : M.Elt (M.decode (den E M H ν Γ (.sort l) γ))) :
    ∃ c : M.U (l.eval ν), M.enc (M.decode (den E M H ν Γ (.sort l) γ)) x = M.tyVal ⟨l.eval ν, c⟩ := by
  have h : M.Mem (M.enc (M.decode (den E M H ν Γ (.sort l) γ)) x)
      (M.decode (den E M H ν Γ (.sort l) γ)) := ⟨x, rfl⟩
  generalize M.enc (M.decode (den E M H ν Γ (.sort l) γ)) x = o at h ⊢
  rw [den_sort] at h
  exact mem_sortVal_iff.1 h

theorem EqValid.isTrue {ηeq : Head ζ (.inductive Eq.sig)} (hEq : EqValid H ηeq)
    (us : Fin 1 → Nat) (ps : Fin 2 → M.Obj) (is : Fin 1 → M.Obj)
    (h0 : ∃ c : M.U (us 0), ps 0 = M.tyVal ⟨us 0, c⟩) (h1 : M.Mem (ps 1) (M.decode (ps 0)))
    (h2 : M.Mem (is 0) (M.decode (ps 0))) (h : ps 1 = is 0) :
    IsTrue M (H.ind ηeq 0 us ps is) := by
  obtain ⟨c, hc, hiff⟩ := hEq us ps is h0 h1 h2
  exact ⟨c, hc, hiff.2 h⟩

variable (H) in
/-- The head `ηiff` of `Iff.sig` is interpreted by equivalence of truth values. -/
def IffValid (ηiff : Head ζ (.inductive Iff.sig)) : Prop :=
  ∀ (us : Fin 0 → Nat) (ps : Fin 2 → M.Obj) (is : Fin 0 → M.Obj),
    (∃ c : M.U 0, ps 0 = M.tyVal ⟨0, c⟩) → (∃ c : M.U 0, ps 1 = M.tyVal ⟨0, c⟩) →
    ∃ c : M.U 0, H.ind ηiff 0 us ps is = M.tyVal ⟨0, c⟩ ∧
      (Nonempty (M.El c) ↔
        (Nonempty (M.El (M.decodeAt 0 (ps 0))) ↔ Nonempty (M.El (M.decodeAt 0 (ps 1)))))

open ClassicalEnv in
/-- **`propext` is valid.** -/
theorem propext_valid (hE : EnvWF E) {ηeq : Head ζ (.inductive Eq.sig)}
    {ηiff : Head ζ (.inductive Iff.sig)} (heq : (E.get ηeq).block = Eq.block)
    (hiff : (E.get ηiff).block = Iff.block) (hEq : EqValid H ηeq) (hIff : IffValid H ηiff)
    (us : Param 0 → Nat) :
    IsTrue M (den E M H us .nil (propextType ηeq ηiff) Fin.elim0) := by
  -- typings, as in `ClassicalEnv.propextType_isType`
  have hΓ₀ : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  have hΓ₀' : E[(Ctx.nil : Ctx ζ 0 0 0).snoc .prop] ⊢ ok := hΓ₀.snoc ⟨_, .sortDF⟩
  let Γ₁ : Ctx ζ 0 0 2 := ((Ctx.nil : Ctx ζ 0 0 0).snoc .prop).snoc .prop
  have hΓ₁ : E[Γ₁] ⊢ ok := hΓ₀'.snoc ⟨_, .sortDF⟩
  have hi : E[Γ₁] ⊢ .ind ηiff 0 ![] ![#0, #1] ![] : .prop := by
    suffices h : E[Γ₁] ⊢ .ind ηiff 0 ![] ![#0, #1] ![] :
        .sort (E.get ηiff).block.level{(![] : Fin 0 → Level 0)} by
      simpa [hiff, Iff.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      · rw [hiff]
        exact .var .sortDF
      · rw [hiff]
        exact .var .sortDF
    · exact fun i => Fin.elim0 i
  let Γ₂ := Γ₁.snoc (.ind ηiff 0 ![] ![#0, #1] ![])
  have hΓ₂ : E[Γ₂] ⊢ ok := hΓ₁.snoc ⟨_, hi⟩
  have he : E[Γ₂] ⊢ .ind ηeq 0 (fun _ => .succ .zero) ![.prop, #0] ![#1] : .prop := by
    suffices h : E[Γ₂] ⊢ .ind ηeq 0 (fun _ => .succ .zero) ![.prop, #0] ![#1] :
        .sort (E.get ηeq).block.level{fun _ : Fin 1 => (Level.succ .zero : Level 0)} by
      simpa [heq, Eq.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      · rw [heq]
        exact .sortDF
      · rw [heq]
        exact .var .sortDF
    · intro i
      fin_cases i
      rw [heq]
      exact .var .sortDF
  have h₃ := Defeq.forallEDF hi he he
  have h₂ := Defeq.forallEDF (.sortDF (l := .zero)) h₃ h₃
  refine isTrue_forallE hE hΓ₀' h₂ (by simp) _ fun xa => ?_
  refine isTrue_forallE hE hΓ₁ h₃ (by simp) _ fun xb => ?_
  refine isTrue_forallE hE hΓ₂ he (by simp) _ fun p => ?_
  obtain ⟨ca, hca⟩ := enc_sort_eq xa
  obtain ⟨cb, hcb⟩ := enc_sort_eq xb
  set δ2 := (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0
    (M.enc _ xa)) (M.enc _ xb) : Fin 2 → M.Obj) with hδ2
  have hq0 : den E M H us Γ₁ ((![#0, #1] : Fin 2 → Expr ζ 0 2) 0) δ2 = M.enc _ xa := by
    rw [show (![#0, #1] : Fin 2 → Expr ζ 0 2) 0 = #0 from rfl, den_var]; rfl
  have hq1 : den E M H us Γ₁ ((![#0, #1] : Fin 2 → Expr ζ 0 2) 1) δ2 = M.enc _ xb := by
    rw [show (![#0, #1] : Fin 2 → Expr ζ 0 2) 1 = #1 from rfl, den_var]; rfl
  obtain ⟨ci, hci, hiffc⟩ := hIff (fun i => (![] : Fin 0 → Level 0) i |>.eval us)
    (fun q => den E M H us Γ₁ (![#0, #1] q) δ2)
    (fun i => den E M H us Γ₁ ((![] : Fin 0 → Expr ζ 0 2) i) δ2)
    ⟨ca, hq0.trans hca⟩ ⟨cb, hq1.trans hcb⟩
  have hy : Nonempty (M.El ci) := by
    have hp : M.Mem (M.enc _ p) (M.decode (den E M H us Γ₁ (.ind ηiff 0 ![] ![#0, #1] ![]) δ2)) :=
      ⟨p, rfl⟩
    generalize M.enc _ p = op at hp
    rw [den_ind, hci, M.decode_tyVal] at hp
    obtain ⟨y, -⟩ := hp
    exact ⟨y⟩
  have hab := hiffc.1 hy
  rw [hq0, hq1] at hab
  have hab' := hab
  have h1 : M.decodeAt 0 (M.enc _ xa) = ca := by rw [hca]; exact M.decodeAt_tyVal' _ _
  have h2 : M.decodeAt 0 (M.enc _ xb) = cb := by rw [hcb]; exact M.decodeAt_tyVal' _ _
  rw [h1, h2] at hab'
  replace hab := hab'
  have hcab : ca = cb := M.prop_ext hab
  rw [den_ind]
  have hv : ∀ (i : Fin 3) (v : M.Obj), den E M H us Γ₂ (.var i)
      (Fin.snoc (α := fun _ => M.Obj) δ2 v) = Fin.snoc (α := fun _ => M.Obj) δ2 v i :=
    fun i v => den_var i
  have hxa : M.Mem (M.enc _ xa) (M.decode (sortVal M us (.zero : Level 0))) := by
    rw [hca]; exact tyVal_mem_sortVal _ rfl
  have hxb : M.Mem (M.enc _ xb) (M.decode (sortVal M us (.zero : Level 0))) := by
    rw [hcb]; exact tyVal_mem_sortVal _ rfl
  refine hEq.isTrue _ _ _ ⟨M.univ 0, ?_⟩ ?_ ?_ ?_
  · change den E M H us Γ₂ .prop _ = _
    rw [den_sort]; rfl
  · change M.Mem (den E M H us Γ₂ (#0) _) (M.decode (den E M H us Γ₂ .prop _))
    rw [hv, den_sort (Γ := Γ₂)]
    exact hxa
  · change M.Mem (den E M H us Γ₂ (#1) _) (M.decode (den E M H us Γ₂ .prop _))
    rw [hv, den_sort (Γ := Γ₂)]
    exact hxb
  change den E M H us Γ₂ (#0) _ = den E M H us Γ₂ (#1) _
  rw [hv, hv]
  change M.enc _ xa = M.enc _ xb
  exact hca.trans ((congrArg (fun c => M.tyVal ⟨_, c⟩) hcab).trans hcb.symm)

/-- A member of a value of type `Sort u` at level `u`. -/
theorem exists_elt_of_tyVal {o : M.Obj} {A : M.Ty} (h : o = M.tyVal A) (x : M.Elt (M.decode o)) :
    ∃ x' : M.Elt A, M.enc A x' = M.enc (M.decode o) x := by
  subst h
  exact exists_enc_of_eq (M.decode_tyVal A).symm x

open ClassicalEnv in
/-- **`Quot.sound` is valid.** -/
theorem quotSound_valid (hE : EnvWF E) {Q : QuotModel M} {ηeq : Head ζ (.inductive Eq.sig)}
    {ηquot : Head ζ .quot} (heq : (E.get ηeq).block = Eq.block) (hq : QuotHeadOK Q H ηquot)
    (hEq : EqValid H ηeq) (us : Param 1 → Nat) :
    IsTrue M (den E M H us .nil (quotSoundType ηeq ηquot) Fin.elim0) := by
  have F : SubstFacts E M H us := substFacts hE
  -- typings, as in `ClassicalEnv.quotSoundType_isType`
  let l : Level 1 := .param ⟨0, by decide⟩
  have hΓ₀ : E[(Ctx.nil : Ctx ζ 1 0 0)] ⊢ ok := .nil
  let Γα : Ctx ζ 1 0 1 := (Ctx.nil : Ctx ζ 1 0 0).snoc (.sort l)
  have hΓα : E[Γα] ⊢ ok := hΓ₀.snoc ⟨_, .sortDF⟩
  let Γr : Ctx ζ 1 0 2 := Γα.snoc (Quot.relType #0)
  have hαr : E[Γα] ⊢ (#0 : Expr ζ 1 1) : .sort l := .var .sortDF
  have hΓr : E[Γr] ⊢ ok := hΓα.snoc ⟨_, Quot.relType_congr hαr⟩
  let Γa : Ctx ζ 1 0 3 := Γr.snoc #0
  have hΓa : E[Γa] ⊢ ok := hΓr.snoc ⟨_, .var .sortDF⟩
  let Γ₁ : Ctx ζ 1 0 4 := Γa.snoc #0
  have hΓ₁ : E[Γ₁] ⊢ ok := hΓa.snoc ⟨_, .var .sortDF⟩
  have hα₁ : E[Γ₁] ⊢ #0 : .sort l := .var .sortDF
  have hr₁ : E[Γ₁] ⊢ #1 : Quot.relType #0 :=
    .var (Quot.relType_congr hα₁)
  have ha₁ : E[Γ₁] ⊢ #2 : #0 := .var hα₁
  have hb₁ : E[Γ₁] ⊢ #3 : #0 := .var hα₁
  have hcod : E[Γ₁.snoc #0] ⊢ .forallE #0 .prop : .sort (.imax l .one) :=
    .forallEDF (.var .sortDF) .sortDF .sortDF
  have hrel : E[Γ₁] ⊢ (.appList #1 [#2, #3]) : .prop :=
    .appDF (t' := .prop) hα₁ .sortDF
      (by
        simpa [Expr.inst, Subst.extend, Subst.id] using
          Defeq.appDF hα₁ hcod hr₁ ha₁ (hcod.inst_congr ha₁))
      hb₁ .sortDF
  let Γ₂ := Γ₁.snoc (.appList #1 [#2, #3])
  have hΓ₂ : E[Γ₂] ⊢ ok := hΓ₁.snoc ⟨_, hrel⟩
  have hα₂ : E[Γ₂] ⊢ #0 : .sort l := .var .sortDF
  have hr₂ : E[Γ₂] ⊢ #1 : Quot.relType #0 :=
    .var (Quot.relType_congr hα₂)
  have ha₂ : E[Γ₂] ⊢ #2 : #0 := .var hα₂
  have hb₂ : E[Γ₂] ⊢ #3 : #0 := .var hα₂
  have htype := Quot.eqApp_congr heq
    (Defeq.quotDF (η := ηquot) hα₂ hr₂)
    (.quotMkDF hα₂ hr₂ ha₂) (.quotMkDF hα₂ hr₂ hb₂)
  have h₄ := Defeq.forallEDF hrel htype htype
  have h₃ := Defeq.forallEDF (.var .sortDF) h₄ h₄
  have h₂ := Defeq.forallEDF (.var .sortDF) h₃ h₃
  have h₁ := Defeq.forallEDF (Quot.relType_congr (.var .sortDF)) h₂ h₂
  refine isTrue_forallE hE hΓα h₁ (by simp [Nat.imax]) _ fun xα => ?_
  refine isTrue_forallE hE hΓr h₂ (by simp [Nat.imax]) _ fun xr => ?_
  refine isTrue_forallE hE hΓa h₃ (by simp [Nat.imax]) _ fun xa => ?_
  refine isTrue_forallE hE hΓ₁ h₄ (by simp [Nat.imax]) _ fun xb => ?_
  refine isTrue_forallE hE hΓ₂ htype (by simp) _ fun xh => ?_
  -- the goal, on values
  rw [Quot.eqApp, den_ind]
  have hps : ∀ δ, (fun p => den E M H us Γ₂
      (![.quot ηquot l #0 #1, .quotMk ηquot l #0 #1 #2] p) δ) =
      ![den E M H us Γ₂ (.quot ηquot l #0 #1) δ, den E M H us Γ₂ (.quotMk ηquot l #0 #1 #2) δ] :=
    fun δ => by funext p; fin_cases p <;> rfl
  have his : ∀ δ, (fun i => den E M H us Γ₂ (![.quotMk ηquot l #0 #1 #3] i) δ) =
      ![den E M H us Γ₂ (.quotMk ηquot l #0 #1 #3) δ] :=
    fun δ => by funext i; fin_cases i; rfl
  rw [hps, his, den_quot, den_quotMk, den_quotMk, hq.quot, hq.quotMk]
  -- membership facts, then the values are generalized
  obtain ⟨cα, hcα⟩ := enc_sort_eq xα
  have m_r : M.Mem (M.enc _ xr) (M.decode (den E M H us Γα (Quot.relType #0)
      (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.enc _ xα)))) := ⟨xr, rfl⟩
  have m_a : M.Mem (M.enc _ xa) (M.decode (den E M H us Γr #0
      (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.enc _ xα))
        (M.enc _ xr)))) := ⟨xa, rfl⟩
  have m_b : M.Mem (M.enc _ xb) (M.decode (den E M H us Γa #0
      (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj)
        (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.enc _ xα)) (M.enc _ xr)) (M.enc _ xa)))) :=
    ⟨xb, rfl⟩
  have m_h : M.Mem (M.enc _ xh) (M.decode (den E M H us Γ₁ (.appList #1 [#2, #3])
      (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj)
        (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.enc _ xα))
          (M.enc _ xr)) (M.enc _ xa)) (M.enc _ xb)))) := ⟨xh, rfl⟩
  generalize M.enc _ xh = vh at m_h ⊢
  generalize M.enc _ xb = vb at m_b m_h ⊢
  generalize M.enc _ xa = va at m_a m_b m_h ⊢
  generalize M.enc _ xr = vr at m_r m_a m_b m_h ⊢
  generalize M.enc _ xα = vα at hcα m_r m_a m_b m_h ⊢
  subst hcα
  simp only [den_var] at m_a m_b ⊢
  change M.Mem va (M.decode (M.tyVal ⟨_, cα⟩)) at m_a
  change M.Mem vb (M.decode (M.tyVal ⟨_, cα⟩)) at m_b
  rw [M.decode_tyVal] at m_a m_b
  change IsTrue M (H.ind ηeq 0 _ ![Q.quotSem.quot _ (M.tyVal ⟨_, cα⟩) vr,
    Q.quotSem.quotMk _ (M.tyVal ⟨_, cα⟩) vr va] ![Q.quotSem.quotMk _ (M.tyVal ⟨_, cα⟩) vr vb])
  have htyAt : tyAt (l.eval us) (M.tyVal ⟨l.eval us, cα⟩) = ⟨l.eval us, cα⟩ := by
    unfold tyAt; rw [M.decodeAt_tyVal']
  have ha' : M.Mem va (tyAt (l.eval us) (M.tyVal ⟨l.eval us, cα⟩)) := by rw [htyAt]; exact m_a
  have hb' : M.Mem vb (tyAt (l.eval us) (M.tyVal ⟨l.eval us, cα⟩)) := by rw [htyAt]; exact m_b
  refine hEq.isTrue _ _ _ ⟨_, rfl⟩ ?_ ?_ ?_
  · change M.Mem (Q.quotSem.quotMk _ _ vr va) (M.decode (M.tyVal _))
    rw [M.decode_tyVal]; exact quotMk_mem ha'
  · change M.Mem (Q.quotSem.quotMk _ _ vr vb) (M.decode (M.tyVal _))
    rw [M.decode_tyVal]; exact quotMk_mem hb'
  change Q.quotSem.quotMk _ (M.tyVal ⟨_, cα⟩) vr va = Q.quotSem.quotMk _ (M.tyVal ⟨_, cα⟩) vr vb
  rw [quotMk_eq ha', quotMk_eq hb']
  -- the relation holds
  obtain ⟨xa', hxa'⟩ := m_a
  obtain ⟨xb', hxb'⟩ := m_b
  have hB : M.decode (den E M H us Γα #0 (Fin.snoc (α := fun _ => M.Obj) Fin.elim0
      (M.tyVal ⟨l.eval us, cα⟩))) = ⟨l.eval us, cα⟩ := by
    rw [den_var]; exact M.decode_tyVal _
  have hΓα' : E[Γα.snoc #0] ⊢ ok := hΓα.snoc ⟨_, hαr⟩
  have hrb : E[Γα.snoc #0] ⊢ Expr.forallE #0 .prop : .sort (.imax l (.succ .zero)) :=
    .forallEDF (.var .sortDF) .sortDF .sortDF
  have mr1 := mem_app_forallE hE hΓα' hrb m_r hB xa'
  rw [hxa'] at mr1
  have hB' : M.decode (den E M H us (Γα.snoc #0) #0 (Fin.snoc (α := fun _ => M.Obj)
      (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.tyVal ⟨l.eval us, cα⟩)) va)) =
      ⟨l.eval us, cα⟩ := by
    rw [den_var]; exact M.decode_tyVal _
  have hΓα'' : E[(Γα.snoc #0).snoc #0] ⊢ ok := hΓα'.snoc ⟨_, .var .sortDF⟩
  rw [decode_den_forallE hE hΓα'' .sortDF _ (by rw [hB', Level.eval_imax])] at mr1
  have mr2 := mem_app_forallE hE hΓα'' .sortDF mr1 hB' xb'
  rw [hxb', den_sort] at mr2
  have mr2' : M.Mem (M.app (M.app vr va) vb) ⟨1, M.univ 0⟩ := by
    have e : M.decodeAt ((Level.succ .zero).eval us) (sortVal M us (.zero : Level 1)) =
        M.univ 0 := M.decodeAt_tyVal' 1 (M.univ 0)
    rw [e] at mr2
    exact mr2
  obtain ⟨c, hc⟩ := M.mem_univ_iff.1 mr2'
  simp only [Expr.appList, List.foldl_cons, List.foldl_nil, den_app, den_var] at m_h
  change M.Mem vh (M.decode (M.app (M.app vr va) vb)) at m_h
  rw [hc, M.decode_tyVal] at m_h
  obtain ⟨y, -⟩ := m_h
  have hR : M.relOf (tyAt (l.eval us) (M.tyVal ⟨l.eval us, cα⟩)) vr (M.toElt ha') (M.toElt hb') := by
    unfold StructModel.relOf
    rw [M.enc_toElt, M.enc_toElt, hc, M.decodeAt_tyVal']
    exact ⟨y⟩
  exact congrArg (fun z => M.enc (Q.quotTy _ _ vr) ((Q.quotEquivM _ _).symm z)) (Quot.sound hR)

variable (H) in
/-- The head `ηne` of `Nonempty.sig` is interpreted by inhabitation. -/
def NonemptyValid (ηne : Head ζ (.inductive Nonempty.sig)) : Prop :=
  ∀ (us : Fin 1 → Nat) (ps : Fin 1 → M.Obj) (is : Fin 0 → M.Obj),
    (∃ c : M.U (us 0), ps 0 = M.tyVal ⟨us 0, c⟩) →
    ∃ c : M.U 0, H.ind ηne 0 us ps is = M.tyVal ⟨0, c⟩ ∧
      (Nonempty (M.El c) ↔ Nonempty (M.Elt (M.decode (ps 0))))

open Classical in
/-- A member of the type that `a` denotes, when it is inhabited. -/
noncomputable def chooseElt (M : StructModel.{w}) (a : M.Obj) : M.Obj :=
  if h : Nonempty (M.Elt (M.decode a)) then M.enc (M.decode a) (Classical.choice h) else none

theorem chooseElt_mem {a : M.Obj} (h : Nonempty (M.Elt (M.decode a))) :
    M.Mem (chooseElt M a) (M.decode a) := by
  simp only [chooseElt, dif_pos h]
  exact ⟨_, rfl⟩

variable (E M H) in
/-- The value of `Classical.choice`: at a type and a proof that it is inhabited, a chosen
element. -/
noncomputable def choiceVal (ηne : Head ζ (.inductive Nonempty.sig)) (us : Param 1 → Nat) :
    M.Obj :=
  M.lam (M.decode (den E M H us .nil (.sort (.param 0)) Fin.elim0))
    ((Level.imax .zero (.param 0) : Level 1).eval us) fun a =>
      M.lam (M.decode (den E M H us ((Ctx.nil : Ctx ζ 1 0 0).snoc (.sort (.param 0)))
          (.ind ηne 0 (fun _ => .param 0) ![#0] ![]) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 a)))
        ((Level.param 0 : Level 1).eval us) fun _ => chooseElt M a

open ClassicalEnv in
/-- **`Classical.choice` is valid.** -/
theorem choice_valid (hE : EnvWF E) {ηne : Head ζ (.inductive Nonempty.sig)}
    (hblock : (E.get ηne).block = Nonempty.block) (hNe : NonemptyValid H ηne)
    (us : Param 1 → Nat) :
    M.Mem (choiceVal E M H ηne us)
      (M.decode (den E M H us .nil (classicalChoiceType ηne) Fin.elim0)) := by
  have hΓ₀ : E[(Ctx.nil : Ctx ζ 1 0 0)] ⊢ ok := .nil
  let Γα : Ctx ζ 1 0 1 := (Ctx.nil : Ctx ζ 1 0 0).snoc (.sort (Level.param 0 : Level 1))
  have hΓα : E[Γα] ⊢ ok := hΓ₀.snoc ⟨_, .sortDF⟩
  have hn : E[Γα] ⊢ .ind ηne 0 (fun _ => (Level.param 0 : Level 1)) ![#0] ![] : .prop := by
    suffices h : E[Γα] ⊢ .ind ηne 0 (fun _ => (Level.param 0 : Level 1)) ![#0] ![] :
        .sort (E.get ηne).block.level{fun _ : Fin 1 => (Level.param 0 : Level 1)} by
      simpa [hblock, Nonempty.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      rw [hblock]
      exact .var .sortDF
    · exact fun i => Fin.elim0 i
  have hΓN : E[Γα.snoc (.ind ηne 0 (fun _ => (Level.param 0 : Level 1)) ![#0] ![])] ⊢ ok := hΓα.snoc ⟨_, hn⟩
  have hv : E[Γα.snoc (.ind ηne 0 (fun _ => (Level.param 0 : Level 1)) ![#0] ![])] ⊢ #0 : .sort (Level.param 0 : Level 1) := .var .sortDF
  have h₁ := Defeq.forallEDF hn hv hv
  rw [show classicalChoiceType ηne =
      .forallE (.sort (Level.param 0 : Level 1)) (.forallE (.ind ηne 0 (fun _ => (Level.param 0 : Level 1)) ![#0] ![]) #0) from rfl,
    den_forallE_eq hE hΓα h₁, M.decode_tyVal]
  apply M.lam_mem
  intro x
  -- the type `α` and the proposition `Nonempty α`
  have hxm : M.Mem (M.enc _ x) (M.decode (den E M H us .nil (.sort (Level.param 0 : Level 1)) Fin.elim0)) := ⟨x, rfl⟩
  obtain ⟨cN, hcN, hiff⟩ := hNe (fun i => ((fun _ => (Level.param 0 : Level 1)) i).eval us)
    (fun p => den E M H us Γα ((![#0] : Fin 1 → Expr ζ 1 1) p)
      (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.enc _ x)))
    (fun i => den E M H us Γα ((![] : Fin 0 → Expr ζ 1 1) i)
      (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.enc _ x)))
    (by
      obtain ⟨cα, hcα⟩ := enc_sort_eq x
      refine ⟨cα, ?_⟩
      rw [show (![#0] : Fin 1 → Expr ζ 1 1) 0 = #0 from rfl, den_var]
      exact hcα)
  have hNden : den E M H us Γα (.ind ηne 0 (fun _ => (Level.param 0 : Level 1)) ![#0] ![])
      (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.enc _ x)) = M.tyVal ⟨0, cN⟩ := by
    rw [den_ind]; exact hcN
  rw [decode_den_forallE hE hΓN hv _ (by rw [hNden, M.decode_tyVal]; simp [Nat.imax])]
  rw [den_forallE_eq hE hΓN hv, M.decode_tyVal]
  apply M.lam_mem
  intro p
  have hne : Nonempty (M.Elt (M.decode (M.enc _ x))) := by
    have hp : Nonempty (M.Elt (M.decode (den E M H us Γα (.ind ηne 0 (fun _ => (Level.param 0 : Level 1)) ![#0] ![])
        (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.enc _ x))))) := ⟨p⟩
    rw [hNden, M.decode_tyVal] at hp
    have h := hiff.1 hp
    rwa [show (![#0] : Fin 1 → Expr ζ 1 1) 0 = #0 from rfl, den_var] at h
  rw [den_var]
  change M.Mem (chooseElt M (M.enc _ x)) ⟨_, M.decodeAt _ (M.enc _ x)⟩
  have hm := chooseElt_mem hne
  generalize chooseElt M (M.enc _ x) = o at hm ⊢
  generalize M.enc _ x = a at hxm hm ⊢
  rw [den_sort] at hxm
  rwa [decode_of_mem_sortVal hxm] at hm

end Metalean.StructSemantics
