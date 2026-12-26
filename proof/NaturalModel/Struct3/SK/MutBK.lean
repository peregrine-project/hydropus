import NaturalModel.Struct3.SK.MutB

/-!
# The two-sort block in the assembly tower with codes per block and arguments

For `mBlock` declared after a prefix `E₀`, in the model `asmSmallKK W` with a relation family `W`
that realises a tree of sort `s` with constructor `c` by `construct (iidM s) c []` (`hWM`): the
two sorts have different codes, each with the relation of its sort.

* `ctorVal_specM`, `relM`;
* `real_ctorM`: a constructor of sort `s` is realised by `construct (iidM s) c []`;
* `maj_realM`: a member of a sort is the value of a constructor of that sort, and its realizers
  are that constructor's λ□ value;
* `real_recrM`: the recursor at sort `s` is realised by the case analysis over the minor premises
  of that sort (`EpM`-style erasure: the first minor for `MA`, the other two for `MC`).
-/

namespace NaturalModel.Struct3.SK.MB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (ty_eq_of_enc brs0)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.IB (substl_caseG)

universe u

/-- The λ□ names of the two sorts. -/
def iidM (s : Nat) : InductiveId := ⟨mutualBlockKername [`MA, `MC], s⟩

def bodyMA : OneInductiveBody :=
  { name := Erasure.nameToString `MA, propositional := false, ctors := [⟨Erasure.nameToString `MA.ma, 0⟩], projs := [] }
def bodyMC : OneInductiveBody :=
  { name := Erasure.nameToString `MC, propositional := false,
    ctors := [⟨Erasure.nameToString `MC.mc0, 0⟩, ⟨Erasure.nameToString `MC.mc1, 0⟩], projs := [] }

/-- The constructor index of a tree of the two-sort block. -/
def ctorIdxM {M : StructModel.{u}} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
    {us : Fin 0 → ℕ} {pv : Fin 0 → M.Obj} {x : IdxSet M mSig} :
    Block.Tree E₀ M H₀ mBlock us pv x → ℕ
  | .sup _ a _ => a.1.val

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  (ρ : RParams)

noncomputable abbrev SKM (W : TreeRelK (MR hm hi ρ) LBTerm) : SmallModelK (MR hm hi ρ) :=
  asmSmallKK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ) W

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)}
  {W : TreeRelK (MR hm hi ρ) LBTerm}

theorem level_m (us : Fin 0 → ℕ) : (mBlock (ζ := ζ₀)).level.eval us = 0 + 1 := rfl

theorem ctorVal_specM (us : Fin 0 → ℕ) (pv : Fin 0 → (MR hm hi ρ).Obj) (s : Fin 2)
    (c : Fin (mSig.nctors s)) (fv : Fin 0 → (MR hm hi ρ).Obj) (rv : Fin 0 → (MR hm hi ρ).Obj)
    (h : Block.ctorVal E₀ (MR hm hi ρ) H₀ mBlock us pv (SKM hm hi ρ W) s c fv rv ≠ none) :
    ∃ (iv : Fin 0 → (MR hm hi ρ).Obj)
      (hs : (SKM hm hi ρ W).Small 0 (Block.Tree E₀ (MR hm hi ρ) H₀ mBlock us pv ⟨s, iv⟩))
      (t : Block.Tree E₀ (MR hm hi ρ) H₀ mBlock us pv ⟨s, iv⟩),
      Block.ctorVal E₀ (MR hm hi ρ) H₀ mBlock us pv (SKM hm hi ρ W) s c fv rv =
        (MR hm hi ρ).enc ⟨1, (SKM hm hi ρ W).codeK hs⟩ (((SKM hm hi ρ W).codeKEquiv hs).symm t) ∧
      ctorIdxM t = c.val := by
  unfold Block.ctorVal at h ⊢
  rw [level_m] at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨_, h1 _, _, rfl, rfl⟩
  all_goals exact absurd rfl h

variable (hWM : ∀ us pv (xi : IdxSet (MR hm hi ρ) mSig) t v, W E₀ H₀ mBlock us pv xi t v ↔
  (Val ρ v ∧ v = .construct (iidM xi.1.val) (ctorIdxM t) List.nil))
include hWM

theorem relM {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj} {s : Fin 2}
    {iv : Fin 0 → (MR hm hi ρ).Obj}
    (hs : (SKM hm hi ρ W).Small 0 (Block.Tree E₀ (MR hm hi ρ) H₀ mBlock us pv ⟨s, iv⟩))
    (x : (MR hm hi ρ).El ((SKM hm hi ρ W).codeK hs)) (v : LBTerm) :
    (SR hm hi ρ).Rel ((SKM hm hi ρ W).codeK hs) x v ↔
      (Val ρ v ∧ v = .construct (iidM s.val) (ctorIdxM ((SKM hm hi ρ W).codeKEquiv hs x)) List.nil) :=
  (rel_codeKK hm hi _ _ W hs x v).trans (hWM _ _ _ _ _)

omit hWM

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive mSig)} {H : HeadSem ζ (MR hm hi ρ)}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρ) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρ) H₀ mBlock us pv (SKM hm hi ρ W) s c fv rv)
  {Ep : ErParams ζ}

include hE HS hHc hWM in
/-- **A constructor of the two-sort block is realised by its λ□ constructor value.** -/
theorem real_ctorM (hfin : ∀ (s : Fin 2) (c : Fin (mSig.nctors s)),
      Final ρ (.construct (iidM s.val) c.val List.nil))
    (hEpc : ∀ s c : Nat, Ep.ctor η s c List.nil = .construct (iidM s) c List.nil)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 2} {c : Fin (mSig.nctors s)}
    {ls : Fin 0 → Level 0} {ps : Fin 0 → Expr ζ 0 n} {fds : Fin 0 → Expr ζ 0 n}
    {recFds : Fin 0 → Expr ζ 0 n} {T : Expr ζ 0 n} {l : Level 0}
    (hty : E[Γ] ⊢ .ctor η s c ls ps fds recFds : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (.ctor η s c ls ps fds recFds) T := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hpf : canonPf E Γ (.ctor η s c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 hl
  have her : erS Ep (canonPf E) Γ (.ctor η s c ls ps fds recFds) =
      .construct (iidM s.val) c.val List.nil := by
    rw [erS, boxIf_of_not hpf]; simp [hEpc]
  have hv : Val ρ (.construct (iidM s.val) c.val List.nil) := ⟨hfin s c, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val ρ hv ?_
  have hdec := decode_of_typ hE HS hΓ hT hγ
  have e : den E (MR hm hi ρ) H ν0 Γ (.ctor η s c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ mBlock (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKM hm hi ρ W) s c
        (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ T γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MR hm hi ρ) H₀ mBlock (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKM hm hi ρ W) s c
      (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi ρ).enc_ne_zero h1]; simp
  obtain ⟨iv, hs, t, ht, hct⟩ := ctorVal_specM hm hi ρ _ _ s c _ _ hne
  have hA := ty_eq_of_enc h1 (hy.trans (e.trans ht))
  rw [e, ht, hA]
  refine (SR hm hi ρ).relO_enc.2 ((relM hm hi ρ hWM hs _ _).2 ⟨hv, ?_⟩)
  rw [Equiv.apply_symm_apply, hct]

/-! ## The recursor -/

section Iota

variable (hb : (E.get η).block = mBlock)
include hb

variable {n : Nat} {s : Fin 2} {ls : Fin 0 → Level 0} {l : Level 0}
  {ps : Fin 0 → Expr ζ 0 n} {ms : Fin 2 → Expr ζ 0 n}
  {mins : (s : Fin 2) → Fin (mSig.nctors s) → Expr ζ 0 n}

omit hb in
theorem iotaType_M (c : Fin (mSig.nctors s)) :
    (E.get η).block.iotaType η ls ps ms s c Fin.elim0 Fin.elim0 =
      .app (ms s) (.ctor η s c ls ps Fin.elim0 Fin.elim0) := by
  simp [Inductive.iotaType, Inductive.motiveResult]

theorem iotaRhs_M (c : Fin (mSig.nctors s)) :
    (E.get η).block.iotaRhs η ls l ps ms mins s c Fin.elim0 Fin.elim0 = mins s c := by
  rw [hb]
  simp [Inductive.iotaRhs]

/-- **The `ι` rule of the two-sort block** at a constructor. -/
theorem iota_M {Γ : Ctx ζ 0 0 n} (hal : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s)
    (hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (c : Fin (mSig.nctors s)) :
    E[Γ] ⊢ .recr η s ls l ps ms mins
        (fun index => ((E.get η).block.ctors s c).targetIndex ls ps Fin.elim0 index)
        (.ctor η s c ls ps Fin.elim0 Fin.elim0) ≡ mins s c :
      .app (ms s) (.ctor η s c ls ps Fin.elim0 Fin.elim0) := by
  have hms' : E[Γ] ⊢ ms s : .forallE (.ind η s ls ps Fin.elim0) (.sort l) := by
    rw [← motiveType_M hb]; exact hms s
  have happ : E[Γ] ⊢ .app (ms s) (.ctor η s c ls ps Fin.elim0 Fin.elim0) : .sort l := by
    have hc : E[Γ] ⊢ .ctor η s c ls ps Fin.elim0 Fin.elim0 : .ind η s ls ps Fin.elim0 :=
      ctorM_typed hb
    have h := Defeq.appDF (indM_typed hb) .sortDF hms' hc .sortDF
    simpa [Expr.inst, Expr.subst] using h
  have hty : E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c Fin.elim0 Fin.elim0 :
      .sort l := by rw [iotaType_M]; exact happ
  have hl : E[Γ] ⊢ (E.get η).block.iotaLhs η ls l ps ms mins s c Fin.elim0 Fin.elim0 :
      (E.get η).block.iotaType η ls ps ms s c Fin.elim0 Fin.elim0 :=
    Defeq.recrDF hal hps hms hmins (fun i => i.elim0) (ctorM_typed hb) hty
  have hr : E[Γ] ⊢ (E.get η).block.iotaRhs η ls l ps ms mins s c Fin.elim0 Fin.elim0 :
      (E.get η).block.iotaType η ls ps ms s c Fin.elim0 Fin.elim0 := by
    rw [iotaRhs_M hb, iotaType_M, ← caseFnType_M hb]; exact hmins s c
  have h := Defeq.iota (largeElimM hb) hps hms hmins (fds := Fin.elim0) (recFds := Fin.elim0)
    (fun f => f.elim0) (fun f => f.elim0) hty hl hr
  rw [iotaRhs_M hb, iotaType_M] at h
  exact h

end Iota

theorem tree_extM {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj} {xi : IdxSet (MR hm hi ρ) mSig}
    (t t' : Block.Tree E₀ (MR hm hi ρ) H₀ mBlock us pv xi) (h : ctorIdxM t = ctorIdxM t') :
    t = t' := by
  cases t with
  | sup x a f =>
    cases t' with
    | sup x' a' f' =>
      obtain ⟨c, fv, p⟩ := a
      obtain ⟨c', fv', p'⟩ := a'
      simp only [ctorIdxM] at h
      obtain rfl : c = c' := Fin.ext h
      obtain rfl : fv = fv' := funext fun i => i.elim0
      obtain rfl : f = f' := funext fun b => b.1.elim0
      rfl

theorem ctorIdx_ltM {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj} {s : Fin 2}
    {iv : Fin 0 → (MR hm hi ρ).Obj}
    (t : Block.Tree E₀ (MR hm hi ρ) H₀ mBlock us pv ⟨s, iv⟩) : ctorIdxM t < s.val + 1 := by
  cases t with
  | sup x a f => exact a.1.isLt

/-- The minor premises of sort `s` in the flattened list of all minor premises. -/
def selM (s : Nat) (ms : List LBTerm) : List LBTerm := if s = 0 then ms.take 1 else ms.drop 1

theorem selM_get (f : (s : Fin 2) → Fin (mSig.nctors s) → LBTerm) (g : LBTerm → LBTerm)
    (s : Fin 2) (c : Fin (mSig.nctors s)) :
    ((selM s.val (List.flatten (List.ofFn fun s => List.ofFn fun c => f s c))).map g)[c.val]? =
      some (g (f s c)) := by
  fin_cases s <;> fin_cases c <;> simp [selM, List.ofFn_succ]

section Recr

variable (hb : (E.get η).block = mBlock)

include hE HS hb hHc in
/-- The value of a constructor of the two-sort block, and the semantic type of its sort. -/
theorem ctor_valueM {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 2}
    {c : Fin (mSig.nctors s)} {ls : Fin 0 → Level 0} {ps : Fin 0 → Expr ζ 0 n}
    {fds : Fin 0 → Expr ζ 0 n} {recFds : Fin 0 → Expr ζ 0 n} {is : Fin 0 → Expr ζ 0 n}
    {γ : Fin n → (MR hm hi ρ).Obj} (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) :
    ∃ (iv : Fin 0 → (MR hm hi ρ).Obj)
      (hs : (SKM hm hi ρ W).Small 0 (Block.Tree E₀ (MR hm hi ρ) H₀ mBlock
        (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) ⟨s, iv⟩))
      (t : Block.Tree E₀ (MR hm hi ρ) H₀ mBlock _ _ ⟨s, iv⟩),
      den E (MR hm hi ρ) H ν0 Γ (.ctor η s c ls ps fds recFds) γ =
        (MR hm hi ρ).enc ⟨1, (SKM hm hi ρ W).codeK hs⟩ (((SKM hm hi ρ W).codeKEquiv hs).symm t) ∧
      ctorIdxM t = c.val ∧
      (MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (.ind η s ls ps is) γ) =
        ⟨1, (SKM hm hi ρ W).codeK hs⟩ := by
  have hty : E[Γ] ⊢ .ctor η s c ls ps fds recFds : .ind η s ls ps is := ctorM_typed hb
  have hind : E[Γ] ⊢ .ind η s ls ps is : .sort (.succ .zero) := indM_typed hb
  have hdec := decode_of_typ hE HS hΓ hind hγ
  have e : den E (MR hm hi ρ) H ν0 Γ (.ctor η s c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ mBlock (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKM hm hi ρ W) s c
        (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (.ind η s ls ps is) γ)).1 ≠ 0 := by
    rw [hdec]; simp
  have hne : Block.ctorVal E₀ (MR hm hi ρ) H₀ mBlock (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKM hm hi ρ W) s c
      (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi ρ).enc_ne_zero h1]; simp
  obtain ⟨iv, hs, t, ht, hct⟩ := ctorVal_specM hm hi ρ _ _ s c _ _ hne
  exact ⟨iv, hs, t, e.trans ht, hct, ty_eq_of_enc h1 (hy.trans (e.trans ht))⟩

include hE HS hb hHc hWM in
/-- **A member of a sort with a realizer is a constructor value of that sort**, and its realizers
are the constructor's λ□ value. -/
theorem maj_realM {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 2}
    {ls : Fin 0 → Level 0} {ps : Fin 0 → Expr ζ 0 n} {is : Fin 0 → Expr ζ 0 n}
    {γ : Fin n → (MR hm hi ρ).Obj} (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) {o : (MR hm hi ρ).Obj}
    (hmem : (MR hm hi ρ).Mem o ((MR hm hi ρ).decode
      (den E (MR hm hi ρ) H ν0 Γ (.ind η s ls ps is) γ))) :
    ∃ c : Fin (mSig.nctors s), (∀ w, (SR hm hi ρ).RelO ((MR hm hi ρ).decode
        (den E (MR hm hi ρ) H ν0 Γ (.ind η s ls ps is) γ)) o w →
          w = .construct (iidM s.val) c.val List.nil) ∧
      o = den E (MR hm hi ρ) H ν0 Γ (.ctor η s c ls ps Fin.elim0 Fin.elim0) γ := by
  obtain ⟨iv0, hs0, -, -, -, hA0⟩ := ctor_valueM hm hi ρ hE HS hHc hb hΓ (s := s) (c := ⟨0, by
    simp⟩) (ls := ls) (ps := ps) (fds := Fin.elim0) (recFds := Fin.elim0) (is := is) hγ
  rw [hA0] at hmem ⊢
  obtain ⟨y, hy⟩ := hmem
  let c : Fin (mSig.nctors s) :=
    ⟨ctorIdxM (((SKM hm hi ρ W).codeKEquiv hs0) y), ctorIdx_ltM hm hi ρ _⟩
  obtain ⟨iv1, hs1, t1, ht1, hct1, hA1⟩ := ctor_valueM hm hi ρ hE HS hHc hb hΓ (s := s) (c := c)
    (ls := ls) (ps := ps) (fds := Fin.elim0) (recFds := Fin.elim0) (is := is) hγ
  obtain rfl : iv0 = iv1 := funext fun i => i.elim0
  refine ⟨c, fun w hw => ?_, ?_⟩
  · obtain ⟨y', hy', hr⟩ := hw
    obtain rfl : y' = y := (MR hm hi ρ).enc_inj _ (hy'.trans hy.symm)
    exact ((relM hm hi ρ hWM hs0 _ _).1 hr).2
  · have h3 : ((SKM hm hi ρ W).codeKEquiv hs0) y = t1 := tree_extM hm hi ρ _ _ hct1.symm
    rw [ht1, ← hy, ← ((SKM hm hi ρ W).codeKEquiv hs0).symm_apply_apply y, h3]

include hE HS hb hHc hWM in
/-- **The recursor of the two-sort block is realised by the case analysis over the minor premises
of the eliminated sort.** -/
theorem real_recrM
    (hcase : ∀ {d : LBTerm} {s c : Nat}, s < 2 → c < s + 1 →
      Ev ρ d (.construct (iidM s) c List.nil) →
      (∀ w, Ev ρ d w → w = .construct (iidM s) c List.nil) → ∀ {ms : List LBTerm} {b : LBTerm},
      ms[c]? = some b → ∀ r, (Ev ρ (.case (iidM s, 0) d (brs0 ms)) r ↔ Ev ρ b r))
    (hEpr : ∀ s ms m, Ep.recr η s ms m = .case (iidM s, 0) m (brs0 (selM s ms)))
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 2}
    {ls : Fin 0 → Level 0} {l : Level 0}
    {ps : Fin 0 → Expr ζ 0 n} {ms : Fin 2 → Expr ζ 0 n}
    {mins : (s : Fin 2) → Fin (mSig.nctors s) → Expr ζ 0 n}
    {is : Fin (mSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hal : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s)
    (hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr η s ls l ps' ms' mins' is' maj' ≡ .recr η s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind η s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi ρ) Ep (canonPf E) Γ (mins' s c)
      ((E.get η).block.caseFnType η ls ps ms s c))
    (ihmaj : Real E H (SR hm hi ρ) Ep (canonPf E) Γ maj' (.ind η s ls ps is)) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (.recr η s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl
  have hp : canonPf E Γ (.recr η s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  rw [erS, boxIf_of_not hp, hEpr, substl_caseG]
  have CA := ihmaj γ σ hσ
  obtain ⟨c, hcw, hval⟩ := maj_realM hm hi ρ hWM hE HS hHc hb hΓ hγ (snd hE HS hΓ hmaj hγ).2
  have hdet : ∀ w, Ev ρ (substl σ (erS Ep (canonPf E) Γ maj')) w →
      w = .construct (iidM s.val) c.val List.nil := fun w hw => by
    have h := (CA.2 w hw).2
    rw [(snd hE HS hΓ hmaj' hγ).1] at h
    exact hcw w h
  obtain ⟨w0, hw0⟩ := CA.1
  have hw0' := hdet w0 hw0
  subst hw0'
  have hiff := hcase s.isLt c.isLt hw0 hdet
    (selM_get (fun s c => erS Ep (canonPf E) Γ (mins' s c)) (substl σ) s c)
  have CM := ihmins s c γ σ hσ
  have hiota := snd hE HS hΓ (iota_M hb hal hps hms hmins c) hγ
  have hv : den E (MR hm hi ρ) H ν0 Γ (mins' s c) γ =
      den E (MR hm hi ρ) H ν0 Γ (.recr η s ls l ps' ms' mins' is' maj') γ := by
    rw [(snd hE HS hΓ (hmins' s c) hγ).1, ← hiota.1, (snd hE HS hΓ hd' hγ).1,
      den_recr, den_recr, hval]
    congr 1
    funext i; exact i.elim0
  have ht : (MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
        ((E.get η).block.caseFnType η ls ps ms s c) γ) =
      (MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
        (Inductive.motiveResult (ms s) is maj) γ) := by
    rw [caseFnType_M hb]
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app, hval]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := CM.1
    exact ⟨r, (hiff r).2 hr⟩
  · obtain ⟨hvr, hrr⟩ := CM.2 r ((hiff r).1 hr)
    rw [hv, ht] at hrr
    exact ⟨hvr, hrr⟩

end Recr

end NaturalModel.Struct3.SK.MB
