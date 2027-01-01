import NaturalModel.Er.Gen.Branch

/-!
# The fixpoint of a recursor

The eraser emits a recursor as the fixpoint of its block. This is the case of the theorem on recursion in
which no premise on an unfolding equation is needed: the equation is the computation rule of the kernel.

* `recFn`: the recursor of sort `s` as a function of the indices and the major premise.
* `recFn_beta`: at typed arguments it is the recursor.
* `recLab`, `dcG_recr`: the structural measure of a recursor; a call at a structurally smaller element is
  accepted by the oracle `DcG`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.SK.GP (lams)

variable {ζ : Sigs} {E : Env ζ}

/-! ## `β` along a telescope -/

theorem lift_wk_inst {n : Nat} (e : Expr ζ 0 (n + 1)) :
    (e.subst Subst.wk.lift).inst (.var (Fin.last n)) = e := by
  show (e.subst Subst.wk.lift).subst (Subst.id.extend _) = e
  rw [Expr.subst_subst, Subst.lift_comp_extend]
  conv_rhs => rw [← Expr.subst_id e]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last => rw [Subst.extend_last]; rfl
  | cast v => rw [Subst.extend_castSucc]; rfl

/-- The last step of `β` along a telescope. -/
theorem lam_app_last {n : Nat} {Γ : Ctx ζ 0 0 n} {A f : Expr ζ 0 n} {e T : Expr ζ 0 (n + 1)}
    (hok : E[Γ.snoc A] ⊢ ok) (h : E[Γ.snoc A] ⊢ e : T) (hf : E[Γ] ⊢ f ≡ .lam A e : .forallE A T) :
    E[Γ.snoc A] ⊢ .app f.wk (.var (Fin.last n)) ≡ e : T := by
  have hok' : E[Γ] ⊢ ok := by cases hok; assumption
  have hA : E[Γ] ⊢ A typ := by cases hok; assumption
  obtain ⟨lA, hA⟩ := hA
  obtain ⟨lT, hT⟩ := h.regular
  have hw : SubstWF E Γ (Γ.snoc A) Subst.wk := SubstWF.wk A hok'
  have hA' : E[Γ.snoc A] ⊢ A.subst Subst.wk : .sort lA := hA.substitution hw
  have hl' := hw.lift ⟨_, hA⟩
  have hb : E[Γ.snoc A] ⊢ .app (.lam (A.subst Subst.wk) (e.subst Subst.wk.lift))
      (.var (Fin.last _)) ≡ (e.subst Subst.wk.lift).inst (.var (Fin.last _)) :
      (T.subst Subst.wk.lift).inst (.var (Fin.last _)) :=
    Defeq.beta hA' (hT.substitution hl') (h.substitution hl')
      (by rw [Expr.subst_wk]; exact hok.varLast)
      (by rw [lift_wk_inst]; exact hT) (by rw [lift_wk_inst, lift_wk_inst]; exact h)
  rw [lift_wk_inst, lift_wk_inst] at hb
  have h4 := hf.wk A
  rw [show (Expr.lam A e).wk = .lam (A.subst Subst.wk) (e.subst Subst.wk.lift) by
      rw [← Expr.subst_wk]; rfl,
    show (Expr.forallE A T).wk = .forallE (A.subst Subst.wk) (T.subst Subst.wk.lift) by
      rw [← Expr.subst_wk]; rfl] at h4
  have h5 := h4.app (a := .var (Fin.last _)) (by rw [Expr.subst_wk]; exact hok.varLast)
  rw [lift_wk_inst] at h5
  exact h5.trans hb

/-- A closure applied to the variables of its telescope. -/
theorem lam_applyBound {n : Nat} {Γ : Ctx ζ 0 0 n} {k : Nat} (Θ : Ctx ζ 0 n (n + k)) :
    ∀ {e T : Expr ζ 0 (n + k)}, E[Γ ++ Θ] ⊢ ok → E[Γ ++ Θ] ⊢ e : T →
      E[Γ ++ Θ] ⊢ (Ctx.lam e Θ).applyBound k ≡ e : T := by
  induction Θ using Tele.addInduction with
  | nil => intro e T _ h; exact h
  | snoc k Θ A ih =>
    intro e T hok h
    rw [Tele.append_snoc] at hok h ⊢
    have hok' : E[Γ ++ Θ] ⊢ ok := by cases hok; assumption
    have hA : E[Γ ++ Θ] ⊢ A typ := by cases hok; assumption
    obtain ⟨lA, hA⟩ := hA
    obtain ⟨lT, hT⟩ := h.regular
    exact lam_app_last hok h (ih hok' (Defeq.lamDF hA hT hT h h))

/-- **`β` along a telescope**, at a typed substitution. -/
theorem lam_apps {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m} {k : Nat} {Θ : Ctx ζ 0 n (n + k)}
    {e T : Expr ζ 0 (n + k)} (hok : E[Γ ++ Θ] ⊢ ok) (he : E[Γ ++ Θ] ⊢ e : T) {τ : Subst ζ 0 n m}
    {xs : Fin k → Expr ζ 0 m} (hσ : SubstWF E (Γ ++ Θ) Δ (Fin.append τ xs)) :
    E[Δ] ⊢ ((Ctx.lam e Θ).subst τ).apps xs ≡ e.subst (Fin.append τ xs) : T.subst (Fin.append τ xs) := by
  have h := (lam_applyBound Θ hok he).substitution hσ
  rw [Expr.applyBound_eq_apps, Expr.subst_apps, Expr.wkN_subst_append] at h
  have hx : (fun i => (Expr.var (Fin.natAdd n i) : Expr ζ 0 (n + k)).subst (Fin.append τ xs)) = xs := by
    funext i
    exact Fin.append_right (α := Expr ζ 0 m) τ xs i
  rwa [hx] at h

/-! ## The recursor as a function -/

section recFn

variable {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
  {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}

/-- Typed parameters, motives and minor premises of a recursor. -/
structure RecArgs (E : Env ζ) (Γ : Ctx ζ 0 0 n) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) (ms : Fin ι.nsorts → Expr ζ 0 n)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n) : Prop where
  ctx : E[Γ] ⊢ ok
  al : (E.get η).block.RecAllowed l
  hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p
  hms : ∀ s, E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s
  hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get η).block.caseFnType η ls ps ms s c

/-- The indices and the major premise as one family. -/
def ixMaj {k m : Nat} (is : Fin k → Expr ζ 0 m) (maj : Expr ζ 0 m) : Fin (k + 1) → Expr ζ 0 m :=
  Fin.snoc (α := fun _ => Expr ζ 0 m) is maj

/-- The recursor at the variables of its indices and of its major premise. -/
def recBody (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (l : Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (ms : Fin ι.nsorts → Expr ζ 0 n)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n) (s : Fin ι.nsorts) :
    Expr ζ 0 (n + (ι.nindices s + 1)) :=
  .recr η s ls l (fun p => (ps p).wkN (ι.nindices s + 1)) (fun t => (ms t).wkN (ι.nindices s + 1))
    (fun t c => (mins t c).wkN (ι.nindices s + 1)) (fun i => .var (Fin.natAdd n i.castSucc))
    (.var (Fin.natAdd n (Fin.last _)))

/-- The type of `recBody`. -/
def recType (ms : Fin ι.nsorts → Expr ζ 0 n) (s : Fin ι.nsorts) : Expr ζ 0 (n + (ι.nindices s + 1)) :=
  Inductive.motiveResult ((ms s).wkN (ι.nindices s + 1)) (fun i => .var (Fin.natAdd n i.castSucc))
    (.var (Fin.natAdd n (Fin.last (ι.nindices s))))

/-- The telescope of the indices and the major premise. -/
abbrev recTele (E : Env ζ) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (s : Fin ι.nsorts) : Ctx ζ 0 n (n + (ι.nindices s + 1)) :=
  (E.get η).block.motiveTele η ls ps s

/-- **The recursor of sort `s` as a function** of the indices and the major premise. -/
def recFn (E : Env ζ) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (l : Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (ms : Fin ι.nsorts → Expr ζ 0 n)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n) (s : Fin ι.nsorts) : Expr ζ 0 n :=
  Ctx.lam (recBody η ls l ps ms mins s) (recTele E η ls ps s)

/-- A typed substitution of the telescope of the indices and the major premise. -/
theorem substWF_motive {m : Nat} {Δ : Ctx ζ 0 0 m} {τ : Subst ζ 0 n m} (hτ : SubstWF E Γ Δ τ)
    {s : Fin ι.nsorts} {is : Fin (ι.nindices s) → Expr ζ 0 m} {maj : Expr ζ 0 m}
    (his : ∀ i, E[Δ] ⊢ is i : (E.get η).block.indexType ls s (fun p => (ps p).subst τ) is i)
    (hmaj : E[Δ] ⊢ maj : .ind η s ls (fun p => (ps p).subst τ) is) :
    SubstWF E (Γ ++ recTele E η ls ps s) Δ (Fin.append τ (ixMaj is maj)) := by
  have h1 : SubstWF E (Γ ++ (E.get η).block.indexTele ls s ps) Δ (Fin.append τ is) :=
    SubstWF.append hτ fun i => by rw [Inductive.indexTele_entry_subst]; exact his i
  have h2 := SubstEq.extend (σ₁ := Fin.append τ is) (σ₂ := Fin.append τ is) (e₁ := maj) (e₂ := maj)
    (t := .ind η s ls (fun i => (ps i).wkN (ι.nindices s)) fun index => .var ⟨n + index.val, by omega⟩)
    (Γ₁ := Γ ++ (E.get η).block.indexTele ls s ps) (Γ₂ := Δ) (by
      have e : (Expr.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
          fun index => .var ⟨n + index.val, by omega⟩ : Expr ζ 0 (n + ι.nindices s)).subst
          (Fin.append τ is) = .ind η s ls (fun p => (ps p).subst τ) is := by
        show Expr.ind η s ls _ _ = _
        congr 1
        · funext p; exact Expr.wkN_subst_append _ _ _
        · funext i; exact Fin.append_right (α := Expr ζ 0 m) τ is i
      rw [e]; exact hmaj) h1
  have e3 : (Fin.append τ (ixMaj is maj) : Subst ζ 0 (n + (ι.nindices s + 1)) m) =
      Subst.extend (Fin.append τ is : Subst ζ 0 (n + ι.nindices s) m) maj := by
    unfold ixMaj
    rw [Fin.append_snoc]
    rfl
  rw [e3]
  exact h2

/-- The telescope of the recursor is typed, and so are its variables. -/
theorem RecArgs.vars (hE : EnvWF E) (h : RecArgs E Γ η ls l ps ms mins) (s : Fin ι.nsorts) :
    E[Γ ++ recTele E η ls ps s] ⊢ ok ∧
    (∀ i : Fin (ι.nindices s), E[Γ ++ recTele E η ls ps s] ⊢
      .var (Fin.natAdd n i.castSucc) : (E.get η).block.indexType ls s
        (fun p => (ps p).wkN (ι.nindices s + 1)) (fun i => .var (Fin.natAdd n i.castSucc)) i) ∧
    E[Γ ++ recTele E η ls ps s] ⊢ .var (Fin.natAdd n (Fin.last (ι.nindices s))) :
      .ind η s ls (fun p => (ps p).wkN (ι.nindices s + 1)) (fun i => .var (Fin.natAdd n i.castSucc)) := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  have hok : E[Γ ++ recTele E η ls ps s] ⊢ ok := (hB.motiveTele h.ctx h.hps).appendCtxWF h.ctx
  refine ⟨hok, fun i => ?_, ?_⟩
  · have hv := hok.var (Fin.natAdd n i.castSucc)
    have e : Ctx.get (Fin.natAdd n i.castSucc) (Γ ++ recTele E η ls ps s) =
        (Ctx.get (Fin.natAdd n i) (Γ ++ (E.get η).block.indexTele ls s ps)).wk :=
      Ctx.get_castSucc (Γ ++ (E.get η).block.indexTele ls s ps) _ (Fin.natAdd n i)
    rw [e, Inductive.indexTele_get, ← Expr.subst_wk, Inductive.indexType_subst] at hv
    simp only [Expr.subst_wk, var_wk] at hv
    exact hv
  · have hv := CtxWF.varLast (Γ := Γ ++ (E.get η).block.indexTele ls s ps) hok
    have e : (Expr.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
        fun index => .var ⟨n + index.val, by omega⟩ : Expr ζ 0 (n + ι.nindices s)).wk =
        .ind η s ls (fun p => (ps p).wkN (ι.nindices s + 1)) fun i => .var (Fin.natAdd n i.castSucc) := by
      have e1 : (Expr.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
          fun index => .var ⟨n + index.val, by omega⟩ : Expr ζ 0 (n + ι.nindices s)).wk =
          .ind η s ls (fun p => ((ps p).wkN (ι.nindices s)).wk)
            fun i => (Expr.var (Fin.natAdd n i) : Expr ζ 0 (n + ι.nindices s)).wk := rfl
      rw [e1]
      simp only [var_wk]
      rfl
    rw [e] at hv
    exact hv

/-- The body of the recursor is typed. -/
theorem RecArgs.body (hE : EnvWF E) (h : RecArgs E Γ η ls l ps ms mins) (s : Fin ι.nsorts) :
    E[Γ ++ recTele E η ls ps s] ⊢ recBody η ls l ps ms mins s : recType ms s := by
  obtain ⟨-, hi, hm⟩ := h.vars hE s
  have hms : ∀ t, E[Γ ++ recTele E η ls ps s] ⊢ (ms t).wkN (ι.nindices s + 1) :
      (E.get η).block.motiveType η ls (fun p => (ps p).wkN (ι.nindices s + 1)) l t := fun t => by
    have := (h.hms t).wkN (k := ι.nindices s + 1) (Δ := recTele E η ls ps s)
    rwa [Inductive.motiveType_wkN] at this
  refine Defeq.recrDF h.al (fun p => ?_) hms (fun t c => ?_) hi hm
    (Inductive.motiveResult_congr (hms s) hi hm)
  · have := (h.hps p).wkN (k := ι.nindices s + 1) (Δ := recTele E η ls ps s)
    rwa [Inductive.paramType_wkN] at this
  · have := (h.hmins t c).wkN (k := ι.nindices s + 1) (Δ := recTele E η ls ps s)
    rwa [Inductive.caseFnType_wkN] at this

/-- The recursor as a function is typed. -/
theorem RecArgs.fn (hE : EnvWF E) (h : RecArgs E Γ η ls l ps ms mins) (s : Fin ι.nsorts) :
    E[Γ] ⊢ recFn E η ls l ps ms mins s : (recTele E η ls ps s).pi (recType ms s) :=
  Ctx.lam_congr (h.vars hE s).1 (h.body hE s)

/-- **The recursor as a function, at typed arguments, is the recursor**, in any context. -/
theorem RecArgs.beta (hE : EnvWF E) (h : RecArgs E Γ η ls l ps ms mins) {m : Nat} {Δ : Ctx ζ 0 0 m}
    {τ : Subst ζ 0 n m} (hτ : SubstWF E Γ Δ τ) {s : Fin ι.nsorts} {is : Fin (ι.nindices s) → Expr ζ 0 m}
    {maj : Expr ζ 0 m}
    (his : ∀ i, E[Δ] ⊢ is i : (E.get η).block.indexType ls s (fun p => (ps p).subst τ) is i)
    (hmaj : E[Δ] ⊢ maj : .ind η s ls (fun p => (ps p).subst τ) is) :
    ∃ T, E[Δ] ⊢ ((recFn E η ls l ps ms mins s).subst τ).apps (ixMaj is maj) ≡
      .recr η s ls l (fun p => (ps p).subst τ) (fun t => (ms t).subst τ) (fun t c => (mins t c).subst τ)
        is maj : T := by
  have hb := lam_apps (h.vars hE s).1 (h.body hE s) (substWF_motive hτ his hmaj)
  have e : (recBody η ls l ps ms mins s).subst (Fin.append τ (ixMaj is maj)) =
      .recr η s ls l (fun p => (ps p).subst τ) (fun t => (ms t).subst τ) (fun t c => (mins t c).subst τ)
        is maj := by
    have ev : ∀ j : Fin (ι.nindices s + 1),
        (Expr.var (Fin.natAdd n j) : Expr ζ 0 (n + (ι.nindices s + 1))).subst
          (Fin.append τ (ixMaj is maj)) = ixMaj is maj j :=
      fun j => Fin.append_right (α := Expr ζ 0 m) τ _ j
    show Expr.recr η s ls l _ _ _ _ _ = _
    congr 1
    · funext p; exact Expr.wkN_subst_append _ _ _
    · funext t; exact Expr.wkN_subst_append _ _ _
    · funext t c; exact Expr.wkN_subst_append _ _ _
    · funext i; exact (ev i.castSucc).trans (Fin.snoc_castSucc (α := fun _ => Expr ζ 0 m) _ _ i)
    · exact (ev (Fin.last _)).trans (Fin.snoc_last (α := fun _ => Expr ζ 0 m) _ _)
  rw [e] at hb
  exact ⟨_, hb⟩

end recFn


/-! ## The measure of a recursor -/

section measure

variable {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
  {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}

/-- **The measure of a recursor.** Member `i` of the fixpoint is the recursor of the sort `so i`; the
measure depends on all variables of the context, and it reads the indices and the major premise. -/
def recLab (E : Env ζ) (Γ : Ctx ζ 0 0 n) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (so : Nat → Fin ι.nsorts) : StrLab ζ where
  η := η
  ls := ls
  k i := n + (ι.nindices (so i) + 1)
  Θ i := Γ ++ recTele E η ls ps (so i)
  so := so
  par i p := (ps p).wkN (ι.nindices (so i) + 1)
  ix _ j := .var (Fin.natAdd n j.castSucc)
  maj i := .var (Fin.natAdd n (Fin.last (ι.nindices (so i))))

theorem append_ixMaj {k m : Nat} (τ : Subst ζ 0 n m) (is : Fin k → Expr ζ 0 m) (maj : Expr ζ 0 m) :
    (∀ i : Fin k, (Expr.var (Fin.natAdd n i.castSucc) : Expr ζ 0 (n + (k + 1))).subst
      (Fin.append τ (ixMaj is maj)) = is i) ∧
    (Expr.var (Fin.natAdd n (Fin.last k)) : Expr ζ 0 (n + (k + 1))).subst
      (Fin.append τ (ixMaj is maj)) = maj :=
  -- both parts read the appended family
  ⟨fun i => (Fin.append_right (α := Expr ζ 0 m) τ _ i.castSucc).trans
      (Fin.snoc_castSucc (α := fun _ => Expr ζ 0 m) _ _ i),
    (Fin.append_right (α := Expr ζ 0 m) τ _ (Fin.last k)).trans
      (Fin.snoc_last (α := fun _ => Expr ζ 0 m) _ _)⟩

/-- **A call of a recursor at a structurally smaller element is accepted.** -/
theorem dcG_recr (hE : EnvWF E) (h : RecArgs E Γ η ls l ps ms mins) (so : Nat → Fin ι.nsorts) {m : Nat}
    {Δ : Ctx ζ 0 0 m} {G : Guards ζ m} {τ : Subst ζ 0 n m} (hτ : SubstWF E Γ Δ τ) (i j N : Nat)
    {is' : Fin (ι.nindices (so i)) → Expr ζ 0 m} {maj' : Expr ζ 0 m}
    {is : Fin (ι.nindices (so j)) → Expr ζ 0 m} {maj : Expr ζ 0 m}
    (his' : ∀ x, E[Δ] ⊢ is' x : (E.get η).block.indexType ls (so i) (fun p => (ps p).subst τ) is' x)
    (hmaj' : E[Δ] ⊢ maj' : .ind η (so i) ls (fun p => (ps p).subst τ) is')
    (his : ∀ x, E[Δ] ⊢ is x : (E.get η).block.indexType ls (so j) (fun p => (ps p).subst τ) is x)
    (hmaj : E[Δ] ⊢ maj : .ind η (so j) ls (fun p => (ps p).subst τ) is)
    (hsub : SubT E Δ G η ls (fun p => (ps p).subst τ) (⟨so i, is'⟩, maj') (⟨so j, is⟩, maj)) :
    DcG E Δ G ⟨.str (recLab E Γ η ls ps so), i, N, List.ofFn τ, j, List.ofFn (ixMaj is maj)⟩
      (List.ofFn (ixMaj is' maj')) := by
  obtain ⟨hoki, hii, hmi⟩ := h.vars hE (so i)
  obtain ⟨hokj, hij, hmj⟩ := h.vars hE (so j)
  have hp : ∀ (s : Fin ι.nsorts) (is : Fin (ι.nindices s) → Expr ζ 0 m) (maj : Expr ζ 0 m) p,
      ((ps p).wkN (ι.nindices s + 1)).subst (Fin.append τ (ixMaj is maj)) = (ps p).subst τ :=
    fun s is maj p => Expr.wkN_subst_append _ _ _
  refine .str (recLab E Γ η ls ps so) i j N _ _ _ (Fin.append τ (ixMaj is' maj'))
    (Fin.append τ (ixMaj is maj)) (List.ofFn_fin_append _ _) (List.ofFn_fin_append _ _) hoki hokj
    (substWF_motive hτ his' hmaj') (substWF_motive hτ his hmaj) (fun p => ⟨_, (h.hps p).wkN⟩)
    (fun x => ⟨_, hii x⟩) ⟨_, hmi⟩ (fun p => ⟨_, (h.hps p).wkN⟩) (fun x => ⟨_, hij x⟩) ⟨_, hmj⟩
    (fun p => ?_) ?_
  · exact (congrArg₂ (CvG E Δ G) (hp (so i) is' maj' p) (hp (so j) is maj p)).mpr
      (.defeq ((h.hps p).substitution hτ))
  · have key : SubT E Δ G η ls
        (fun p => ((ps p).wkN (ι.nindices (so j) + 1)).subst (Fin.append τ (ixMaj is maj)))
        (⟨so i, fun x => (Expr.var (Fin.natAdd n x.castSucc) : Expr ζ 0 (n + (ι.nindices (so i) + 1))).subst
            (Fin.append τ (ixMaj is' maj'))⟩,
          (Expr.var (Fin.natAdd n (Fin.last (ι.nindices (so i)))) :
            Expr ζ 0 (n + (ι.nindices (so i) + 1))).subst (Fin.append τ (ixMaj is' maj')))
        (⟨so j, fun x => (Expr.var (Fin.natAdd n x.castSucc) : Expr ζ 0 (n + (ι.nindices (so j) + 1))).subst
            (Fin.append τ (ixMaj is maj))⟩,
          (Expr.var (Fin.natAdd n (Fin.last (ι.nindices (so j)))) :
            Expr ζ 0 (n + (ι.nindices (so j) + 1))).subst (Fin.append τ (ixMaj is maj))) := by
      rw [funext (hp (so j) is maj), funext (append_ixMaj τ is' maj').1, (append_ixMaj τ is' maj').2,
        funext (append_ixMaj τ is maj).1, (append_ixMaj τ is maj).2]
      exact hsub
    exact key

end measure

/-! ## The emitted fixpoint -/

section fix

variable {m n : Nat} {C : Cx ζ (Lab ζ) m n} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
  {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}

/-- The context of the body of member `i` of the fixpoint of a recursor. -/
def recCx (E : Env ζ) (C : Cx ζ (Lab ζ) m n) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (so : Nat → Fin ι.nsorts) {Ns : Nat} (f : Fin Ns → Expr ζ 0 m)
    (i : Fin Ns) : Cx ζ (Lab ζ) (m + Ns + (ι.nindices (so i) + 1)) (n + (ι.nindices (so i) + 1)) :=
  C.fixBody (.str (recLab E C.Γ η ls ps so)) (List.ofFn fun v => .var v) f
    (fun i => ι.nindices (so i) + 1) (fun i => recTele E η ls ps (so i)) i

/-- The context of the branch of the constructor `c` in member `i`. -/
def recBr (E : Env ζ) (N : Names ζ) (C : Cx ζ (Lab ζ) m n) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) (so : Nat → Fin ι.nsorts)
    {Ns : Nat} (f : Fin Ns → Expr ζ 0 m) (i : Fin Ns) (c : Fin (ι.nctors (so i))) :=
  (recCx E C η ls ps so f i).branch E η (so i) c ls (fun p => (ps p).wkN (ι.nindices (so i) + 1))
    (fun x => .var (Fin.natAdd n x.castSucc)) (.var (Fin.natAdd n (Fin.last (ι.nindices (so i)))))
    (N.ctor η (so i).val c.val).order

/-- **The fixpoint of a recursor block is an erasure of the recursor.** The members are the recursors of the
sorts `so i`. The premise `hb` on the branch of a constructor: an erasure of the minor premise at the fields and
the induction hypotheses, that is, of the right side of the computation rule; the calls in it are accepted by
`dcG_recr`. No unfolding equation is a premise. -/
theorem erG_recr {ρ : NaturalModel.SetModel.Real.RParams} {N : Names ζ} {A : AllowG ζ} (hE : EnvWF E)
    (h : RecArgs E C.Γ η ls l ps ms mins) (hl : l.eval ν0 ≠ 0) (hA : A.cas η (zpat ls)) {Ns : Nat}
    (so : Nat → Fin ι.nsorts) (f : Fin Ns → Expr ζ 0 m)
    (hf : ∀ i, (f i).subst C.s = recFn E η ls l ps ms mins (so i))
    -- the inductive types are data at this instance
    (hd : ∀ i : Fin Ns, pfL2 E (C.Γ ++ recTele E η ls ps (so i))
      (.var (Fin.natAdd n (Fin.last (ι.nindices (so i))))) = false)
    (ra : Fin Ns → Nat) (hra : ∀ i, ra i < ι.nindices (so i) + 1)
    (iid : Fin Ns → InductiveId) (np : Fin Ns → Nat) (brs : Fin Ns → List (List BinderName × LBTerm))
    (nms : (i : Fin Ns) → Fin (ι.nctors (so i)) → List BinderName)
    (tb : (i : Fin Ns) → Fin (ι.nctors (so i)) → LBTerm)
    (hid : ∀ (i : Fin Ns) (c : Fin (ι.nctors (so i))),
      (N.ctor η (so i).val c.val).ind = iid i ∧ (N.ctor η (so i).val c.val).npars = np i)
    (hbr : ∀ i c, (brs i)[(N.ctor η (so i).val c.val).tag]? = some (nms i c, tb i c))
    (hbr' : ∀ i, ∀ br ∈ brs i, ∃ c, br = (nms i c, tb i c))
    (hlen : ∀ i c, (nms i c).length = (N.ctor η (so i).val c.val).order.length)
    (hb : ∀ i c, ∃ e', CvG E (recBr E N C η ls ps so f i c).Γ (recBr E N C η ls ps so f i c).eqs
        (branchRhs E η (so i) c ls l (fun p => (ps p).wkN (ι.nindices (so i) + 1))
          (fun t => (ms t).wkN (ι.nindices (so i) + 1))
          (fun t c => (mins t c).wkN (ι.nindices (so i) + 1)))
        (e'.subst (recBr E N C η ls ps so f i c).s) ∧
      ErG E (genSys E ρ N A) (recBr E N C η ls ps so f i c) e' (tb i c)) (i₀ : Fin Ns) :
    ErG E (genSys E ρ N A) C (f i₀) (.fix (List.ofFn fun i =>
      ⟨.anon, lams (ι.nindices (so i) + 1) (.case (iid i, np i) (.bvar 0) (brs i)), ra i⟩) i₀.val) := by
  -- the body of member `i` and its typing
  have hbeta : ∀ i, E[C.Γ ++ recTele E η ls ps (so i)] ⊢
      (recFn E η ls l ps ms mins (so i)).applyBound (ι.nindices (so i) + 1) ≡
        recBody η ls l ps ms mins (so i) : recType ms (so i) :=
    fun i => lam_applyBound _ (h.vars hE (so i)).1 (h.body hE (so i))
  have hty : ∀ s, E[C.Γ ++ recTele E η ls ps s] ⊢ recType ms s : .sort l := fun s => by
    obtain ⟨-, hi, hm⟩ := h.vars hE s
    have := (h.hms s).wkN (k := ι.nindices s + 1) (Δ := recTele E η ls ps s)
    rw [Inductive.motiveType_wkN] at this
    exact Inductive.motiveResult_congr this hi hm
  have hpf : ∀ i, pfL2 E (C.Γ ++ recTele E η ls ps (so i))
      ((recFn E η ls l ps ms mins (so i)).applyBound (ι.nindices (so i) + 1)) = false := fun i => by
    refine Bool.eq_false_iff.2 fun hp => hl ?_
    exact (pfL2_ok hE _ _ _ _ (h.vars hE (so i)).1 (hbeta i).left (hty (so i))).1 hp
  have hsub : ∀ i, ((((f i).wkN Ns).applyBound (ι.nindices (so i) + 1)).subst
      (recCx E C η ls ps so f i).s) =
      (recFn E η ls l ps ms mins (so i)).applyBound (ι.nindices (so i) + 1) := fun i => by
    rw [← hf i]
    exact fixBody_subst C _ _ f _ _ i
  refine .fix i₀ f (fun i => ι.nindices (so i) + 1) ra (fun i => recTele E η ls ps (so i))
    (fun i => recType ms (so i)) (.str (recLab E C.Γ η ls ps so)) (List.ofFn fun v => .var v)
    (fun i => .case (iid i, np i) (.bvar 0) (brs i)) (fun i => ?_) (fun i => ?_) (fun p hp => ?_) hra
    fun i => ?_
  · rw [hf i]; exact h.fn hE (so i)
  · rw [hf i]; exact hpf i
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨_, h.ctx.var v⟩
  · obtain ⟨hok, hi, hm⟩ := h.vars hE (so i)
    have hmsub : (Expr.var (Fin.natAdd (m + Ns) (Fin.last (ι.nindices (so i)))) :
        Expr ζ 0 (m + Ns + (ι.nindices (so i) + 1))).subst (recCx E C η ls ps so f i).s =
        .var (Fin.natAdd n (Fin.last (ι.nindices (so i)))) :=
      Fin.append_right (α := Expr ζ 0 (n + (ι.nindices (so i) + 1))) _
        (fun a => .var (Fin.natAdd n a)) (Fin.last (ι.nindices (so i)))
    refine .cas (maj := .var (Fin.natAdd (m + Ns) (Fin.last (ι.nindices (so i))))) η (so i) ls
      (fun p => (ps p).wkN (ι.nindices (so i) + 1)) (fun x => .var (Fin.natAdd n x.castSucc)) (iid i)
      (np i) (.bvar 0) (brs i) (nms i) (tb i) hA ?_ ?_ ?_ (hid i) (hbr i) (hbr' i) (hlen i) ?_ fun c => ?_
    · exact (congrArg _ (hsub i)).trans (hpf i)
    · exact (congrArg _ hmsub).trans (hd i)
    · exact hmsub ▸ hm
    · have := ErG.var (E := E) (X := genSys E ρ N A) (C := recCx E C η ls ps so f i)
        (Fin.natAdd (m + Ns) (Fin.last (ι.nindices (so i))))
        (Fin.append_right (α := Option (Mark ζ (Lab ζ) (n + (ι.nindices (so i) + 1)))) _ (fun _ => none)
          (Fin.last (ι.nindices (so i))))
      have e0 : m + Ns + (ι.nindices (so i) + 1) - 1 -
          (Fin.natAdd (m + Ns) (Fin.last (ι.nindices (so i)))).val = 0 := by
        simp only [Fin.val_natAdd, Fin.val_last]; omega
      rwa [e0] at this
    · obtain ⟨e', hc, he⟩ := hb i c
      have hbc : (recCx E C η ls ps so f i).branch E η (so i) c ls
          (fun p => (ps p).wkN (ι.nindices (so i) + 1)) (fun x => .var (Fin.natAdd n x.castSucc))
          ((Expr.var (Fin.natAdd (m + Ns) (Fin.last (ι.nindices (so i)))) :
            Expr ζ 0 (m + Ns + (ι.nindices (so i) + 1))).subst (recCx E C η ls ps so f i).s)
          (N.ctor η (so i).val c.val).order = recBr E N C η ls ps so f i c := by
        rw [hmsub]; rfl
      refine hbc ▸ ErG.conv (e' := e') ?_ he
      show CvG E _ _ _ _
      refine .trans ?_ hc
      have hs := branch_subst (E := E) (recCx E C η ls ps so f i) η (so i) c ls
        (fun p => (ps p).wkN (ι.nindices (so i) + 1)) (fun x => .var (Fin.natAdd n x.castSucc))
        (.var (Fin.natAdd n (Fin.last (ι.nindices (so i))))) (N.ctor η (so i).val c.val).order
        (((f i).wkN Ns).applyBound (ι.nindices (so i) + 1))
      refine (congrArg (fun x => CvG E (recBr E N C η ls ps so f i c).Γ
        (recBr E N C η ls ps so f i c).eqs x _) (hs.trans (congrArg _ (hsub i)))).mpr ?_
      refine .trans (.defeq (wk2_typed (hbeta i))) ?_
      exact (cvG_branch hE hok (h.body hE (so i)) c _).1

end fix


/-! ## The recursive fields are smaller -/

section field

variable {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}

/-- The first part of a typed substitution of a longer context. -/
theorem substWF_left {a m k : Nat} {Γ₀ : Ctx ζ 0 0 a} {Δ : Ctx ζ 0 0 m} {Θ : Ctx ζ 0 a (a + k)}
    {σ : Subst ζ 0 a m} {xs : Fin k → Expr ζ 0 m} (h : SubstWF E (Γ₀ ++ Θ) Δ (Fin.append σ xs)) :
    SubstWF E Γ₀ Δ σ := fun v => by
  have hv := h (Fin.castAdd k v)
  rw [Ctx.get_append, Expr.wkN_subst_append] at hv
  rwa [show Fin.append σ xs (Fin.castAdd k v) = σ v from Fin.append_left (α := Expr ζ 0 m) σ xs v] at hv

/-- **A recursive field of the constructor `c` is smaller than the scrutinee**, in the branch of `c` and in
every context below it (`τ`), also when the field is a function and is applied to arguments `ts`. The guards
of the branch are the only link between the scrutinee and the field. -/
theorem subT_field (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts} (c : Fin (ι.nctors s))
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hd : ∀ l, E[Γ] ⊢ .ind η s ls ps is : .sort l → l.eval ν0 ≠ 0)
    {G : Guards ζ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)} {p : Nat} {Δ : Ctx ζ 0 0 p}
    {τ : Subst ζ 0 (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) p}
    (hτ : SubstWF E (Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps) Δ τ)
    (f : Fin (ι.ctors s c).nrecFields) (ts : Fin ((ι.ctors s c).recursiveArity f) → Expr ζ 0 p)
    (hts : SubstWF E (((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele ++
      (((E.get η).block.ctors s c).recursive f).tele){ls}) Δ
      (Fin.append (Fin.append (fun q => (wkF s c (ps q)).subst τ)
        fun x => ((ι.ctors s c).fieldOrdinary x).subst τ) ts)) :
    SubT E Δ (((wkF s c maj, fieldNode η s c ls ps) :: (indexGuards E η s c ls ps is ++ G)).map
        fun q => (q.1.subst τ, q.2.subst τ)) η ls (fun q => (wkF s c (ps q)).subst τ)
      (⟨(ι.ctors s c).recursiveTarget f, fun i =>
          (((((E.get η).block.ctors s c).recursive f).indices i){ls}).subst
            (Fin.append (Fin.append (fun q => (wkF s c (ps q)).subst τ)
              fun x => ((ι.ctors s c).fieldOrdinary x).subst τ) ts)⟩,
        (((ι.ctors s c).fieldRecursive f).subst τ).apps ts)
      (⟨s, fun i => (wkF s c (is i)).subst τ⟩, (wkF s c maj).subst τ) := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  obtain ⟨li, hli⟩ := hmaj.regular
  obtain ⟨hps, his⟩ := Defeq.ind_typed hE hli
  have hps' := fun q => CtorWF.fieldParams ((E.get η).block.ctors s c) q hps
  have hfo := fun x => (hB.ctors s c).fieldOrdinary (η := η) (Γ := Γ) (ls := ls) x hps
  have hfr := fun x => (hB.ctors s c).fieldRecursive (η := η) (ls := ls) x hΓ hps
  have hnode := Defeq.ctor_congr hB hps' hfo hfr
  have hmaj' : E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ wkF s c maj :
      wkF s c (.ind η s ls ps is) := wk2_typed hmaj
  -- the sort of the constructor is that of the scrutinee
  obtain ⟨lt, hlt⟩ := hnode.regular
  have hlt0 : lt.eval ν0 ≠ 0 := by
    have hok : E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ ok :=
      TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
    obtain ⟨_, _, _, _, h1⟩ := Defeq.ind_inv hlt
    obtain ⟨_, _, _, _, h2⟩ := Defeq.ind_inv hli
    rw [TypeEq.sort_inj hE hok h1]
    have h3 := hd li hli
    rwa [TypeEq.sort_inj hE hΓ h2] at h3
  refine .step (y := (⟨s, fun i => (wkF s c (is i)).subst τ⟩, (wkF s c maj).subst τ)) c
    (fun x => ((ι.ctors s c).fieldOrdinary x).subst τ) (fun x => ((ι.ctors s c).fieldRecursive x).subst τ)
    f ts _ lt (hnode.substitution hτ) (hlt.substitution hτ) hlt0 ?_ ?_ hts fun i => ?_
  · exact CvG.substitution hτ (.guard (List.mem_cons_self ..) ⟨_, hmaj'⟩ ⟨_, hnode⟩)
  · rw [Ctx.instL_append] at hts
    exact substWF_left hts
  · have hg : CvG E _ ((wkF s c maj, fieldNode η s c ls ps) :: (indexGuards E η s c ls ps is ++ G))
        (wkF s c (is i)) (fieldIndex E η s c ls ps i) :=
      .guard (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
        ⟨_, wk2_typed (his i)⟩ ⟨_, (hB.ctors s c).targetIndex_congr hB.params i hps' hfo⟩
    have := hg.substitution hτ
    rwa [show (fieldIndex E η s c ls ps i).subst τ = _ from Ctor.targetIndex_subst ..] at this

end field

end NaturalModel.E4.Gen
