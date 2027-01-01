import NaturalModel.Er.Gen.WalkSound
import NaturalModel.Er.Gen.WfMeas
import NaturalModel.Er.Gen.NameFam
import NaturalModel.Adeq.AlphaSim
import EraseProof.Oracle.Sound
import NaturalModel.EraseSim.Terms

/-!
# The steps of the walk, without branches and recursors

`WEnv`: what the soundness of the walk reads from the environment, the names and the kept heads. `Snd rec`: the walk
`rec` is sound. The lemmas `*_snd` say that the steps of `walkStep` are sound if `rec` is.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an anL anB anL_eq an_mkApps)

variable {ζ : Sigs}

/-- The names of the emitted program are those that the eraser computes from the Lean names. -/
structure NamesOfG (P : List ConstantInfo) (B : Binds ζ) (N : Names ζ) : Prop where
  cst : ∀ {c : Name} {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)},
    B c = some (.const η) → ∀ p, N.cst η p = toKername c
  ctor : ∀ {c : Name} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {k : Fin (ι.nctors s)} {order : List Nat} {cv : ConstructorVal} {iv : InductiveVal},
    B c = some (.ctor η s k order) → findDecl P c = some (.ctorInfo cv) →
    findDecl P cv.induct = some (.inductInfo iv) →
    N.ctor η s.val k.val = ⟨WCtx.iid iv, cv.cidx, cv.numParams, (List.range order.length).map order.idxOf⟩

/-- The member `i` of the block `r` of the kernel is the one that the walk calls `m`. -/
structure SelfMem (B : Binds ζ) (r : Rc ζ) (i : Nat) (m : SelfM) : Prop where
  lt : i < r.Ns
  head : B m.f = some (.const (r.η i))
  k : r.K i = m.k
  j : (r.j i).val = m.j

/-- The block `r` of recursive definitions of the kernel is the one that the walk calls `sw`. -/
structure SelfRc (E : Env ζ) (B : Binds ζ) {lps : List Name} (us : Fin lps.length → Metalean.Level 0) (sw : SelfW)
    (r : Rc ζ) : Prop where
  stat : r.OK E
  lvl : ∀ vs l, isParams vs lps = true → TrLevels lps vs r.nl = some l → (fun i => (l i){us}) = r.lsf
  mem : ∀ i m, sw[i]? = some m → SelfMem B r i m
  meas : ∀ i m, sw[i]? = some m → MeasOK E B us r.Ns (r.K i) m r.wf

theorem mem?_some : ∀ {sw : SelfW} {c : Name} {i : Nat} {m : SelfM}, sw.mem? c = some (i, m) → sw[i]? = some m ∧ m.f = c
  | .nil, _, _, _, h => by simp [SelfW.mem?] at h
  | m' :: ms, c, i, m, h => by
    unfold SelfW.mem? at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hf⟩
    · obtain ⟨⟨i', m''⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact mem?_some (sw := ms) h1

theorem mem?_none : ∀ {sw : SelfW} {c : Name}, sw.mem? c = none ↔ ∀ m ∈ sw, m.f ≠ c
  | .nil, _ => by simp [SelfW.mem?]
  | m' :: ms, c => by
    unfold SelfW.mem?
    split
    · rename_i hf; simp [hf]
    · rename_i hf
      rw [Option.map_eq_none_iff, mem?_none (sw := ms)]
      simp [hf]

/-- The walk knows the constant as a member of the block. -/
def WCtx.IsSelf (w : WCtx) (c : Name) : Prop := ∃ sw, w.self = some sw ∧ ∃ m ∈ sw, m.f = c

/-- **If the program declares `Eq`, then it is the equality of the kernel.** This is true of every Lean program: `Eq` is
declared in the prelude. -/
def EqOK (E : Env ζ) (B : Binds ζ) : Prop :=
  B ``Eq ≠ none → ∃ η : Head ζ (.inductive Metalean.Eq.sig), B ``Eq = some (.ind η 0) ∧ (E.get η).block = Metalean.Eq.block

/-- **What the walk reads from outside**: the environment, the names, the pattern of the level arguments `us`, and the
kept heads. `Old`: the constants that may occur. `R`: the recursive definition below which the walk is. -/
structure WEnv (E : Env ζ) (P : List ConstantInfo) (B : Binds ζ) (R : Option (Rc ζ)) (N : Names ζ) (A : AllowG ζ) (w : WCtx)
    (us : Fin w.lps.length → Metalean.Level 0) (Old : Name → Prop) : Prop where
  prog : ProgEnv P ζ E B
  wf : EnvWF E
  sub : SubEnv w.decls P
  names : NamesOfG P B N
  pat : ∀ i, w.p.getD i.val false = zpat us i
  cst : ∀ {c : Name} {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)} {z : ZPat nl},
    B c = some (.const η) → Old c → ¬ w.IsSelf c → (c, List.ofFn z) ∈ w.S → A.const η z
  ctor : ∀ {ι : IndSig} {η : Head ζ (.inductive ι)} {z : ZPat ι.nlevels}, DeclaredBlock w.lenv N η true → A.ctor η z
  cas : ∀ {ι : IndSig} {η : Head ζ (.inductive ι)} {z : ZPat ι.nlevels}, DeclaredBlock w.lenv N η false → A.cas η z
  quot : ∀ {η : Head ζ .quot}, A.quot η
  self : ∀ sw, w.self = some sw → ∃ r, R = some r ∧ SelfRc E B us sw r
  /-- The value of an old constant mentions only old constants. -/
  old : ∀ {c : Name} {d : DefinitionVal}, Old c → ¬ w.IsSelf c → findConst w.decls c = some (.defnInfo d) → ConstsIn Old d.value
  eq : EqOK E B

variable {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx}
  {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}

/-- **The walk `rec` is sound.** -/
def Snd (E : Env ζ) (B : Binds ζ) (R : Option (Rc ζ)) (ρ : RParams) (N : Names ζ) (A : AllowG ζ) (w : WCtx)
    (us : Fin w.lps.length → Metalean.Level 0) (Old : Name → Prop) (rec : WalkT) : Prop :=
  ∀ {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
    {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}, Node E B R us Γ₀ Δ₀ τ C ls xs k →
    ∀ {e : Expr} {t : Metalean.Expr ζ w.lps.length n₀} {tb : LBTerm}, ConstsIn Old e → TrM E B w.lps Γ₀ Δ₀ e t →
      (∃ T, E[Γ₀] ⊢ t : T) → rec ls xs k e tb = true → ErV E (genSys E ρ N A) C (tm us τ t) (an tb)

theorem cvIn_gen : CvIn E (genSys E ρ N A) := fun h => h

section

variable {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

theorem Node.typed (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {t : Metalean.Expr ζ w.lps.length n₀}
    (ht : ∃ T, E[Γ₀] ⊢ t : T) : Typed E C.Γ (tm us τ t) := by
  obtain ⟨T, ht⟩ := ht
  exact ⟨_, h.defeq ht⟩

/-- The answer of the level oracle at a node. -/
theorem level_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : ∃ T, E[Γ₀] ⊢ t : T) {u : Level}
    (hu : Pure.typeLevel ⟨w.decls⟩ oracleFuel ls e = .ok u) :
    pfL2 E C.Γ (tm us τ t) = true ↔ zAt w.lps w.p u = true := by
  obtain ⟨l, T, hl, hT, hs⟩ := Pure.typeLevel_sound W.prog W.wf W.sub h.ok₀ h.loc h.nobv he ht hu
  rw [zAt_iff W.pat hl]
  exact pfL2_ok W.wf _ _ _ _ h.wfC (h.defeq hT) (h.defeq hs)

theorem isData_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    (hd : w.isData ls e = true) : pfL2 E C.Γ (tm us τ t) = false := by
  unfold WCtx.isData at hd
  split at hd
  · rename_i u hu
    have := level_snd W h he ht hu
    rw [Bool.not_eq_true'] at hd
    rw [hd] at this
    simpa using this
  · cases hd

theorem isBox_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    (hb : w.isBox ls e = true) : (pfL2 E C.Γ (tm us τ t) || canonTy E C.Γ (tm us τ t)) = true := by
  unfold WCtx.isBox at hb
  rcases Bool.or_eq_true _ _ ▸ hb with hb | hb
  · split at hb
    · rename_i b hu
      subst hb
      obtain ⟨t', he', T, hT, hA⟩ := Pure.isErasable_sound W.prog W.wf W.sub h.ok₀ h.loc h.nobv he ht hu
      obtain ⟨U, hU⟩ := ht
      have hT' := OracleInfer.trM_retype W.wf h.ok₀ he he' hU hT
      rw [Bool.or_eq_true]
      rcases hA with hA | hA
      · exact .inr (canonTy_iff.2 ⟨h.wfC, _, h.defeq hT', IsArity.inst h.sub hA⟩)
      · exact .inl ((pfL2_ok W.wf _ _ _ .zero h.wfC (h.defeq hT') (h.defeq hA)).2 (by simp))
    · cases hb
  · split at hb
    · rename_i u hu
      rw [(level_snd W h he ht hu).2 hb]; rfl
    · cases hb

/-! ## The simple forms -/

theorem box_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (he : TrM E B w.lps Γ₀ Δ₀ e t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    (hb : w.isBox ls e = true) : ErV E (genSys E ρ N A) C (tm us τ t) .box :=
  ErV.box h.cover (isBox_snd W h he ht hb)

theorem fvar_snd (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {x : FVarId} {t : Metalean.Expr ζ w.lps.length n₀}
    (he : TrM E B w.lps Γ₀ Δ₀ (.fvar x) t) {i : Nat} {g : SlotTag} (hi : xs[i]? = some (some (x, g))) :
    ErV E (genSys E ρ N A) C (tm us τ t) (.bvar i) := by
  obtain ⟨v, t', hv, hf, hs, hm, -⟩ := h.scope i x g hi
  have := NaturalModel.EraseSim.trM_fvar_inv he
  rw [hf] at this
  cases this
  exact ErV.var hs hm hv

/-- **The tag of a term is right.** -/
theorem tagOf_snd (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {e : Expr} {t : Metalean.Expr ζ w.lps.length n₀}
    (he : TrM E B w.lps Γ₀ Δ₀ e t) : BaseOK E R C (tagOf xs e) (tm us τ t) := by
  unfold tagOf
  split
  · rename_i x
    split
    · rename_i y g hf
      obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
      have hy := List.find?_some hf
      simp only [beq_iff_eq] at hy
      subst hy
      obtain ⟨v, t', -, hf', -, -, hg⟩ := h.scope i y g (by rw [List.getElem?_eq_getElem hi, hxi])
      have := NaturalModel.EraseSim.trM_fvar_inv he
      rw [hf'] at this
      cases this
      exact hg.1
    · exact .inl rfl
  · exact .inl rfl

theorem lam_snd {rec : WalkT} (hr : Snd E B R ρ N A w us Old rec) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {x : Name}
    {D b : Expr} {bi : BinderInfo} {t : Metalean.Expr ζ w.lps.length n₀} (ho : ConstsIn Old b)
    (he : TrM E B w.lps Γ₀ Δ₀ (.lam x D b bi) t) (ht : ∃ T, E[Γ₀] ⊢ t : T) {tb : LBTerm} {na : BinderName}
    (hw : rec (⟨fv k, x, D, none⟩ :: ls) (some (fv k, ⟨.no, none⟩) :: xs) (k + 1) (b.instantiate1' (.fvar (fv k))) tb = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (an (.lambda na tb)) := by
  obtain ⟨D', b', rfl, hD, hb⟩ := Steps.trM_lam_inv he
  obtain ⟨T, ht⟩ := ht
  obtain ⟨U, hDt, hbt, -⟩ := ht.lam_inv
  exact ErV.lam h.cover (hr (h.push hD hDt) (Steps.ConstsIn_inst_fvar ho)
    (TrM.inst_fvar (h.fresh k (Nat.le_refl k)) hb) ⟨_, hbt⟩ hw)

theorem letE_snd {rec : WalkT} (hr : Snd E B R ρ N A w us Old rec) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {x : Name}
    {T v b : Expr} {nd : Bool} {t : Metalean.Expr ζ w.lps.length n₀} (hv : ConstsIn Old v) (hb : ConstsIn Old b)
    (he : TrM E B w.lps Γ₀ Δ₀ (.letE x T v b nd) t) (ht : ∃ T, E[Γ₀] ⊢ t : T) {va tb : LBTerm} {na : BinderName}
    (h₁ : rec ls xs k v va = true)
    (h₂ : rec (⟨fv k, x, T, some v⟩ :: ls) (some (fv k, ⟨tagOf xs v, none⟩) :: xs) (k + 1) (b.instantiate1' (.fvar (fv k))) tb = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (an (.letIn na va tb)) := by
  obtain ⟨T', v', b', rfl, hT, hv', hb'⟩ := Steps.trM_letE_inv he
  obtain ⟨U, hU⟩ := ht
  obtain ⟨R, -, hvT, hbR, -⟩ := hU.letE_inv
  rw [Metalean.Expr.inst_wk] at hbR
  have e : tm us τ (.letE T' v' b'.wk) = .letE (tm us τ T') (tm us τ v') (tm us τ b').wk := by
    show Metalean.Expr.letE _ _ ((b'.wk{us}).subst τ.lift) = _
    rw [← Metalean.Expr.wk_subst_lift]
    simp [Metalean.Expr.wk]
    exact ⟨rfl, rfl⟩
  rw [e]
  exact ErV.letE cvIn_gen h.cover ⟨_, h.defeq hbR⟩ (hr h hv hv' ⟨_, hvT⟩ h₁)
    (hr (h.pushLet hT hv' hvT (tagOf_snd h hv')) (Steps.ConstsIn_inst_fvar hb)
      (TrM.instN_fvar hb' (Steps.InstFV.zeroLet (h.fresh k (Nat.le_refl k)) _)) ⟨_, hbR⟩ h₂)

/-- One application. -/
theorem app_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {f a : Expr} {f' a' : Metalean.Expr ζ w.lps.length n₀}
    (ho : ConstsIn Old (.app f a)) (he : TrM E B w.lps Γ₀ Δ₀ (.app f a) (.app f' a'))
    (hf : TrM E B w.lps Γ₀ Δ₀ f f') (ha : TrM E B w.lps Γ₀ Δ₀ a a') (ht : ∃ T, E[Γ₀] ⊢ .app f' a' : T)
    {tf ta : LBTerm} (hd : w.isData ls (.app f a) = true) (h₁ : rec ls xs k f tf = true)
    (h₂ : rec ls xs k a ta = true) : ErV E (genSys E ρ N A) C (tm us τ (.app f' a')) (an (.app tf ta)) := by
  have hp := isData_snd W h he ht hd
  obtain ⟨T, ht⟩ := ht
  obtain ⟨_, _, hf', ha', -⟩ := ht.app_inv
  exact ErV.app hp (hr h ho.1 hf ⟨_, hf'⟩ h₁) (hr h ho.2 ha ⟨_, ha'⟩ h₂)

end

end NaturalModel.E4.Gen
