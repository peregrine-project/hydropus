import NaturalModel.Er.Gen.RecErase
import NaturalModel.Er.Gen.WalkProj

/-!
# The walk at a recursor

`recrD_snd`: the step `walkRecD` is sound. The minor premises are bound by `let`s (`walkLets_snd`); below them the emitted
fixpoint is an erasure of the recursor as a function (`erG_recr`, `recBranch_er`), and it is applied to the major premise.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an anB anB_eq)
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)

variable {ζ : Sigs}

section

variable {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx}
  {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}
  {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

/-- One more variable of the scope that no variable of the source stands for. -/
theorem Node.skip (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) (v : Metalean.Expr ζ 0 n) :
    Node E B R us Γ₀ Δ₀ τ (C.letv v) ls (none :: xs) k := by
  refine ⟨h.ok₀, h.loc, h.nobv, h.fresh, h.wfC, h.sub, by simp [h.len], fun i y g hy => ?_, h.cover.letv v, h.self.letv v⟩
  cases i with
  | zero => simp at hy
  | succ i =>
    simp only [List.getElem?_cons_succ] at hy
    obtain ⟨u, t, hu, ht, hs, hm, hg⟩ := h.scope i y g hy
    refine ⟨u.castSucc, t, by simp; omega, ht, ?_, ?_, hg.letv v⟩
    · exact (Subst.extend_castSucc ..).trans hs
    · exact (Fin.snoc_castSucc (α := fun _ => Option (Mark ζ (Lab ζ) n)) _ _ _).trans hm

/-- **The `let`s of the minor premises.** -/
theorem walkLets_snd {rec : WalkT} (hr : Snd E B R ρ N A w us Old rec) {body : List Slot → LBTerm → Bool}
    {T : Metalean.Expr ζ 0 n} (hT : Typed E C.Γ T) {Nf : Nat} {ms : List Expr} (hms : ms.length = Nf)
    {v : Fin Nf → Metalean.Expr ζ w.lps.length n₀}
    (hv : ∀ i (h : i < Nf), ∃ e, ms[i]? = some e ∧ ConstsIn Old e ∧ TrM E B w.lps Γ₀ Δ₀ e (v ⟨i, h⟩) ∧ ∃ T, E[Γ₀] ⊢ v ⟨i, h⟩ : T)
    (hb : ∀ xs' tb', Node E B R us Γ₀ Δ₀ τ (C.first (fun i => tm us τ (v i)) Nf (Nat.le_refl _)) ls xs' k →
      body xs' tb' = true → ErV E (genSys E ρ N A) (C.first (fun i => tm us τ (v i)) Nf (Nat.le_refl _)) T (an tb')) :
    ∀ (r i : Nat) (hi : i ≤ Nf) (_ : i + r = Nf) (xs : List Slot) (tb : LBTerm),
      Node E B R us Γ₀ Δ₀ τ (C.first (fun i => tm us τ (v i)) i hi) ls xs k → walkLets rec ls k body xs (ms.drop i) tb = true →
      ErV E (genSys E ρ N A) (C.first (fun i => tm us τ (v i)) i hi) T (an tb) := by
  intro r
  induction r with
  | zero =>
    intro i hi hir xs tb h hw
    obtain rfl : i = Nf := by omega
    rw [List.drop_eq_nil_of_le (by omega)] at hw
    exact hb xs tb h (by simpa [walkLets] using hw)
  | succ r ih =>
    intro i hi hir xs tb h hw
    have hiN : i < Nf := by omega
    obtain ⟨e, he, ho, htr, hty⟩ := hv i hiN
    rw [List.drop_eq_getElem_cons (by omega), (List.getElem?_eq_some_iff.1 he).2] at hw
    cases tb with
    | letIn na tm' tb' =>
      simp only [walkLets, Bool.and_eq_true] at hw
      have h₁ := hr h ho htr hty hw.1
      have h' := h.skip (tm us τ (v ⟨i, hiN⟩))
      have es := Cx.first_succ C (fun i => tm us τ (v i)) i hiN
      rw [← es] at h'
      have h₂ := ih (i + 1) hiN (by omega) (none :: xs) tb' h' hw.2
      rw [es] at h₂
      obtain ⟨Tv, hTv⟩ := h.typed hty
      obtain ⟨U, hU⟩ := hT
      obtain ⟨u, hu⟩ := hTv.regular
      obtain ⟨l, hl⟩ := hU.regular
      refine (ErV.letE (A := Tv) cvIn_gen h.cover ⟨U, hU⟩ h₁ h₂).conv cvIn_gen h.cover (.symm (.defeq (T := U) ?_))
      have z := Defeq.zeta (e' := T.wk) hu hTv hl (by rw [Metalean.Expr.inst_wk]; exact hU)
      rwa [Metalean.Expr.inst_wk] at z
    | _ => simp [walkLets] at hw

theorem wrapCase_range {ι : IndSig} (I : Metalean.Inductive ζ ι) (η : Head ζ (.inductive ι)) {ℓ n : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n) (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) (e : Metalean.Expr ζ ℓ n) :
    Metalean.Frontend.wrapCase I η ls ps ms t c (List.range ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields)) e =
      .ok e := by
  unfold Metalean.Frontend.wrapCase
  dsimp only
  rw [ite_eq_left (by unfold Metalean.Frontend.isIdentityOrder; exact beq_iff_eq.mpr rfl)]
  rfl

theorem apps_one {n k : Nat} (hk : k = 0) (e : Metalean.Expr ζ 0 n) (xs : Fin (k + 1) → Metalean.Expr ζ 0 n) :
    e.apps xs = .app e (xs (Fin.last k)) := by
  subst hk
  rw [ML.Expr.apps_succ]
  exact apps0 rfl _ _

/-- The emitted fixpoint in the form of `erG_recr`. -/
theorem recFixG_eq {ι : IndSig} {Is : Fin ι.nsorts → InductiveVal} {Nm np : Nat} {minors : List RecMinor}
    {s : Fin ι.nsorts} (hni : ∀ t, ι.nindices t = 0) {so : Nat → Fin ι.nsorts} (hso : ∀ t : Fin ι.nsorts, so t.val = t) :
    recFixG Nm np (List.ofFn Is) minors s.val = .fix (List.ofFn fun i : Fin ι.nsorts =>
      ⟨.anon, SK.GP.lams (ι.nindices (so i) + 1) (.case (WCtx.iid (Is (so i)), np) (.bvar 0)
        ((List.range (Is (so i)).ctors.length).map fun c => recAltG Nm ι.nsorts (recOff (List.ofFn Is) (so i).val + c)
          (minors.getD (recOff (List.ofFn Is) (so i).val + c) default))), 0⟩) s.val := by
  unfold recFixG
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < ι.nsorts := by simpa using h2
  simp only [List.getElem_ofFn, List.length_ofFn, Fin.getElem_fin, hso ⟨i, hi⟩, hni]
  rfl

/-- **A recursor with all its arguments**, on data without indices. -/
theorem recrD_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name} {vs : List Level} {as : List Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : ∀ a ∈ as, ConstsIn Old a)
    (he : TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const c vs) as.toArray) t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    {r : RecursorVal} (hcr : findConst w.decls c = some (.recInfo r))
    (hl : as.length = r.numParams + r.numMotives + r.numMinors + r.numIndices + 1) {tb : LBTerm}
    (hw : walkRecD w rec r ls xs k (mkAppN (.const c vs) as.toArray) as tb = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  unfold walkRecD at hw
  split at hw
  case h_2 => cases hw
  rename_i ivs minors j mj hrd hmj
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨hnm, hni⟩, hfl⟩, hde⟩, hdm⟩, hdb⟩, hwl⟩ := hw
  have hcr' : findDecl w.decls c = some (.recInfo r) := hcr
  obtain rfl : r.name = c := (findDecl_eq_some hcr').2
  obtain ⟨ι, η, s, Is, orders, S⟩ := recData_spec W.prog W.sub hcr' hrd hnm
    (fun mi hmi => by simpa [fieldsLast] using hfl mi hmi)
  have noix : ∀ t, ι.nindices t = 0 := fun t => by
    rw [S.nix]; exact hni _ (by rw [S.inds]; exact List.mem_ofFn.mpr ⟨t, rfl⟩)
  have hbO : ∀ t c, (((List.ofFn fun t => List.ofFn fun c => orders t c))[t.val]?.bind (·[c.val]?)) = some (orders t c) := by
    intro t c; simp
  have hlen : as.length = ι.recrEnd s := by
    rw [hl]
    obtain ⟨ι', η', s', os', hB', h1⟩ := EraseProof.ProgEnv.lookup_recr W.prog (OracleWhnf.findConst_sub W.sub hcr)
    rw [S.recr] at hB'
    simp only [Option.some.injEq, MBinding.recr.injEq] at hB'
    obtain ⟨rfl, e1, e2, -⟩ := hB'
    cases e1; cases e2
    exact h1
  obtain ⟨lsR, l, mo, A₀, mins, hA, hmo, hwr, rfl, -⟩ := CasesWhred.trM_recr_inv S.recr hlen he
  have hmok : ∀ t c, mo t c = orders t c := fun t c => Option.some.inj ((hmo t c).symm.trans (hbO t c))
  have hmins : mins = fun t c => A₀ (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve := by
    funext t c
    have := hwr t c
    rw [hmok, S.ident, wrapCase_range] at this
    exact (Except.ok.inj this).symm
  subst hmins
  -- the parts at the level arguments and the values of the variables
  have hpT := isData_snd W h he ht hde
  have htyT := h.typed ht
  have hTy : ∀ i, ∃ T, E[Γ₀] ⊢ A₀ i : T := fun i => by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := Defeq.recr_typed W.wf ht.choose_spec
    obtain ⟨b, rfl⟩ := Metalean.IndSig.RecrBinder.resolve_surjective i
    cases b with
    | param p => exact ⟨_, h1 p⟩
    | motive t => exact ⟨_, h2 t⟩
    | case t c => exact ⟨_, h3 t c⟩
    | index i => exact ⟨_, h4 i⟩
    | major => exact ⟨_, h5⟩
  let PS := fun p => tm us τ (A₀ (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
  let MS := fun t => tm us τ (A₀ (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve)
  let MN := fun t c => tm us τ (A₀ (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve)
  let IS := fun i => tm us τ (A₀ (Metalean.IndSig.RecrBinder.index (s := s) i).resolve)
  let MJ := tm us τ (A₀ (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve)
  have hT : tm us τ (.recr η s lsR l (fun p => A₀ (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
      (fun t => A₀ (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve)
      (fun t c => A₀ (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve)
      (fun i => A₀ (Metalean.IndSig.RecrBinder.index i).resolve)
      (A₀ (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve)) =
      .recr η s lsR{us} l{us} PS MS MN IS MJ := rfl
  obtain ⟨am, ham, htm⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
  obtain rfl : mj = am := by
    rw [List.getLast?_eq_getElem?, hlen] at hmj
    exact Option.some.inj (hmj.symm.trans ham)
  have hMJ := isData_snd W h htm (hTy _) hdm
  rw [hT] at hpT htyT ⊢
  obtain ⟨U, htyU⟩ := htyT
  obtain ⟨hal, hps, hms, hmn, his, hmaj⟩ := Defeq.recr_typed W.wf htyU
  have H : RecArgs E C.Γ η lsR{us} l{us} PS MS MN := ⟨h.wfC, hal, hps, hms, hmn⟩
  -- the recursor is data, and so is the inductive type
  have hl0 : (l{us} : Metalean.Level 0).eval ν0 ≠ 0 := fun h0 => by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hres, hT'⟩ := Defeq.recr_inv htyU
    exact Bool.false_ne_true (hpT.symm.trans ((pfL2_ok W.wf _ _ _ _ h.wfC (hT'.conv htyU) hres.left).2 h0))
  have hd : ∀ (t : Fin ι.nsorts) l', E[C.Γ ++ recTele E η lsR{us} PS t] ⊢
      .ind η t lsR{us} (fun p => (PS p).wkN (ι.nindices t + 1)) (fun i => .var (Fin.natAdd n i.castSucc)) : .sort l' →
        l'.eval ν0 ≠ 0 := fun t l' hl' h0 => by
    obtain ⟨u, hu⟩ := hmaj.regular
    obtain ⟨_, _, _, _, h1⟩ := Defeq.ind_inv hl'
    obtain ⟨_, _, _, _, h2⟩ := Defeq.ind_inv hu
    have e1 := TypeEq.sort_inj W.wf (H.vars W.wf t).1 h1
    have e2 := TypeEq.sort_inj W.wf h.wfC h2
    exact Bool.false_ne_true (hMJ.symm.trans ((pfL2_ok W.wf _ _ _ _ h.wfC hmaj hu).2 (by rw [e2, ← e1]; exact h0)))
  -- the minor premises
  have hrE : ι.nparams + ι.nsorts + r.numMinors + ι.nindices s + 1 = ι.recrEnd s := by
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    rw [S.nmin, CasesWhred.fin_sum_eq]
  have hcase : ∀ t c, ((Metalean.IndSig.RecrBinder.case (s := s) t c).resolve).val =
      ι.nparams + ι.nsorts + (recOff ivs t.val + c.val) := fun t c => by
    simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd,
      Fin.val_natAdd, CasesWhred.encodeSigma_val, Metalean.IndSig.motivesEnd]
    rw [S.off]
  have hgi : ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)), recOff ivs t.val + c.val < r.numMinors := fun t c => by
    have h1 := (Fin.encodeSigma ι.nctors ⟨t, c⟩).isLt
    rw [CasesWhred.encodeSigma_val, ← S.off, CasesWhred.fin_sum_eq, ← S.nmin] at h1
    exact h1
  let v : Fin r.numMinors → Metalean.Expr ζ w.lps.length n₀ := fun i =>
    A₀ ⟨ι.nparams + ι.nsorts + i.val, by have := i.isLt; omega⟩
  let v' : Fin r.numMinors → Metalean.Expr ζ 0 n := fun i => tm us τ (v i)
  have hvc : ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)), v' ⟨recOff ivs t.val + c.val, hgi t c⟩ = MN t c := fun t c =>
    congrArg (fun i => tm us τ (A₀ i)) (Fin.ext (hcase t c).symm)
  refine Cx.first_zero C v' ▸ walkLets_snd hr (C := C) (T := .recr η s lsR{us} l{us} PS MS MN IS MJ) ⟨U, htyU⟩
    (ms := (as.drop (r.numParams + r.numMotives)).take r.numMinors) (Nf := r.numMinors) (v := v)
    (by rw [List.length_take, List.length_drop]; omega) (fun i hi => ?_) (fun xs' tb' h₁ hb' => ?_) r.numMinors 0
    (Nat.zero_le _) (Nat.zero_add _) xs tb (by rw [Cx.first_zero]; exact h) (by rw [List.drop_zero]; exact hwl)
  · obtain ⟨a, ha, hta⟩ := hA ⟨ι.nparams + ι.nsorts + i, by omega⟩
    refine ⟨a, ?_, ho a (List.mem_of_getElem? ha), hta, hTy _⟩
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop, S.npar, S.nmot]
    exact ha
  · -- the fixpoint at the major premise
    split at hb'
    case h_2 => cases hb'
    rename_i tf ta
    simp only [Bool.and_eq_true] at hb'
    have hta := hr h₁ (ho mj (List.mem_of_getElem? ham)) htm (hTy _) hb'.2
    have efx := lbEqB_sound hb'.1
    show ErV E (genSys E ρ N A) _ _ (.app (an tf) (an ta))
    obtain ⟨T₂, hbeta⟩ := H.beta W.wf (SubstWF.id h.wfC) (s := s) (is := IS) (maj := MJ)
      (fun i => by simpa only [Metalean.Expr.subst_id] using his i) (by simpa only [Metalean.Expr.subst_id] using hmaj)
    simp only [Metalean.Expr.subst_id] at hbeta
    rw [apps_one (noix s), show ixMaj IS MJ (Fin.last _) = MJ from Fin.snoc_last (α := fun _ => Metalean.Expr ζ 0 n) _ _] at hbeta
    refine (ErV.app (pf_recr W.wf h.wfC hbeta.symm hl0) ?_ hta).conv cvIn_gen h₁.cover (.symm (.defeq hbeta))
    let so : Nat → Fin ι.nsorts := fun i => if hi : i < ι.nsorts then ⟨i, hi⟩ else s
    have hso : ∀ t : Fin ι.nsorts, so t.val = t := fun t => by simp [so]
    choose f hf using fun i : Fin ι.nsorts => h₁.cover.lift (recFn E η lsR{us} l{us} PS MS MN (so i))
    choose mi hmi hmf hmih using S.minor
    have hcd := fun (t : Fin ι.nsorts) c => ctor_data W (S.ind t) (OracleWhnf.findConst_sub W.sub (S.decl t)) c
    have hrec : ErG E (genSys E ρ N A) (C.first v' r.numMinors (Nat.le_refl _)) (f s) (an tf) := by
      have hmd : ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)), minors.getD (recOff ivs t.val + c.val) default = mi t c :=
        fun t c => by rw [List.getD_eq_getElem?_getD, hmi]; rfl
      rw [efx, S.pos, S.inds, recFixG_eq noix hso, ← S.inds]
      refine erG_recr (C := C.first v' r.numMinors (Nat.le_refl _)) W.wf H hl0
        (W.cas (declB_snd W (OracleWhnf.findConst_sub W.sub (S.decl s)) (S.ind s)
          (hdb _ (by rw [S.inds]; exact List.mem_ofFn.mpr ⟨s, rfl⟩)))) so f hf (fun i => ?_) (fun _ => 0)
        (fun _ => Nat.succ_pos _) (fun i => WCtx.iid (Is (so i))) (fun _ => r.numParams) _
        (fun i c => List.replicate (mi (so i) c).fields.length .anon)
        (fun i c => (recAltG r.numMinors ι.nsorts (recOff ivs (so i).val + c.val) (mi (so i) c)).2) (fun i c => ?_)
        (fun i c => ?_) (fun i b hb => ?_) (fun i c => ?_) (fun i c => ?_) s
      · obtain ⟨-, -, hm⟩ := H.vars W.wf (so i)
        obtain ⟨l', hl'⟩ := hm.regular
        exact Bool.eq_false_iff.2 fun hp => hd (so i) l' hl'
          ((pfL2_ok W.wf _ _ _ _ (H.vars W.wf (so i)).1 hm hl').1 hp)
      · obtain ⟨cv, o, -, -, -, -, -, hN⟩ := hcd (so i) c
        rw [hN]
        exact ⟨rfl, S.npar.symm⟩
      · obtain ⟨cv, o, -, -, -, -, -, hN⟩ := hcd (so i) c
        rw [hN]
        show ((List.range _).map _)[c.val]? = _
        rw [List.getElem?_map, List.getElem?_range (by rw [S.nct]; exact c.isLt), Option.map_some, hmd]
        rfl
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        rw [List.mem_range, S.nct] at hc
        refine ⟨⟨c, hc⟩, ?_⟩
        have := hmd (so i) ⟨c, hc⟩
        simp only at this
        rw [this]
        rfl
      · obtain ⟨cv, o, -, -, -, hBc, hmo', hN⟩ := hcd (so i) c
        obtain ⟨hOl, -, -⟩ := fieldArg_perm (ζ := ζ) (n := n) hmo'
        rw [hN, List.length_replicate, hmf]
        exact hOl.symm
      · obtain ⟨cv, o, -, -, -, hBc, hmo', hN⟩ := hcd (so i) c
        obtain rfl := S.ctor _ _ _ _ hBc
        obtain ⟨hs1, hs2⟩ := Cx.bind_right C (fun a : Fin r.numMinors => v' (a.castLE (Nat.le_refl _)))
          ⟨recOff ivs (so i).val + c.val, hgi (so i) c⟩
        refine recBranch_er (C := C.first v' r.numMinors (Nat.le_refl _)) (vm := Fin.natAdd m ⟨recOff ivs (so i).val + c.val, hgi (so i) c⟩) (o := orders (so i) c)
          (M := MN (so i) c) W.wf H hl0 noix hd hf h₁.cover hso i c hmo' (by rw [hN]) ?_ (hs1.trans (hvc _ _)) hs2 ?_
          (hmf _ _) (hmih _ _) ?_
        · rw [S.ident]
          exact wrapCase_range ..
        · have := hgi (so i) c
          simp only [Fin.val_natAdd]
          omega
        · intro x hx
          have h1 := hfl (mi (so i) c) (List.mem_of_getElem? (hmi (so i) c))
          simp only [fieldsLast, beq_iff_eq] at h1
          have h2 := List.mem_map_of_mem (f := fun h : RecIH => (h.field, h.binders)) hx
          rw [h1] at h2
          obtain ⟨_, -, e⟩ := List.mem_map.1 h2
          have := (Prod.mk.inj e).2
          rw [← this]
          rfl
    refine ⟨f s, ?_, hrec⟩
    rw [hf, hso]

end

end NaturalModel.E4.Gen
