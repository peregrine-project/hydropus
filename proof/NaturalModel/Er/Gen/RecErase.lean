import NaturalModel.Er.Gen.RecCall
import NaturalModel.Er.Gen.RecData

/-!
# The fixpoint of a recursor is an erasure

`recCall_er`: a call of the fixpoint at a recursive field is an erasure of the induction hypothesis. `recBranch_er`: the
branch that `recAltG` emits is an erasure of the right side of the computation rule. The minor premises are variables of
the scope.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.SetModel.Real (RParams)

variable {ζ : Sigs} {E : Env ζ}

/-! ## Proofs -/

/-- A term equal to a recursor on data is no proof. -/
theorem pf_recr (hE : EnvWF E) {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj X T : Expr ζ 0 n}
    (h : E[Δ] ⊢ .recr η s ls l ps ms mins is maj ≡ X : T) (hl : l.eval ν0 ≠ 0) : pfL2 E Δ X = false := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hres, hT⟩ := Defeq.recr_inv h.left
  exact Bool.eq_false_iff.2 fun hp => hl ((pfL2_ok hE _ _ _ _ hΔ (hT.conv h.right) hres.left).1 hp)

/-- The function of an application that is no proof is no proof. -/
theorem pf_app (hE : EnvWF E) {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok) {f a T : Expr ζ 0 n}
    (h : E[Δ] ⊢ .app f a : T) (hp : pfL2 E Δ (.app f a) = false) : pfL2 E Δ f = false := by
  obtain ⟨A, B, hf, ha, -⟩ := h.app_inv
  obtain ⟨u, hu⟩ := hf.regular
  obtain ⟨u₁, u₂, hA, hB, hs⟩ := hu.forallE_ty_inv
  refine Bool.eq_false_iff.2 fun hq => ?_
  have h1 := (pfL2_ok hE _ _ _ _ hΔ hf (Defeq.forallEDF hA hB hB)).1 hq
  have h2 : u₂.eval ν0 = 0 := by
    rw [Level.eval_imax] at h1
    exact Classical.byContradiction fun h => ModelCore.imax_ne_zero h h1
  have h3 := (pfL2_ok hE _ _ _ _ hΔ (hf.app ha) (hB.inst_congr ha)).2 h2
  exact Bool.false_ne_true (hp.symm.trans h3)

theorem pf_appList (hE : EnvWF E) {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok) : ∀ {as : List (Expr ζ 0 n)}
    {f T : Expr ζ 0 n}, E[Δ] ⊢ f.appList as : T → pfL2 E Δ (f.appList as) = false → pfL2 E Δ f = false
  | [], _, _, _, hp => hp
  | a :: as, f, _, h, hp => by
    have h1 := pf_appList hE hΔ (as := as) (f := .app f a) h hp
    obtain ⟨⟨T₁, hT₁⟩, -⟩ := InstPre.appList_inv (f := .app f a) (as := as) h
    exact pf_app hE hΔ hT₁ h1

/-- **An application spine.** -/
theorem ErV.spine (hE : EnvWF E) {ρ : RParams} {N : Names ζ} {A : AllowG ζ} {m n : Nat} {C : Cx ζ (Lab ζ) m n}
    (hΓ : E[C.Γ] ⊢ ok) {as : List (Expr ζ 0 n)} {tas : List LBTerm}
    (ha : List.Forall₂ (ErV E (genSys E ρ N A) C) as tas) : ∀ {f T : Expr ζ 0 n} {tf : LBTerm},
    ErV E (genSys E ρ N A) C f tf → E[C.Γ] ⊢ f.appList as : T → pfL2 E C.Γ (f.appList as) = false →
      ErV E (genSys E ρ N A) C (f.appList as) (mkApps tf tas) := by
  induction ha with
  | nil => intro f T tf hf _ _; exact hf
  | @cons a ta as tas ha _ ih =>
    intro f T tf hf hT hp
    exact ih (f := .app f a) (.app (pf_appList hE hΓ (as := as) (f := .app f a) hT hp) hf ha) hT hp

/-! ## The scope of a branch -/

section scope

variable {L : Type} {m n k : Nat} (C : Cx ζ L m n)

theorem Cx.bind_left (xs : Fin k → Expr ζ 0 n) (v : Fin m) :
    (C.bind xs).s (Fin.castAdd k v) = C.s v ∧ (C.bind xs).mk (Fin.castAdd k v) = C.mk v :=
  ⟨Fin.append_left C.s xs v, Fin.append_left C.mk (fun _ => none) v⟩

theorem Cx.bind_right (xs : Fin k → Expr ζ 0 n) (v : Fin k) :
    (C.bind xs).s (Fin.natAdd m v) = xs v ∧ (C.bind xs).mk (Fin.natAdd m v) = none :=
  ⟨Fin.append_right C.s xs v, Fin.append_right C.mk (fun _ => none) v⟩

theorem Cx.bindFix_left (fs : Fin k → Expr ζ 0 n) (μs : Fin k → Mark ζ L n) (v : Fin m) :
    (C.bindFix fs μs).s (Fin.castAdd k v) = C.s v ∧ (C.bindFix fs μs).mk (Fin.castAdd k v) = C.mk v :=
  ⟨Fin.append_left C.s fs v, Fin.append_left C.mk (fun i => some (μs i)) v⟩

theorem Cx.bindFix_right (fs : Fin k → Expr ζ 0 n) (μs : Fin k → Mark ζ L n) (v : Fin k) :
    (C.bindFix fs μs).s (Fin.natAdd m v) = fs v ∧ (C.bindFix fs μs).mk (Fin.natAdd m v) = some (μs v) :=
  ⟨Fin.append_right C.s fs v, Fin.append_right C.mk (fun i => some (μs i)) v⟩

end scope

section branch

variable {m n : Nat} {C : Cx ζ (Lab ζ) m n} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
  {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
  {N : Names ζ} {so : Nat → Fin ι.nsorts} {Ns : Nat} {f : Fin Ns → Expr ζ 0 m}

theorem recBr_out (i : Fin Ns) (c : Fin (ι.nctors (so i))) (v : Fin m) :
    (recBr E N C η ls ps so f i c).s (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ v))) =
      (C.s v).subst (recWk (so i) c) ∧
    (C.mk v = none → (recBr E N C η ls ps so f i c).mk (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ v))) = none) := by
  have h1 := Cx.bind_left ((((recCx E C η ls ps so f i).over (((E.get η).block.ctors (so i) c).fieldTele η ls
      (fun p => (ps p).wkN (ι.nindices (so i) + 1))) (wkF (so i) c)).guards (indexGuards E η (so i) c ls
      (fun p => (ps p).wkN (ι.nindices (so i) + 1)) (fun x => .var (Fin.natAdd n x.castSucc)))).guard
      (wkF (so i) c (.var (Fin.natAdd n (Fin.last (ι.nindices (so i))))))
      (fieldNode η (so i) c ls (fun p => (ps p).wkN (ι.nindices (so i) + 1))))
    (fieldArg (so i) c (N.ctor η (so i).val c.val).order) (Fin.castAdd _ (Fin.castAdd _ v))
  have h2 := Cx.bind_left ((C.over (recTele E η ls ps (so i)) fun e => e.wkN (ι.nindices (so i) + 1)).bindFix
      (fun j => ((f j).subst C.s).wkN (ι.nindices (so i) + 1))
      (fun j => ⟨.str (recLab E C.Γ η ls ps so), j.val, ι.nindices (so j) + 1,
        (List.ofFn fun v : Fin n => (.var v : Expr ζ 0 n)).map fun e : Expr ζ 0 n => e.wkN (ι.nindices (so i) + 1), i.val,
        List.ofFn fun a : Fin (ι.nindices (so i) + 1) => .var (Fin.natAdd n a)⟩))
    (fun a => .var (Fin.natAdd n a)) (Fin.castAdd _ v)
  have h3 := Cx.bindFix_left (C.over (recTele E η ls ps (so i)) fun e => e.wkN (ι.nindices (so i) + 1))
      (fun j => ((f j).subst C.s).wkN (ι.nindices (so i) + 1))
      (fun j => ⟨.str (recLab E C.Γ η ls ps so), j.val, ι.nindices (so j) + 1,
        (List.ofFn fun v : Fin n => (.var v : Expr ζ 0 n)).map fun e : Expr ζ 0 n => e.wkN (ι.nindices (so i) + 1), i.val,
        List.ofFn fun a : Fin (ι.nindices (so i) + 1) => .var (Fin.natAdd n a)⟩) v
  constructor
  · rw [recWk_subst]
    exact h1.1.trans (congrArg (wkF (so i) c) (h2.1.trans h3.1))
  · intro h
    exact h1.2.trans ((congrArg (Option.map _) (h2.2.trans (h3.2.trans (congrArg (Option.map _) h)))).trans rfl)

theorem recBr_fix (i : Fin Ns) (c : Fin (ι.nctors (so i))) (t : Fin Ns) :
    (recBr E N C η ls ps so f i c).s (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ t))) =
      ((f t).subst C.s).subst (recWk (so i) c) ∧
    (recBr E N C η ls ps so f i c).mk (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ t))) =
      some ⟨.str (recLab E C.Γ η ls ps so), t.val, ι.nindices (so t) + 1, List.ofFn (recWk (so i) c), i.val,
        List.ofFn fun a => wkF (so i) c (.var (Fin.natAdd n a))⟩ := by
  have h1 := Cx.bind_left ((((recCx E C η ls ps so f i).over (((E.get η).block.ctors (so i) c).fieldTele η ls
      (fun p => (ps p).wkN (ι.nindices (so i) + 1))) (wkF (so i) c)).guards (indexGuards E η (so i) c ls
      (fun p => (ps p).wkN (ι.nindices (so i) + 1)) (fun x => .var (Fin.natAdd n x.castSucc)))).guard
      (wkF (so i) c (.var (Fin.natAdd n (Fin.last (ι.nindices (so i))))))
      (fieldNode η (so i) c ls (fun p => (ps p).wkN (ι.nindices (so i) + 1))))
    (fieldArg (so i) c (N.ctor η (so i).val c.val).order) (Fin.castAdd _ (Fin.natAdd _ t))
  have h2 := Cx.bind_left ((C.over (recTele E η ls ps (so i)) fun e => e.wkN (ι.nindices (so i) + 1)).bindFix
      (fun j => ((f j).subst C.s).wkN (ι.nindices (so i) + 1))
      (fun j => ⟨.str (recLab E C.Γ η ls ps so), j.val, ι.nindices (so j) + 1,
        (List.ofFn fun v : Fin n => (.var v : Expr ζ 0 n)).map fun e : Expr ζ 0 n => e.wkN (ι.nindices (so i) + 1), i.val,
        List.ofFn fun a : Fin (ι.nindices (so i) + 1) => .var (Fin.natAdd n a)⟩))
    (fun a => .var (Fin.natAdd n a)) (Fin.natAdd _ t)
  have h3 := Cx.bindFix_right (C.over (recTele E η ls ps (so i)) fun e => e.wkN (ι.nindices (so i) + 1))
      (fun j => ((f j).subst C.s).wkN (ι.nindices (so i) + 1))
      (fun j => ⟨.str (recLab E C.Γ η ls ps so), j.val, ι.nindices (so j) + 1,
        (List.ofFn fun v : Fin n => (.var v : Expr ζ 0 n)).map fun e : Expr ζ 0 n => e.wkN (ι.nindices (so i) + 1), i.val,
        List.ofFn fun a : Fin (ι.nindices (so i) + 1) => .var (Fin.natAdd n a)⟩) t
  constructor
  · rw [recWk_subst]
    exact h1.1.trans (congrArg (wkF (so i) c) (h2.1.trans h3.1))
  · refine h1.2.trans ((congrArg (Option.map _) (h2.2.trans h3.2)).trans ?_)
    simp only [Option.map_some, Mark.over, List.map_map, List.map_ofFn]
    rfl

theorem recBr_field (i : Fin Ns) (c : Fin (ι.nctors (so i))) (q : Fin (N.ctor η (so i).val c.val).order.length) :
    (recBr E N C η ls ps so f i c).s (Fin.natAdd _ q) = fieldArg (so i) c (N.ctor η (so i).val c.val).order q ∧
    (recBr E N C η ls ps so f i c).mk (Fin.natAdd _ q) = none :=
  ⟨Fin.append_right (α := Expr ζ 0 _) _ _ _, Fin.append_right (α := Option (Mark ζ (Lab ζ) _)) _ (fun _ => none) _⟩

theorem recCx_cover (hC : C.Cover) (i : Fin Ns) : (recCx E C η ls ps so f i).Cover := fun v => by
  refine Fin.addCases (fun v => ?_) (fun a => ?_) v
  · obtain ⟨w, hw⟩ := hC v
    refine ⟨Fin.castAdd _ (Fin.castAdd _ w), ?_⟩
    refine (Cx.bind_left _ _ _).1.trans ((Cx.bindFix_left _ _ _ _).1.trans ?_)
    show (C.s w).wkN _ = _
    rw [hw, wkN_var]
  · exact ⟨Fin.natAdd _ a, (Cx.bind_right _ _ _).1⟩

variable {ρ : RParams} {A : AllowG ζ}

/-- **A call of the fixpoint at a recursive field is an erasure of the induction hypothesis.** -/
theorem recCall_er (hE : EnvWF E) (h : RecArgs E C.Γ η ls l ps ms mins) (hl : l.eval ν0 ≠ 0) (hni : ∀ t, ι.nindices t = 0)
    (hd : ∀ (t : Fin ι.nsorts) l', E[C.Γ ++ recTele E η ls ps t] ⊢ .ind η t ls (fun p => (ps p).wkN (ι.nindices t + 1))
      (fun i => .var (Fin.natAdd n i.castSucc)) : .sort l' → l'.eval ν0 ≠ 0)
    (hf : ∀ i, (f i).subst C.s = recFn E η ls l ps ms mins (so i))
    (i t : Fin Ns) (c : Fin (ι.nctors (so i))) (hC : (recBr E N C η ls ps so f i c).Cover) (j : Fin (ι.ctors (so i) c).nrecFields)
    (har : (ι.ctors (so i) c).recursiveArity j = 0) (ht : so t = (ι.ctors (so i) c).recursiveTarget j)
    (is' : Fin (ι.nindices (so t)) → Expr ζ 0 _) {ta : LBTerm} {x : Nat}
    (hx : t.val + x + 1 = Ns + (ι.nindices (so i) + 1) + (N.ctor η (so i).val c.val).order.length)
    (hta : ErV E (genSys E ρ N A) (recBr E N C η ls ps so f i c) ((ι.ctors (so i) c).fieldRecursive j) ta) :
    ErV E (genSys E ρ N A) (recBr E N C η ls ps so f i c)
      (.recr η (so t) ls l (fun p => (ps p).subst (recWk (so i) c)) (fun s => (ms s).subst (recWk (so i) c))
        (fun s c' => (mins s c').subst (recWk (so i) c)) is' ((ι.ctors (so i) c).fieldRecursive j))
      (.app (.bvar x) ta) := by
  obtain ⟨a, ha, hq⟩ := hta
  have hok := h.br_ok hE (so i) c
  obtain ⟨T, hbeta⟩ := h.beta hE (h.wk hE (so i) c) (s := so t) (is := is')
    (fun x => absurd x.isLt (by have := hni (so t); omega)) (h.field hE hni (so i) c j har ht is')
  have hix : ixMaj is' ((ι.ctors (so i) c).fieldRecursive j) = fun _ => (ι.ctors (so i) c).fieldRecursive j := by
    funext a
    refine Fin.lastCases ?_ (fun a => absurd a.isLt (by have := hni (so t); omega)) a
    exact Fin.snoc_last (α := fun _ => Expr ζ 0 _) _ _
  have hdc := recCall_dc hE h hni hd so i t (ι.nindices (so t) + 1) c j har ht
    ((recCx E C η ls ps so f i).eqs.map fun p => (wkF (so i) c p.1, wkF (so i) c p.2)) is'
  obtain ⟨hs, hmk⟩ := recBr_fix (E := E) (N := N) (C := C) (η := η) (ls := ls) (ps := ps) (f := f) i c t
  have hval : ((Expr.var (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ t)))).apps
      fun _ : Fin (ι.nindices (so t) + 1) => a).subst (recBr E N C η ls ps so f i c).s =
      ((recFn E η ls l ps ms mins (so t)).subst (recWk (so i) c)).apps
        (ixMaj is' ((ι.ctors (so i) c).fieldRecursive j)) := by
    rw [Expr.subst_apps, hix]
    show ((recBr E N C η ls ps so f i c).s _).apps _ = _
    rw [hs, hf t]
    simp only [ha]
  have hcall := ErG.recCall (E := E) (X := genSys E ρ N A) (C := recBr E N C η ls ps so f i c) _ _
    (fun _ => a) (fun _ => ta) hmk (by rw [hval]; exact pf_recr hE hok hbeta.symm hl)
    (by
      simp only [ha]
      rw [← hix]
      exact hdc) (fun _ => hq)
  refine ErV.conv cvIn_gen hC (T' := _) ?_ (.symm (.defeq hbeta))
  refine ⟨_, hval, ?_⟩
  have e1 : mkApps (.bvar x) (List.ofFn fun _ : Fin (ι.nindices (so t) + 1) => ta) = .app (.bvar x) ta := by
    rw [List.ofFn_const, hni (so t)]; rfl
  rw [← e1]
  convert hcall using 3
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  omega

/-- **The branch of a constructor is an erasure of the right side of the computation rule.** -/
theorem recBranch_er {f : Fin ι.nsorts → Expr ζ 0 m} (hE : EnvWF E) (h : RecArgs E C.Γ η ls l ps ms mins)
    (hl : l.eval ν0 ≠ 0) (hni : ∀ t, ι.nindices t = 0)
    (hd : ∀ (t : Fin ι.nsorts) l', E[C.Γ ++ recTele E η ls ps t] ⊢ .ind η t ls (fun p => (ps p).wkN (ι.nindices t + 1))
      (fun i => .var (Fin.natAdd n i.castSucc)) : .sort l' → l'.eval ν0 ≠ 0)
    (hf : ∀ i, (f i).subst C.s = recFn E η ls l ps ms mins (so i)) (hC : C.Cover)
    (hso : ∀ t : Fin ι.nsorts, so t.val = t) (i : Fin ι.nsorts) (c : Fin (ι.nctors (so i))) {o : List Nat}
    (ho : MetaOrderOK o (ι.ctors (so i) c).nfields (ι.ctors (so i) c).nrecFields)
    (hN : (N.ctor η (so i).val c.val).order = (List.range o.length).map o.idxOf) {M : Expr ζ 0 n}
    (hw : Metalean.Frontend.wrapCase (E.get η).block η ls ps ms (so i) c o M = .ok (mins (so i) c)) {vm : Fin m}
    (hvm : C.s vm = M) (hvk : C.mk vm = none) {Nm gi : Nat} (hgi : vm.val + (Nm - 1 - gi) + 1 = m)
    {mi : Erasure.RecMinor} (hfl : mi.fields.length = (ι.ctors (so i) c).nfields + (ι.ctors (so i) c).nrecFields)
    (hih : mi.ihs.map (fun h => (h.member, h.field, h.binders.length)) = List.ofFn fun k =>
      (((ι.ctors (so i) c).recursiveTarget k).val, o.getD ((ι.ctors (so i) c).nfields + k.val) 0,
        (ι.ctors (so i) c).recursiveArity k)) (hnb : ∀ h ∈ mi.ihs, h.binders.length = 0) :
    ∃ e', CvG E (recBr E N C η ls ps so f i c).Γ (recBr E N C η ls ps so f i c).eqs
        (branchRhs E η (so i) c ls l (fun p => (ps p).wkN (ι.nindices (so i) + 1))
          (fun t => (ms t).wkN (ι.nindices (so i) + 1)) (fun t c => (mins t c).wkN (ι.nindices (so i) + 1)))
        (e'.subst (recBr E N C η ls ps so f i c).s) ∧
      ErG E (genSys E ρ N A) (recBr E N C η ls ps so f i c) e' (recAltG Nm ι.nsorts gi mi).2 := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  obtain ⟨hokR, hiR, hmR⟩ := h.vars hE (so i)
  have hok := h.br_ok hE (so i) c
  obtain ⟨hOl, hmem, hperm⟩ := fieldArg_perm (ζ := ζ) (n := n + (ι.nindices (so i) + 1)) ho
  rw [← hN] at hOl hmem hperm
  have hcov : (recBr E N C η ls ps so f i c).Cover := (recCx_cover hC i).branch hmem
  have har : ∀ j, (ι.ctors (so i) c).recursiveArity j = 0 := by
    intro j
    have hj : mi.ihs.length = (ι.ctors (so i) c).nrecFields := by simpa using congrArg List.length hih
    have e1 := congrArg (·[j.val]?) hih
    have hj' : j.val < mi.ihs.length := by omega
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some, List.getElem?_ofFn, j.isLt,
      ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at e1
    rw [← e1.2.2]
    exact hnb _ (List.getElem_mem hj')
  -- the parts of the recursor in the branch
  have ep : (fun p => (ps p).subst (recWk (so i) c)) = (ι.ctors (so i) c).fieldParams fun p => (ps p).wkN (ι.nindices (so i) + 1) := by
    funext p; rw [recWk_subst]; rfl
  have em : (fun t => (ms t).subst (recWk (so i) c)) = fun t => wkF (so i) c ((ms t).wkN (ι.nindices (so i) + 1)) :=
    funext fun t => recWk_subst ..
  have en : (fun t c' => (mins t c').subst (recWk (so i) c)) =
      fun t c' => wkF (so i) c ((mins t c').wkN (ι.nindices (so i) + 1)) :=
    funext fun t => funext fun c' => recWk_subst ..
  have hτ := h.wk hE (so i) c
  -- the right side is no proof
  have hio := iota_all (s := so i) (c := c) (η := η) (ls := ls) (l := l) hE hok h.al
    (ps := fun p => (ps p).subst (recWk (so i) c)) (ms := fun t => (ms t).subst (recWk (so i) c))
    (mins := fun t c' => (mins t c').subst (recWk (so i) c))
    (fds := (ι.ctors (so i) c).fieldOrdinary) (recFds := (ι.ctors (so i) c).fieldRecursive)
    (fun p => by
      have := CtorWF.fieldParams ((E.get η).block.ctors (so i) c) p (h.hpsR (so i))
      rw [← ep] at this
      exact this)
    (fun t => by
      have := (h.hms t).substitution hτ
      rwa [Inductive.motiveType_subst] at this)
    (fun t c' => by
      have := (h.hmins t c').substitution hτ
      rwa [Inductive.caseFnType_subst] at this)
    (fun x => by rw [ep]; exact (hB.ctors (so i) c).fieldOrdinary (η := η) (ls := ls) x (h.hpsR (so i)))
    (fun x => by rw [ep]; exact (hB.ctors (so i) c).fieldRecursive (η := η) (ls := ls) x hokR (h.hpsR (so i)))
  -- the minor premise at the fields and the induction hypotheses
  have hw' := wrapCase_subst _ _ _ _ _ _ _ _ (recWk (so i) c) hw
  let ihs : Fin (ι.ctors (so i) c).nrecFields → Expr ζ 0 _ := fun j =>
    .recr η (so ((ι.ctors (so i) c).recursiveTarget j).val) ls l (fun p => (ps p).subst (recWk (so i) c))
      (fun t => (ms t).subst (recWk (so i) c)) (fun t c' => (mins t c').subst (recWk (so i) c))
      (fun x => absurd x.isLt (by have := hni (so ((ι.ctors (so i) c).recursiveTarget j).val); omega))
      ((ι.ctors (so i) c).fieldRecursive j)
  have hred : E ⊢ (E.get η).block.iotaRhs η ls l (fun p => (ps p).subst (recWk (so i) c))
      (fun t => (ms t).subst (recWk (so i) c)) (fun t c' => (mins t c').subst (recWk (so i) c)) (so i) c
      (ι.ctors (so i) c).fieldOrdinary (ι.ctors (so i) c).fieldRecursive ⤳*
      (M.subst (recWk (so i) c)).appList (List.ofFn (fieldArg (so i) c (N.ctor η (so i).val c.val).order) ++
        List.ofFn ihs) := by
    rw [TrApps.appList_append,appList_ofFn _ ihs, Inductive.iotaRhs]
    have eih : (E.get η).block.iotaIHs η ls l (fun p => (ps p).subst (recWk (so i) c))
        (fun t => (ms t).subst (recWk (so i) c)) (fun t c' => (mins t c').subst (recWk (so i) c)) (so i) c
        (ι.ctors (so i) c).fieldOrdinary (ι.ctors (so i) c).fieldRecursive = ihs := by
      funext j
      exact RecWhred.iotaIH_eq _ (har j) (hso _).symm (hni _) _ _ _ _ _ _ _ _ _
    rw [eih]
    exact ctorSat_iota hw' ho _ (by simp [hOl]) _ _ hperm _
  have hdV := Metalean.WHRedS.defeq hE hok hred hio.right
  have hpV := pf_recr hE hok (hio.trans hdV) hl
  have hlen : mi.ihs.length = (ι.ctors (so i) c).nrecFields := by simpa using congrArg List.length hih
  have hBl : mi.fields.length = (N.ctor η (so i).val c.val).order.length := by rw [hfl, hOl]
  -- the variable of a field
  have hvar : ∀ (q : Nat) (hq : q < (N.ctor η (so i).val c.val).order.length),
      ErV E (genSys E ρ N A) (recBr E N C η ls ps so f i c) (fieldArg (so i) c (N.ctor η (so i).val c.val).order ⟨q, hq⟩)
        (.bvar (mi.fields.length - 1 - q)) := fun q hq => by
    obtain ⟨h1, h2⟩ := recBr_field (E := E) (N := N) (C := C) (η := η) (ls := ls) (ps := ps) (f := f) i c ⟨q, hq⟩
    refine ErV.var h1 h2 ?_
    simp only [Fin.val_natAdd]
    omega
  have key : ErV E (genSys E ρ N A) (recBr E N C η ls ps so f i c)
      ((M.subst (recWk (so i) c)).appList (List.ofFn (fieldArg (so i) c (N.ctor η (so i).val c.val).order) ++
        List.ofFn ihs)) (recAltG Nm ι.nsorts gi mi).2 := by
    refine ErV.spine hE hok (List.rel_append (CasesWhred.forall₂_of_getElem? (by simp [hBl]) fun q x y hx hy => ?_)
      (CasesWhred.forall₂_of_getElem? (by simp [hlen]) fun j x y hx hy => ?_)) ?_ hdV.right hpV
    · rw [List.getElem?_ofFn] at hx
      split at hx
      · rename_i hq
        cases hx
        rw [List.getElem?_map, List.getElem?_range (by omega)] at hy
        cases hy
        exact hvar q hq
      · cases hx
    · rw [List.getElem?_ofFn] at hx
      split at hx
      · rename_i hj
        cases hx
        have hj' : j < mi.ihs.length := by omega
        rw [List.getElem?_map, List.getElem?_eq_getElem hj'] at hy
        cases hy
        have e1 := congrArg (·[j]?) hih
        simp only [List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some, List.getElem?_ofFn, hj,
          ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at e1
        obtain ⟨e1, e2, -⟩ := e1
        obtain ⟨q, a, hq, ha, hqa⟩ := hperm (Fin.natAdd _ ⟨j, hj⟩)
        simp only [Fin.val_natAdd] at hq
        rw [List.getD_eq_getElem?_getD, hq] at e2
        rw [Fin.append_right] at hqa
        rw [List.getElem?_ofFn] at ha
        split at ha
        · rename_i hqo
          cases ha
          have hta := hvar q hqo
          rw [← hqa] at hta
          have ht := ((ι.ctors (so i) c).recursiveTarget ⟨j, hj⟩).isLt
          refine recCall_er hE h hl hni hd hf i ((ι.ctors (so i) c).recursiveTarget ⟨j, hj⟩) c hcov ⟨j, hj⟩ (har _)
            (hso _) _ ?_ ?_
          · rw [e1, hni (so i), hBl]
            omega
          · rw [e2]
            exact hta
        · cases ha
      · cases hx
    · obtain ⟨h1, h2⟩ := recBr_out (E := E) (N := N) (C := C) (η := η) (ls := ls) (ps := ps) (f := f) i c vm
      refine ErV.var (h1.trans (congrArg _ hvm)) (h2 hvk) ?_
      simp only [Fin.val_castAdd]
      rw [hni (so i), hBl]
      omega
  obtain ⟨e', he', hk⟩ := key
  refine ⟨e', ?_, hk⟩
  rw [he']
  have eb : branchRhs E η (so i) c ls l (fun p => (ps p).wkN (ι.nindices (so i) + 1))
      (fun t => (ms t).wkN (ι.nindices (so i) + 1)) (fun t c => (mins t c).wkN (ι.nindices (so i) + 1)) =
      (E.get η).block.iotaRhs η ls l (fun p => (ps p).subst (recWk (so i) c))
        (fun t => (ms t).subst (recWk (so i) c)) (fun t c' => (mins t c').subst (recWk (so i) c)) (so i) c
        (ι.ctors (so i) c).fieldOrdinary (ι.ctors (so i) c).fieldRecursive := by
    rw [ep, em, en]; rfl
  rw [eb]
  exact .defeq hdV

end branch

end NaturalModel.E4.Gen
