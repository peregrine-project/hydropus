import NaturalModel.Er.Gen.WalkSpine
import EraseProof.Bridge.RecBlockMut
import EraseProof.Core.StepsCtor
import EraseProof.BErase.EraseEq

/-!
# The walk at constructors, literals and quotients

* `declB_snd`: the check `WCtx.declB` gives `DeclaredBlock`.
* `ctor_snd`: a constructor with all its arguments. The emitted fields stand in the order of the declaration, the
  kernel has the ordinary fields first (`ctor_perm`).
* `lit_snd`: a literal of `Nat`; `quotMk_snd`, `quotLift_snd`: quotients.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an anL an_mkApps)

variable {ζ : Sigs}

/-! ## Lists -/

theorem lbSpine_eq : ∀ (t : LBTerm) (as : List LBTerm), mkApps (lbSpine t as).1 (lbSpine t as).2 = mkApps t as
  | .app f a, as => lbSpine_eq f (a :: as)
  | .box, _ | .bvar _, _ | .fvar _, _ | .lambda .., _ | .letIn .., _ | .const _, _ | .construct .., _ | .case .., _
  | .proj .., _ | .fix .., _ | .prim _, _ => rfl

theorem iidB_eq {a b : InductiveId} (h : iidB a b = true) : a = b := by
  cases a; cases b
  simp only [iidB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem walkArgs_get {rec : WalkT} {ls : List Local} {xs : List Slot} {k : Nat} :
    ∀ {as : List Expr} {ts : List LBTerm}, walkArgs rec ls xs k as ts = true → as.length = ts.length ∧
      ∀ (i : Nat) a t, as[i]? = some a → ts[i]? = some t → rec ls xs k a t = true
  | [], [], _ => ⟨rfl, fun i a t h => by simp at h⟩
  | a :: as, t :: ts, h => by
    simp only [walkArgs, Bool.and_eq_true] at h
    obtain ⟨hl, hg⟩ := walkArgs_get h.2
    refine ⟨by simp [hl], fun i a' t' h₁ h₂ => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂; exact h₁ ▸ h₂ ▸ h.1
    | succ i => exact hg i a' t' (by simpa using h₁) (by simpa using h₂)
  | [], _ :: _, h | _ :: _, [], h => by simp [walkArgs] at h

/-- The emitted order of the fields undoes the order of the kernel. -/
theorem ctor_perm {ts : List LBTerm} {np nf nr npars : Nat} {o : List Nat} (ho : MetaOrderOK o nf nr)
    (hl : ts.length = np + (nf + nr)) (hn : npars = np) :
    List.ofFn (fun p : Fin npars => ts.getD p.val .box) ++ ((List.range o.length).map o.idxOf).map (fun i =>
      (List.ofFn (fun f : Fin nf => ts.getD (np + o.getD f.val 0) .box) ++
        List.ofFn (fun f : Fin nr => ts.getD (np + o.getD (nf + f.val) 0) .box)).getD i .box) = ts := by
  subst hn
  obtain ⟨-, -, -, -, -, -, -, hp⟩ := ho
  have hol : o.length = nf + nr := by rw [hp.length_eq, List.length_range]
  have hfl : List.ofFn (fun f : Fin nf => ts.getD (npars + o.getD f.val 0) .box) ++
      List.ofFn (fun f : Fin nr => ts.getD (npars + o.getD (nf + f.val) 0) .box) =
      (List.range (nf + nr)).map fun q => ts.getD (npars + o.getD q 0) .box := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.length_map, List.length_range] at h₂
    by_cases hi : i < nf
    · rw [List.getElem_append_left (by simpa using hi)]; simp
    · rw [List.getElem_append_right (by simpa using hi)]
      simp only [List.length_ofFn, List.getElem_ofFn, List.getElem_map, List.getElem_range]
      rw [show nf + (i - nf) = i by omega]
  rw [hfl]
  refine List.ext_getElem (by simp [hol, hl]) fun i h₁ h₂ => ?_
  by_cases hi : i < npars
  · rw [List.getElem_append_left (by simpa using hi)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  · rw [List.getElem_append_right (by simpa using hi)]
    simp only [List.length_ofFn, List.getElem_map, List.getElem_range]
    have hj : i - npars ∈ o := hp.symm.subset (List.mem_range.2 (by omega))
    have hx : o.idxOf (i - npars) < o.length := List.idxOf_lt_length_iff.2 hj
    have h1 : o.getD (o.idxOf (i - npars)) 0 = i - npars := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_idxOf]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [h1, show npars + (i - npars) = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
    rfl

section

variable {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx}
  {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}

/-! ## The declared blocks -/

/-- The table binds each constructor of a block. -/
theorem ctor_binds (hP : ProgEnv P ζ E B) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {lps : List Name} {Is : Fin ι.nsorts → InductiveVal}
    {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal} {Rs : Fin ι.nsorts → RecursorVal}
    {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    (hb : CasesWhred.BlockAt P B η lps Is Cs Rs orders) (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) :
    B (Cs t c).name = some (.ctor η t c (orders t c)) ∧ findDecl P (Cs t c).name = some (.ctorInfo (Cs t c)) ∧
      findDecl P (Is t).name = some (.inductInfo (Is t)) := by
  have hI := MutFrag.ind_binds hP hb t
  obtain ⟨⟨_, _, _, _, hIB⟩, -, hfd, -, -, ho⟩ := hb
  have hmC : ConstantInfo.ctorInfo (Cs t c) ∈ IndBlock.decls Is Cs Rs := by
    simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
    simp only [List.mem_ofFn, ConstantInfo.ctorInfo.injEq, reduceCtorEq, exists_false, false_or, or_false,
      exists_exists_eq_and]
    exact ⟨t, c, rfl⟩
  have hmI : ConstantInfo.inductInfo (Is t) ∈ IndBlock.decls Is Cs Rs := by simp [IndBlock.decls, List.mem_ofFn]
  have hf := hfd _ hmC
  refine ⟨?_, hf, hfd _ hmI⟩
  obtain ⟨ι', η', s', c', o, hB, hci, -, -, -, hB'⟩ := hP.lookup_ctor hf
  obtain ⟨-, -, hind, hcx, -⟩ := hIB.ctor t c
  rw [hind, hI] at hB'
  simp only [Option.some.injEq, MBinding.ind.injEq] at hB'
  obtain ⟨rfl, h1, h2⟩ := hB'
  cases h1; cases h2
  obtain rfl : c = c' := Fin.ext (hcx.symm.trans hci)
  obtain rfl := ho _ _ _ _ hB
  exact hB

/-- **The declared block**: the check on the λ□ declarations. -/
theorem declB_snd (W : WEnv E P B R N A w us Old) {T : Name} {iv : InductiveVal} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} (hf : findDecl P T = some (.inductInfo iv))
    (hB : B T = some (.ind η s)) {prop : Bool} (hd : w.declB iv prop = true) : DeclaredBlock w.lenv N η prop := by
  obtain ⟨lps, Is, Cs, Rs, orders, hb⟩ := CasesWhred.ProgEnv.block W.prog η
  intro si c
  obtain ⟨hBc, hfc, hfi⟩ := ctor_binds W.prog hb si c
  obtain ⟨⟨_, _, _, _, hIB⟩, -, hfd, -, hind, -⟩ := hb
  have hmI : ConstantInfo.inductInfo (Is s) ∈ IndBlock.decls Is Cs Rs := by simp [IndBlock.decls, List.mem_ofFn]
  obtain rfl : iv = Is s := by
    have := hfd _ hmI
    rw [show (ConstantInfo.inductInfo (Is s)).name = (Is s).name from rfl, ← hind T s hB, hf] at this
    simpa using this
  simp only [WCtx.declB, List.all_eq_true] at hd
  have h1 := hd (Is si).name (by rw [(hIB.ind s).2.2.1]; exact List.mem_ofFn.2 ⟨si, rfl⟩)
  split at h1
  · rename_i iv' hiv'
    have e := OracleWhnf.findConst_sub W.sub hiv'
    rw [hfi] at e
    cases e
    rw [List.all_eq_true] at h1
    have h2 := h1 (Cs si c).name (by rw [(hIB.ind si).2.2.2.2.2.1]; exact List.mem_ofFn.2 ⟨c, rfl⟩)
    split at h2
    · rename_i cv' hcv'
      have e := OracleWhnf.findConst_sub W.sub hcv'
      rw [hfc] at e
      cases e
      split at h2
      · rename_i b np cd hcd
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h2
        obtain ⟨⟨h3, h4⟩, h5⟩ := h2
        obtain ⟨-, -, hin, -, -, hnf, -, hmo⟩ := hIB.ctor si c
        have hN := W.names.ctor hBc hfc (hin ▸ hfi)
        refine ⟨b, cd, ?_, ?_, fun hb => ?_⟩
        · rw [hN, hcd, h3]
        · obtain ⟨-, -, -, -, -, -, -, hp⟩ := hmo
          rw [hN, h4, hnf]
          simp [hp.length_eq]
        · rcases h5 with h5 | h5
          · rw [hb] at h5; cases h5
          · exact h5
      · cases h2
    · cases h2
  · cases h1

variable {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

/-- **A constructor with all its arguments.** -/
theorem ctor_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name} {vs : List Level} {as : List Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : ∀ a ∈ as, ConstsIn Old a)
    (he : TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const c vs) as.toArray) t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    {cv : ConstructorVal} {iv : InductiveVal} (hcv : findDecl P c = some (.ctorInfo cv))
    (hiv : findDecl P cv.induct = some (.inductInfo iv)) (hl : as.length = cv.numParams + cv.numFields)
    {ts : List LBTerm} (hd : w.declB iv true = true) (hw : walkArgs rec ls xs k as ts = true) :
    ErV E (genSys E ρ N A) C (tm us τ t)
      (an (mkApps (.construct (WCtx.iid iv) cv.cidx .nil) ts)) := by
  obtain ⟨ι, η, s, c', o, hB, hci, hnp, hnf, hmo, hBi⟩ := W.prog.lookup_ctor hcv
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hB rfl he
  have hty := Steps.ctor_args_typed hmo hsat ht
  obtain ⟨hlt, hget⟩ := walkArgs_get hw
  have hN := W.names.ctor hB hcv hiv
  have hdecl := declB_snd W hiv hBi hd
  -- an argument and its erasure
  have garg : ∀ (i : Nat) a', as'[i]? = some a' →
      ErV E (genSys E ρ N A) C (tm us τ a') ((ts.map an).getD i .box) := by
    intro i a' ha'
    have hi := (List.getElem?_eq_some_iff.1 ha').1
    have h₁ : as[i]? = some as[i] := List.getElem?_eq_getElem (by omega)
    have h₂ : ts[i]? = some ts[i] := List.getElem?_eq_getElem (by omega)
    have := hr h (ho _ (List.getElem_mem _)) (hargs i _ _ h₁ ha') (hty a' (List.mem_of_getElem? ha'))
      (hget i _ _ h₁ h₂)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_map, h₂]
  generalize hx : as' = bs at hsat
  cases hsat with
  | ctorEta _ hlt' => have := congrArg List.length hx; omega
  | ctorSat ps fs rest fds recFds hls hfs hord hperm =>
    rename_i lvls
    have hlx := congrArg List.length hx
    simp only [List.length_append, List.length_ofFn] at hlx
    obtain rfl : rest = [] := List.length_eq_zero_iff.1 (by omega)
    rw [List.append_nil] at hx
    subst hx
    -- the field that the kernel has at the position `q`
    have hq : ∀ (q : Nat) (hq : q < (ι.ctors s c').nfields + (ι.ctors s c').nrecFields),
        (List.ofFn ps ++ fs)[ι.nparams + o.getD q 0]? = some (Fin.append fds recFds ⟨q, hq⟩) := by
      intro q hq
      obtain ⟨j, a, h1, h2, h3⟩ := hperm ⟨q, hq⟩
      rw [List.getD_eq_getElem?_getD, h1, Option.getD_some, List.getElem?_append_right (by simp)]
      simp [h2, h3]
    have key := ErV.ctor (E := E) (X := genSys E ρ N A) (C := C) (η := η) (si := s) (c := c') (ls := fun i => (lvls i){us})
      (ps := fun p => tm us τ (ps p)) (fds := fun f => tm us τ (fds f)) (recFds := fun f => tm us τ (recFds f))
      (tf := fun f => (ts.map an).getD (ι.nparams + o.getD f.val 0) .box)
      (tr := fun f => (ts.map an).getD (ι.nparams + o.getD ((ι.ctors s c').nfields + f.val) 0) .box)
      (qs := fun p => tm us τ ((List.ofFn ps ++ fs).getD p.val (.sort .zero)))
      (tq := fun p => (ts.map an).getD p.val .box) h.cover (W.ctor hdecl) ?_ ?_ ?_ ?_
    · have hterm := ctor_perm (ts := ts.map an) (np := ι.nparams) hmo (by simp; omega)
        (show (N.ctor η s.val c'.val).npars = ι.nparams by rw [hN]; exact hnp)
      have e : ctorTerm (N.ctor η s.val c'.val)
          (List.ofFn fun p : Fin (N.ctor η s.val c'.val).npars => (ts.map an).getD p.val .box)
          (List.ofFn (fun f : Fin (ι.ctors s c').nfields => (ts.map an).getD (ι.nparams + o.getD f.val 0) .box) ++
            List.ofFn (fun f : Fin (ι.ctors s c').nrecFields =>
              (ts.map an).getD (ι.nparams + o.getD ((ι.ctors s c').nfields + f.val) 0) .box)) =
          an (mkApps (.construct (WCtx.iid iv) cv.cidx .nil) ts) := by
        rw [an_mkApps]
        unfold ctorTerm
        rw [show (N.ctor η s.val c'.val).order = (List.range o.length).map o.idxOf by rw [hN],
          show (N.ctor η s.val c'.val).ind = WCtx.iid iv by rw [hN],
          show (N.ctor η s.val c'.val).tag = cv.cidx by rw [hN], hterm]
        rfl
      rw [← e]
      exact key
    · intro p
      have hp : p.val < (List.ofFn ps ++ fs).length := by
        have := Nat.lt_of_lt_of_eq p.isLt (congrArg CtorName.npars hN)
        simp at this ⊢; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
      exact h.typed (hty _ (List.getElem_mem _))
    · intro p
      have hp : p.val < (List.ofFn ps ++ fs).length := by
        have := Nat.lt_of_lt_of_eq p.isLt (congrArg CtorName.npars hN)
        simp at this ⊢; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
      exact garg _ _ (List.getElem?_eq_getElem hp)
    · intro f
      have := garg _ _ (hq f.val (by omega))
      rwa [show (⟨f.val, _⟩ : Fin ((ι.ctors s c').nfields + (ι.ctors s c').nrecFields)) = Fin.castAdd _ f from rfl,
        Fin.append_left] at this
    · intro f
      have := garg _ _ (hq ((ι.ctors s c').nfields + f.val) (by omega))
      rwa [show (⟨_ + f.val, _⟩ : Fin ((ι.ctors s c').nfields + (ι.ctors s c').nrecFields)) = Fin.natAdd _ f from rfl,
        Fin.append_right] at this

/-! ## Literals -/

theorem lit_ctors (W : WEnv E P B R N A w us Old) {η : Head ζ (.inductive natSig)} (hB : B ``Nat = some (.ind η 0))
    {iv : InductiveVal} (hiv : findDecl P ``Nat = some (.inductInfo iv)) (c : Fin (natSig.nctors 0)) :
    ∃ o, MetaOrderOK o (natSig.ctors 0 c).nfields (natSig.ctors 0 c).nrecFields ∧
      N.ctor η 0 c.val = ⟨WCtx.iid iv, c.val, 0, (List.range o.length).map o.idxOf⟩ := by
  obtain ⟨lps, Is, Cs, Rs, orders, hb⟩ := CasesWhred.ProgEnv.block W.prog η
  obtain ⟨hBc, hfc, hfi⟩ := ctor_binds W.prog hb 0 c
  obtain ⟨⟨_, _, _, _, hIB⟩, -, hfd, -, hind, -⟩ := hb
  obtain ⟨-, -, hin, hcx, hnp, -, -, hmo⟩ := hIB.ctor 0 c
  have hn : ``Nat = (Is 0).name := hind _ _ hB
  rw [← hn, hiv] at hfi
  cases hfi
  refine ⟨_, hmo, ?_⟩
  have := W.names.ctor hBc hfc (hin ▸ hn ▸ hiv)
  rw [hcx, hnp] at this
  exact this

theorem isNum_zero {nat : InductiveId} : ∀ {tb : LBTerm}, isNum nat 0 tb = true → tb = .construct nat 0 .nil := by
  intro tb h
  unfold isNum at h
  split at h
  · rw [iidB_eq h]
  · rename_i heq; cases heq
  · cases h

theorem isNum_succ {nat : InductiveId} {v : Nat} : ∀ {tb : LBTerm}, isNum nat (v + 1) tb = true →
    ∃ t, tb = .app (.construct nat 1 .nil) t ∧ isNum nat v t = true := by
  intro tb h
  unfold isNum at h
  split at h
  · rename_i heq; cases heq
  · rename_i heq
    cases heq
    rw [Bool.and_eq_true] at h
    exact ⟨_, by rw [iidB_eq h.1], h.2⟩
  · cases h

/-- The emitted term of a constructor without parameters whose fields keep their order. -/
theorem ctorTerm_nopar {nm : CtorName} {i : InductiveId} {c : Nat} {o : List Nat} (h : nm = ⟨i, c, 0, o⟩)
    (args : List LBTerm) : ctorTerm nm (List.ofFn fun _ : Fin nm.npars => .box) args =
      mkApps (.construct i c .nil) (o.map fun j => args.getD j .box) := by
  subst h; rfl

/-- **A literal of `Nat`.** -/
theorem lit_snd (W : WEnv E P B R N A w us Old) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {v : Nat}
    {t : Metalean.Expr ζ w.lps.length n₀} (he : TrM E B w.lps Γ₀ Δ₀ (.lit (.natVal v)) t)
    {iv : InductiveVal} (hiv : findDecl P ``Nat = some (.inductInfo iv)) (hd : w.declB iv true = true)
    {tb : LBTerm} (hw : isNum (WCtx.iid iv) v tb = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  obtain ⟨η, hB, rfl⟩ := CasesWhred.trM_lit_inv he
  have hdecl := declB_snd W hiv hB hd
  clear he
  induction v generalizing tb with
  | zero =>
    obtain rfl := isNum_zero hw
    obtain ⟨o, hmo, hN⟩ := lit_ctors W hB hiv 0
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := hmo
    obtain rfl : o = [] := List.length_eq_zero_iff.1 (by rw [hp.length_eq]; rfl)
    have hz : ∀ p : Fin ((genSys E ρ N A).N.ctor η (0 : Fin natSig.nsorts).val (0 : Fin (natSig.nctors 0)).val).npars,
        False := fun p => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq p.isLt (congrArg CtorName.npars hN))
    have key := ErV.ctor (E := E) (X := genSys E ρ N A) (C := C) (η := η) (si := 0) (c := 0) (ls := ![]) (ps := ![])
      (fds := ![]) (recFds := ![]) (tf := ![]) (tr := ![]) (qs := fun _ => .sort .zero) (tq := fun _ => .box) h.cover
      (W.ctor hdecl) (fun p => (hz p).elim) (fun p => (hz p).elim) (fun f => f.elim0) (fun f => f.elim0)
    have e := ctorTerm_nopar hN (List.ofFn (![] : Fin 0 → LBTerm) ++ List.ofFn (![] : Fin 0 → LBTerm))
    have key' := Eq.subst (motive := fun x => ErV E (genSys E ρ N A) C _ x) e key
    convert key' using 1
    · simp only [tm, natLitM]
      change Metalean.Expr.ctor _ _ _ _ _ _ _ = _
      congr 1 <;> funext i <;> exact i.elim0
    · rfl
  | succ v ih =>
    obtain ⟨t, rfl, hw'⟩ := isNum_succ hw
    obtain ⟨o, hmo, hN⟩ := lit_ctors W hB hiv 1
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := hmo
    obtain rfl : o = [0] := List.perm_singleton.1 hp
    have hz : ∀ p : Fin ((genSys E ρ N A).N.ctor η (0 : Fin natSig.nsorts).val (1 : Fin (natSig.nctors 0)).val).npars,
        False := fun p => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq p.isLt (congrArg CtorName.npars hN))
    have key := ErV.ctor (E := E) (X := genSys E ρ N A) (C := C) (η := η) (si := 0) (c := 1) (ls := ![]) (ps := ![])
      (fds := ![]) (recFds := ![tm us τ (natLitM η v)]) (tf := ![]) (tr := ![an t]) (qs := fun _ => .sort .zero)
      (tq := fun _ => .box) h.cover
      (W.ctor hdecl) (fun p => (hz p).elim) (fun p => (hz p).elim) (fun f => f.elim0)
      (fun f => by obtain rfl : f = 0 := Subsingleton.elim (α := Fin 1) _ _; exact ih hw')
    have e := ctorTerm_nopar hN (List.ofFn (![] : Fin 0 → LBTerm) ++ List.ofFn (![an t] : Fin 1 → LBTerm))
    have key' := Eq.subst (motive := fun x => ErV E (genSys E ρ N A) C _ x) e key
    convert key' using 1
    · simp only [tm, natLitM]
      change Metalean.Expr.ctor _ _ _ _ _ _ _ = _
      congr 1 <;> funext i
      · exact i.elim0
      · exact i.elim0
      · exact i.elim0
      · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl
    · rfl

/-! ## Quotients -/

/-- **`Quot.mk`.** -/
theorem quotMk_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name} {vs : List Level} {a₁ a₂ a : Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : ConstsIn Old a)
    (he : TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const c vs) (List.toArray ([a₁, a₂, a]))) t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    {q : QuotVal} (hq : findDecl P c = some (.quotInfo q)) (hk : q.kind = .ctor) {tb : LBTerm}
    (hw : rec ls xs k a tb = true) : ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  obtain ⟨η, hB⟩ := W.prog.lookup_quot hq
  rw [hk] at hB
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hB rfl he
  obtain ⟨T, ht⟩ := ht
  have hty := satTr_quot_typed hsat ht
  cases hsat with
  | quotEta _ hlt => simp [quotKindOf, quotArity] at hlt hlen; omega
  | @quotMk _ α₀ r₀ a₀ rest _ u hu =>
    obtain rfl : rest = [] := by cases rest with
      | nil => rfl
      | cons => simp at hlen
    exact ErV.quotMk (X := genSys E ρ N A) h.cover W.quot
      (hr h ho (hargs 2 a a₀ rfl rfl) (hty a₀ (by simp)) hw)

/-- **`Quot.lift`.** -/
theorem quotLift_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name} {vs : List Level} {a₁ a₂ a₃ f a₅ a : Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (hof : ConstsIn Old f) (ho : ConstsIn Old a)
    (he : TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const c vs) (List.toArray ([a₁, a₂, a₃, f, a₅, a]))) t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    {q : QuotVal} (hq : findDecl P c = some (.quotInfo q)) (hk : q.kind = .lift) {tf ta : LBTerm}
    (hd : w.isData ls (mkAppN (.const c vs) (List.toArray ([a₁, a₂, a₃, f, a₅, a]))) = true)
    (hwf : rec ls xs k f tf = true) (hw : rec ls xs k a ta = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (an (.app tf ta)) := by
  have hp := isData_snd W h he ht hd
  obtain ⟨η, hB⟩ := W.prog.lookup_quot hq
  rw [hk] at hB
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hB rfl he
  obtain ⟨T, ht⟩ := ht
  have hty := satTr_quot_typed hsat ht
  cases hsat with
  | quotEta _ hlt => simp [quotKindOf, quotArity] at hlt hlen; omega
  | @quotLift _ α₀ r₀ β₀ f₀ h₀ a₀ rest _ u v hu =>
    obtain rfl : rest = [] := by cases rest with
      | nil => rfl
      | cons => simp at hlen
    exact ErV.quotLift (X := genSys E ρ N A) h.cover hp W.quot
      (hr h hof (hargs 3 f f₀ rfl rfl) (hty f₀ (by simp)) hwf)
      (hr h ho (hargs 5 a a₀ rfl rfl) (hty a₀ (by simp)) hw)

end

end NaturalModel.E4.Gen
