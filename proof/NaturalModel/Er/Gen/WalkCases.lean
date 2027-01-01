import NaturalModel.Er.Gen.WalkAlt
import NaturalModel.Er.Gen.WalkCtor
import NaturalModel.Er.Gen.CasesParts
import NaturalModel.Er.Gen.SelfTag
import NaturalModel.Er.Gen.RecData
import NaturalModel.Er.Gen.WalkFact

/-!
# The walk at a `casesOn`

`cases_snd`: the step `walkCases` is sound. In the branch of a constructor the `casesOn` is its recursor
(`casesOn_parts`), the guards of the branch replace the major premise by the constructor and the indices by those of the
constructor (`cvG_branch`), the computation rule gives the alternative applied to the fields, and the walk goes through
the alternative (`walkAlt_snd`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an anB anB_eq)

variable {ζ : Sigs}

/-! ## The recognizer -/

theorem casesInfo_spec {decls : List ConstantInfo} {c : Name} {ci : CasesInfo} (h : casesInfo? decls c = some ci) :
    ∃ iv alts, findDecl decls ci.indName = some (.inductInfo iv) ∧ ci.arity = casesArity iv ∧
      ci.discrPos = casesMajor iv ∧ ci.altsRange.lower = casesMajor iv + 1 ∧
      ctorAlts decls iv.ctors = some alts ∧ ci.altNumParams = alts.toArray := by
  unfold casesInfo? at h
  split at h
  next T =>
    split at h
    next d I R hd hI hR =>
      dsimp only at h
      split at h
      next j body alts before hj hb ha hbe =>
        split at h
        next hok =>
          cases h
          exact ⟨I, alts, hI, rfl, rfl, rfl, ha, rfl⟩
        next => cases h
      next => cases h
    next => cases h
  next => cases h

theorem walkAlts_get {w : WCtx} {rec : WalkT} {ls : List Local} {k : Nat} :
    ∀ {as : List Expr} {ns : List (List SlotTag × List Slot)} {bs : List (List BinderName × LBTerm)},
      walkAlts w rec ls k as ns bs = true →
      as.length = ns.length ∧ bs.length = ns.length ∧ ∀ (i : Nat) a n b, as[i]? = some a → ns[i]? = some n →
        bs[i]? = some b → b.1.length = n.1.length ∧ walkAlt w rec n.1 ls n.2 k a b.2 = true
  | [], [], [], _ => ⟨rfl, rfl, fun i a n b h => by simp at h⟩
  | a :: as, (n, xs) :: ns, (nms, t) :: bs, h => by
    simp only [walkAlts, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2, h3⟩ := walkAlts_get h.2
    refine ⟨by simp [h1], by simp [h2], fun i a' n' b' ha hn hb => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hn hb
      subst ha hn hb
      exact h.1
    | succ i => exact h3 i a' n' b' (by simpa using ha) (by simpa using hn) (by simpa using hb)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [walkAlts] at h

/-! ## Weakening by the fields -/

section fields

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

theorem wkF_appList {n : Nat} (f : Metalean.Expr ζ 0 n) (as : List (Metalean.Expr ζ 0 n)) :
    wkF s c (f.appList as) = (wkF s c f).appList (as.map (wkF s c)) := by
  rw [wkF_eq, CasesWhred.subst_appList, ← wkF_eq]
  congr 2
  funext a
  exact (wkF_eq a).symm

theorem getD_ofFn_append {α : Type} {a b : Nat} (u : Fin a → α) (v : Fin b → α) {q : Nat} (h : q < a + b) (d : α) :
    (List.ofFn u ++ List.ofFn v).getD q d = Fin.append u v ⟨q, h⟩ := by
  rw [← List.ofFn_fin_append, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos h]
  rfl

theorem fieldArg_eq {n : Nat} {ord : List Nat} (j : Fin ord.length)
    (h : ord.get j < (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) : fieldArg (n := n) (ζ := ζ) s c ord j =
      Fin.append (ι.ctors s c).fieldOrdinary (ι.ctors s c).fieldRecursive ⟨ord.get j, h⟩ :=
  getD_ofFn_append _ _ h _

/-- The emitted order `ord` of the fields undoes the order `o` of the kernel: it has all fields, and the values of the
scope are the fields in the order of the declaration. -/
theorem fieldArg_perm {n : Nat} {o : List Nat} (ho : MetaOrderOK o (ι.ctors s c).nfields (ι.ctors s c).nrecFields) :
    ((List.range o.length).map o.idxOf).length = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields ∧
      (∀ q, q < (ι.ctors s c).nfields + (ι.ctors s c).nrecFields → q ∈ (List.range o.length).map o.idxOf) ∧
      CasesWhred.FieldsPerm o (List.ofFn (fieldArg (n := n) (ζ := ζ) s c ((List.range o.length).map o.idxOf)))
        (ι.ctors s c).fieldOrdinary (ι.ctors s c).fieldRecursive := by
  obtain ⟨-, -, -, -, -, -, -, hp⟩ := ho
  have hol : o.length = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := by
    rw [hp.length_eq, List.length_range]
  have hnd : o.Nodup := hp.nodup_iff.2 List.nodup_range
  have hOl : ((List.range o.length).map o.idxOf).length = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := by
    simp [hol]
  have hOo : ∀ (a : Nat) (ha : a < o.length) (hj : o[a] < ((List.range o.length).map o.idxOf).length),
      ((List.range o.length).map o.idxOf)[o[a]] = a := fun a ha hj => by simp [hnd.idxOf_getElem a ha]
  have hOlt : ∀ (a : Nat) (ha : a < o.length), o[a] < ((List.range o.length).map o.idxOf).length := fun a ha => by
    rw [hOl]; exact List.mem_range.1 (hp.subset (List.getElem_mem ha))
  refine ⟨hOl, fun q hq => ?_, fun a => ?_⟩
  · have hq' : q < o.length := by rw [hol]; exact hq
    exact List.mem_iff_getElem.2 ⟨_, hOlt q hq', hOo q hq' _⟩
  · have ha : a.val < o.length := by rw [hol]; exact a.isLt
    have hj := hOlt a.val ha
    refine ⟨_, fieldArg s c _ ⟨_, hj⟩, List.getElem?_eq_getElem ha, by
      rw [List.getElem?_ofFn, dif_pos hj], ?_⟩
    have e : ((List.range o.length).map o.idxOf).get ⟨o[a.val], hj⟩ = a.val := hOo a.val ha hj
    rw [fieldArg_eq _ (by rw [e]; exact a.isLt)]
    congr 1
    exact Fin.ext e.symm

variable {L : Type} {E : Env ζ} {m n : Nat} {C : Cx ζ L m n}

/-- The scope of a branch covers its context. -/
theorem Cx.Cover.branch (hC : C.Cover) {ls : Fin ι.nlevels → Metalean.Level 0} {ps : Fin ι.nparams → Metalean.Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Metalean.Expr ζ 0 n} {maj : Metalean.Expr ζ 0 n} {ord : List Nat}
    (ho : ∀ q, q < (ι.ctors s c).nfields + (ι.ctors s c).nrecFields → q ∈ ord) :
    (C.branch E η s c ls ps is maj ord).Cover := by
  have key : ∀ q : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields), ∃ w : Fin (m + ord.length),
      (C.branch E η s c ls ps is maj ord).s w =
        Fin.append (ι.ctors s c).fieldOrdinary (ι.ctors s c).fieldRecursive q := by
    intro q
    obtain ⟨j, hj, hq⟩ := List.getElem_of_mem (ho q.val q.isLt)
    refine ⟨Fin.natAdd m ⟨j, hj⟩, ?_⟩
    refine (Fin.append_right _ _ (⟨j, hj⟩ : Fin ord.length)).trans ?_
    rw [fieldArg_eq _ (by simp [hq])]
    congr 1
    exact Fin.ext hq
  intro v
  refine Fin.addCases (fun v => ?_) (fun r => ?_) v
  · refine Fin.addCases (fun v => ?_) (fun f => ?_) v
    · obtain ⟨w, hw⟩ := hC v
      refine ⟨Fin.castAdd _ w, ?_⟩
      refine (Fin.append_left _ _ w).trans ?_
      show wkF s c (C.s w) = _
      rw [hw]
      unfold wkF
      rw [wkN_var, wkN_var]
    · obtain ⟨w, hw⟩ := key (Fin.castAdd _ f)
      refine ⟨w, hw.trans ?_⟩
      rw [Fin.append_left]
      unfold Metalean.CtorSig.fieldOrdinary
      rw [wkN_var]
  · obtain ⟨w, hw⟩ := key (Fin.natAdd _ r)
    refine ⟨w, hw.trans ?_⟩
    rw [Fin.append_right]
    rfl

section self

variable {R : Option (Rc ζ)} {C : Cx ζ (Lab ζ) m n} {ls' : Fin ι.nlevels → Metalean.Level 0}
  {ps : Fin ι.nparams → Metalean.Expr ζ 0 n}

theorem substWF_wkF (hΓ : E[C.Γ] ⊢ ok) :
    SubstWF E C.Γ (C.Γ ++ ((E.get η).block.ctors s c).fieldTele η ls' ps) fun v => wkF s c (.var v) := fun v => by
  rw [← wkF_eq]; exact wk2_typed (hΓ.var v)

theorem SelfOK.fields (h : SelfOK E R C) (G : Guards ζ _) :
    SelfOK E R { C.over (((E.get η).block.ctors s c).fieldTele η ls' ps) (wkF s c) with eqs := G } := fun r hr => by
  obtain ⟨cur, hc, h, ha⟩ := h r hr
  refine ⟨fun a => wkF s c (cur a), fun a => ?_, fun i hi => ?_, fun a => ?_⟩
  · rw [wkF_subst]; exact wk2_typed (hc a)
  · obtain ⟨v, hv, hm, hs⟩ := h i hi
    refine ⟨v, hv, ?_, ?_⟩
    · show (C.mk v).map _ = _
      rw [hm, Option.map_some, Rc.mark_over]
    · show wkF s c (C.s v) = _
      rw [hs, wkF_eq]; rfl
  · obtain ⟨v, hv, hs⟩ := ha a
    exact ⟨v, hv, congrArg (wkF s c) hs⟩

theorem BaseOK.fields {g : Tag} {T : Metalean.Expr ζ 0 n} (h : BaseOK E R C g T) (hΓ : E[C.Γ] ⊢ ok) {G : Guards ζ _}
    (hG : ∀ q ∈ C.eqs, (wkF s c q.1, wkF s c q.2) ∈ G) :
    BaseOK E R { C.over (((E.get η).block.ctors s c).fieldTele η ls' ps) (wkF s c) with eqs := G } g (wkF s c T) := by
  rcases h with h | ⟨r, hr, v, cur, hv, hm, hs⟩
  · exact .inl h
  · refine .inr ⟨r, hr, v, fun a => wkF s c (cur a), hv, ?_, ?_⟩
    · show (C.mk v).map _ = _
      rw [hm, Option.map_some, Rc.mark_over]
    · have := hs.sub (G' := G) (substWF_wkF (η := η) (s := s) (c := c) (ls' := ls') (ps := ps) hΓ) fun q hq => by
        rw [← wkF_eq, ← wkF_eq]; exact hG q hq
      simp only [← wkF_eq] at this
      exact this

theorem TagOK.fields {B : Binds ζ} {g : SlotTag} {T : Metalean.Expr ζ 0 n} (h : TagOK E B R C g T) (hΓ : E[C.Γ] ⊢ ok)
    {G : Guards ζ _} (hG : ∀ q ∈ C.eqs, (wkF s c q.1, wkF s c q.2) ∈ G) :
    TagOK E B R { C.over (((E.get η).block.ctors s c).fieldTele η ls' ps) (wkF s c) with eqs := G } g (wkF s c T) := by
  refine ⟨h.1.fields hΓ hG, fun f hf => (h.2 f hf).sub (substWF_wkF (η := η) (s := s) (c := c) (ls' := ls') (ps := ps) hΓ)
    (fun q hq => ?_) fun v => ⟨v, rfl, wkF_eq _⟩⟩
  rw [← wkF_eq, ← wkF_eq]
  exact hG q hq

/-- A recursive field that is no function is smaller. The type of the major premise is in the inductive block of the
measure, since the type of a term is unique. -/
theorem BaseOK.field (hE : EnvWF E) (hΓ : E[C.Γ] ⊢ ok) {g : Tag} (hg : g ≠ .no) {maj : Metalean.Expr ζ 0 n}
    (h : BaseOK E R C g maj) {is : Fin (ι.nindices s) → Metalean.Expr ζ 0 n} (hmaj : E[C.Γ] ⊢ maj : .ind η s ls' ps is)
    (hd : ∀ l, E[C.Γ] ⊢ .ind η s ls' ps is : .sort l → l.eval ν0 ≠ 0) (k : Fin (ι.ctors s c).nrecFields)
    (har : (ι.ctors s c).recursiveArity k = 0) :
    BaseOK E R { C.over (((E.get η).block.ctors s c).fieldTele η ls' ps) (wkF s c) with
      eqs := (wkF s c maj, fieldNode η s c ls' ps) :: (indexGuards E η s c ls' ps is ++
        C.eqs.map fun q => (wkF s c q.1, wkF s c q.2)) } .lt ((ι.ctors s c).fieldRecursive k) := by
  rcases h with h | ⟨r, hr, v, cur, hv, hm, hs⟩
  · exact absurd h hg
  · have hty : ∃ s' ps' is', E[C.Γ] ⊢ maj : .ind r.ηi s' r.ls ps' is' := by
      have h0 := hs.here hΓ
      cases g with
      | no => exact absurd rfl hg
      | top => obtain ⟨is', hT, -⟩ := h0; exact ⟨_, _, _, hT⟩
      | lt => obtain ⟨s', is', hT, -⟩ := h0; exact ⟨_, _, _, hT⟩
    obtain ⟨s', ps', is', hT⟩ := hty
    obtain ⟨hι, hη, -⟩ := EraseProof.CtorInv.TypeEq.ind_model_head_eq hE hΓ (Defeq.uniqTy hE hΓ hmaj hT)
    subst hι
    obtain rfl := eq_of_heq hη
    refine .inr ⟨r, hr, v, fun a => wkF s c (cur a), hv, ?_, Sm_field hE hΓ hg hs hmaj hd c k har⟩
    show (C.mk v).map _ = _
    rw [hm, Option.map_some, Rc.mark_over]

/-- The state of a walk in the context of a branch. -/
theorem Open.fields {B : Binds ζ} {lps : List Name} {us : Fin lps.length → Metalean.Level 0} {n₀ : Nat}
    {Γ₀ : Ctx ζ lps.length 0 n₀} {Δ₀ : MLCtx ζ lps.length n₀} {τ : Subst ζ 0 n₀ n} {ls : List Local}
    {xs : List Slot} {k : Nat} (h : Open E B R us Γ₀ Δ₀ τ C ls xs k)
    (hok : E[C.Γ ++ ((E.get η).block.ctors s c).fieldTele η ls' ps] ⊢ ok) {G : Guards ζ _}
    (hG : ∀ q ∈ C.eqs, (wkF s c q.1, wkF s c q.2) ∈ G) :
    Open E B R us Γ₀ Δ₀ (fun v => wkF s c (τ v))
      { C.over (((E.get η).block.ctors s c).fieldTele η ls' ps) (wkF s c) with eqs := G } ls xs k := by
  refine ⟨h.ok₀, h.loc, h.nobv, h.fresh, hok, fun v => ?_, h.len, fun i x g hx => ?_, h.self.fields G⟩
  · rw [wkF_subst]
    exact wk2_typed (h.sub v)
  · obtain ⟨v, t, hv, ht, hs, hm, hg⟩ := h.scope i x g hx
    refine ⟨v, t, hv, ht, ?_, ?_, by
      rw [show tm us (fun v => wkF s c (τ v)) t = wkF s c (tm us τ t) from wkF_subst ..]
      exact hg.fields h.wfC hG⟩
    · show wkF s c (C.s v) = _
      rw [hs]
      exact (wkF_subst ..).symm
    · show (C.mk v).map _ = none
      rw [hm]; rfl

/-- What `addFact` changes: one variable gets the fact. -/
theorem addFact_get {f : Fact} : ∀ {xs : List Slot} {i : Nat} {x : FVarId} {g : SlotTag},
    (addFact f xs)[i]? = some (some (x, g)) → ∃ g₀, xs[i]? = some (some (x, g₀)) ∧ g.tag = g₀.tag ∧ (g.fact = g₀.fact ∨ g.fact = some f)
  | [], i, x, g, h => by simp [addFact] at h
  | s :: xs, i, x, g, h => by
    unfold addFact at h
    split at h
    · rename_i heq; cases heq
    · rename_i y t xs' heq
      cases heq
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, rfl, rfl, .inr rfl⟩
      | succ i => exact ⟨g, by simpa using h, rfl, .inl rfl⟩
    · rename_i s' xs' _ heq
      cases heq
      cases i with
      | zero => exact ⟨g, by simpa using h, rfl, .inl rfl⟩
      | succ i =>
        obtain ⟨g₀, h1, h2⟩ := addFact_get (xs := xs) (i := i) (by simpa using h)
        exact ⟨g₀, by simpa using h1, h2⟩

theorem addFact_length {f : Fact} : ∀ {xs : List Slot}, (addFact f xs).length = xs.length
  | [] => rfl
  | s :: xs => by
    unfold addFact
    split
    · rename_i heq; cases heq
    · rename_i heq; cases heq; rfl
    · rename_i heq; cases heq; simp [addFact_length (xs := xs)]

/-- **The fact of a constructor without fields**: the scope of the branch may keep it. -/
theorem Open.nul {B : Binds ζ} {lps : List Name} {us : Fin lps.length → Metalean.Level 0} {n₀ : Nat}
    {Γ₀ : Ctx ζ lps.length 0 n₀} {Δ₀ : MLCtx ζ lps.length n₀} {τ : Subst ζ 0 n₀ n} {ls : List Local}
    {xs : List Slot} {k : Nat} (h : Open E B R us Γ₀ Δ₀ τ C ls xs k) {o : Option Fact} {nf : Nat}
    (hf : nf = 0 → ∀ f, o = some f → FactOK E B C f) : Open E B R us Γ₀ Δ₀ τ C ls (nulScope o nf xs) k := by
  unfold nulScope
  split
  · rename_i f
    refine ⟨h.ok₀, h.loc, h.nobv, h.fresh, h.wfC, h.sub, addFact_length.trans h.len, fun i x g hx => ?_, h.self⟩
    obtain ⟨g₀, h1, h2, h3⟩ := addFact_get hx
    obtain ⟨v, t, hv, ht, hs, hm, hg⟩ := h.scope i x g₀ h1
    refine ⟨v, t, hv, ht, hs, hm, h2 ▸ hg.1, fun f' hf' => ?_⟩
    rcases h3 with h3 | h3
    · exact hg.2 f' (h3 ▸ hf')
    · rw [h3] at hf'
      cases hf'
      exact hf rfl _ rfl
  · exact h

end self

end fields

/-! ## The step -/

section

variable {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx}
  {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}

/-- A constructor of an inductive type of the program. -/
theorem ctor_data (W : WEnv E P B R N A w us Old) {T : Name} {iv : InductiveVal} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} (hB : B T = some (.ind η s)) (hiv : findDecl P T = some (.inductInfo iv)) (c : Fin (ι.nctors s)) :
    ∃ cv o, iv.ctors[c.val]? = some cv.name ∧ findDecl P cv.name = some (.ctorInfo cv) ∧
      cv.numFields = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields ∧ B cv.name = some (.ctor η s c o) ∧
      MetaOrderOK o (ι.ctors s c).nfields (ι.ctors s c).nrecFields ∧
      N.ctor η s.val c.val = ⟨WCtx.iid iv, c.val, ι.nparams, (List.range o.length).map o.idxOf⟩ := by
  obtain ⟨cv, h1, h2, h3, h4, h5, h6⟩ := SimInd.ind_ctor W.prog hB hiv c
  obtain ⟨ι', η', s', c', o, hBc, hci, -, -, hmo, hBi⟩ := W.prog.lookup_ctor h2
  rw [h5, hB] at hBi
  simp only [Option.some.injEq, MBinding.ind.injEq] at hBi
  obtain ⟨rfl, e1, e2⟩ := hBi
  cases e1; cases e2
  obtain rfl : c = c' := Fin.ext (h6.symm.trans hci)
  have := W.names.ctor hBc h2 (h5.symm ▸ hiv)
  rw [h6, h4] at this
  exact ⟨cv, o, h1, h2, h3, hBc, hmo, this⟩

variable {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

theorem fieldTags_length (decls : List ConstantInfo) (self : Option SelfW) (g : Tag) (T : Name) (c n : Nat) :
    (fieldTags decls self g T c n).length = n := by
  unfold fieldTags
  repeat' split
  all_goals simp

/-- What the tag `lt` of a field says. -/
theorem fieldTags_get {decls : List ConstantInfo} {self : Option SelfW} {g : Tag} {T : Name} {c n i : Nat} {g' : Tag}
    (h : (fieldTags decls self g T c n)[i]? = some g') : g' = .no ∨ g' = .lt ∧ g ≠ .no ∧
      ∃ r ivs minors j mi h', findConst decls (mkRecName T) = some (.recInfo r) ∧
        recData decls r = some (ivs, minors, j) ∧ r.name = mkRecName T ∧ r.getMajorInduct = T ∧
        minors[recOff ivs j + c]? = some mi ∧ h' ∈ mi.ihs ∧ h'.field = i ∧ h'.binders = .nil := by
  have rep : ∀ {i : Nat}, (List.replicate n Tag.no)[i]? = some g' → g' = .no := fun h =>
    List.eq_of_mem_replicate (List.mem_of_getElem? h)
  unfold fieldTags at h
  split at h
  · exact .inl (rep h)
  · exact .inl (rep h)
  · rename_i hg
    split at h
    case h_2 => exact .inl (rep h)
    rename_i r hr
    split at h
    case h_2 => exact .inl (rep h)
    rename_i ivs minors j hd
    split at h
    case isFalse => exact .inl (rep h)
    rename_i hn
    split at h
    case h_2 => exact .inl (rep h)
    rename_i mi hmi
    rw [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨f, hf, hg'⟩ := h
    obtain ⟨hf1, hf2⟩ := List.getElem?_eq_some_iff.1 hf
    simp only [List.getElem_range] at hf2
    subst hf2
    split at hg'
    · rename_i hany
      obtain ⟨h', hm, hp⟩ := List.any_eq_true.1 hany
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hp
      exact .inr ⟨hg'.symm, hg, r, ivs, minors, j, mi, h', hr, hd, hn.1, hn.2, hmi, hm, hp.1, hp.2⟩
    · exact .inl hg'.symm

/-- **The tags of the fields are right** in the branch of a constructor. -/
theorem fieldTags_snd (W : WEnv E P B R N A w us Old) {T : Name} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} (hBT : B T = some (.ind η s)) (hΓ : E[C.Γ] ⊢ ok) {c : Fin (ι.nctors s)} {o : List Nat} {x : Name}
    (hBc : B x = some (.ctor η s c o)) (hmo : MetaOrderOK o (ι.ctors s c).nfields (ι.ctors s c).nrecFields)
    {g : Tag} {maj : Metalean.Expr ζ 0 n} (h : BaseOK E R C g maj) {ls : Fin ι.nlevels → Metalean.Level 0}
    {ps : Fin ι.nparams → Metalean.Expr ζ 0 n} {is : Fin (ι.nindices s) → Metalean.Expr ζ 0 n}
    (hmaj : E[C.Γ] ⊢ maj : .ind η s ls ps is)
    (hd : ∀ l, E[C.Γ] ⊢ .ind η s ls ps is : .sort l → l.eval ν0 ≠ 0) (nf i : Nat) (g' : Tag)
    (hi : i < ((List.range o.length).map o.idxOf).length)
    (hg : (fieldTags w.decls w.self g T c.val nf)[i]? = some g') :
    BaseOK E R { C.over (((E.get η).block.ctors s c).fieldTele η ls ps) (wkF s c) with
      eqs := (wkF s c maj, fieldNode η s c ls ps) :: (indexGuards E η s c ls ps is ++
        C.eqs.map fun q => (wkF s c q.1, wkF s c q.2)) } g'
      (fieldArg s c ((List.range o.length).map o.idxOf) ⟨i, hi⟩) := by
  rcases fieldTags_get hg with rfl | ⟨rfl, hg0, r, ivs, minors, j, mi, h', hr, hrd, hn, hmaj', hmi, hm, hf, hb⟩
  · exact .inl rfl
  · obtain ⟨ι', η', s', orders, hB', rfl, hord, hmin⟩ := recData_ihs W.prog W.sub (hn.symm ▸ hr) hrd (hmaj'.symm ▸ hn)
    rw [hmaj', hBT] at hB'
    simp only [Option.some.injEq, MBinding.ind.injEq] at hB'
    obtain ⟨rfl, e1, e2⟩ := hB'
    cases e1; cases e2
    obtain rfl := hord _ _ _ _ hBc
    obtain ⟨mi', hmi', hihs⟩ := hmin c
    obtain rfl : mi = mi' := Option.some.inj (hmi.symm.trans hmi')
    have hmem := List.mem_map_of_mem (f := fun h : RecIH => (h.member, h.field, h.binders.length)) hm
    rw [hihs] at hmem
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 hmem
    simp only [Prod.mk.injEq] at hk
    obtain ⟨hk1, hk2, hk3⟩ := hk
    obtain ⟨hOl, -, hperm⟩ := fieldArg_perm (ζ := ζ) (n := n) hmo
    obtain ⟨q, a, h1, h2, h3⟩ := hperm (Fin.natAdd _ k)
    have hq : q = i := by
      rw [← hf, ← hk2, List.getD_eq_getElem?_getD]
      have : (orders s c)[(ι.ctors s c).nfields + k.val]? = some q := h1
      rw [this]; rfl
    subst hq
    rw [List.getElem?_ofFn, dif_pos hi] at h2
    rw [Option.some.inj h2, show a = (ι.ctors s c).fieldRecursive k from
      h3.symm.trans (Fin.append_right (ι.ctors s c).fieldOrdinary (ι.ctors s c).fieldRecursive k)]
    exact h.field W.wf hΓ hg0 hmaj hd k (by rw [hk3, hb]; rfl)

/-- **A `casesOn` with all its arguments.** -/
theorem cases_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hr : Snd E B R ρ N A w us Old rec)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name} {vs : List Level} {as : List Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : ∀ a ∈ as, ConstsIn Old a)
    (he : TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const c vs) as.toArray) t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    {ci : CasesInfo} {iv : InductiveVal} (hci : casesInfo? w.decls c = some ci)
    (hiv : findConst w.decls ci.indName = some (.inductInfo iv)) (hl : as.length = ci.arity) {tb : LBTerm}
    (hw : walkCases w rec ci iv ls xs k (mkAppN (.const c vs) as.toArray) as tb = true) :
    ErV E (genSys E ρ N A) C (tm us τ t) (an tb) := by
  unfold walkCases at hw
  split at hw
  case h_2 => cases hw
  rename_i i np tmaj brs mj hmj
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨hi, rfl⟩, hd⟩, hde⟩, hdm⟩, hwm⟩, hwa⟩ := hw
  obtain rfl := iidB_eq hi
  -- the recognizer
  obtain ⟨iv', alts, hiv', har, hdp, hlo, halts, hanp⟩ := casesInfo_spec hci
  obtain rfl : iv = iv' := by
    have := hiv.symm.trans hiv'
    simpa using this
  have hivP := OracleWhnf.findConst_sub W.sub hiv
  have hname : iv.name = ci.indName := (findDecl_eq_some hivP).2
  obtain ⟨ι, η, s, hBT, hnp, hni, hnc⟩ := W.prog.lookup_ind hivP
  have hcs : (⟨w.decls, fun _ => false, fun _ => none⟩ : EvalEnv).casesOn? c = some iv := by
    unfold EvalEnv.casesOn?
    simp only [hci]
    rw [show findDecl w.decls ci.indName = _ from hiv]
  obtain ⟨nl, ηc, orders, hBc, hcM, hcA, hord, lsR, lR, PS, MS, MINS, IS, hparts⟩ :=
    CasesWhred.casesOn_parts W.prog W.sub hcs (hname ▸ hBT)
  -- the kernel term
  have hns : ¬ SpecialHead B (.const c vs) := by
    rintro ⟨c', us'', b, h1, h2, h3⟩
    cases h1; rw [hBc] at h2; cases h2; cases h3
  obtain ⟨h', xs', hh', hxs, rfl⟩ := CasesWhred.trM_spine_inv hns as he
  obtain ⟨lsc, rfl⟩ := CasesWhred.trM_const_inv hBc hh'
  have hxl : xs'.length = casesArity iv := by rw [← hxs.length_eq, hl, har]
  let x₀ : Subst ζ w.lps.length (0 + casesArity iv) n₀ := fun v => xs'[v.val]'(by have := v.isLt; omega)
  have hx₀ : List.ofFn x₀ = xs' := by
    refine List.ext_getElem (by simp [hxl]) fun i h₁ h₂ => by simp [x₀]
  let x : Subst ζ 0 (0 + casesArity iv) n := fun v => tm us τ (x₀ v)
  let lsc' : Metalean.Param nl → Metalean.Level 0 := fun i => (lsc i){us}
  have hT : tm us τ ((Metalean.Expr.const ηc lsc).appList xs') = (Metalean.Expr.const ηc lsc').appList (List.ofFn x) := by
    rw [← hx₀]
    show ((((Metalean.Expr.const ηc lsc).appList (List.ofFn x₀)){us}).subst τ) = _
    rw [ML.Expr.instL_appList, CasesWhred.subst_appList]
    congr 1
    show (List.map _ (List.ofFn x₀)).map _ = _
    rw [List.map_map, List.map_ofFn]
    rfl
  have hMl : casesMajor iv < 0 + casesArity iv := by omega
  have hred := (hparts lsc' x).1 hMl
  have hpT := isData_snd W h he ht hde
  have htyT := h.typed ht
  have hargs := InstPre.appList_inv ht.choose_spec
  rw [hT] at hpT htyT ⊢
  obtain ⟨U, htyU⟩ := htyT
  have hdR := Metalean.WHRedS.defeq W.wf h.wfC hred htyU
  have hR := hdR.right
  obtain ⟨hal, hps, hms, hmins, his, hmajT⟩ := Defeq.recr_typed W.wf hR
  -- the major premise
  rw [hdp] at hmj
  obtain ⟨m', hxm, hm'⟩ := CasesWhred.forall₂_getElem? hxs hmj
  have hmm : m' = x₀ ⟨casesMajor iv, hMl⟩ := by
    have := (List.getElem?_eq_some_iff.1 hxm).2
    exact this.symm
  have htm : ∃ T, E[Γ₀] ⊢ m' : T := hargs.2 m' (List.mem_of_getElem? hxm)
  have hdecl := declB_snd W hivP hBT hd
  -- the alternatives
  obtain ⟨hal1, hal2, halg⟩ := walkAlts_get hwa
  obtain ⟨hkl, hkg⟩ := StepsCasesCase.ctorAlts_get halts
  have hnsl : (altTags w ci iv ls xs mj).length = ι.nctors s := by simp [altTags, altNs, hanp, hkl, hnc]
  have cdata : ∀ q : Fin (ι.nctors s), ∃ cv o, iv.ctors[q.val]? = some cv.name ∧
      findDecl P cv.name = some (.ctorInfo cv) ∧
      cv.numFields = (ι.ctors s q).nfields + (ι.ctors s q).nrecFields ∧ B cv.name = some (.ctor η s q o) ∧
      MetaOrderOK o (ι.ctors s q).nfields (ι.ctors s q).nrecFields ∧
      N.ctor η s.val q.val = ⟨WCtx.iid iv, q.val, ι.nparams, (List.range o.length).map o.idxOf⟩ :=
    ctor_data W hBT hivP
  have hns' : ∀ q : Fin (ι.nctors s), (altTags w ci iv ls xs mj)[q.val]? =
      some (withFact (factOf w.decls w.self ls xs mj iv q.val ((ι.ctors s q).nfields + (ι.ctors s q).nrecFields))
        (fieldTags w.decls w.self (tagOf xs mj) ci.indName q.val ((ι.ctors s q).nfields + (ι.ctors s q).nrecFields)),
        nulScope (factOf w.decls w.self ls xs mj iv q.val ((ι.ctors s q).nfields + (ι.ctors s q).nrecFields))
          ((ι.ctors s q).nfields + (ι.ctors s q).nrecFields) xs) := by
    intro q
    obtain ⟨cv, o, h1, h2, h3, -⟩ := cdata q
    obtain ⟨cv', h4, h5⟩ := hkg q.val _ h1
    have := OracleWhnf.findConst_sub W.sub h4
    rw [h2] at this
    cases this
    simp [altTags, altNs, hanp, h5, h3]
  let br := fun q : Fin (ι.nctors s) => brs.getD q.val (List.nil, .box)
  have hbr : ∀ q : Fin (ι.nctors s), brs[q.val]? = some (br q) := fun q => by
    have : q.val < brs.length := by rw [hal2, hnsl]; exact q.isLt
    simp [br, List.getD_eq_getElem?_getD, this]
  show ErV E (genSys E ρ N A) C _ (.case (WCtx.iid iv, iv.numParams) (an tmaj) (anB brs))
  rw [anB_eq]
  refine ErV.cas (X := genSys E ρ N A) (η := η) (si := s) (nms := fun q => List.replicate (br q).1.length .anon)
    (tb := fun q => an (br q).2) cvIn_gen h.cover (W.cas hdecl) hpT ?_ hmajT ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := isData_snd W h hm' htm hdm
    rw [hmm] at this
    exact this
  · intro q
    obtain ⟨cv, o, -, -, -, -, -, hN⟩ := cdata q
    show (N.ctor η s.val q.val).ind = _ ∧ (N.ctor η s.val q.val).npars = _
    rw [hN]; exact ⟨rfl, hnp.symm⟩
  · intro q
    obtain ⟨cv, o, -, -, -, -, -, hN⟩ := cdata q
    show (List.map _ brs)[(N.ctor η s.val q.val).tag]? = _
    rw [hN, List.getElem?_map, hbr q]
    rfl
  · intro b hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb'
    refine ⟨⟨i, by rw [← hnsl, ← hal2]; exact hi⟩, ?_⟩
    simp [br, List.getD_eq_getElem?_getD, hi]
  · intro q
    obtain ⟨cv, o, -, -, -, -, hmo, hN⟩ := cdata q
    show (List.replicate _ _).length = (N.ctor η s.val q.val).order.length
    rw [hN]
    have hq1 : q.val < (as.drop ci.altsRange.lower).length := by rw [hal1, hnsl]; exact q.isLt
    have := (halg q.val _ _ _ (List.getElem?_eq_getElem hq1) (hns' q) (hbr q)).1
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := hmo
    simp [this, hp.length_eq, withFact_length, fieldTags_length]
  · have := hr h (ho mj (List.mem_of_getElem? hmj)) hm' htm hwm
    rw [hmm] at this
    exact this
  · intro q
    exact ⟨_, wk2_typed htyU⟩
  · intro q
    obtain ⟨cv, o, hcq, -, -, hBcv, hmo, hN⟩ := cdata q
    obtain rfl := hord _ _ _ _ hBcv
    have hB : Metalean.InductiveWF E (E.get η).block := (W.wf.entryWF η).block
    have hokB : E[C.Γ ++ ((E.get η).block.ctors s q).fieldTele η lsR{lsc'} fun p => ((PS p){lsc'}).subst x] ⊢ ok :=
      Metalean.TeleWF.appendCtxWF ((hB.ctors s q).fieldTele rfl h.wfC hps) h.wfC
    obtain ⟨hOl, hmem, hperm⟩ := fieldArg_perm (ζ := ζ) (n := n) hmo
    have hdm' := isData_snd W h hm' htm hdm
    rw [hmm] at hdm'
    have htags := fun i g' hi => fieldTags_snd W hBT h.wfC (c := q) hBcv hmo (hmm ▸ tagOf_snd h hm') hmajT (fun l hl h0 =>
        Bool.false_ne_true (hdm'.symm.trans ((pfL2_ok W.wf _ _ _ _ h.wfC hmajT hl).2 h0)))
      ((ι.ctors s q).nfields + (ι.ctors s q).nrecFields) i g' hi
    show ErV E (genSys E ρ N A) (C.branch E η s q _ _ _ _ (N.ctor η s.val q.val).order) _ (an (br q).2)
    rw [show (N.ctor η s.val q.val).order = (List.range (orders s q).length).map (orders s q).idxOf by rw [hN]]
    generalize (List.range (orders s q).length).map (orders s q).idxOf = ord at hOl hmem hperm htags ⊢
    -- the computation rule in the branch
    obtain ⟨hcg, hcgT⟩ := cvG_branch W.wf h.wfC hR q (C.eqs.map fun p => (wkF s q p.1, wkF s q p.2))
    let x' : Subst ζ 0 (0 + casesArity iv) _ := fun v => wkF s q (x v)
    have hbR : branchRhs E η s q lsR{lsc'} lR{lsc'} (fun p => ((PS p){lsc'}).subst x) (fun t => ((MS t){lsc'}).subst x)
        (fun t k => ((MINS t k){lsc'}).subst x) =
        (E.get η).block.iotaRhs η lsR{lsc'} lR{lsc'} (fun p => ((PS p){lsc'}).subst x')
          (fun t => ((MS t){lsc'}).subst x') (fun t k => ((MINS t k){lsc'}).subst x') s q
          (ι.ctors s q).fieldOrdinary (ι.ctors s q).fieldRecursive := by
      simp only [x', wkF_subst]
      rfl
    have hkl' : casesMajor iv + 1 + q.val < 0 + casesArity iv := by have := q.isLt; omega
    rw [hbR] at hcg hcgT
    have hd3 := Metalean.WHRedS.defeq W.wf hokB ((hparts lsc' x').2 q _ _ _ (by simp [hOl]) hperm hkl') hcgT
    -- the alternative
    have hq1 : q.val < (as.drop ci.altsRange.lower).length := by rw [hal1, hnsl]; exact q.isLt
    have hwq := (halg q.val _ _ _ (List.getElem?_eq_getElem hq1) (hns' q) (hbr q)).2
    generalize halt : (as.drop ci.altsRange.lower)[q.val] = alt at hwq
    have halt' : as[casesMajor iv + 1 + q.val]? = some alt := by
      rw [← halt, ← hlo, List.getElem_drop, List.getElem?_eq_getElem]
    obtain ⟨a', hxa, ha'⟩ := CasesWhred.forall₂_getElem? hxs halt'
    have hma : a' = x₀ ⟨casesMajor iv + 1 + q.val, hkl'⟩ := ((List.getElem?_eq_some_iff.1 hxa).2).symm
    have e2 : x' ⟨casesMajor iv + 1 + q.val, hkl'⟩ = tm us (fun v => wkF s q (τ v)) a' := by
      rw [hma]; exact (wkF_subst ..).symm
    rw [e2] at hd3
    have hopen := h.open.fields (s := s) (c := q) hokB (G :=
      (wkF s q (x ⟨casesMajor iv, hMl⟩), fieldNode η s q lsR{lsc'} fun p => ((PS p){lsc'}).subst x) ::
        (indexGuards E η s q lsR{lsc'} (fun p => ((PS p){lsc'}).subst x) (fun i => ((IS i){lsc'}).subst x) ++
          C.eqs.map fun p => (wkF s q p.1, wkF s q p.2)))
      (fun p hp => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)))
    have hcov : (C.branch E η s q lsR{lsc'} (fun p => ((PS p){lsc'}).subst x) (fun i => ((IS i){lsc'}).subst x)
        (x ⟨casesMajor iv, hMl⟩) ord).Cover := h.cover.branch hmem
    rw [← Cx.first_zero (C := Cx.of _ _ _ _) (fieldArg (n := n) (ζ := ζ) s q ord)] at hopen
    -- the fact of a constructor without fields
    replace hopen := hopen.nul (o := factOf w.decls w.self ls xs mj iv q.val ((ι.ctors s q).nfields + (ι.ctors s q).nrecFields))
      (nf := (ι.ctors s q).nfields + (ι.ctors s q).nrecFields) fun h0 f hf => by
        obtain ⟨Tm, htmT⟩ := htm
        obtain ⟨vy, hfe, hfc, hfd⟩ := factOf_snd W h hm' htmT hf
        rw [hcq] at hfc
        rw [hfe.trans (show _ = (⟨vy.val, m, 0, cv.name⟩ : Fact) by rw [← Option.some.inj hfc, h0])]
        rw [hmm] at hfd
        exact FactOK.branch (ord := ord) W.wf h.wfC hmajT (Defeq.retype W.wf h.wfC hfd hmajT) hBcv hperm
          (indexGuards E η s q lsR{lsc'} (fun p => ((PS p){lsc'}).subst x) (fun i => ((IS i){lsc'}).subst x) ++
            C.eqs.map fun p => (wkF s q p.1, wkF s q p.2)) 0 (Nat.zero_le _) (by omega)
    have key := walkAlt_snd W hr hcov _ 0 (Nat.zero_le _) (by
        rw [Nat.zero_add, withFact_length, fieldTags_length]; exact hOl.symm)
      (fun i g' hi hg => by
        rw [show (⟨0 + i, hi⟩ : Fin ord.length) = ⟨i, by omega⟩ from Fin.ext (Nat.zero_add i)]
        obtain ⟨hg1, hg2⟩ := withFact_get hg
        refine ⟨(htags i g'.tag _ hg1).first _ _ hi, fun f hf => ?_⟩
        rcases hg2 with hg2 | ⟨hg2, hlen⟩
        · rw [hg2] at hf; cases hf
        · obtain ⟨Tm, htmT⟩ := htm
          obtain ⟨vy, hfe, hfc, hfd⟩ := factOf_snd W h hm' htmT (hg2.symm.trans hf)
          rw [hcq] at hfc
          rw [fieldTags_length] at hlen
          rw [hfe.trans (show _ = (⟨vy.val, m, 0 + i + 1, cv.name⟩ : Fact) by
            rw [← Option.some.inj hfc, ← hlen, Nat.zero_add])]
          rw [hmm] at hfd
          exact FactOK.branch (ord := ord) W.wf h.wfC hmajT (Defeq.retype W.wf h.wfC hfd hmajT) hBcv hperm
            (indexGuards E η s q lsR{lsc'} (fun p => ((PS p){lsc'}).subst x) (fun i => ((IS i){lsc'}).subst x) ++
              C.eqs.map fun p => (wkF s q p.1, wkF s q p.2)) (0 + i + 1) hi (by omega)) hopen
      (ho alt (List.mem_of_getElem? halt')) ha' (hargs.2 a' (List.mem_of_getElem? hxa)) ⟨_, hd3.right⟩ hwq
    exact key.conv cvIn_gen hcov (.trans (.defeq (wk2_typed hdR)) (.trans hcg (.defeq hd3)))

end

end NaturalModel.E4.Gen
