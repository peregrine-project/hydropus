import EraseProof.Machine.CollectM

/-!
# The reads of the `.machine` closure

`RunM`: the facts of a successful run of `closureM` (`closureM_ok`), which computes the closure of
a program's declarations under dependencies, and its lemmas: a declaration of the
closure that is no `@[extern]` leaf was scanned by `closureStep` or is a companion recursor
(`scanS`); the expressions the semantics reads were scanned except the value of a leaf
(`read`), and so were the compiled pre-definitions of the declarations that are no leaf
(`readPre`). A definition recognized as a `casesOn`, and the declaration whose step returns a
companion, are no leaves (`leaf_false_of_recog`, `leaf_false_of_step`).

Counterpart: none (MetaRocq's erasure takes a closed environment).
-/

open Lean Erasure EraseProof
open EraseProof.CollectSpec EraseProof.CollectSub EraseProof.NonRec EraseProof.Extend

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- The facts of a successful run of `closureM`. -/
structure RunM (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (cases : List Name) : Prop where
  closed : ∀ ci ∈ P, NamesClosed P ci
  hview : ViewAgrees view P
  sub : ∀ ci ∈ decls, ci ∈ P
  scan : ∀ ci ∈ decls, ScannedM view cfg (Covered view cfg decls) decls cases ci

/-- A definition that the view recognizes as a `casesOn` is no `@[extern]` leaf. -/
theorem leaf_false_of_recog {view : EnvView} {cfg : ErasureConfig} {d : DefinitionVal} {x}
    (h : recognizeCasesOn view (.defnInfo d) = some x) : externLeaf view cfg (.defnInfo d) = false := by
  simp [externLeaf, h]

/-- A declaration whose step returns a companion recursor is no `@[extern]` leaf. -/
theorem leaf_false_of_step {view : EnvView} {cfg : ErasureConfig} {ci r : ConstantInfo}
    {ns : List Name} (h : closureStep view cfg ci = .ok (ns, some r)) :
    externLeaf view cfg ci = false := by
  have spec := closureStep_spec h
  rcases (spec.2.2.2.2.2.2.2 _ rfl).2 with ⟨d, rfl⟩ | ⟨iv, rfl⟩
  · rcases spec.2.2.2.1 d rfl with ⟨-, hnone, -⟩ | ⟨I, R, ctors, hrec, -⟩
    · cases hnone
    · exact leaf_false_of_recog hrec
  · rfl

namespace RunM

variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {cases : List Name}
  (hr : RunM P view cfg decls cases)
include hr

/-- A declaration of the closure is the first of its name. -/
theorem fd {y : ConstantInfo} (hy : y ∈ decls) : findDecl decls y.name = some y := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (findDecl_isSome_iff.2 (List.mem_map_of_mem hy))
  obtain ⟨hz1, hz2⟩ := findDecl_eq_some hz
  rw [hz, eq_of_name hr.hview (hr.sub z hz1) (hr.sub y hy) hz2]

/-- A covered name is found in the closure, as a declaration that is not a recursor or a recursor
that `declExclusion` accepts. -/
theorem cov {n : Name} (h : Covered view cfg decls n) :
    ∃ y, findDecl decls n = some y ∧ y ∈ decls ∧
      ∀ R, y = .recInfo R → declExclusion view cfg y = .ok () := by
  obtain ⟨y, hy, rfl, hr'⟩ := h
  exact ⟨y, hr.fd hy, hy, hr'⟩

/-- The view returns the closure's declarations. -/
theorem vw {y : ConstantInfo} (hy : y ∈ decls) : view.find? y.name = some y :=
  hr.hview y (hr.sub y hy)

/-- A declaration of the closure that is no `@[extern]` leaf and has no compiled body is `Scanned`. -/
theorem scanS {ci : ConstantInfo} (hci : ci ∈ decls) (hnl : externLeaf view cfg ci = false)
    (hnc : compiledLeaf view cfg ci = false) :
    Scanned view cfg (Covered view cfg decls) decls cases ci := by
  rcases hr.scan ci hci with h | ⟨hleaf, -⟩ | ⟨hleaf, -⟩
  · exact h
  · rw [hleaf] at hnl; cases hnl
  · rw [hleaf] at hnc; cases hnc

/-- A declaration of the closure that is not a recursor was scanned by `closureStep`. -/
theorem scanned {ci : ConstantInfo} (hci : ci ∈ decls) (hnr : ∀ R, ci ≠ .recInfo R)
    (hnl : externLeaf view cfg ci = false) (hnc : compiledLeaf view cfg ci = false) :
    ∃ ns ro, closureStep view cfg ci = .ok (ns, ro) ∧ (∀ n ∈ ns, Covered view cfg decls n) ∧
      (∀ r, ro = some r → r ∈ decls) ∧ (∀ r d, ro = some r → ci = .defnInfo d → ci.name ∈ cases) := by
  rcases hr.scanS hci hnl hnc with h | ⟨R, rfl, -⟩
  · exact h
  · exact absurd rfl (hnr R)

/-- The constructors and block members of an inductive of the closure are covered. -/
theorem ind_reads {iv : InductiveVal} (hiv : .inductInfo iv ∈ decls) :
    (∀ n ∈ iv.ctors, Covered view cfg decls n) ∧ ∀ n ∈ iv.all, Covered view cfg decls n := by
  obtain ⟨ns, ro, hcs, hns, -, -⟩ := hr.scanned hiv nofun rfl rfl
  have spec := closureStep_spec hcs
  refine ⟨fun n hn => hns n ((spec.2.2.2.2.2.1 iv rfl).1 n hn), fun n hn => ?_⟩
  rcases spec.2.2.1 n hn with h | h
  · exact hns n h
  · exact ⟨_, hiv, h.symm, nofun⟩

/-- The constructors and block members of an inductive of the closure are names of the closure. -/
theorem inds : ∀ iv, .inductInfo iv ∈ decls →
    (∀ n ∈ iv.ctors, n ∈ decls.map (·.name)) ∧ ∀ n ∈ iv.all, n ∈ decls.map (·.name) :=
  fun _ hiv => ⟨fun n hn => ((hr.ind_reads hiv).1 n hn).mem,
    fun n hn => ((hr.ind_reads hiv).2 n hn).mem⟩

/-- An inductive of the program named like a covered name is the closure's. -/
theorem ind_of_view {T : Name} {I : InductiveVal} (hI : view.find? T = some (.inductInfo I))
    (hT : Covered view cfg decls T) : .inductInfo I ∈ decls := by
  obtain ⟨y, hy, hyn, -⟩ := hT
  have h := hr.vw hy
  rw [hyn, hI] at h
  cases h
  exact hy

/-- On the two lists, the recognizer's reads agree when the inductive and the recursor are the
closure's. -/
theorem reads_agree {d : DefinitionVal} {iv : InductiveVal} {R : RecursorVal} {T : Name}
    (hd : .defnInfo d ∈ decls) (hT : d.name = .str T "casesOn")
    (hI : viewFind view T = [.inductInfo iv]) (hR : viewFind view (mkRecName T) = [.recInfo R])
    (hIdecl : .inductInfo iv ∈ decls) (hRdecl : .recInfo R ∈ decls) :
    ∀ x, (CasesReads (recogList view (.defnInfo d) iv R) T x ∨ CasesReads decls T x) →
      x ∈ (recogList view (.defnInfo d) iv R).map (·.name) ∧ x ∈ decls.map (·.name) :=
  reads_agree_of hr.closed hr.hview hr.sub hr.inds hd hT hI hR hIdecl hRdecl

/-- A `casesOn` that the view recognizes is recognized on the closure. -/
theorem recog_ds {d : DefinitionVal} {I : InductiveVal} {R : RecursorVal}
    {ctors : List ConstantInfo} (hd : .defnInfo d ∈ decls)
    (hrec : recognizeCasesOn view (.defnInfo d) = some (I, R, ctors)) (ax : ConstantInfo → Bool)
    (rp : ConstantInfo → Option Lean.Expr := fun _ => none) :
    EvalEnv.casesOn? ⟨decls, ax, rp⟩ d.name = some I ∧ .inductInfo I ∈ decls ∧
      .recInfo R ∈ decls ∧ ∃ T, d.name = .str T "casesOn" ∧ R.name = mkRecName T ∧
      ctors = I.ctors.flatMap (viewFind view) := by
  obtain ⟨T, hT, hI, hR, hct, hc⟩ := recognize_iff.1 hrec
  obtain ⟨hIf, hIn⟩ := viewFind_eq hI
  obtain ⟨hRf, hRn⟩ := viewFind_eq hR
  obtain ⟨ns, ro, hcs, hns, hro, -⟩ := hr.scanned hd nofun (leaf_false_of_recog hrec) (compiled_false_of_recog hrec)
  have spec := closureStep_spec hcs
  rcases spec.2.2.2.1 d rfl with ⟨hnone, -, -⟩ | ⟨I', R', ctors', hrec', hIns, hro', -⟩
  · rw [hnone] at hrec; cases hrec
  rw [hrec] at hrec'
  simp only [Option.some.injEq, Prod.mk.injEq] at hrec'
  obtain ⟨rfl, rfl, rfl⟩ := hrec'
  have hIdecl : .inductInfo I ∈ decls := hr.ind_of_view hIf (hIn ▸ hns _ hIns)
  have hRdecl : .recInfo R ∈ decls := hro _ hro'
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
  have hc' : casesInfo? decls d.name = some c := by
    refine casesInfo?_congr hc fun T' hT' x hx => ?_
    have hTT : T' = T := by
      have h2 : Name.str T "casesOn" = Name.str T' "casesOn" := hT.symm.trans hT'
      injection h2 with h; exact h.symm
    subst hTT
    obtain ⟨h1, h2⟩ := hr.reads_agree hd hT hI hR hIdecl hRdecl x (.inl hx)
    exact findConst_agree (recog_view (hr.vw hd) hI hR) (fun y hy => hr.vw hy) h1 h2
  obtain ⟨T', I'', hn, hind, -, -, -⟩ := casesInfo?_name hc'
  have hTT : T' = T := by
    have h2 : Name.str T "casesOn" = Name.str T' "casesOn" := hT.symm.trans hn
    injection h2 with h; exact h.symm
  subst hTT
  refine ⟨?_, hIdecl, hRdecl, T', hT, hRn, hct⟩
  unfold EvalEnv.casesOn?
  simp only [hc', hind]
  rw [← hIn, hr.fd hIdecl]

/-- A `casesOn` recognized on the closure is recognized by the view. -/
theorem recog_of_ds {d : DefinitionVal} {iv : InductiveVal} (hd : .defnInfo d ∈ decls)
    {ax : ConstantInfo → Bool} {rp : ConstantInfo → Option Lean.Expr}
    (hcs : EvalEnv.casesOn? ⟨decls, ax, rp⟩ d.name = some iv) :
    .inductInfo iv ∈ decls ∧ ∃ R ctors, recognizeCasesOn view (.defnInfo d) = some (iv, R, ctors) :=
  recog_of_ds_of hr.closed hr.hview hr.sub hr.inds hd hcs

/-- Every expression the traversal reads from the closure, other than the value of an `@[extern]`
leaf or of a definition with a compiled body, was scanned, with its names covered. -/
theorem read {ci : ConstantInfo} (hci : ci ∈ decls) {x : Lean.Expr} (hx : ReadExpr decls ci x)
    (hl : (externLeaf view cfg ci = false ∧ compiledLeaf view cfg ci = false) ∨ x = ci.type) :
    ∃ xs, exprConsts cfg x = .ok xs ∧ ∀ n ∈ xs, Covered view cfg decls n := by
  rcases hr.scan ci hci with (⟨ns, ro, hcs, hns, -, -⟩ | ⟨R, rfl, ⟨tys, htys, htc⟩, -⟩) |
    ⟨hleaf, tys, htys, htc⟩ | ⟨hleaf, ns, hns, hnc⟩
  · have spec := closureStep_spec hcs
    rcases hx with rfl | ⟨d, rfl, rfl, hnone⟩ | ⟨o, rfl, rfl⟩
    · obtain ⟨ty, hty, hsub⟩ := spec.2.1
      exact ⟨ty, hty, fun n hn => hns n (hsub n hn)⟩
    · rcases spec.2.2.2.1 d rfl with ⟨-, -, ⟨vs, hvs, hsub⟩, -⟩ | ⟨I, R, ctors, hrec, -⟩
      · exact ⟨vs, hvs, fun n hn => hns n (hsub n hn)⟩
      · rw [(hr.recog_ds hci hrec _).1] at hnone; cases hnone
    · obtain ⟨vs, hvs, hsub⟩ := spec.2.2.2.2.1 o rfl
      exact ⟨vs, hvs, fun n hn => hns n (hsub n hn)⟩
  · rcases hx with rfl | ⟨d, h, -⟩ | ⟨o, h, -⟩
    · exact ⟨tys, htys, htc⟩
    · cases h
    · cases h
  · rcases hl with ⟨hl, -⟩ | rfl
    · rw [hleaf] at hl; cases hl
    · exact ⟨tys, htys, htc⟩
  · rcases hl with ⟨-, hl⟩ | rfl
    · rw [hleaf] at hl; cases hl
    · obtain ⟨-, ty, ps, hty, rfl, -⟩ := compiledReads_ok hns
      exact ⟨ty, hty, fun n hn => hnc n (List.mem_append_left _ (List.mem_append_left _ hn))⟩

/-- The compiled pre-definition of a declaration of the closure that is not a recognized `casesOn`
was scanned, with its names covered. -/
theorem readPre {ci : ConstantInfo} (hci : ci ∈ decls) {p : Lean.Expr}
    (hp : preDef? view cfg ci = some p)
    (hcs : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone)
    (hnl : externLeaf view cfg ci = false) :
    ∃ ps, exprConsts cfg p = .ok ps ∧ ∀ n ∈ ps, Covered view cfg decls n := by
  obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
    cases ci with
    | defnInfo d => exact ⟨d, rfl⟩
    | _ => simp [preDef?] at hp
  by_cases hleaf : compiledLeaf view cfg (.defnInfo d) = true
  · rcases hr.scan _ hci with (⟨ns, ro, hcs', hns, -, -⟩ | ⟨R, hR, -⟩) | ⟨hl, -⟩ | ⟨-, ns, hns, hnc⟩
    · rcases (closureStep_spec hcs').2.2.2.1 d rfl with ⟨-, -, -, hpre⟩ | ⟨I, R, ctors, hrec, -⟩
      · obtain ⟨ps, hps, hsub⟩ := hpre p hp
        exact ⟨ps, hps, fun n hn => hns n (hsub n hn)⟩
      · rw [compiled_false_of_recog hrec] at hleaf; cases hleaf
    · cases hR
    · rw [hl] at hnl; cases hnl
    · obtain ⟨-, ty, ps, -, rfl, hps, -⟩ := compiledReads_ok hns
      exact ⟨ps, hps p hp, fun n hn => hnc n (List.mem_append_left _ (List.mem_append_right _ hn))⟩
  obtain ⟨ns, ro, hcs', hns, -, -⟩ := hr.scanned hci nofun hnl (Bool.eq_false_iff.2 hleaf)
  rcases (closureStep_spec hcs').2.2.2.1 d rfl with ⟨-, -, -, hpre⟩ | ⟨I, R, ctors, hrec, -⟩
  · obtain ⟨ps, hps, hsub⟩ := hpre p hp
    exact ⟨ps, hps, fun n hn => hns n (hsub n hn)⟩
  · have hcs2 : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ d.name).isNone = true := hcs
    rw [(hr.recog_ds hci hrec _).1] at hcs2; cases hcs2

/-- The inductive block of a recursor of the closure is in the closure. -/
theorem recr_all {R : RecursorVal} (hR : .recInfo R ∈ decls) :
    ∀ n ∈ R.all, Covered view cfg decls n := by
  rcases hr.scanS hR rfl rfl with ⟨ns, ro, hcs, hns, -, -⟩ | ⟨R', hR', -, -, cj, hcj, ns, hcs⟩
  · -- a scanned recursor: its type names its inductive, whose block is covered
    obtain ⟨iv, hivP, -, hivall, -, hocc⟩ := (hr.closed _ (hr.sub _ hR)).recr R rfl
    obtain ⟨ty, hty, hsub⟩ := (closureStep_spec hcs).2.1
    have hT : Covered view cfg decls iv.name := hns _ (hsub _ (hocc _ (exprConsts_ok hty).1))
    have hI : .inductInfo iv ∈ decls := hr.ind_of_view (hr.hview _ hivP) hT
    rw [hivall]
    exact (hr.ind_reads hI).2
  cases hR'
  obtain ⟨iv, hivP, hivn, hivall, -⟩ := (hr.closed _ (hr.sub _ hR)).recr R rfl
  have spec := closureStep_spec hcs
  obtain ⟨-, hkind⟩ := spec.2.2.2.2.2.2.2 _ rfl
  obtain ⟨ns', ro', hcs', hns', hro', -⟩ := hr.scanned hcj
    (by rcases hkind with ⟨d, rfl⟩ | ⟨iv', rfl⟩ <;> exact nofun) (leaf_false_of_step hcs)
    (compiled_false_of_step hcs)
  rw [hcs] at hcs'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hcs'
  obtain ⟨rfl, rfl⟩ := hcs'
  -- the inductive `T` with `T.rec = R`
  have key : ∀ T I, R.name = mkRecName T → .inductInfo I ∈ decls → I.name = T →
      ∀ n ∈ R.all, Covered view cfg decls n := by
    intro T I hRT hI hIT
    have hiv : iv = I := by
      have := eq_of_name hr.hview hivP (hr.sub _ hI)
        ((mkRecName_inj (hivn.symm.trans hRT)).trans hIT.symm)
      cases this; rfl
    subst hiv
    rw [hivall]
    exact (hr.ind_reads hI).2
  rcases hkind with ⟨d, rfl⟩ | ⟨iv', rfl⟩
  · rcases spec.2.2.2.1 d rfl with ⟨-, hnone, -⟩ | ⟨I, R', ctors, hrec, -, hro, -⟩
    · cases hnone
    · cases hro
      obtain ⟨-, hIdecl, -, T, hTd, hRT, -⟩ := hr.recog_ds hcj hrec (fun _ => false)
      obtain ⟨T', hT', hI, -, -, -⟩ := recognize_iff.1 hrec
      obtain ⟨-, hIn⟩ := viewFind_eq hI
      have hTT : T' = T := by
        have h2 : Name.str T' "casesOn" = Name.str T "casesOn" := hT'.symm.trans hTd
        injection h2
      exact key T I hRT hIdecl (hIn.trans hTT)
  · obtain ⟨-, hvf, -⟩ := (spec.2.2.2.2.2.1 iv' rfl).2 _ rfl
    obtain ⟨-, hRn⟩ := viewFind_eq hvf
    exact key iv'.name iv' hRn hcj rfl

omit hr in
/-- The constructors of names the closure has as constructors, looked up through the view, are the
closure's. -/
theorem viewCtors_agree : ∀ {l : List Name}, (∀ n ∈ l, ∃ cv, viewFind view n = [.ctorInfo cv] ∧
    findDecl decls n = some (.ctorInfo cv)) →
    l.mapM (EvalEnv.ctorOf? ⟨decls, fun _ => false, fun _ => none⟩) = some (viewCtors view l)
  | [], _ => rfl
  | n :: l, h => by
    obtain ⟨cv, hv, hf⟩ := h n List.mem_cons_self
    have ih := viewCtors_agree (l := l) (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have hc : EvalEnv.ctorOf? ⟨decls, fun _ => false, fun _ => none⟩ n = some cv := by
      simp [EvalEnv.ctorOf?, hf]
    simp only [List.mapM_cons, hc, ih, viewCtors, List.flatMap_cons, hv, bind, pure,
      Option.bind_some]
    rfl

/-- The members of a list of names covered by the closure, looked up through the view, are the
inductive types `indOf?` finds in the closure, when as many are found as there are names. -/
theorem viewIvs_agree : ∀ {l : List Name}, (∀ n ∈ l, ∃ y ∈ decls, y.name = n) →
    ((l.flatMap (viewFind view)).filterMap fun | .inductInfo iv => some iv | _ => none).length =
      l.length →
    l.mapM (EvalEnv.indOf? ⟨decls, fun _ => false, fun _ => none⟩) =
      some ((l.flatMap (viewFind view)).filterMap fun | .inductInfo iv => some iv | _ => none)
  | [], _, _ => rfl
  | n :: l, h, hlen => by
    obtain ⟨y, hy, hyn⟩ := h n List.mem_cons_self
    have hv : viewFind view n = [y] := viewFind_of (hyn ▸ hr.vw hy) hyn
    have hf : findDecl decls n = some y := hyn ▸ hr.fd hy
    simp only [List.flatMap_cons, hv, List.singleton_append] at hlen ⊢
    have hle : ∀ l : List Name, ((l.flatMap (viewFind view)).filterMap
        fun | .inductInfo iv => some iv | _ => none).length ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons m l ih =>
        rw [List.flatMap_cons, List.filterMap_append, List.length_append, List.length_cons]
        have h1 : (viewFind view m).length ≤ 1 := by
          unfold viewFind; cases (view.find? m).filter (·.name == m) <;> simp
        have h2 := List.length_filterMap_le (fun | .inductInfo iv => some iv | _ => none)
          (viewFind view m)
        omega
    have hle := hle l
    cases y with
    | inductInfo iv =>
      simp only [List.filterMap_cons, List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
      have ih := viewIvs_agree (l := l) (fun m hm => h m (List.mem_cons_of_mem _ hm)) hlen
      have hi : EvalEnv.indOf? ⟨decls, fun _ => false, fun _ => none⟩ n = some iv := by
        simp [EvalEnv.indOf?, hf]
      simp only [List.mapM_cons, hi, ih, bind, pure, Option.bind_some]
    | _ => simp only [List.filterMap_cons, List.length_cons] at hlen; omega

/-- A recursor of the closure that `declExclusion` accepts has the recursors of the members of its
block in the closure: a scanned recursor reads them (`closureStep_rec`), a companion has them read
with it (`companionSiblings`). -/
theorem rec_sibs {R : RecursorVal} (hR : .recInfo R ∈ decls)
    (hd : declExclusion view cfg (.recInfo R) = .ok ()) :
    ∀ n ∈ R.all, Covered view cfg decls (mkRecName n) := by
  intro n hn
  by_cases hne : mkRecName n = R.name
  · rw [hne]
    exact ⟨_, hR, rfl, fun R' h => by cases h; exact hd⟩
  rcases hr.scanS hR rfl rfl with ⟨ns, ro, hcs, hns, -, -⟩ | ⟨R', hR', -, hsib, -⟩
  · exact hns _ (closureStep_rec hcs n hn hne)
  · cases hR'
    refine hsib _ ?_
    simp only [companionSiblings, hd]
    exact List.mem_filter.2 ⟨List.mem_map_of_mem hn, by simpa using hne⟩

end RunM

end EraseProof.Machine
