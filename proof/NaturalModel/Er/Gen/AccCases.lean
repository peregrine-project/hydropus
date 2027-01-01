import NaturalModel.Er.Gen.AccAlt

/-!
# A match

The class asks that the level of the type of the major premise is never `0`. So a run on a `casesOn` with its arguments visits
the major premise, declares the type, and visits the alternatives in the order of the constructors (`cases_run`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree EraseProof.TravFrame EraseProof.Steps
open EraseProof.StepsCasesCase (forIn_inv ctorAlts_get)
open NaturalModel.Struct3.Anon (an anB)

variable {decls : List ConstantInfo} {S : List At} {view : EnvView} {cfg : ErasureConfig} {Sc : Scp}

/-- If a spine with more arguments is accepted, so is the spine. -/
theorem src_peel {w : Wit} {e : Expr} (ho : Over decls e) (hv : Src.visitsHead e = false) : ∀ (bs : List Expr) {f : Nat} {as : List At},
    SrcAt decls w f false (mkAppN e bs.toArray) as → ∃ f' as', SrcAt decls w f' false e as' := by
  intro bs
  induction bs generalizing e with
  | nil => intro f as h; exact ⟨f, as, h⟩
  | cons b bs ih =>
    intro f as h
    obtain ⟨f', as', h'⟩ := ih (e := .app e b) (ho.app b) rfl (f := f) (as := as) (by rw [mkAppN_toArray] at h ⊢; exact h)
    obtain ⟨f', er, rfl, -⟩ := src_false h'
    have hs := src_app (over_ren (π := w.π) ho) (src_spine (e := .app e b) True.intro h')
    unfold Src.app at hs
    dsimp only at hs
    obtain ⟨u, hu, hs⟩ := bind_ok hs
    obtain ⟨as₁, hs1, hs⟩ := bind_ok hs
    rw [visitsHead_ren, hv] at hs1
    exact ⟨f', as₁, hs1⟩

/-! ## The alternatives in order -/

/-- The constructors, masks, alternatives and numbers of fields, as the loop reads them. -/
inductive AltsZip (mp : Erasure.AssocMap Name (Nat × Expr)) : List Name → List ConstructorArgMask → List Expr → List Nat → Prop
  | nil {ms : List ConstructorArgMask} : AltsZip mp .nil ms .nil .nil
  | cons {c : Name} {n : Nat} {a : Expr} {cs : List Name} {ms : List ConstructorArgMask} {as : List Expr} {ns : List Nat} :
      mp[c]? = some (n, a) → AltsZip mp cs ms as ns → AltsZip mp (c :: cs) (Array.replicate n .keep :: ms) (a :: as) (n :: ns)

theorem altsZip_of {mp : Erasure.AssocMap Name (Nat × Expr)} : ∀ (cs : List Name) (ms : List ConstructorArgMask) (as : List Expr)
    (ns : List Nat), as.length = cs.length → ns.length = cs.length →
    (∀ (i : Nat) c, cs[i]? = some c → ∃ n a, mp[c]? = some (n, a) ∧ ms[i]? = some (Array.replicate n .keep) ∧ as[i]? = some a ∧
      ns[i]? = some n) → AltsZip mp cs ms as ns
  | [], ms, [], [], _, _, _ => .nil
  | c :: cs, ms, as, ns, h1, h2, h => by
    obtain ⟨n, a, k1, k2, k3, k4⟩ := h 0 c rfl
    cases ms with
    | nil => cases k2
    | cons m ms =>
    cases as with
    | nil => cases k3
    | cons a' as =>
    cases ns with
    | nil => cases k4
    | cons n' ns =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at k2 k3 k4
    subst k2 k3 k4
    exact .cons k1 (altsZip_of cs ms as ns (by simpa using h1) (by simpa using h2) fun i c hi => by
      obtain ⟨n, a, l1, l2, l3, l4⟩ := h (i + 1) c (by simpa using hi)
      exact ⟨n, a, l1, by simpa using l2, by simpa using l3, by simpa using l4⟩)
  | [], _, _ :: _, _, h, _, _ => by cases h
  | [], _, _, _ :: _, _, h, _ => by cases h

theorem loop_ok (hS : Setting decls S view cfg) {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc)
    {w : Wit} {tc : TravCtx} (hp : AtPos cfg Sc w tc) {mp : Erasure.AssocMap Name (Nat × Expr)}
    {body : Name → Array (List BinderName × LBTerm) × List ConstructorArgMask →
      EraseT PureM (ForInStep (Array (List BinderName × LBTerm) × List ConstructorArgMask))}
    (hbody : ∀ (c : Name) (n : Nat) (a : Expr) arr ms st ps r st' ps', mp[c]? = some (n, a) →
      (body c (arr, Array.replicate n .keep :: ms)).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') →
      ∃ br, (visitAlt (m := PureM) g n (Array.replicate n .keep) .nil a).runPure st tc ⟨decls, view⟩ ps = .ok ((br, st'), ps') ∧
        r = .yield (arr.push br, ms)) {f : Nat} :
    ∀ {cs : List Name} {ms : List ConstructorArgMask} {as : List Expr} {ns : List Nat}, AltsZip mp cs ms as ns →
      ∀ {arr : Array (List BinderName × LBTerm)} {st st' : ErasureState} {N : Nat} {ps' : PureState}
        {res : Array (List BinderName × LBTerm) × List ConstructorArgMask} {bs : List At},
      w.OK N → StOK decls S view cfg st → (∀ a ∈ as, FVarsIn w.In a ∧ ConstsIn Sc.all a) →
      (forIn cs (arr, ms) body).runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok ((res, st'), ps') →
      Src.alts (sAt decls w.lps w.p) (srcOK (sAt decls w.lps w.p) f) w.L' w.k (as.map (ren w.π)) ns = .ok bs → InS decls S bs →
      ∃ brs, res.1.toList = arr.toList ++ brs ∧ StepOK decls S view cfg Sc st st' N ps'.next ∧
        (∀ br ∈ brs, closedn br.1.length br.2 = true ∧ ∀ y, hasFVar y br.2 = true → w.Fr y) ∧ Reg Sc.mem st' bs ∧
        (w.self = .nil → ∀ lenv, Later st'.gdecls lenv →
          walkAlts (wAt decls S lenv w.lps w.p) (walk (wAt decls S lenv w.lps w.p) f) w.L' w.k
            (as.map (ren w.π)) (ns.map fun n => (noTags n, w.slots)) (closeB 0 w.zs brs) = true) ∧
        anB (closeB 0 w.scope brs) = Mod.alts decls (srcM decls w.mem f) w.zsM w.L' w.k (as.map (ren w.π)) ns := by
  intro cs ms as ns hz
  induction hz with
  | nil =>
    intro arr st st' N ps' res bs hw hst _ hr hs _
    rw [List.forIn_nil] at hr
    cases hr; cases hs
    exact ⟨.nil, by simp, .refl hst _, nofun, .nil, fun _ _ _ => by rw [closeB_nil]; rfl, by rw [closeB_nil]; rfl⟩
  | @cons c n a cs ms as ns hm hz ihz =>
    intro arr st st' N ps' res bs hw hst ha hr hs hin
    rw [List.forIn_cons, runPure_bind] at hr
    obtain ⟨⟨⟨x, st₁⟩, ps₁⟩, hx, hr⟩ := OracleWhnf.ok_of_bind hr
    obtain ⟨br, hbr, rfl⟩ := hbody c n a arr ms st _ x st₁ ps₁ hm hx
    dsimp only at hr
    rw [List.map_cons, Src.alts] at hs
    obtain ⟨bs₁, hs1, hs⟩ := bind_ok hs
    obtain ⟨bs₂, hs2, hs⟩ := bind_ok hs
    cases hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := visit_alt hS ih hSc hw (ha a (.head _)).1 (ha a (.head _)).2 hst hp hbr hs1 hin.left
    obtain ⟨brs, k1, k2, k3, k4, k5, k6⟩ := ihz (hw.mono h1.next) h1.inv (fun b hb => ha b (.tail _ hb)) hr hs2 hin.right
    refine ⟨br :: brs, by rw [k1]; simp, h1.trans k2, fun b hb => ?_, (h3.mono k2.ext).append k4, fun h0 lenv hl => ?_, ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨h2.closed, h2.fvs⟩
      · exact k3 b hb
    · obtain ⟨nms, tb⟩ := br
      rw [closeB_cons, List.map_cons, List.map_cons]
      have h4' := h4 h0 lenv (k2.ext.later.trans hl)
      have hn : nms.length = n := h2.names
      show (nms.length == (noTags n).length && walkAlt _ _ (noTags n) _ _ _ _ _ && walkAlts _ _ _ _ _ _ _) = true
      rw [Nat.zero_add, h4', k5 h0 lenv hl, List.length_replicate, hn]
      simp
    · obtain ⟨nms, tb⟩ := br
      rw [closeB_cons, List.map_cons]
      have hn : nms.length = n := h2.names
      show (List.replicate nms.length BinderName.anon, an _) :: anB _ = _ :: Mod.alts _ _ _ _ _ _ _
      rw [Nat.zero_add, h5, k6, hn]

/-! ## The `case` -/

/-- The declaration of the type and the alternatives. -/
theorem visit_casesOn (hS : Setting decls S view cfg) {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc)
    {iv : InductiveVal} (hiv : findConst decls iv.name = some (.inductInfo iv)) {mp : Erasure.AssocMap Name (Nat × Expr)}
    {alts : List Expr} {ns : List Nat} (hla : alts.length = iv.ctors.length) (hln : ns.length = iv.ctors.length)
    (hm : ∀ (i : Nat) cn, iv.ctors[i]? = some cn → ∃ cv a, findConst decls cn = some (.ctorInfo cv) ∧ alts[i]? = some a ∧
      ns[i]? = some cv.numFields ∧ mp[cn]? = some (cv.numFields, a))
    {w : Wit} {tc : TravCtx} (hp : AtPos cfg Sc w tc) {N : Nat} (hw : w.OK N) {st st' : ErasureState} (hst : StOK decls S view cfg st)
    (ha : ∀ a ∈ alts, FVarsIn w.In a ∧ ConstsIn Sc.all a) {d t : LBTerm} {ps' : PureState}
    (hr : (visitCasesOn (m := PureM) (g + 1) iv mp ∅ none d).runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok ((t, st'), ps'))
    {f : Nat} {bs : List At}
    (hs : Src.alts (sAt decls w.lps w.p) (srcOK (sAt decls w.lps w.p) f) w.L' w.k (alts.map (ren w.π)) ns = .ok bs) (hin : InS decls S bs) :
    ∃ brs, t = .case (WCtx.iid iv, iv.numParams) d brs ∧ StepOK decls S view cfg Sc st st' N ps'.next ∧
      (∀ br ∈ brs, closedn br.1.length br.2 = true ∧ ∀ y, hasFVar y br.2 = true → w.Fr y) ∧ Reg Sc.mem st' bs ∧ Reg Sc.mem st' (Src.natAt iv) ∧
      Declared decls S st'.gdecls iv ∧
      (w.self = .nil → ∀ lenv, Later st'.gdecls lenv →
        walkAlts (wAt decls S lenv w.lps w.p) (walk (wAt decls S lenv w.lps w.p) f) w.L' w.k
          (alts.map (ren w.π)) (ns.map fun n => (noTags n, w.slots)) (closeB 0 w.zs brs) = true) ∧
      anB (closeB 0 w.scope brs) = Mod.alts decls (srcM decls w.mem f) w.zsM w.L' w.k (alts.map (ren w.π)) ns := by
  rw [visitCasesOn, runPure_bind, StepsCases.runPure_pure, ok_bind'] at hr
  dsimp only at hr
  rw [runPure_read_bind] at hr
  have hnat : tc.config.nat = .peano := by rw [hp.cfg]; exact hS.nat
  split at hr
  · rename_i h1 h2; rw [hnat] at h2; cases h2
  · rename_i h1 h2; rw [hnat] at h2; cases h2
  rw [runPure_bind] at hr
  obtain ⟨⟨⟨⟨indid, masks⟩, st₂⟩, ps₂⟩, hreg, hr₂⟩ := OracleWhnf.ok_of_bind hr
  clear hr
  obtain ⟨k1, k2, h1, k3, k4, k5, k6⟩ := register_ok hS (Sc := Sc) hiv hp.cfg hst hreg
  subst ps₂
  dsimp only at hr₂ k3 k4
  subst k3
  rw [runPure_bind] at hr₂
  obtain ⟨⟨⟨⟨arr, s'⟩, st₃⟩, ps₃⟩, hloop, hr₃⟩ := OracleWhnf.ok_of_bind hr₂
  cases hr₃
  have hz : AltsZip mp iv.ctors masks alts ns := altsZip_of _ _ _ _ hla hln fun i c hi => by
    obtain ⟨cv, a, l1, l2, l3, l4⟩ := hm i c hi
    exact ⟨_, a, l4, k4.2 i c cv hi l1, l2, l3⟩
  obtain ⟨brs, l1, l2, l3, l4, l5⟩ := loop_ok hS ih hSc hp (mp := mp) (fun c n a arr ms st ps r st' ps' hc hb => by
    simp only [show ∀ (a : ConstructorArgMask) (l : List ConstructorArgMask),
      Std.Stream.next? (a :: l) = some (a, l) from fun _ _ => rfl, hc,
      Erasure.AssocMap.getD_empty] at hb
    rw [runPure_bind] at hb
    obtain ⟨⟨⟨br, st₄⟩, ps₄⟩, hvis, hb⟩ := OracleWhnf.ok_of_bind hb
    cases hb
    exact ⟨br, hvis, rfl⟩) hz hw k1 ha hloop hs hin
  have l1 : arr.toList = brs := by simpa using l1
  subst l1
  exact ⟨_, rfl, ⟨l2.inv, k2.trans l2.ext, l2.next⟩, l3, l4, (reg_natAt hiv (by rw [k5]; rfl)).mono l2.ext, k6.mono l2.ext.later, l5⟩

theorem forIn_fold {g : Nat} {tc : TravCtx} {pc : PureCtx} {body : Expr → LBTerm → EraseT PureM (ForInStep LBTerm)}
    (hb : ∀ a b st ps r st' ps', (body a b).runPure st tc pc ps = .ok ((r, st'), ps') →
      ∃ ta, (visitExpr (m := PureM) g a).runPure st tc pc ps = .ok ((ta, st'), ps') ∧ r = .yield (.app b ta)) :
    ∀ (l : List Expr) {b r : LBTerm} {st st' : ErasureState} {ps ps' : PureState},
      (forIn l b body).runPure st tc pc ps = .ok ((r, st'), ps') → (l.foldlM (argStep g) b).runPure st tc pc ps = .ok ((r, st'), ps')
  | [], b, r, st, st', ps, ps', h => by rw [List.forIn_nil] at h; exact h
  | a :: l, b, r, st, st', ps, ps', h => by
    rw [List.forIn_cons, runPure_bind] at h
    obtain ⟨⟨⟨x, st₁⟩, ps₁⟩, hx, h⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨ta, hta, rfl⟩ := hb a b st ps x st₁ ps₁ hx
    rw [List.foldlM_cons, runPure_bind]
    have : (argStep g b a).runPure st tc pc ps = .ok ((.app b ta, st₁), ps₁) := by
      unfold argStep
      rw [runPure_bind, hta]; rfl
    rw [this, ok_bind']
    exact forIn_fold hb l h

/-- **The run on a `casesOn`** whose major premise has a type at a level that is never `0`. -/
theorem cases_run (hS : Setting decls S view cfg) {j : Nat} {c : Name} {ci : CasesInfo} (hci : casesInfo? decls c = some ci)
    {cd : DefinitionVal} {iv : InductiveVal} (hd : findDecl decls c = some (.defnInfo cd))
    (hiv : findDecl decls ci.indName = some (.inductInfo iv)) (hlp : cd.levelParams.length ≠ iv.levelParams.length)
    {as : List Expr} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm} {u : Level}
    (hu : ∀ m, as[casesMajor iv]? = some m → Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals m = .ok u) (hnz : u.isNeverZero = true)
    (hsat : ci.arity ≤ as.length)
    (hrun : (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    ∃ f m dnt st₂ ps₂ mp ret st₃ ps₃, j = f + 2 ∧ as[casesMajor iv]? = some m ∧
      (visitExpr (m := PureM) (f + 1) m).runPure st tc ⟨decls, view⟩ ps = .ok ((dnt, st₂), ps₂) ∧
      (∀ (i : Nat) cn, iv.ctors[i]? = some cn → ∃ cv a, findConst decls cn = some (.ctorInfo cv) ∧
        as[casesMajor iv + 1 + i]? = some a ∧ mp[cn]? = some (cv.numFields, a)) ∧
      (visitCasesOn (m := PureM) (f + 1) iv mp ∅ none dnt).runPure st₂ tc ⟨decls, view⟩ ps₂ = .ok ((ret, st₃), ps₃) ∧
      ((as.drop ci.arity).foldlM (argStep (f + 1)) ret).runPure st₃ tc ⟨decls, view⟩ ps₃ = .ok ((r, st'), ps') := by
  obtain ⟨iv', cd', hiv', hd', hdn, -, har, hdp⟩ := StepsCases.casesInfo?_eval (view := view) (cfg := cfg) hci
  rw [hiv] at hiv'; cases hiv'
  rw [hd] at hd'; cases hd'
  obtain ⟨alts, halts, hanp, hrange⟩ := StepsCases.casesInfo?_alts hci hiv
  obtain ⟨hlena, haltsg⟩ := ctorAlts_get halts
  have hmlt : casesMajor iv < as.length := by
    rw [har] at hsat; simp only [casesArity] at hsat; omega
  have hdisc : as.toArray[ci.discrPos]? = some (as[casesMajor iv]'hmlt) := by
    rw [hdp]; simp
  cases j with
  | zero => rw [visitCases] at hrun; cases hrun
  | succ j =>
  rw [visitCases, TravFrame.runPure_bind, StepsCases.getOrFail_run hdisc, Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [TravFrame.runPure_bind,
    StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hiv),
    Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [TravFrame.runPure_bind, hdn,
    StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hd),
    Steps.ok_bind'] at hrun
  dsimp only at hrun
  simp only [show (cd.levelParams.length == iv.levelParams.length) = false by simpa using hlp,
    Bool.false_eq_true, ↓reduceIte] at hrun
  rw [TravFrame.runPure_read_bind, TravFrame.runPure_read_bind, TravFrame.runPure_bind,
    TravFrame.runPure_liftM, TravFrame.typeLevel_run, hu _ (List.getElem?_eq_getElem _)] at hrun
  dsimp only [Except.map] at hrun
  rw [Steps.ok_bind', Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [hanp, hrange, TravFrame.runPure_bind, TravFrame.range'_rco] at hrun
  obtain ⟨⟨⟨⟨mp, ca, s₀⟩, st₁⟩, ps₁⟩, hloop, hrun⟩ := OracleWhnf.ok_of_bind hrun
  have hLlen : (casesMajor iv + 1...casesArity iv).toList.length = alts.length := by
    rw [Nat.length_toList_rco, hlena]; simp [casesArity]
  have hI := forIn_inv (tc := tc) (pc := ⟨decls, view⟩) (L := (casesMajor iv + 1...casesArity iv).toList)
    (fun pre (b : Erasure.AssocMap Name (Nat × Expr) × Option (Nat × Expr) × List CasesAltInfo)
        st₂ ps₂ => st₂ = st ∧ ps₂ = ps ∧ b.2.1 = none ∧ b.2.2 = alts.drop pre.length ∧
      ∀ i < pre.length, ∀ cn, iv.ctors[i]? = some cn → ∃ cv a,
        findConst decls cn = some (.ctorInfo cv) ∧ as[casesMajor iv + 1 + i]? = some a ∧
        b.1[cn]? = some (cv.numFields, a)) _ ?_ _ .nil _ st ps _ _ _ rfl
    ⟨rfl, rfl, rfl, by simp [Std.toStream], fun i hi => by simp at hi⟩ hloop
  swap
  · intro pre i rest ⟨mp, ca, s⟩ st₂ ps₂ res st₃ ps₃ hL ⟨rfl, rfl, hca, hs, hmap⟩ hb
    dsimp only at hca hs hmap hb
    have hk : pre.length < alts.length := by
      rw [← hLlen, ← hL]; simp
    have hi : i = casesMajor iv + 1 + pre.length := by
      have h1 : (casesMajor iv + 1...casesArity iv).toList[pre.length]? = some i := by
        rw [← hL]; simp
      rw [Nat.getElem?_toList_rco] at h1
      split at h1
      · cases h1; rfl
      · cases h1
    subst hi
    obtain ⟨cn, hcn⟩ : ∃ cn, iv.ctors[pre.length]? = some cn :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlena]; exact hk)⟩
    obtain ⟨cv, hcv, hacn⟩ := haltsg _ _ hcn
    have hsa : alts[pre.length]'hk = CasesAltInfo.ctor cn cv.numFields :=
      (List.getElem?_eq_some_iff.1 hacn).2
    rw [hs, List.drop_eq_getElem_cons hk, hsa] at hb
    dsimp only [Std.Stream.next?] at hb
    have hbd : casesMajor iv + 1 + pre.length < as.length := by
      rw [har] at hsat; simp only [casesArity] at hsat; rw [hlena] at hk; omega
    have has : as.toArray[casesMajor iv + 1 + pre.length]? =
        some (as[casesMajor iv + 1 + pre.length]'hbd) := by
      simp
    rw [TravFrame.runPure_bind, StepsCases.getOrFail_run has, Steps.ok_bind'] at hb
    cases hb
    refine ⟨_, rfl, rfl, rfl, hca, by simp only [List.length_append, List.length_singleton],
      fun i' hi' cn' hcn' => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi'
    rw [Erasure.AssocMap.getElem?_insert]
    rcases Nat.lt_or_ge i' pre.length with hlt' | hge
    · have hne : (cn == cn') = false := by
        rcases Bool.eq_false_or_eq_true (cn == cn') with h' | h'
        · have e := beq_iff_eq.mp h'
          subst e
          have h1 := (hS.ctor hiv hcn hcv).1
          have h2 := (hS.ctor hiv hcn' hcv).1
          omega
        · exact h'
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hmap i' hlt' cn' hcn'
    · have : i' = pre.length := by omega
      subst this
      rw [hcn] at hcn'; cases hcn'
      exact ⟨cv, _, hcv, List.getElem?_eq_getElem hbd, by simp⟩
  obtain ⟨hst₁, hps₁, hca, -, hmap⟩ := hI
  dsimp only at hst₁ hps₁ hca hmap hrun
  rw [hst₁, hps₁, hca] at hrun
  rw [hnz] at hrun
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
  rw [TravFrame.runPure_bind] at hrun
  obtain ⟨⟨⟨dnt, st₂⟩, ps₂⟩, hdrun, hrun⟩ := OracleWhnf.ok_of_bind hrun
  have hall : (iv.ctors.all fun x => mp.contains x) = true := by
    rw [List.all_eq_true]
    intro cn hcn
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcn
    obtain ⟨cv, a, -, -, hma⟩ := hmap i (by rw [hLlen, hlena]; exact (List.getElem?_eq_some_iff.1 hi).1) cn hi
    simp [Erasure.AssocMap.contains_iff_mem, Erasure.AssocMap.mem_iff_isSome_getElem?, hma]
  rw [ite_eq_left hall, TravFrame.runPure_bind] at hrun
  obtain ⟨⟨⟨ret, st₃⟩, ps₃⟩, hcrun, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hcrun hrun
  cases j with
  | zero => rw [visitExpr] at hdrun; cases hdrun
  | succ f =>
  have hsl : (as.toArray.extract ci.arity as.toArray.size).toList = as.drop ci.arity := by
    simp only [Array.toList_extract, List.extract_eq_drop_take]
    simp [Nat.min_eq_left hsat]
  rw [TravFrame.array_forIn, hsl, TravFrame.runPure_bind] at hrun
  obtain ⟨⟨⟨ret', st₄⟩, ps₄⟩, hext, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  refine ⟨f, _, dnt, st₂, ps₂, mp, ret, st₃, ps₃, rfl, List.getElem?_eq_getElem hmlt, hdrun, fun i cn hi => ?_, hcrun,
    forIn_fold (fun a b st ps r st' ps' h => ?_) _ hext⟩
  · exact hmap i (by rw [hLlen, hlena]; exact (List.getElem?_eq_some_iff.1 hi).1) cn hi
  · rw [TravFrame.runPure_bind] at h
    obtain ⟨⟨⟨x, st₇⟩, ps₇⟩, hx, h⟩ := OracleWhnf.ok_of_bind h
    cases h
    exact ⟨x, hx, rfl⟩

theorem altTags_none {lenv : GlobalDeclarations} {lps : List Name} {p : List Bool} {ci : CasesInfo} {iv : InductiveVal}
    {ls : List Local} {xs : List Slot} {m : Expr} : altTags (wAt decls S lenv lps p) ci iv ls xs m = (altNs ci).map fun n => (noTags n, xs) := by
  unfold altTags
  rw [List.ext_getElem?_iff]
  intro i
  rw [List.getElem?_mapIdx, List.getElem?_map]
  congr 1
  funext n
  show (withFact none (List.replicate n .no), xs) = _
  congr 1
  unfold withFact noTags
  rw [List.ext_getElem?_iff]
  intro j
  rw [List.getElem?_mapIdx, List.getElem?_replicate, List.getElem?_replicate]
  split <;> simp

theorem hasFVarB_iff' {y : FVarId} : ∀ {bs : List (List BinderName × LBTerm)}, hasFVarB y bs = true → ∃ b ∈ bs, hasFVar y b.2 = true
  | [], h => by cases h
  | (ns, b) :: bs, h => by
    simp only [hasFVarB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨_, .head _, h⟩
    · obtain ⟨b, hb, h⟩ := hasFVarB_iff' h; exact ⟨b, .tail _ hb, h⟩

theorem closednB_iff' {k : Nat} : ∀ {bs : List (List BinderName × LBTerm)}, (∀ b ∈ bs, closedn (k + b.1.length) b.2 = true) →
    closednB k bs = true
  | [], _ => rfl
  | (ns, b) :: bs, h => by
    simp only [closednB, Bool.and_eq_true]
    exact ⟨h _ (.head _), closednB_iff' fun b hb => h b (.tail _ hb)⟩

/-- **A `casesOn` with at least its arguments.** -/
theorem visit_cases (hS : Setting decls S view cfg) {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc)
    {c : Name} {us : List Level} {ci : CasesInfo} {iv : InductiveVal}
    (hh : headW (sAt decls .nil .nil) (.const c us) = .cases ci iv) :
    KontOK decls S view cfg Sc ci.arity c us fun _ args => visitCases (m := PureM) g ci args := by
  intro as hlen hcs w N st st' tc ps' t hw he hst hp hrun
  have he := fvarsIn_mk.1 he
  dsimp only at hrun
  obtain ⟨hci, hiv⟩ := headAt_cases hh
  obtain ⟨iv', cd, hiv', hd, hdn, -, har, hdp⟩ := StepsCases.casesInfo?_eval (view := view) (cfg := cfg) hci
  rw [show findDecl decls ci.indName = _ from hiv] at hiv'; cases hiv'
  obtain ⟨alts, halts, hanp, hrange⟩ := StepsCases.casesInfo?_alts hci hiv
  obtain ⟨hlena, haltsg⟩ := ctorAlts_get halts
  have hsplit := (List.take_append_drop ci.arity as).symm
  have hlen' : (as.take ci.arity).length = ci.arity := by rw [List.length_take]; omega
  have hdrop : ∀ as₁ as₂ : List Expr, as₁.length = ci.arity → (as₁ ++ as₂).drop ci.arity = as₂ := fun as₁ as₂ h => by
    rw [← h]; exact List.drop_left
  generalize as.take ci.arity = as₁ at hsplit hlen'
  generalize as.drop ci.arity = as₂ at hsplit
  subst hsplit
  have ho : Over decls (mkAppN (.const c us) as₁.toArray) :=
    .inr (by rw [spine_mk]; dsimp only; rw [hh]; exact ⟨nofun, by show ci.arity ≤ _; omega⟩)
  -- if the match is not accepted, there is nothing to prove
  by_cases hacc : ∃ f bs, SrcAt decls w f false (mkAppN (.const c us) as₁.toArray) bs
  swap
  · intro f bs hs _
    rw [mkAppN_append₁] at hs
    exact absurd (src_peel ho (visitsHead_isApp (isApp_mk _ _ _)) as₂ hs) hacc
  have hhar : (HeadW.cases ci iv).arity = as₁.length := hlen'.symm
  have facts : ∀ {f bs}, SrcAt decls w (f + 1) false (mkAppN (.const c us) as₁.toArray) bs → ∃ m u bs₁ bs₂,
      as₁[casesMajor iv]? = some m ∧ cd.levelParams.length ≠ iv.levelParams.length ∧
      Pure.typeLevel ⟨decls⟩ oracleFuel w.L m = .ok u ∧ u.isNeverZero = true ∧ Src.ind (sAt decls w.lps w.p) iv false = .ok () ∧
      (sAt decls w.lps w.p).isData w.L' (ren w.π (mkAppN (.const c us) as₁.toArray)) = true ∧
      (sAt decls w.lps w.p).isData w.L' (ren w.π m) = true ∧
      srcOK (sAt decls w.lps w.p) f true w.L' w.k (ren w.π m) = .ok bs₁ ∧
      Src.alts (sAt decls w.lps w.p) (srcOK (sAt decls w.lps w.p) f) w.L' w.k ((as₁.drop (casesMajor iv + 1)).map (ren w.π)) (altNs ci) = .ok bs₂ ∧
      bs = Src.natAt iv ++ bs₁ ++ bs₂ := by
    intro f bs hs
    have hs := src_head hh nofun nofun hhar hs
    unfold Src.head at hs
    dsimp only at hs
    split at hs
    case h_2 => cases hs
    rename_i m' cd' hm' hcd'
    rw [hdn, show findConst decls c = _ from hd] at hcd'
    cases hcd'
    rw [hdp, List.getElem?_map] at hm'
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hm'
    obtain ⟨u1, hu1, hs⟩ := bind_ok hs
    obtain ⟨u2, hu2, hs⟩ := bind_ok hs
    obtain ⟨u3, hu3, hs⟩ := bind_ok hs
    obtain ⟨u4, hu4, hs⟩ := bind_ok hs
    obtain ⟨bs₁, hs1, hs⟩ := bind_ok hs
    obtain ⟨bs₂, hs2, hs⟩ := bind_ok hs
    cases hs
    unfold Src.major at hu4
    split at hu4
    case h_2 => cases hu4
    rename_i u hu
    obtain ⟨u5, hu5, hu6⟩ := bind_ok hu4
    have hmf : FVarsIn w.In m := he m (List.mem_append_left _ (List.mem_of_getElem? hm))
    rw [show Pure.typeLevel ⟨(sAt decls w.lps w.p).decls⟩ oracleFuel w.L' (ren w.π m) = _ from level_ren hS hw hmf _] at hu
    rw [hrange, ← List.map_drop] at hs2
    exact ⟨m, u, bs₁, bs₂, hm, by simpa using need_ok hu1, hu, need_ok hu5, hu2, need_ok hu3, need_ok hu6, hs1, hs2, rfl⟩
  obtain ⟨f₀, bs₀, h₀⟩ := hacc
  obtain ⟨f₀, er, rfl, -⟩ := src_false h₀
  obtain ⟨m, u, -, -, hm, hlp, hu, hnz, -⟩ := facts h₀
  have hmaj : (as₁ ++ as₂)[casesMajor iv]? = some m := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1]; exact hm
  obtain ⟨j, m', dnt, st₂, ps₂, mp, ret, st₃, ps₃, rfl, hm', hr1, hmp, hr2, hr3⟩ := cases_run hS hci hd hiv hlp (u := u)
    (fun m₁ h => by rw [hmaj] at h; cases h; rw [hp.locals]; exact hu) hnz hlen hrun
  rw [hmaj] at hm'; cases hm'
  rw [hdrop _ _ hlen'] at hr3
  refine exact_ok hh nofun hhar (ih (j + 1) (by omega)) hSc hp hw (N₁ := ps₃.next) (fun f bs hs hin => ?_)
    (fun a ha => ⟨he a (List.mem_append_right _ ha), hcs a (List.mem_append_right _ ha)⟩) hr3
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  obtain ⟨m', u', bs₁, bs₂, hm', -, -, -, hu2, hd1, hd2, hs1, hs2, rfl⟩ := facts hs
  rw [hm] at hm'; cases hm'
  have hmem : ∀ a ∈ as₁, FVarsIn w.In a ∧ ConstsIn Sc.all a := fun a ha =>
    ⟨he a (List.mem_append_left _ ha), hcs a (List.mem_append_left _ ha)⟩
  have hmm := hmem m (List.mem_of_getElem? hm)
  have R := ih (j + 1) (by omega) Sc hSc m hmm.2 hw hmm.1 hst hp hr1 f bs₁ hs1 hin.left.right
  have hcA : ci.arity = casesMajor iv + 1 + iv.ctors.length := har
  have hns : altNs ci = alts.map fun | .ctor _ n => n | .default n => n := by unfold altNs; rw [hanp, List.toList_toArray]; exact List.map_congr_left fun x _ => by cases x <;> rfl
  obtain ⟨brs, rfl, k1, k2, k3, k4, k5, k6, k7⟩ := visit_casesOn hS (g := j) (fun k hk => ih k (by omega)) hSc
    (by rw [show iv.name = ci.indName from (findDecl_eq_some hiv).2]; exact hiv) (mp := mp) (alts := as₁.drop (casesMajor iv + 1)) (ns := altNs ci)
    (by rw [List.length_drop]; omega) (by rw [hns, List.length_map, hlena])
    (fun i cn hi => by
      obtain ⟨cv, a, l1, l2, l3⟩ := hmp i cn hi
      have hil := (List.getElem?_eq_some_iff.1 hi).1
      obtain ⟨cv', l4, l5⟩ := haltsg i cn hi
      rw [l1] at l4; cases l4
      refine ⟨cv, a, l1, ?_, ?_, l3⟩
      · rw [List.getElem?_drop]
        rw [List.getElem?_append_left (by omega)] at l2
        exact l2
      · rw [hns, List.getElem?_map, l5]; rfl) hp (hw.mono R.next) R.inv
    (fun a ha => hmem a (List.mem_of_mem_drop ha)) hr2 hs2 hin.right
  refine ⟨R.toStepOK.trans k1, ⟨?_, fun y hy => ?_⟩, (k4.append (R.reg.mono k1.ext)).append k3, fun h0 lenv hl => ?_, ?_⟩
  · simp only [closedn, Bool.and_eq_true]
    exact ⟨R.out.closed, closednB_iff' fun b hb => by rw [Nat.zero_add]; exact (k2 b hb).1⟩
  · simp only [hasFVar, Bool.or_eq_true] at hy
    rcases hy with hy | hy
    · exact R.out.fvs y hy
    · obtain ⟨b, hb, hy⟩ := hasFVarB_iff' hy; exact (k2 b hb).2 y hy
  · rw [closeAt_case]
    refine walk_head hh nofun nofun hhar (fun h => by cases h) ?_
    refine (Bool.or_eq_true _ _).mpr (.inl ?_)
    unfold walkCases
    rw [hdp, List.getElem?_map, hm]
    dsimp only [Option.map]
    rw [altTags_none, hrange, ← List.map_drop]
    have hd : (wAt decls S lenv w.lps w.p).declB iv false = true := k5 lenv hl false hu2
    rw [hd, show (wAt decls S lenv w.lps w.p).isData w.L' (ren w.π (mkAppN (.const c us) as₁.toArray)) = true from hd1,
      show (wAt decls S lenv w.lps w.p).isData w.L' (ren w.π m) = true from hd2, R.acc h0 lenv (k1.ext.later.trans hl), k6 h0 lenv hl]
    simp [iidB]
  · unfold ModAt
    rw [mod_head hh nofun nofun hhar, closeAt_case]
    unfold Mod.head
    dsimp only
    rw [hdp, List.getElem?_map, hm]
    dsimp only [Option.map]
    rw [hrange, ← List.map_drop]
    show LBTerm.case _ (an (closeAt 0 w.scope dnt)) (anB _) = _
    rw [k7, show an (closeAt 0 w.scope dnt) = _ from R.mod]

end NaturalModel.E4.Gen
