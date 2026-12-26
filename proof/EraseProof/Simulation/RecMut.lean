import EraseProof.Simulation.Rec
import MetaleanExt.Compat.Typing.Inversion
import EraseProof.Simulation.RecFixMut
import EraseProof.Bridge.RecIotaMut

/-!
# The members of a block and their recursors

Lemmas for the recursor ι of a block of mutual inductive types, whose erasure is one λ□ fixpoint with
a definition for each member of the block. `SimRec.recMembers_get` gives the alternatives of the
`j`-th member, `SimRec.recFixOf_sibling` says that the recursors of the block's members have the same
fixpoint, each at its own index, and `SimRec.rec_args_mut` gives typed translations of the arguments
of a typed recursor spine.
-/

open Lean Erasure
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)

namespace EraseProof

namespace SimRec

open TargetSubst TargetLift RecEval RecFix MutFrag

/-- The member `j` of the block's members (`recMembers`): the inductive `ivs[j]`, its λ□
inductive, and its alternatives, the `c`-th at the minor `gi + off + c` after the minors of the
members before it. -/
theorem recMembers_get {σ : EvalEnv} {minors : List RecMinor} :
    ∀ (ivs : List InductiveVal) (mots : List (List Name)) (gi : Nat) (ms : List RecMember),
      ivs.length = mots.length →
      recMembers σ minors gi ivs mots = some ms → ∀ (j : Nat) (iv : InductiveVal),
      ivs[j]? = some iv → ∃ mem, ms[j]? = some mem ∧ mem.name = iv.name ∧
        IndIdOf σ iv.name = some mem.indid ∧
        mem.minors.length = ((minors.drop (gi + ((ivs.take j).map (·.ctors.length)).sum)).take
          iv.ctors.length).length ∧
        ∀ (c : Nat) mi, c < iv.ctors.length →
          minors[gi + ((ivs.take j).map (·.ctors.length)).sum + c]? = some mi →
          ∃ mask, mem.minors[c]? = some (gi + ((ivs.take j).map (·.ctors.length)).sum + c, mi, mask)
  | [], _, _, _, _, _, j, iv, h => by simp at h
  | _ :: _, [], _, ms, hl, _, j, iv, hj => by simp at hl
  | iv₀ :: ivs, xs :: mots, gi, ms, hl, h, j, iv, hj => by
    simp only [recMembers, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨indid, hid, masks, hmasks, rest, hrest, rfl⟩ := h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      refine ⟨_, rfl, rfl, hid, by simp, fun c mi hc hmi => ?_⟩
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at hmi ⊢
      have hml := (RecWhred.mapM_get hmasks).1
      refine ⟨masks.getD c #[], ?_⟩
      have hcl : c < ((minors.drop gi).take iv₀.ctors.length).length := by
        simp only [List.length_take, List.length_drop]
        have := (List.getElem?_eq_some_iff.mp hmi).1
        omega
      rw [List.getElem?_map, List.getElem?_range hcl, Option.map_some]
      congr 2
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hc, List.getElem?_drop, hmi,
        Option.getD_some]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      obtain ⟨mem, hmem, hn, hid', hlen, hc⟩ :=
        recMembers_get ivs mots _ rest (by simpa using hl) hrest j iv hj
      have e0 : gi + ((iv₀ :: ivs).take (j + 1) |>.map (·.ctors.length)).sum =
          gi + iv₀.ctors.length + ((ivs.take j).map (·.ctors.length)).sum := by
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      refine ⟨mem, by simpa using hmem, hn, hid', by rw [e0]; exact hlen, fun c mi hcl hmi => ?_⟩
      have e : gi + ((iv₀ :: ivs).take (j + 1) |>.map (·.ctors.length)).sum + c =
          gi + iv₀.ctors.length + ((ivs.take j).map (·.ctors.length)).sum + c := by
        rw [e0]
      rw [e] at hmi ⊢
      exact hc c mi hcl hmi

/-- The position `idxOf?` finds of the name of a member in the names of a block is its sort. -/
theorem idxOf_ofFn {ι : Metalean.IndSig} {Is : Fin ι.nsorts → InductiveVal}
    (hinj : Function.Injective fun t => (Is t).name) (m : Fin ι.nsorts) :
    (List.ofFn fun t => (Is t).name).idxOf? (Is m).name = some m.val := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨by simp, by simp, fun i hi => ?_⟩
  simp only [List.getElem_ofFn]
  intro h
  have := hinj h
  have := congrArg Fin.val this
  simp at this
  omega

/-- The recursors of the members of a block whose recursors read the same minors and motives
(`hsib`) and whose members have the same sort (`hsort`): the recursor of the member `m` has the
block's fixpoint at `m` (`RecFixOf`). -/
theorem recFixOf_sibling {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {members : List RecMember}
    {us : List Level} {ivT : InductiveVal} {direct : Bool}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs)) (hivT : findDecl σ.decls T = some (.inductInfo ivT))
    (hmlen : minors.length = rv.numMinors)
    (hrm : recMembers σ minors 0 ivs motives = some members)
    (hd1 : direct = false → ∃ l, casesSortLevel ivT us = some l ∧ l.isNeverZero = true)
    (hd2 : direct = true → ∀ iv ∈ ivs, iv.ctors.length = 1 → FieldsErasable E B iv.name)
    (hss : ∀ t ∈ rv.all, Subsingleton E B t) (hok : MembersOK rv.numMinors members)
    (hsib : ∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
      recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
        some (motives, minors))
    (hsort : ∀ iv' ∈ ivs, (arityShape iv'.type).map Prod.snd = (arityShape ivT.type).map Prod.snd)
    (hniv : ∀ iv ∈ ivs, iv.numIndices = 0) {m : Nat} (hm : m < rv.all.length) :
    ∃ rvm, findDecl σ.decls (mkRecName (rv.all.getD m .anonymous)) = some (.recInfo rvm) ∧
      RecFixOf E B σ rvm us minors (recFix rv.numMinors rv.numParams direct members m) ∧
      rvm.numParams = rv.numParams ∧ rvm.numMotives = rv.numMotives ∧
      rvm.numMinors = rv.numMinors ∧ rvm.numIndices = 0 := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, hTs, -, -, hall, rfl, rfl⟩ :=
    rec_block_mut henv hsub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, hnd, hfd, -, -, -⟩ := hb
  have hinj := names_inj hnd
  have hmlt : m < ι.nsorts := by rw [hall] at hm; simpa using hm
  set mf : Fin ι.nsorts := ⟨m, hmlt⟩
  have hgetD : (Rs s).all.getD m .anonymous = (Is mf).name := by
    rw [hall, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [mf, hmlt]
  rw [hgetD]
  have hTm : (Is mf).name ∈ (Rs s).all := by rw [hall]; exact List.mem_ofFn.mpr ⟨mf, rfl⟩
  obtain ⟨rv', hrv', hsh'⟩ := hsib _ hTm
  have hRm : (Rs mf).name = mkRecName (Is mf).name := (hIB.recr mf).1
  have hRmem : ConstantInfo.recInfo (Rs mf) ∈ IndBlock.decls Is Cs Rs := by
    simp [IndBlock.decls, List.mem_ofFn]
  have hfdR := hfd _ hRmem
  have hrv'P := SrcDefeq.findDecl_sub hsub hrv'
  rw [← hRm] at hrv'P
  rw [show (ConstantInfo.recInfo (Rs mf)).name = (Rs mf).name from rfl, hrv'P] at hfdR
  cases hfdR
  obtain ⟨-, -, -, -, -, hRall_m, hRnp_m, hRnm_m, hRmin_m, hRni_m⟩ := hIB.recr mf
  obtain ⟨-, -, -, -, -, hRall_s, hRnp_s, hRnm_s, hRmin_s, hRni_s⟩ := hIB.recr s
  have hallm : (Rs mf).all = (Rs s).all := by
    rw [hRall_m, hRall_s, (hIB.ind mf).2.2.1, (hIB.ind s).2.2.1]
  have hblkm : σ.recBlock? (Rs mf) = some (List.ofFn Is, (List.ofFn fun t => List.ofFn (Cs t)).flatten) := by
    rw [← hblk]; unfold EvalEnv.recBlock?; rw [hallm]
  have hTm' : (Is mf).name ∈ (Rs mf).all := by rw [hallm]; exact hTm
  have hmaj := major_induct_mut henv hsub hrv' hTm' rfl hblkm
  obtain ⟨hivd, -⟩ := recBlock_facts hblk
  have hivm := hivd (Is mf) (List.mem_ofFn.mpr ⟨mf, rfl⟩)
  have hnp : (Rs mf).numParams = (Rs s).numParams := by rw [hRnp_m, hRnp_s]
  have hnm : (Rs mf).numMotives = (Rs s).numMotives := by rw [hRnm_m, hRnm_s]
  have hnmin : (Rs mf).numMinors = (Rs s).numMinors := by rw [hRmin_m, hRmin_s]
  have hcl := recFix_closed_mut (npars := (Rs s).numParams) (direct := direct) (j := m) hok
  refine ⟨Rs mf, hrv', ⟨List.ofFn Is, _, motives, members, (Is mf).name, Is mf, m, direct, hblkm,
    hsh', by rw [hnmin, hmlen], hrm, hmaj, hivm, ?_, fun hd => ?_, hd2, ?_, by rw [hnmin, hnp],
    by rw [hnmin]; exact hcl.1, hcl.2⟩, hnp, hnm, hnmin, ?_⟩
  · rw [hallm, hall]; exact idxOf_ofFn hinj mf
  · obtain ⟨l, hl, hnz⟩ := hd1 hd
    refine ⟨l, ?_, hnz⟩
    have hs := hsort (Is mf) (List.mem_ofFn.mpr ⟨mf, rfl⟩)
    have hlp : (Is mf).levelParams = ivT.levelParams := by
      have hT' : findDecl σ.decls (Is s).name = some (.inductInfo (Is s)) :=
        hivd (Is s) (List.mem_ofFn.mpr ⟨s, rfl⟩)
      rw [← hTs, hivT] at hT'
      cases hT'
      rw [(hIB.ind mf).2.1, (hIB.ind s).2.1]
    unfold casesSortLevel at hl ⊢
    rw [hlp]
    cases h1 : arityShape (Is mf).type with
    | none => rw [h1] at hs; cases h2 : arityShape ivT.type <;> simp_all
    | some p =>
      cases h2 : arityShape ivT.type with
      | none => rw [h1, h2] at hs; cases hs
      | some q =>
        rw [h1, h2] at hs
        rw [h2] at hl
        simp only [Option.map_some, Option.some.injEq] at hs hl ⊢
        rw [hs]; exact hl
  · rw [hallm]; exact hss
  · rw [hRni_m, ← (hIB.ind mf).2.2.2.2.1]
    exact hniv _ (List.mem_ofFn.mpr ⟨mf, rfl⟩)

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-- The dependencies of a member's body give those of the minors' erasures. -/
theorem deps_innerSM {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {ws : List LBTerm} {fixv : Nat → Nat → LBTerm}
    (h : ErasesDeps E B σ lenv (innerS direct indid npars cs
      (altGM (fun gi _ => ws.getD gi .box) fixv))) :
    ∀ c ∈ cs, ErasesDeps E B σ lenv (ws.getD c.1 .box) := by
  have hhead : ∀ (gi n : Nat) (fv : Nat → LBTerm) (ihs : List RecIH),
      ErasesDeps E B σ lenv (recAltSM (ws.getD gi .box) n fv ihs) →
        ErasesDeps E B σ lenv (ws.getD gi .box) := fun gi B fv ihs h =>
    (ErasesDeps.mkApps_iff.1 h).1
  unfold innerS at h
  split at h
  · rename_i _ c'
    intro c hc
    obtain rfl := List.mem_singleton.1 hc
    obtain ⟨gi, mi, mask⟩ := c
    rw [foldl_app_eq_mkApps] at h
    have h1 := (ErasesDeps.mkApps_iff.1 h).1
    simp only [altGM] at h1
    have : ∀ (xs : List BinderName) (b : LBTerm), ErasesDeps E B σ lenv (xs.foldr .lambda b) →
        ErasesDeps E B σ lenv b := by
      intro xs
      induction xs with
      | nil => exact fun _ h => h
      | cons x xs ih => intro b h; cases h with | lambda h => exact ih b h
    exact hhead _ _ _ _ (this _ _ h1)
  · cases h with
    | case _ _ _ hbrs =>
    intro c hc
    obtain ⟨gi, mi, mask⟩ := c
    exact hhead _ _ _ _ (hbrs _ (List.mem_map.2 ⟨_, hc, rfl⟩))


/-- The entry at an offset of a `flatMap`: the `c`-th entry of the image of `l[j]` follows the
images of the entries before it. -/
theorem getElem?_flatMap_off {α β : Type} (f : α → List β) :
    ∀ (l : List α) (j c : Nat) (a : α), l[j]? = some a → c < (f a).length →
      (l.flatMap f)[((l.take j).map (fun x => (f x).length)).sum + c]? = (f a)[c]?
  | [], j, c, a, h, _ => by simp at h
  | x :: l, 0, c, a, h, hc => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons]
    rw [List.getElem?_append_left hc]
  | x :: l, j + 1, c, a, h, hc => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
    rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact getElem?_flatMap_off f l j c a h hc

/-- The images of the entries up to `l[j]` add up to at most the sum of all the images. -/
theorem sum_take_add_le {α : Type} (l : List α) (f : α → Nat) (j : Nat) (hj : j < l.length) :
    ((l.take j).map f).sum + f l[j] ≤ (l.map f).sum := by
  have h1 : ((l.take (j + 1)).map f).sum = ((l.take j).map f).sum + f l[j] := by
    rw [List.take_succ, List.map_append, List.sum_append, List.getElem?_eq_getElem hj]
    simp
  have h2 : ((l.take (j + 1)).map f).sum ≤ (l.map f).sum := by
    conv_rhs => rw [← List.take_append_drop (j + 1) l]
    rw [List.map_append, List.sum_append]
    omega
  omega

/-- The ι of a block recursor with the minors' erasures substituted into the fixpoint: λ□ unfolds
the member of the major's inductive, selects the constructor's alternative and applies the minor's
value to the fields and the recursive calls into the members; these are erasures of the source
induction hypotheses (`recFixOf_sibling`). The block form of `rec_core`. -/
theorem rec_core_mut (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls)
    {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {maj mj₀ mj : Expr} {j k : Nat}
    {mi : RecMinor} {mk : Expr} {us : List Level} {v : Expr}
    {ps ms mins mvs fs rfs ihvs : List Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs)) (hni : rv.numIndices = 0)
    (hniv : ∀ iv ∈ ivs, iv.numIndices = 0) (hj : rv.all.idxOf? T = some j)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    (hsib : ∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
      recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
        some (motives, minors))
    (hsort : ∀ iv ∈ ivs, ∀ iv' ∈ ivs,
      (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd)
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hlm : mins.length = mvs.length)
    (hmv : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      SrcEval σ (SrcConv E B lps) m mv)
    (hmajS : SrcDefeq.Sound E B lps maj mj)
    (hfields : ∀ f ∈ fs, SrcValue σ f ∧ SimIota.Fixed σ (SrcConv E B lps) f)
    (hcv : CtorValue σ T mj k fs)
    (hmi : minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi)
    (hmk : mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk)
    (hrfs : (mi.ihs.mapM fun h => fs[h.field]?) = some rfs)
    (hrl : rfs.length = ihvs.length)
    (hih : ∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEval σ (SrcConv E B lps) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (ihmaj : ErasesSim E B lps σ lenv maj mj₀)
    (hconv : ∀ mb, Erases E B lps σ .nil [] mj₀ mb → ¬ PropInductive E B T →
      Erases E B lps σ .nil [] mj mb)
    (ihih : ∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      ErasesSim E B lps σ lenv (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (ihv : ErasesSim E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v)
    {t T₀ : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil [] (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) t)
    (ht : E[.nil] ⊢ t : T₀)
    {minors' : List RecMinor} {F : LBTerm} (hRF : RecFixOf E B σ rv us minors' F)
    {ws : List LBTerm} (hwl : mvs.length = ws.length)
    (hwe : ∀ (i : Nat) x x', mvs[i]? = some x → ws[i]? = some x' → Erases E B lps σ .nil [] x x')
    (hwc : ∀ w ∈ ws, closedn 0 w = true ∧ (∀ x, hasFVar x w = false) ∧ LBFixed w)
    (hdF : ErasesDeps E B σ lenv (substl ws.reverse F))
    {maj' : LBTerm} (hmaj' : Erases E B lps σ .nil [] maj maj')
    (hdmaj : ErasesDeps E B σ lenv maj') :
    ∃ vb, Erases E B lps σ .nil [] v vb ∧
      LBEval defaultFlags lenv (.app (substl ws.reverse F) maj') vb := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  -- the fixpoint of the block
  obtain ⟨ivs', cvs', motives', members, T', ivT, j', direct, hblk', hsh', hmlN, hrm, hmajI, hivT,
    hj', hd1, hd2, hss, rfl, hFcl0, -⟩ := hRF
  rw [hblk] at hblk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
  rw [hshape] at hsh'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh')
  rw [major_induct_mut henv hsub hcr hT hcT hblk] at hmajI
  subst hmajI
  rw [hj] at hj'
  cases hj'
  obtain ⟨hmolen, hmo1, hivlen, -, hmc, hmin⟩ := rec_minors_mut henv hsub hcr hT hcT hblk hniv hshape
  obtain ⟨hivd, hcvd⟩ := recBlock_facts hblk
  have hn : members.length = ivs.length := recMembers_length ivs motives 0 _ hmolen.symm hrm
  have hMOK : MembersOK rv.numMinors members := by
    intro mem hmem
    obtain ⟨h1, h2⟩ := recMembers_ok (n := ivs.length) (cvs := cvs) hmin
      (hihs) ivs motives 0 _ hmo1 hcvd hrm mem hmem
    refine ⟨h1, fun c hc => ?_⟩
    obtain ⟨h3, h4⟩ := h2 c hc
    exact ⟨hn ▸ h3, hmlN ▸ h4⟩
  have hwscl : ∀ w ∈ ws, closedn 0 w = true := fun w hw => (hwc w hw).1
  have hFIX := substl_recFixM (npars := rv.numParams) (direct := direct) (j := j) hMOK
    (ws := ws) (by omega) hwscl
  have hFcl' : closedn 0 (substl ws.reverse
      (recFix rv.numMinors rv.numParams direct members j)) = true := by
    refine TargetLift.closedn_substl _ _ 0 (fun u hu => hwscl u (List.mem_reverse.1 hu)) ?_
    rw [List.length_reverse, Nat.zero_add, ← hwl, ← hlm, hmins]
    exact hFcl0
  rw [hFIX] at hdF hFcl' ⊢
  set defs := fixDefsM direct rv.numParams (fun gi _ => ws.getD gi .box)
    (callM members.length) members with hdefs
  have hFcl : closedn 0 (.fix defs 0) = true := by simpa [closedn] using hFcl'
  have hsort' : ∀ iv' ∈ ivs, (arityShape iv'.type).map Prod.snd =
      (arityShape ivT.type).map Prod.snd := by
    intro iv' hiv'
    obtain ⟨ivT', hivT', hTv⟩ := CollectSpec.mapM_mem_img (by
      have hb := hblk
      unfold EvalEnv.recBlock? at hb
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨ivs'', hivs'', -, -, rfl, -⟩ := hb
      exact hivs'') T hT
    rw [MutFrag.indOf?_some hTv] at hivT
    cases hivT
    exact hsort iv' hiv' ivT hivT'
  -- the block
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, hTs, hBT, hBc, hall, rfl, rfl⟩ :=
    rec_block_mut henv hsub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, hnd, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  obtain ⟨-, -, -, hInp, -, -, -, -⟩ := hIB.ind s
  have hnis : ι.nindices s = 0 := by rw [← hRni, hni]
  have hjs : j = s.val := by
    have hj2 := hj
    rw [hall, hTs] at hj2
    exact idxOf_sort (names_inj hnd) hj2
  subst hjs
  have hTivT : ivT = Is s := by
    have := hivd (Is s) (List.mem_ofFn.mpr ⟨s, rfl⟩)
    rw [← hTs, hivT] at this
    cases this
    rfl
  subst hTivT
  have hidO : ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) mo,
      ((List.ofFn fun t => List.ofFn fun c => orders t c)[t.val]?.bind (·[c.val]?)) = some mo →
      mo = List.range ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) := by
    intro t c mo h
    simp only [List.getElem?_ofFn, t.isLt, c.isLt, ↓reduceDIte, Option.bind_some,
      Option.some.injEq] at h
    subst h
    exact orders_identity_mut hIB s hshape hihs t c
  -- the major's erasure evaluates to an erasure of its value
  obtain ⟨bs', hlenb, hargs, hsat⟩ := TrM.special_inv hBc rfl he
  have htyb := RecWhred.satTr_recr_typed hE hok hsat ht hidO
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, bs'[(ps ++ ms ++ mins).length]? = some m₀ :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlenb]; simp)⟩
  have hmT := hargs _ maj m₀ (by simp) hm₀
  obtain ⟨M, hM⟩ := htyb m₀ (List.mem_of_getElem? hm₀)
  obtain ⟨mb, hmb, hevmb⟩ := ihmaj hmT ⟨M, hM⟩ hmaj' hdmaj
  -- the spine at the values of the minors and of the major
  have srefl : ∀ x, SrcDefeq.Sound E B lps x x := fun _ _ _ he ht => ⟨_, he, ht⟩
  have hself : ∀ l : List Expr, List.Forall₂ (SrcDefeq.Sound E B lps) l l := fun l =>
    List.forall₂_same.2 fun x _ => srefl x
  have hall' : List.Forall₂ (SrcDefeq.Sound E B lps) (ps ++ ms ++ mins ++ [maj])
      (ps ++ ms ++ mvs ++ [mj]) :=
    List.rel_append (List.rel_append (List.rel_append (hself ps) (hself ms))
      (CasesWhred.forall₂_of_getElem? hlm fun i m mv h1 h2 => by
        intro _ _ he ht; exact SrcEval.defeq henv hE hsub he ht (hmv i m mv h1 h2)))
      (.cons hmajS .nil)
  obtain ⟨t₂, ht₂, hd₂⟩ := SrcDefeq.special_congr hE hBc rfl he ht
    (fun hsat => RecWhred.satTr_recr_typed hE hok hsat ht hidO) hall'
  have ht₂T := hd₂.right
  -- ι in Metalean
  obtain ⟨a₁, fs₀, ihs₀, ha₁, hfs₀, hihs₀, hred⟩ := recIota_whred_mut henv hsub hcr hT hcT
    hblk hniv hshape hihs hps hms (hlm ▸ hmins) hcv hj hmi hmk hrfs ht₂
  have hd₃ := WHRedS.defeq hE hok hred ht₂T
  obtain ⟨-, htyped⟩ := InstPre.appList_inv hd₃.right
  -- the major's value in the recursor node
  have hlen₂ : (ps ++ ms ++ mvs ++ [mj]).length = ι.recrEnd s := by
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    simp only [List.length_append, List.length_singleton, hps, hms, ← hlm, hmins, hRnp, hRnm,
      hRmin, CasesWhred.fin_sum_eq, hnis]
  obtain ⟨ls, l, mo, A, minsM, hA, -, -, rfl, us₂, hRL, hTL⟩ := CasesWhred.trM_recr_inv hBc hlen₂ ht₂
  obtain ⟨-, hps₀, -, -, his₀, hmajT⟩ := Defeq.recr_typed hE ht₂T
  have hpre : (ps ++ ms ++ mvs).length = ι.recrEnd s - 1 := by
    simp only [List.length_append, List.length_singleton] at hlen₂ ⊢; omega
  obtain ⟨a₀, ha₀, htr₀⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
  have hlast : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
      ι.recrEnd s - 1 := rfl
  rw [hlast, ← hpre, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at ha₀
  cases ha₀
  have hcv₀ := hcv
  obtain ⟨C, usC, cv, psC, hC, hind, hcidx, hpsC, hfsC, rfl⟩ := hcv
  have hlenC : (psC ++ fs).length = cv.numParams + cv.numFields := by simp [hpsC, hfsC]
  obtain ⟨ι', η', s', c', lsC, psN, fds, rfsN, hBC, hnode⟩ :=
    SimInd.ctorNode_tr henv hsub hC hlenC htr₀
  rw [hind, hBT] at hBC
  cases hBC
  rw [hnode] at hmajT htr₀
  -- the member of the major's inductive
  obtain ⟨hCi, hnpI⟩ := SimInd.ctor_block henv hsub hC (by rw [hind]; exact hivT)
  rw [hcidx] at hCi
  have hkc' : k < (Is s).ctors.length := (List.getElem?_eq_some_iff.mp hCi).1
  obtain ⟨kg, hkg⟩ : ∃ kg, kg = (((List.ofFn Is).take s.val).map (·.ctors.length)).sum + k :=
    ⟨_, rfl⟩
  rw [← hkg] at hmi hmk
  obtain ⟨mem, hmemj, -, hidm, hmeml, hmemc⟩ :=
    recMembers_get (List.ofFn Is) motives 0 members hmolen.symm hrm s.val (Is s) (by simp)
  obtain ⟨mask, hmk''⟩ := hmemc k mi hkc' (by rw [Nat.zero_add, ← hkg]; exact hmi)
  rw [Nat.zero_add, ← hkg] at hmk''
  have hmemm : mem ∈ members := List.mem_of_getElem? hmemj
  have hmask : mask = Array.replicate mi.fields.length .keep :=
    ((hMOK mem hmemm).2 _ (List.mem_of_getElem? hmk'')).1.1
  subst hmask
  have hkc : (kg, mi, Array.replicate mi.fields.length ConstructorArgRelevance.keep) ∈
      mem.minors := List.mem_of_getElem? hmk''
  have hdFm : ∀ m, ErasesDeps E B σ lenv (.fix defs m) := fun m => by
    cases hdF with | fix hd => exact .fix hd
  have hdbody : ErasesDeps E B σ lenv (innerS direct mem.indid (Rs s).numParams mem.minors
      (altGM (fun gi _ => ws.getD gi .box) (callM members.length))) := by
    cases hdF with
    | fix hd =>
      have := hd _ (by rw [hdefs]; exact List.mem_map.2 ⟨mem, hmemm, rfl⟩)
      cases this with
      | lambda hb => exact hb
  have hdws := deps_innerSM hdbody
  have hkm : kg < minors.length := (List.getElem?_eq_some_iff.mp hmi).1
  have hwk : ws.getD kg .box = ws[kg]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hmkw : Erases E B lps σ .nil [] mk (ws.getD kg .box) := by
    rw [hwk]; exact hwe kg mk _ hmk (List.getElem?_eq_getElem _)
  have hdwk : ErasesDeps E B σ lenv (ws.getD kg .box) := hdws _ hkc
  -- the constructor's minor binds its fields
  have hmif : mi.fields.length = fs.length := by
    have hC' : ((List.ofFn Is).flatMap (·.ctors))[kg]? = some C := by
      rw [hkg, getElem?_flatMap_off _ _ _ _ _ (by simp) hkc', hCi]
    obtain ⟨cv', hcv', hcvd'⟩ := hcvd kg C hC'
    rw [hC] at hcv'
    cases hcv'
    obtain ⟨mi', hmi', hmf, -⟩ := hmin _ cv (by simpa using hcvd')
    rw [hmi] at hmi'
    cases hmi'
    rw [hmf, hfsC]
  -- the continuation, given erasures of the fields
  have htail : ∀ fs' : List LBTerm, List.Forall₂ (ArgOK E B lps σ lenv) fs fs' →
      ∃ vb, Erases E B lps σ .nil [] v vb ∧ LBEval defaultFlags lenv
        (mkApps (ws.getD kg .box) (fs' ++ mi.ihs.map fun h => .app (.fix defs h.member)
          (fs'.getD h.field .box))) vb := by
    intro fs' hfa
    obtain ⟨hrlen, hrget⟩ := RecWhred.mapM_get hrfs
    have hdg : ∀ j, ErasesDeps E B σ lenv (fs'.getD j .box) := by
      intro j
      rw [List.getD_eq_getElem?_getD]
      cases hj : fs'[j]? with
      | none => exact .box
      | some f' =>
        exact SimIota.forall₂_right (fun _ _ h => h.2.2.2.1) hfa f' (List.mem_of_getElem? hj)
    -- the induction hypotheses' erasures
    have hIHer : ∀ (i : Nat) h rf, mi.ihs[i]? = some h → rfs[i]? = some rf →
        Erases E B lps σ .nil [] (mkAppN (.const (mkRecName ((Rs s).all.getD h.member .anonymous))
          us) (ps ++ ms ++ mvs ++ [rf]).toArray) (.app (.fix defs h.member) (fs'.getD h.field .box)) := by
      intro i h rf hh hrf
      obtain ⟨y, hy, hfy⟩ := hrget i h hh
      rw [hrf] at hy
      cases hy
      obtain ⟨f', hf', hok'⟩ := CasesWhred.forall₂_getElem? hfa hfy
      have hfd : fs'.getD h.field .box = f' := by
        rw [List.getD_eq_getElem?_getD, hf', Option.getD_some]
      have hmlt : h.member < (Rs s).all.length := by
        have h2 := (((hMOK mem hmemm).2 _ hkc).1.2 h (List.mem_of_getElem? hh)).2.1
        rw [hn, hivlen] at h2
        exact h2
      obtain ⟨rvm, hrvm, hRFm, hnp', hnm', hnmin', hnim'⟩ := recFixOf_sibling henv hsub hcr hT hcT
        hblk hivT hmlN hrm hd1 hd2 hss hMOK hsib hsort' hniv hmlt
      have h1 := Erases.recFix (ps := ps) (ms := ms) (mins := mvs) (is := []) (extra := [])
        (is' := []) (extra' := []) (maj := rf) (maj' := f') hrvm hRFm (hps.trans hnp'.symm)
        (hms.trans hnm'.symm) (by rw [hnmin', ← hlm, hmins]) (by rw [hnim']; rfl) hwl hwe hwc rfl
        (fun _ _ _ h => by simp at h) hok'.2.1 rfl (fun _ _ _ h => by simp at h)
      simp only [List.append_nil, List.nil_append] at h1
      rw [substl_recFixM hMOK (by omega) hwscl] at h1
      rw [hfd]
      exact h1
    have hIH : ∀ i < ihvs.length, ∃ d : LBTerm × Metalean.Expr ζ lps.length 0,
        ∃ h rf w ih0, mi.ihs[i]? = some h ∧ rfs[i]? = some rf ∧ ihvs[i]? = some w ∧
          ihs₀[i]? = some ih0 ∧ Erases E B lps σ .nil [] w d.1 ∧
          LBEval defaultFlags lenv (.app (.fix defs h.member) (fs'.getD h.field .box)) d.1 ∧
          TrM E B lps .nil [] w d.2 ∧ (∃ A, E[.nil] ⊢ ih0 ≡ d.2 : A) := by
      intro i hi
      obtain ⟨h, hh⟩ : ∃ h, mi.ihs[i]? = some h :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨rf, hrf⟩ : ∃ rf, rfs[i]? = some rf := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w, hw⟩ : ∃ w, ihvs[i]? = some w := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨ih0, hih0, hTr⟩ := CasesWhred.forall₂_getElem? hihs₀
        (i := i) (a := mkAppN (.const (mkRecName ((Rs s).all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [rf]).toArray)
        (by rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (h, rf))).2 ⟨hh, hrf⟩]; rfl)
      obtain ⟨A, hA⟩ := htyped ih0 (List.mem_append_right _ (List.mem_of_getElem? hih0))
      obtain ⟨vb, hvb, hev⟩ := ihih i h rf w hh hrf hw hTr ⟨A, hA⟩ (hIHer i h rf hh hrf)
        (.app (hdFm _) (hdg _))
      obtain ⟨ihv0, hTrw, hdd⟩ := SrcEval.defeq henv hE hsub hTr hA (hih i h rf w hh hrf hw)
      exact ⟨(vb, ihv0), h, rf, w, ih0, hh, hrf, hw, hih0, hvb, hev, hTrw, ⟨A, hdd⟩⟩
    obtain ⟨ds, hdsl, hds⟩ := choose_list _ hIH
    have hlv : ihvs.length = (ds.map Prod.fst).length := by simp [hdsl]
    have hlv₂ : ihvs.length = (ds.map Prod.snd).length := by simp [hdsl]
    have hget : ∀ i (d : LBTerm × Metalean.Expr ζ lps.length 0), ds[i]? = some d →
        ∃ (h : RecIH) (rf w : Lean.Expr) (ih0 : Metalean.Expr ζ lps.length 0),
        mi.ihs[i]? = some h ∧ rfs[i]? = some rf ∧
        ihvs[i]? = some w ∧ ihs₀[i]? = some ih0 ∧ Erases E B lps σ .nil [] w d.1 ∧
        LBEval defaultFlags lenv (.app (.fix defs h.member) (fs'.getD h.field .box)) d.1 ∧
        TrM E B lps .nil [] w d.2 ∧ (∃ A, E[.nil] ⊢ ih0 ≡ d.2 : A) := hds
    have hmap : ∀ {γ : Type} (g : LBTerm × Metalean.Expr ζ lps.length 0 → γ) (i : Nat) (y : γ),
        (ds.map g)[i]? = some y → ∃ d, ds[i]? = some d ∧ g d = y := by
      intro γ g i y hy
      rw [List.getElem?_map] at hy
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact ⟨d, hd, rfl⟩
    have hTrs : List.Forall₂ (TrM E B lps .nil []) ihvs (ds.map Prod.snd) :=
      CasesWhred.forall₂_of_getElem? hlv₂ fun i w y hw hy => by
        obtain ⟨d, hd, rfl⟩ := hmap _ i y hy
        obtain ⟨_, _, w', _, _, _, hw', _, _, _, hT, _⟩ := hget i d hd
        rw [hw] at hw'; cases hw'; exact hT
    have hlen₀ : ihs₀.length = ihvs.length := by
      rw [← hihs₀.length_eq, List.length_map, List.length_zip, hrlen, Nat.min_self, ← hrlen, hrl]
    have hDC : List.Forall₂ (DCong E False .nil .nil) ihs₀ (ds.map Prod.snd) :=
      CasesWhred.forall₂_of_getElem? (by rw [hlen₀, hlv₂]) fun i a y ha hy => by
        obtain ⟨d, hd, rfl⟩ := hmap _ i y hy
        obtain ⟨_, _, _, ih0, _, _, _, hih0, _, _, _, ⟨A, hdd⟩⟩ := hget i d hd
        rw [ha] at hih0; cases hih0; exact .leaf hdd
    have hOK : List.Forall₂ (ArgOK E B lps σ lenv) ihvs (ds.map Prod.fst) :=
      CasesWhred.forall₂_of_getElem? hlv fun i w y hw hy => by
        obtain ⟨d, hd, rfl⟩ := hmap _ i y hy
        obtain ⟨h, rf, w', _, hh, hrf, hw', _, hvb, hev, hT, _⟩ := hget i d hd
        rw [hw] at hw'; cases hw'
        exact ⟨SrcEval.value (hih i h rf w hh hrf hw), hvb, SimCases.closed0 hT hvb,
          ErasesDeps.eval (.app (hdFm _) (hdg _)) hev, LBEval.self hev⟩
    have hrep : List.Forall₂ (fun b c => LBEval defaultFlags lenv b c ∧ LBFixed c)
        (mi.ihs.map fun h => .app (.fix defs h.member) (fs'.getD h.field .box)) (ds.map Prod.fst) :=
      CasesWhred.forall₂_of_getElem? (by rw [List.length_map, ← hlv, ← hrl, hrlen])
        fun i b y hb hy => by
        obtain ⟨d, hd, rfl⟩ := hmap _ i y hy
        obtain ⟨h, _, _, _, hh, _, _, _, _, hev, _, _⟩ := hget i d hd
        rw [List.getElem?_map, hh] at hb
        cases hb
        exact ⟨hev, LBEval.fixed hev⟩
    -- the continuation's translation
    have hcong : List.Forall₂ (DCong E False .nil .nil) (fs₀ ++ ihs₀) (fs₀ ++ ds.map Prod.snd) :=
      List.rel_append (List.forall₂_same.mpr fun x _ => DCong.refl) hDC
    have h1 := DCong.defeq hE not_false
      (TrDet.appList .refl hcong.length_eq (forall₂_getElem? hcong)) hok
      (DCong.CtxConv.refl hok) hd₃.right
    obtain ⟨G', hG', hdG', hevG'⟩ := appArgs henv hE hsub (List.rel_append hfs₀ hTrs)
      (List.rel_append hfa hOK) hmkw hdwk ha₁ ⟨_, h1.right⟩
    obtain ⟨t₄, ht₄, hred₄⟩ := TrM.apps ha₁ (List.rel_append hfs₀ hTrs)
    have hd₄ := WHRedS.defeq hE hok hred₄ h1.right
    obtain ⟨vb, hvb, hevb⟩ := ihv ht₄ ⟨_, hd₄.right⟩ hG' hdG'
    exact ⟨vb, hvb, eval_args_replace hrep fs' vb (hevG' vb hevb)⟩
  have hnc : (Is s).ctors.length = ι.nctors s := by
    rw [(hIB.ind s).2.2.2.2.2.1, List.length_ofFn]
  have hmemlen : mem.minors.length = (Is s).ctors.length := by
    have hsum : minors.length = ((List.ofFn Is).map (·.ctors.length)).sum := by
      rw [hmlN, hRmin, List.map_ofFn]
      congr 2
      funext t
      simp [(hIB.ind t).2.2.2.2.2.1]
    have hle := sum_take_add_le (List.ofFn Is) (·.ctors.length) s.val (by simp)
    simp only [List.getElem_ofFn, Fin.eta] at hle
    rw [hmeml, List.length_take, List.length_drop, Nat.zero_add]
    omega
  by_cases hdir : direct = true ∧ (Is s).ctors.length = 1
  · -- the reduced form: the alternative applied to `□` for each field
    obtain ⟨hdt, h1⟩ := hdir
    subst hdt
    have hfe := SimIota.fields_erasable henv hE hsub hC hpsC hfsC htr₀ hmajT
      (by rw [hind, hTs]; exact hd2 rfl (Is s) (List.mem_ofFn.mpr ⟨s, rfl⟩) h1)
    have hfa : List.Forall₂ (ArgOK E B lps σ lenv) fs (List.replicate fs.length .box) :=
      CasesWhred.forall₂_of_getElem? (by simp) fun i f f' hf hf' => by
        rw [List.getElem?_replicate] at hf'
        split at hf' <;> cases hf'
        exact ⟨(hfields f (List.mem_of_getElem? hf)).1, .box (hfe f (List.mem_of_getElem? hf)), rfl,
          .box, .atom rfl⟩
    obtain ⟨vb, hvb, hev⟩ := htail _ hfa
    refine ⟨vb, hvb, eval_recFIXM hMOK hwscl hFcl hmemj hevmb ?_⟩
    obtain ⟨c0, hc0⟩ : ∃ c0, mem.minors = [c0] :=
      List.length_eq_one_iff.1 (by rw [hmemlen]; exact h1)
    have hc0' : c0 = (kg, mi, Array.replicate mi.fields.length ConstructorArgRelevance.keep) := by
      rw [hc0] at hkc; exact (List.mem_singleton.1 hkc).symm
    subst hc0'
    rw [hc0]
    simp only [innerSD, altGM, length_altNames]
    rw [foldl_app_eq_mkApps, ← length_altNames]
    refine eval_lams_boxes _ _ _ ?_
    have hus : ∀ u ∈ List.replicate fs.length LBTerm.box, closedn 0 u = true := fun u hu => by
      rw [List.eq_of_mem_replicate hu]; rfl
    have := substl_recAltSM (fixv := fun m => .fix defs m) (closedn_getDM hwscl kg)
      (fun m => by simpa [closedn] using hFcl) hus mi.ihs (by
      intro h hh; rw [List.length_replicate, ← hmif]
      exact (((hMOK mem hmemm).2 _ (hc0 ▸ List.mem_singleton_self _)).1.2 h hh).2.2)
    rw [List.reverse_replicate, List.length_replicate] at this
    rw [length_altNames, hmif, this]
    exact hev
  · -- a λ□ `case` on the major's value
    have hnz : (E.get η).block.level{ls} ≠ .zero := by
      intro hz
      by_cases hdt : direct = true
      · have h1 : (Is s).ctors.length ≠ 1 := fun h => hdir ⟨hdt, h⟩
        have hind' := Defeq.indDF hps₀ his₀
        rw [hz] at hind'
        have hprf : IsProof E .nil (.ctor η s c' lsC psN fds rfsN) := ⟨_, hmajT, hind'⟩
        have := (hss T hT ι η s hBT .nil c' lsC psN fds rfsN hE hok hprf).1
        have : k < (Is s).ctors.length := by omega
        omega
      · obtain ⟨l₀, hl₀, hnz₀⟩ := hd1 (by simpa using hdt)
        have hlev := rec_level henv hE (SrcDefeq.findDecl_sub hsub (hTs ▸ hivT)) (hTs ▸ hBT) hRL hTL l₀ hl₀
        have := SimInd.isNeverZero_tr hnz₀ hlev (fun _ => 0)
        rw [hz, Metalean.Level.eval_zero] at this
        omega
    have hnpT : ¬ PropInductive E B T := fun ⟨ι', η', s', hB', hl⟩ => by
      rw [hBT] at hB'
      cases hB'
      exact hnz (by rw [hl, Metalean.Level.inst_zero])
    have hmb := hconv mb hmb hnpT
    rcases Erases.ctor_inv hC (by omega) (fun _ => rfl) hmb with ⟨rfl, hbx⟩ | ⟨iid, as', hid', rfl, hlen', hallE⟩
    · exfalso
      obtain ⟨w, hw, Tw, hwT, hwA⟩ := hbx
      exact SimIota.ind_not_erasable hE hmajT hnz
        (RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE hw htr₀ hwT hmajT) hwA)
    rw [hind, hTs, hidm] at hid'
    cases hid'
    -- the λ□ inductive
    obtain ⟨T₁, hidT, hindT⟩ : ∃ T₁, IndIdOf σ T₁ = some mem.indid ∧ ErasesInd E B σ lenv T₁ := by
      have hb := hdbody
      unfold innerS at hb
      split at hb
      · rename_i c₁ hcs₁
        exact absurd ⟨rfl, by rw [← hmemlen, hcs₁]; rfl⟩ hdir
      · cases hb with
        | case hidT hindT _ _ => exact ⟨_, hidT, hindT⟩
    rw [SimInd.indIdOf_inj hbinj hidT hidm] at hindT
    have hnp : ¬ PropInductive E B cv.induct := fun hp =>
      SimInd.mkApps_construct_ne_box (Erases.ctorProp_box hC hp (by omega) (fun _ => rfl) hmb)
    obtain ⟨mib, ob, cb, hlk, hnpars, hnargs, hprop⟩ :=
      SimInd.lookupCtor_of henv hsub hC (by rw [hind, hTs]; exact hidm) (by rw [hind, hTs]; exact hindT)
    have hpf : ob.propositional = false := by
      cases h : ob.propositional
      · rfl
      · exact absurd (hprop.mp h) hnp
    have hnpR : (Rs s).numParams = cv.numParams := by rw [hRnp, ← hInp, hnpI]
    -- the fields
    have hdmb := ErasesDeps.eval hdmaj hevmb
    obtain ⟨-, hdargs⟩ := SimInd.deps_mkApps hdmb
    have hfs' : (as'.drop cv.numParams).length = fs.length := by simp; omega
    have hfa : List.Forall₂ (ArgOK E B lps σ lenv) fs (as'.drop cv.numParams) := by
      refine CasesWhred.forall₂_of_getElem? hfs'.symm fun j f f' hf hf' => ?_
      have hf'' : as'[cv.numParams + j]? = some f' := by
        rw [List.getElem?_drop] at hf'; exact hf'
      have hpf' : (psC ++ fs)[cv.numParams + j]? = some f := by
        rw [List.getElem?_append_right (by omega), hpsC, Nat.add_sub_cancel_left]; exact hf
      have herf := hallE _ _ _ hpf' hf''
      obtain ⟨f₀, hf₀, hff₀⟩ := CasesWhred.forall₂_getElem? hfs₀ hf
      have hmem : f' ∈ as' := List.mem_of_getElem? hf''
      exact ⟨(hfields f (List.mem_of_getElem? hf)).1, herf, SimCases.closed0 hff₀ herf,
        hdargs f' hmem, construct_args_self hevmb rfl f' hmem⟩
    obtain ⟨vb, hvb, hev⟩ := htail _ hfa
    refine ⟨vb, hvb, eval_recFIXM hMOK hwscl hFcl hmemj hevmb ?_⟩
    have hcase : innerSD direct mem.indid (Rs s).numParams mem.minors
        (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix defs m)
        (mkApps (.construct mem.indid cv.cidx []) as') =
        .case (mem.indid, (Rs s).numParams) (mkApps (.construct mem.indid cv.cidx []) as')
          (mem.minors.map (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix defs m)) := by
      unfold innerSD
      split
      · rename_i c₁ hcs₁
        exact absurd ⟨rfl, by rw [← hmemlen, hcs₁]; rfl⟩ hdir
      · rfl
    rw [hcase]
    have hbr : (mem.minors.map (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix defs m))[cv.cidx]? =
        some (altNames mi, recAltSM (ws.getD kg .box) mi.fields.length
          (fun m => .fix defs m) mi.ihs) := by
      rw [List.getElem?_map, hcidx, hmk'']
      rfl
    refine .iota (args := as') (cdecl := cb) rfl (LBEval.self hevmb) ?_ hbr ?_ ?_ ?_
    · show (lookupCtor lenv mem.indid cv.cidx).map _ = _
      rw [hlk]
      simp [hpf, hnpars, hnpR]
    · rw [← hlen', hlenC, hnpR, hnargs]
    · rw [hnpR, hfs', length_altNames, hmif]
    · show LBEval defaultFlags lenv (substl (as'.drop (Rs s).numParams).reverse
        (recAltSM (ws.getD kg .box) mi.fields.length (fun m => .fix defs m) mi.ihs)) vb
      have hdrop : as'.drop (Rs s).numParams = as'.drop cv.numParams := by rw [hnpR]
      rw [hdrop]
      have hus : ∀ u ∈ as'.drop cv.numParams, closedn 0 u = true :=
        SimIota.forall₂_right (fun _ _ h => h.2.2.1) hfa
      have := substl_recAltSM (fixv := fun m => .fix defs m) (closedn_getDM hwscl kg)
        (fun m => by simpa [closedn] using hFcl) hus mi.ihs (by
        intro h hh; rw [hfs', ← hmif]
        exact (((hMOK mem hmemm).2 _ hkc).1.2 h hh).2.2)
      rw [← hfs'.trans hmif.symm, this]
      exact hev

/-- Typed translations of the arguments of a typed spine of a block recursor. -/
theorem rec_args_mut (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {us : List Level} {as : List Lean.Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    {t T₀ : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil [] (mkAppN (.const c us) as.toArray) t) (ht : E[.nil] ⊢ t : T₀) :
    ∀ (i : Nat) a, as[i]? = some a → ∃ (a₀ A : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] a a₀ ∧ E[.nil] ⊢ a₀ : A := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    rec_block_mut henv hsub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  have hidO : ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) mo,
      ((List.ofFn fun t => List.ofFn fun c => orders t c)[t.val]?.bind (·[c.val]?)) = some mo →
      mo = List.range ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) := by
    intro t c mo h
    simp only [List.getElem?_ofFn, t.isLt, c.isLt, ↓reduceDIte, Option.bind_some,
      Option.some.injEq] at h
    subst h
    exact orders_identity_mut hIB s hshape hihs t c
  obtain ⟨bs', hlenb, hargs, hsat⟩ := TrM.special_inv hBc rfl he
  have htyb := RecWhred.satTr_recr_typed hE hok hsat ht hidO
  intro i a ha
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, bs'[i]? = some a₀ :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlenb]; exact (List.getElem?_eq_some_iff.mp ha).1)⟩
  obtain ⟨A, hA⟩ := htyb a₀ (List.mem_of_getElem? ha₀)
  exact ⟨a₀, A, hargs i a a₀ ha ha₀, hA⟩


/-- The `recIotaMut` case of `erases_correct`, given the source evaluation `hsrc`: as
`erases_correct_recIota`, through `rec_core_mut`. -/
theorem erases_correct_recIota_mut (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hbinj : BlockNamesInj σ.decls)
    {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {maj mj : Expr} {j k : Nat}
    {mi : RecMinor} {mk : Expr} {us : List Level} {v : Expr}
    {ps ms mins mvs fs rfs ihvs : List Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs)) (hni : rv.numIndices = 0)
    (hniv : ∀ iv ∈ ivs, iv.numIndices = 0) (hj : rv.all.idxOf? T = some j)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    (hsib : ∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
      recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
        some (motives, minors))
    (hsort : ∀ iv ∈ ivs, ∀ iv' ∈ ivs,
      (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd)
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hlm : mins.length = mvs.length)
    (hmv : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      SrcEval σ (SrcConv E B lps) m mv)
    (hmaj : SrcEval σ (SrcConv E B lps) maj mj) (hcv : CtorValue σ T (natLitCtor mj) k fs)
    (hmi : minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi)
    (hmk : mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk)
    (hrfs : (mi.ihs.mapM fun h => fs[h.field]?) = some rfs)
    (hrl : rfs.length = ihvs.length)
    (hih : ∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEval σ (SrcConv E B lps) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (hsrc : SrcEval σ (SrcConv E B lps)
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v)
    (ihm : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → ErasesSim E B lps σ lenv m mv)
    (ihmaj : ErasesSim E B lps σ lenv maj mj)
    (ihih : ∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      ErasesSim E B lps σ lenv (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (ihv : ErasesSim E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v) :
    ErasesSim E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v := by
  intro t tb he ⟨T₀, ht⟩ her hdeps
  have hargs := rec_args_mut henv hE hsub hcr hT hcT hblk hshape hihs he ht
  have hminT : ∀ (i : Nat) m, mins[i]? = some m → ∃ (a₀ A : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] m a₀ ∧ E[.nil] ⊢ a₀ : A := fun i m h =>
    hargs ((ps ++ ms).length + i) m (by
      have hi := (List.getElem?_eq_some_iff.mp h).1
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
        Nat.add_sub_cancel_left]
      exact h)
  have hmajT : ∃ (a₀ A : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] maj a₀ ∧
      E[.nil] ⊢ a₀ : A := hargs (ps ++ ms ++ mins).length maj (by simp)
  -- the major's value in constructor form
  have hmajS : SrcDefeq.Sound E B lps maj (natLitCtor mj) :=
    SrcDefeq.sound_trans hE (fun he ht => SrcEval.defeq henv hE hsub he ht hmaj)
      (SrcDefeq.sound_natLitCtor henv hsub hcv)
  have hfields := fields_natLitCtor hmaj hcv
  have hconv : ∀ mb, Erases E B lps σ .nil [] mj mb → ¬ PropInductive E B T →
      Erases E B lps σ .nil [] (natLitCtor mj) mb := fun mb hmb hnp => by
    obtain ⟨a₀, A, hTm, hAm⟩ := hmajT
    obtain ⟨t₀, ht₀, -⟩ := SrcEval.defeq henv hE hsub hTm hAm hmaj
    exact erases_natLitCtor henv hsub hcv hnp ht₀ hmb
  -- the minors' values with closed erasures that are λ□ values
  have hvalue : ∀ (i : Nat) m mv w, mins[i]? = some m → mvs[i]? = some mv →
      Erases E B lps σ .nil [] mv w → closedn 0 w = true ∧ (∀ x, hasFVar x w = false) := by
    intro i m mv w h1 h2 hw
    obtain ⟨a₀, A, hTr, hA⟩ := hminT i m h1
    obtain ⟨mv₀, hmv₀, -⟩ := SrcEval.defeq henv hE hsub hTr hA (hmv i m mv h1 h2)
    exact ⟨SimCases.closed0 hmv₀ hw, noFVar_of_tr hmv₀ hw⟩
  rcases Erases.rec_inv hcr
      (by simp only [List.length_append, List.length_singleton, hps, hms, hmins, hni]; omega) her
    with ⟨rfl, hbx⟩ |
    ⟨minors', F, ps', ms', mins', is, maj', extra, minsE, is', majE, extra', hRF, has, hps', hms',
      hmins', his, hlmE, hminE, hli, -, hmajE, hle, -, rfl⟩ |
    ⟨minors', F, ps', ms', mins', is, maj', extra, ws, is', majE, extra', hRF, has, hps', hms',
      hmins', his, hlw, hwE, hws, hli, -, hmajE, hle, -, rfl⟩
  · exact erases_correct_box henv hE hsub he ht hbx hsrc
  · -- the fixpoint under `let`s of the erased minors
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      spine_split has (by omega) (by omega) (by omega) (by omega)
    obtain rfl : is' = [] := List.eq_nil_of_length_eq_zero (by simpa using hli.symm)
    obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero (by simpa using hle.symm)
    have hclE : ∀ (i : Nat) m m', mins[i]? = some m → minsE[i]? = some m' → closedn 0 m' = true :=
      fun i m m' h1 h2 => by
        obtain ⟨a₀, A, hTr, -⟩ := hminT i m h1
        exact SimCases.closed0 hTr (hminE i m m' h1 h2)
    have hclZ : ∀ p ∈ minsE.zip minors', closedn 0 p.1 = true := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      simp only [List.getElem_zip]
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m :=
        ⟨_, List.getElem?_eq_getElem (by simp at hi; omega)⟩
      exact hclE i m _ hm (List.getElem?_eq_getElem _)
    obtain ⟨a₀, A, hTm, hAm⟩ := hmajT
    have hclmaj : closedn 0 majE = true := SimCases.closed0 hTm hmajE
    simp only [List.nil_append, List.map_cons, List.map_nil, mkApps] at hdeps ⊢
    rw [RecLam.recLets_closed _ 0 _ hclZ, TargetLift.lbLift_closedn _ _ 0 hclmaj] at hdeps ⊢
    obtain ⟨hdZ, hdb⟩ := deps_letChain (ms := minsE.zip minors') hdeps
    cases hdb with
    | app hdF hdmaj =>
    have hdE : ∀ (i : Nat) m', minsE[i]? = some m' → ErasesDeps E B σ lenv m' := by
      intro i m' h
      have hi := (List.getElem?_eq_some_iff.mp h).1
      have hmem : (m', minors'[i]'(by
          have := (RecLam.RecFixOf.closed hRF).1; omega)) ∈ minsE.zip minors' := by
        rw [List.mem_iff_getElem?]
        exact ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨h, List.getElem?_eq_getElem _⟩⟩
      exact hdZ _ hmem
    -- the minors' erasures evaluate to erasures of their values
    have hW : ∀ i < mins.length, ∃ w, ∃ m mv m', mins[i]? = some m ∧ mvs[i]? = some mv ∧
        minsE[i]? = some m' ∧ Erases E B lps σ .nil [] mv w ∧ LBEval defaultFlags lenv m' w := by
      intro i hi
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨mv, hmv'⟩ : ∃ mv, mvs[i]? = some mv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨m', hm'⟩ : ∃ m', minsE[i]? = some m' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨a₀, A, hTr, hA⟩ := hminT i m hm
      obtain ⟨w, hw, hev⟩ := ihm i m mv hm hmv' hTr ⟨A, hA⟩ (hminE i m m' hm hm') (hdE i m' hm')
      exact ⟨w, m, mv, m', hm, hmv', hm', hw, hev⟩
    obtain ⟨ws, hwl, hwsP⟩ := choose_list _ hW
    have hwget : ∀ (i : Nat) w, ws[i]? = some w → ∃ m mv m', mins[i]? = some m ∧
        mvs[i]? = some mv ∧ minsE[i]? = some m' ∧ Erases E B lps σ .nil [] mv w ∧
        LBEval defaultFlags lenv m' w := hwsP
    have hwe : ∀ (i : Nat) x x', mvs[i]? = some x → ws[i]? = some x' →
        Erases E B lps σ .nil [] x x' := fun i x x' h1 h2 => by
      obtain ⟨m, mv, m', -, hmv', -, hw, -⟩ := hwget i x' h2
      rw [h1] at hmv'; cases hmv'; exact hw
    have hwc : ∀ w ∈ ws, closedn 0 w = true ∧ (∀ x, hasFVar x w = false) ∧ LBFixed w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨m, mv, m', hm, hmv', -, hwE', hev⟩ := hwget i _ (List.getElem?_eq_getElem hi)
      obtain ⟨h1, h2⟩ := hvalue i m mv _ hm hmv' hwE'
      exact ⟨h1, h2, LBEval.fixed hev⟩
    have hdws : ∀ w ∈ ws, ErasesDeps E B σ lenv w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨m, mv, m', -, -, hm', -, hev⟩ := hwget i _ (List.getElem?_eq_getElem hi)
      exact ErasesDeps.eval (hdE i m' hm') hev
    have hdFs : ErasesDeps E B σ lenv (substl ws.reverse F) :=
      ErasesDeps.substl (fun w hw => hdws w (List.mem_reverse.1 hw)) hdF
    obtain ⟨vb, hvb, hevb⟩ := rec_core_mut henv hE hsub hbinj hcr hT hcT hblk hni hniv hj hshape
      hihs hsib hsort hps hms hmins hlm hmv hmajS hfields hcv hmi hmk hrfs hrl hih ihmaj hconv ihih
      ihv he ht hRF (by omega) hwe hwc hdFs hmajE hdmaj
    have hmn := (RecLam.RecFixOf.closed hRF).1
    refine ⟨vb, hvb, eval_letChain _ ws _ vb (by simp; omega) ?_ hclZ (fun w hw => (hwc w hw).1) ?_⟩
    · intro i p w hp hw
      obtain ⟨m, mv, m', -, -, hm', -, hev⟩ := hwget i w hw
      rw [List.getElem?_zip_eq_some] at hp
      obtain ⟨hp1, -⟩ := hp
      rw [hm'] at hp1
      cases hp1
      exact hev
    · have happ : substl ws.reverse (LBTerm.app F majE) = .app (substl ws.reverse F) majE :=
        substl_app_closed hclmaj _ _
      rw [happ]
      exact hevb
  · -- the fixpoint with erasures of the minors substituted
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      spine_split has (by omega) (by omega) (by omega) (by omega)
    obtain rfl : is' = [] := List.eq_nil_of_length_eq_zero (by simpa using hli.symm)
    obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero (by simpa using hle.symm)
    simp only [List.nil_append] at hdeps ⊢
    cases hdeps with
    | app hdF hdmaj =>
    -- the dependencies of the minors' erasures
    have hdws : ∀ (i : Nat) w, ws[i]? = some w → ErasesDeps E B σ lenv w := by
      have hRF' := hRF
      obtain ⟨ivs', cvs', motives', members, T', ivT, j', direct, hblk', hsh', hmlN, hrm, -, -,
        -, -, -, -, rfl, -, -⟩ := hRF'
      rw [hblk] at hblk'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
      rw [hshape] at hsh'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh')
      obtain ⟨hmolen, hmo1, hivlen, hminl, hmc, hmin⟩ :=
        rec_minors_mut henv hsub hcr hT hcT hblk hniv hshape
      obtain ⟨hivd, hcvd⟩ := recBlock_facts hblk
      have hn : members.length = ivs.length := recMembers_length ivs motives 0 _ hmolen.symm hrm
      have hMOK : MembersOK rv.numMinors members := by
        intro mem hmem
        obtain ⟨h1, h2⟩ := recMembers_ok (n := ivs.length) (cvs := cvs) hmin
          (hihs) ivs motives 0 _ hmo1 hcvd hrm mem hmem
        refine ⟨h1, fun c hc => ?_⟩
        obtain ⟨h3, h4⟩ := h2 c hc
        exact ⟨hn ▸ h3, hmlN ▸ h4⟩
      have hwscl : ∀ w ∈ ws, closedn 0 w = true := fun w hw => (hws w hw).1
      rw [substl_recFixM hMOK (by omega) hwscl] at hdF
      intro i w hw
      have hi := (List.getElem?_eq_some_iff.mp hw).1
      obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, -, -, rfl, rfl⟩ :=
        rec_block_mut henv hsub hcr hT hcT hblk
      obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
      obtain ⟨cv, hcv'⟩ : ∃ cv, ((List.ofFn fun t => List.ofFn (Cs t)).flatten)[i]? = some cv :=
        ⟨_, List.getElem?_eq_getElem (by rw [← hminl]; omega)⟩
      obtain ⟨t', c', rfl, -⟩ := getElem?_flatten_ofFn hcv'
      have hoff : (((List.ofFn Is).take t'.val).map (·.ctors.length)).sum =
          ((List.ofFn ι.nctors).take t'.val).sum := by
        have hf : ((fun x : InductiveVal => x.ctors.length) ∘ Is) = ι.nctors :=
          funext fun t => by simp [(hIB.ind t).2.2.2.2.2.1]
        rw [List.map_take, List.map_ofFn, hf]
      obtain ⟨mi', hmi'⟩ : ∃ mi', minors[((List.ofFn ι.nctors).take t'.val).sum +
          c'.val]? = some mi' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨mem, hmemj, -, -, -, hmemc⟩ :=
        recMembers_get (List.ofFn Is) motives 0 members hmolen.symm hrm t'.val (Is t') (by simp)
      obtain ⟨mask, hmk'⟩ := hmemc c'.val mi' (by simp [(hIB.ind t').2.2.2.2.2.1])
        (by rw [Nat.zero_add, hoff]; exact hmi')
      cases hdF with
      | fix hd =>
        have := hd _ (by unfold fixDefsM; exact List.mem_map.2 ⟨mem, List.mem_of_getElem? hmemj, rfl⟩)
        cases this with
        | lambda hb =>
          have := deps_innerSM hb _ (List.mem_of_getElem? hmk')
          rw [Nat.zero_add, hoff, List.getD_eq_getElem?_getD, hw, Option.getD_some] at this
          exact this
    -- the erasures of the minors are erasures of their values
    have hwe : ∀ (i : Nat) x x', mvs[i]? = some x → ws[i]? = some x' →
        Erases E B lps σ .nil [] x x' := by
      intro i mv w h1 h2
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m :=
        ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp h1).1; omega)⟩
      obtain ⟨a₀, A, hTr, hA⟩ := hminT i m hm
      obtain ⟨w', hw', hev⟩ := ihm i m mv hm h1 hTr ⟨A, hA⟩ (hwE i m w hm h2) (hdws i w h2)
      obtain rfl := (hws w (List.mem_of_getElem? h2)).2.2 _ _ hev
      exact hw'
    exact rec_core_mut henv hE hsub hbinj hcr hT hcT hblk hni hniv hj hshape hihs hsib hsort hps
      hms hmins hlm hmv hmajS hfields hcv hmi hmk hrfs hrl hih ihmaj hconv ihih ihv he ht hRF
      (by omega) hwe hws hdF hmajE hdmaj

end SimRec

end EraseProof
