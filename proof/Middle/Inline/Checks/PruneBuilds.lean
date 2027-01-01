import Middle.Inline.Checks.BuildSame
import Middle.Inline.Checks.Fresh

/-!
# A part of a module that builds, builds

`prune_builds`: if `buildModule` gives a module for `m`, it gives one for every `pruneMod roots m`. So the compiler need not refuse a program because its
part does not build.

A function that builds in one context builds in every context with `Below` (`buildFunc_total`): the two builds have the same names and labels with the
same types (`SameKeys`), and only these decide whether the builder succeeds.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Checks

/-! ## The same names with the same types -/

/-- The same keys with the same data. -/
def SameKeys {α β : Type} (L L' : List (String × α × β)) : Prop := ∀ s, (L.lookup s).map (·.2) = (L'.lookup s).map (·.2)

theorem SameKeys.some {α β : Type} {L L' : List (String × α × β)} (h : SameKeys L L') {s : String} {p : α} {t : β} (hl : L.lookup s = some (p, t)) :
    ∃ p', L'.lookup s = some (p', t) := by
  have := h s
  rw [hl] at this
  cases e : L'.lookup s with
  | none => rw [e] at this; cases this
  | some q => rw [e] at this; cases this; exact ⟨q.1, rfl⟩

theorem SameKeys.none {α β : Type} {L L' : List (String × α × β)} (h : SameKeys L L') {s : String} (hl : L.lookup s = none) :
    L'.lookup s = none := by
  have := h s
  rw [hl] at this
  cases e : L'.lookup s with
  | none => rfl
  | some q => rw [e] at this; cases this

theorem SameKeys.cons {α β : Type} {L L' : List (String × α × β)} (h : SameKeys L L') (s : String) (p p' : α) (t : β) :
    SameKeys ((s, p, t) :: L) ((s, p', t) :: L') := fun r => by
  by_cases hs : r = s
  · simp [List.lookup, hs]
  · simpa [List.lookup, beq_eq_false_iff_ne.2 hs] using h r

variable {L L' : Names} {P P' : Labels}

theorem valOf_none (h : SameKeys L L') (a : MArg) (hn : valOf L' a = none) : valOf L a = none := by
  cases e : valOf L a with
  | none => rfl
  | some p =>
    obtain ⟨p', hp⟩ := h.some (valOf_lookup e)
    simp [valOf, hp] at hn

theorem blkOf_none (h : SameKeys P P') (l : String) (ts : List MTy) (hn : blkOf P' l ts = none) : blkOf P l ts = none := by
  cases e : blkOf P l ts with
  | none => rfl
  | some p =>
    obtain ⟨p', hp⟩ := h.some (blkOf_lookup e)
    simp [blkOf, hp] at hn

theorem mapM_none {α β : Type} {f g : α → Option β} (h : ∀ a, g a = none → f a = none) : ∀ as : List α, as.mapM g = none → as.mapM f = none
  | [], hn => by cases hn
  | a :: as, hn => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hn ⊢
    cases e : g a with
    | none => rw [h a e]; rfl
    | some b =>
      rw [e] at hn
      cases e' : as.mapM g with
      | none => rw [mapM_none h as e']; cases f a <;> rfl
      | some bs => rw [e'] at hn; cases hn

/-- From the failures of `g` and `f` to their values. -/
theorem total_of_none {α β : Type} {f g : α → Option β} (h : ∀ a, g a = none → f a = none) {a : α} {b : β} (hf : f a = some b) :
    ∃ b', g a = some b' :=
  Option.ne_none_iff_exists'.1 fun hn => by rw [h a hn] at hf; cases hf

/-- **An operation in scope for `L` is in scope for `L'`.** -/
theorem opD_total (h : SameKeys L L') {o : MOp} {d : OpD} (hd : opD L o = some d) : ∃ d', opD L' o = some d' := by
  have hn := valOf_none h
  have hv : ∀ {a p}, valOf L a = some p → ∃ p', valOf L' a = some p' := total_of_none hn
  have hm : ∀ {as ps}, List.mapM (valOf L) as = some ps → ∃ ps', List.mapM (valOf L') as = some ps' := total_of_none (mapM_none hn)
  cases o with
  | const r t v => cases t <;> exact ⟨_, hd⟩
  | binop r op t a b =>
    cases t with
    | ptr => cases hd
    | i w =>
      simp only [opD] at hd ⊢
      split at hd
      · split at hd
        · rename_i e1 e2 e3
          obtain ⟨p', h2⟩ := hv e2
          obtain ⟨q', h3⟩ := hv e3
          simp only [e1, h2, h3]
          exact ⟨_, rfl⟩
        · cases hd
      · cases hd
  | icmp r pred t a b =>
    cases t with
    | ptr => cases hd
    | i w =>
      simp only [opD] at hd ⊢
      split at hd
      · rename_i e1 e2 e3
        obtain ⟨p', h2⟩ := hv e2
        obtain ⟨q', h3⟩ := hv e3
        simp only [e1, h2, h3]
        exact ⟨_, rfl⟩
      · cases hd
  | cast r op s t a => refine Option.ne_none_iff_exists'.1 fun hd' => ?_; simp only [opD] at hd hd'; grind
  | gep r b i => refine Option.ne_none_iff_exists'.1 fun hd' => ?_; simp only [opD] at hd hd'; grind
  | gepDyn r b i =>
    simp only [opD] at hd ⊢
    split at hd
    · rename_i e1 e2
      obtain ⟨p', h1⟩ := hv e1
      obtain ⟨q', h2⟩ := hv e2
      simp only [h1, h2]
      exact ⟨_, rfl⟩
    · cases hd
  | load r t p => refine Option.ne_none_iff_exists'.1 fun hd' => ?_; simp only [opD] at hd hd'; grind
  | store v t p =>
    simp only [opD] at hd ⊢
    split at hd
    · rename_i e1 e2
      obtain ⟨p', h1⟩ := hv e1
      obtain ⟨q', h2⟩ := hv e2
      simp only [h1, h2]
      exact ⟨_, rfl⟩
    · cases hd
  | call r t f as =>
    simp only [opD] at hd ⊢
    split at hd
    · rename_i e1 e2
      obtain ⟨ps', h1⟩ := hm e1
      simp only [h1, e2]
      exact ⟨_, rfl⟩
    · cases hd
  | callInd r t f as =>
    simp only [opD] at hd ⊢
    split at hd
    · rename_i e1 e2
      obtain ⟨p', h1⟩ := hv e1
      obtain ⟨ps', h2⟩ := hm e2
      simp only [h1, h2]
      exact ⟨_, rfl⟩
    · cases hd
  | addressof r s => exact ⟨_, hd⟩
  | alloca r n => refine Option.ne_none_iff_exists'.1 fun hd' => ?_; simp only [opD] at hd hd'; grind
  | memcpy a b n =>
    simp only [opD] at hd ⊢
    split at hd
    · rename_i e1 e2 e3
      obtain ⟨p', h1⟩ := hv e1
      obtain ⟨q', h2⟩ := hv e2
      obtain ⟨s', h3⟩ := hv e3
      simp only [h1, h2, h3]
      exact ⟨_, rfl⟩
    · cases hd

/-- **A terminator in scope for `L` and `P` is in scope for `L'` and `P'`.** -/
theorem termD_total (h : SameKeys L L') (hP : SameKeys P P') {t : MTerm} {d : OpD} (hd : termD L P t = some d) :
    ∃ d', termD L' P' t = some d' := by
  have hn := valOf_none h
  have hv : ∀ {a p}, valOf L a = some p → ∃ p', valOf L' a = some p' := total_of_none hn
  have hm : ∀ {as ps}, List.mapM (valOf L) as = some ps → ∃ ps', List.mapM (valOf L') as = some ps' := total_of_none (mapM_none hn)
  have hb : ∀ {l ts β}, blkOf P l ts = some β → ∃ β', blkOf P' l ts = some β' := fun {l ts β} => total_of_none (blkOf_none hP l)
  match t, hd with
  | .ret v, hd =>
    simp only [termD] at hd ⊢
    split at hd
    · rename_i e
      obtain ⟨p', h1⟩ := hv e
      simp only [h1]
      exact ⟨_, rfl⟩
    · cases hd
  | .br l args, hd =>
    simp only [termD] at hd ⊢
    split at hd
    · rename_i e1 e2
      obtain ⟨ps', h1⟩ := hm e1
      obtain ⟨β', h2⟩ := hb e2
      simp only [h1, h2]
      exact ⟨_, rfl⟩
    · cases hd
  | .condBr b t .nil f .nil, hd =>
    simp only [termD] at hd ⊢
    split at hd
    · rename_i e1 e2 e3
      obtain ⟨p', h1⟩ := hv e1
      obtain ⟨β', h2⟩ := hb e2
      obtain ⟨γ', h3⟩ := hb e3
      simp only [h1, h2, h3]
      exact ⟨_, rfl⟩
    · cases hd
  | .condBr _ _ (_ :: _) _ _, hd => cases hd
  | .condBr _ _ .nil _ (_ :: _), hd => cases hd
  | .switch v (.i w) dl cs, hd =>
    simp only [termD] at hd ⊢
    split at hd
    · rename_i e1 e2 e3
      split at hd
      · rename_i hk
        obtain ⟨p', h1⟩ := hv e1
        obtain ⟨β', h2⟩ := hb e2
        obtain ⟨βs', h3⟩ := total_of_none (mapM_none (f := fun q : Nat × String => blkOf P q.2 []) (g := fun q => blkOf P' q.2 [])
          fun q => blkOf_none hP q.2 []) e3
        simp only [h1, h2, h3, ite_eq_left hk]
        exact ⟨_, rfl⟩
      · cases hd
    · cases hd
  | .switch _ .ptr _ _, hd => cases hd
  | .unreachable, _ => exact ⟨_, rfl⟩

theorem allPairs_mem {α : Type} [DecidableEq α] {V : List (α × α)} : ∀ {ps ps' : List α}, Used.allPairs (inB V) ps ps' = true →
    ∀ p' ∈ ps', ∃ p, (p, p') ∈ V
  | [], [], _, _, h => by cases h
  | a :: as, b :: bs, h, p', hp => by
    simp only [Used.allPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨a, h.1⟩
    · exact allPairs_mem h.2 p' hp
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

/-! ## The operations of a block -/

theorem bind_total {r : String} {p p' : ValuePtr} {t : MTy} {L1 : Names} (h : bind L r p t = some L1) (hL : SameKeys L L') :
    ∃ L1', bind L' r p' t = some L1' ∧ SameKeys L1 L1' := by
  unfold Middle.RouteRR.RcM.bind at h ⊢
  split at h
  · cases h
  · rename_i hr
    cases h
    rw [hL.none hr]
    exact ⟨_, rfl, hL.cons r p p' t⟩

theorem bindRes_total {o o' : OperationPtr} {res : Option (String × MTy)} {L1 : Names} (h : bindRes L o res = some L1) (hL : SameKeys L L') :
    ∃ L1', bindRes L' o' res = some L1' ∧ SameKeys L1 L1' := by
  cases res with
  | none => cases h; exact ⟨L', rfl, hL⟩
  | some q => exact bind_total h hL

/-- An operation whose description is in scope in one context is created in the other. -/
theorem emit_total {K : List ByteArray} {d d' : OpD} {c' : WfIRContext OpCode}
    {β' : BlockPtr} (hs : DSame (pairsOf L L') (pairsOf P P') K d d') (hb : Below c'.raw) (hL' : NOk c' L') (hP' : POk c' P')
    (hβ : β'.InBounds c'.raw) :
    ∃ c1' o', emit c' β' d' = some (c1', o') ∧ Below c1'.raw ∧ ∀ r : RegionPtr, r.getParent! c1'.raw = r.getParent! c'.raw := by
  have ha : ∀ v ∈ d'.args, v.InBounds c'.raw := fun v hv => by
    obtain ⟨p, hp⟩ := allPairs_mem hs.args v hv
    obtain ⟨s, t, -, h⟩ := mem_pairsOf.1 hp
    exact hL'.inb h
  have hs' : ∀ b ∈ d'.succs, b.InBounds c'.raw := fun b hb => by
    obtain ⟨p, hp⟩ := allPairs_mem hs.succs b hb
    obtain ⟨s, t, -, h⟩ := mem_pairsOf.1 hp
    exact hP'.inb h
  obtain ⟨c1', o', h1, h2, h3⟩ := emit_some (d := d') (rs := []) (β := β') hb ha hs' (by simp) hβ (by simp) (by simp)
  exact ⟨c1', o', h1, h2, fun r => h3 r (by simp)⟩

theorem buildOps_total {β β' : BlockPtr} {t : MTerm} (hP : SameKeys P P') : ∀ {ops : List MOp} {c c1 c' : WfIRContext OpCode} {L L1 L' : Names},
    buildOps β P t ops c L = some (c1, L1) → SameKeys L L' → Below c'.raw → NOk c' L' → POk c' P' → β'.InBounds c'.raw →
      ∃ c1' L1', buildOps β' P' t ops c' L' = some (c1', L1') ∧ SameKeys L1 L1' ∧ Below c1'.raw ∧
        ∀ r : RegionPtr, r.getParent! c1'.raw = r.getParent! c'.raw
  | [], c, c1, c', L, L1, L', h, hL, hb, hL', hP', hβ => by
    simp only [buildOps] at h ⊢
    split at h
    · rename_i d hd
      split at h
      · cases h
        obtain ⟨d', hd'⟩ := termD_total hL hP hd
        obtain ⟨c1', o', h1, h2, h3⟩ := emit_total (termD_pair (K := []) hd hd').1 hb hL' hP' hβ
        exact ⟨c1', L', by rw [hd']; dsimp only; rw [h1], hL, h2, h3⟩
      · cases h
    · cases h
  | op :: ops, c, c1, c', L, L1, L', h, hL, hb, hL', hP', hβ => by
    simp only [buildOps] at h ⊢
    split at h
    · rename_i d hd
      split at h
      · rename_i c2 o he
        split at h
        · rename_i L2 hbd
          obtain ⟨d', hd'⟩ := opD_total hL hd
          have hs : DSame (pairsOf L L') (pairsOf P P') (op.refs.map sym) d d' := opD_pair hd hd' fun r hr => List.mem_map_of_mem hr
          obtain ⟨c2', o', h1, h2, h3⟩ := emit_total hs hb hL' hP' hβ
          have E := emit_spec h1
          have hres : d'.res = d.res := by rw [hs.eq]
          obtain ⟨L2', h4, h5⟩ := bindRes_total (o' := o') hbd hL
          rw [← hres] at h4
          obtain ⟨hL2, -, -⟩ := bindRes_spec h4 (hL'.ext E.ext) E.isOp (hL'.ne_result E.fresh)
          obtain ⟨c1', L1', g1, g2, g3, g4⟩ := buildOps_total hP h h5 h2 hL2 (hP'.ext E.ext) (E.ext.blk hβ)
          exact ⟨c1', L1', by rw [hd']; dsimp only; rw [h1]; dsimp only; rw [h4]; exact g1, g2, g3, fun r => (g4 r).trans (h3 r)⟩
        · cases h
      · cases h
    · cases h

/-! ## The blocks -/

theorem bindArgs_total {β β' : BlockPtr} : ∀ {as : List MArg} {i : Nat} {L L1 L' : Names}, bindArgs β i as L = some L1 → SameKeys L L' →
    ∃ L1', bindArgs β' i as L' = some L1' ∧ SameKeys L1 L1'
  | [], i, L, L1, L', h, hL => by cases h; exact ⟨L', rfl, hL⟩
  | (a, t) :: as, i, L, L1, L', h, hL => by
    simp only [Middle.RouteRR.RcM.bindArgs] at h ⊢
    split at h
    · rename_i L2 hb
      obtain ⟨L2', h1, h2⟩ := bind_total (p' := .blockArgument (β'.getArgument i)) hb hL
      rw [h1]
      exact bindArgs_total h h2
    · cases h

theorem buildBlocks_total {rg rg' : RegionPtr} : ∀ {bs : List MBlock} {c c1 c' : WfIRContext OpCode} {L L1 L' : Names} {P P1 P' : Labels},
    buildBlocks rg bs c L P = some (c1, L1, P1) → SameKeys L L' → SameKeys P P' → Below c'.raw → rg'.InBounds c'.raw →
      ∃ c1' L1' P1', buildBlocks rg' bs c' L' P' = some (c1', L1', P1') ∧ SameKeys L1 L1' ∧ SameKeys P1 P1' ∧ Below c1'.raw ∧
        ∀ r : RegionPtr, r.getParent! c1'.raw = r.getParent! c'.raw
  | [], c, c1, c', L, L1, L', P, P1, P', h, hL, hP, hb, hr => by cases h; exact ⟨c', L', P', rfl, hL, hP, hb, fun _ => rfl⟩
  | b :: bs, c, c1, c', L, L1, L', P, P1, P', h, hL, hP, hb, hr => by
    simp only [buildBlocks] at h ⊢
    split at h
    · split at h
      · cases h
      · rename_i hl
        split at h
        · rename_i c2 β hc
          split at h
          · rename_i L2 ha
            obtain ⟨c2', β', h1, h2, h3⟩ := wf_block_some hb (b.args.map fun a => Tm a.2).toArray rg'
              (by simpa [Option.maybe, BlockInsertPoint.InBounds] using hr)
            obtain ⟨L2', h4, h5⟩ := bindArgs_total (β' := β') ha hL
            have B := h1
            rw [show (b.args.map fun a => Tm a.2) = (b.args.map (·.2)).map Tm by simp] at B
            obtain ⟨c1', L1', P1', g1, g2, g3, g4, g5⟩ := buildBlocks_total h h5 (hP.cons b.label β β' _) h2 ((ext_createBlock B).ext.reg hr)
            refine ⟨c1', L1', P1', ?_, g2, g3, g4, fun r => (g5 r).trans (h3 r)⟩
            rw [dite_eq_left hr, hP.none hl]
            dsimp only
            rw [h1]
            dsimp only
            rw [h4]
            exact g1
          · cases h
        · cases h
    · cases h

theorem fillBlocks_total (hP : SameKeys P P') : ∀ {bs : List MBlock} {c c1 c' : WfIRContext OpCode} {L L1 L' : Names},
    fillBlocks P bs c L = some (c1, L1) → SameKeys L L' → Below c'.raw → NOk c' L' → POk c' P' →
      ∃ c1' L1', fillBlocks P' bs c' L' = some (c1', L1') ∧ Below c1'.raw ∧ ∀ r : RegionPtr, r.getParent! c1'.raw = r.getParent! c'.raw
  | [], c, c1, c', L, L1, L', h, hL, hb, hL', hP' => ⟨c', L', rfl, hb, fun _ => rfl⟩
  | b :: bs, c, c1, c', L, L1, L', h, hL, hb, hL', hP' => by
    simp only [fillBlocks] at h ⊢
    split at h
    · rename_i β ts hβ
      split at h
      · rename_i c2 L2 ho
        obtain ⟨β', hβ'⟩ := hP.some hβ
        obtain ⟨c2', L2', h1, h2, h3, h4⟩ := buildOps_total (β' := β') hP ho hL hb hL' hP' (hP'.inb hβ')
        obtain ⟨e, hL2, -, -⟩ := buildOps_spec h1 (hP'.inb hβ') hL'
        obtain ⟨c1', L1', g1, g2, g3⟩ := fillBlocks_total hP h h2 h3 hL2 (hP'.ext e)
        exact ⟨c1', L1', by rw [hβ']; dsimp only; rw [h1]; exact g1, g2, fun r => (g3 r).trans (h4 r)⟩
      · cases h
    · cases h

/-! ## The functions -/

/-- **A function that builds in one context builds in every other one with `Below`.** -/
theorem buildFunc_total {mb mb' : BlockPtr} {fn : MFunc} {c c1 c' : WfIRContext OpCode} {o : OperationPtr}
    (h : buildFunc mb fn c = some (c1, o)) (hb : Below c'.raw) (hmb : mb'.InBounds c'.raw) :
    ∃ c1' o', buildFunc mb' fn c' = some (c1', o') ∧ Below c1'.raw := by
  simp only [buildFunc] at h ⊢
  split at h
  · rename_i hen
    split at h
    · split at h
      · rename_i c2 L P hbs
        split at h
        · rename_i c3 L3 hf
          obtain ⟨d1, rg', h1, b1, p1⟩ := wf_region_some hb
          obtain ⟨e1, hrin, -, -⟩ := ext_createRegion h1
          obtain ⟨d2, L', P', h2, hL, hP, b2, p2⟩ := buildBlocks_total (rg' := rg') hbs (L' := []) (P' := []) (fun _ => rfl) (fun _ => rfl) b1 hrin
          obtain ⟨e2, hL', hP', -, -, hem, -, hnd, -, -⟩ := buildBlocks_spec h2 .nil .nil (by simp)
          obtain ⟨d3, L3', h3, b3, p3⟩ := fillBlocks_total hP hf hL b2 hL' hP'
          obtain ⟨e3, -⟩ := fillBlocks_spec h3 hL' hP' hnd fun b _ β ts hl => hem _ β ts hl
          obtain ⟨d4, o', h4, b4, -⟩ := emit_some (d := funcD fn) (rs := [rg']) (β := mb') b3 (by simp [funcD]) (by simp [funcD])
            (by simpa using e3.reg (e2.reg hrin)) (e3.blk (e2.blk (e1.blk hmb))) (by simp)
            (by simpa using (p3 rg').trans ((p2 rg').trans p1))
          refine ⟨d4, o', ?_, b4⟩
          rw [ite_eq_left hen, h1]
          dsimp only
          rw [h2]
          dsimp only
          rw [h3]
          exact h4
        · cases h
      · cases h
    · cases h
  · cases h

/-- Some of the functions build if all do. -/
theorem buildFuncs_total {mb mb' : BlockPtr} (p : MFunc → Bool) : ∀ {fns : List MFunc} {c c1 c' : WfIRContext OpCode}
    {fs : List (String × OperationPtr)}, buildFuncs mb fns c = some (c1, fs) → Below c'.raw → mb'.InBounds c'.raw →
      ∃ c1' fs', buildFuncs mb' (fns.filter p) c' = some (c1', fs')
  | [], c, c1, c', fs, h, hb, hmb => ⟨c', [], rfl⟩
  | fn :: fns, c, c1, c', fs, h, hb, hmb => by
    simp only [buildFuncs] at h
    split at h
    · rename_i c2 o hf
      split at h
      · rename_i c3 fs3 hr
        by_cases hp : p fn = true
        · obtain ⟨c2', o', h1, h2⟩ := buildFunc_total (mb' := mb') hf hb hmb
          obtain ⟨c1', fs', h3⟩ := buildFuncs_total p hr h2 ((buildFunc_spec h1).1.blk hmb)
          rw [List.filter_cons_of_pos hp]
          simp only [buildFuncs, h1, h3]
          exact ⟨_, _, rfl⟩
        · rw [List.filter_cons_of_neg hp]
          exact buildFuncs_total p hr hb hmb
      · cases h
    · cases h

/-- The listed operations are functions. -/
theorem buildFuncs_fn {mb : BlockPtr} {c' : WfIRContext OpCode} : ∀ {fns : List MFunc} {c : WfIRContext OpCode} {fs : List (String × OperationPtr)},
    buildFuncs mb fns c = some (c', fs) → ∀ q ∈ fs, q.2.InBounds c'.raw ∧ q.2.getOpType! c'.raw = .llvm .func
  | [], c, fs, h => by cases h; simp
  | fn :: fns, c, fs, h => by
    simp only [buildFuncs] at h
    split at h
    · rename_i c2 o hf
      split at h
      · rename_i c3 fs3 hr
        cases h
        have ih := buildFuncs_fn hr
        have hi := (buildFunc_spec hf).2.1.ext (buildFuncs_spec hr).1
        intro q hq
        split at hq
        · exact ih q hq
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact ⟨hi.inb, hi.type⟩
          · exact ih q hq
      · cases h
    · cases h

theorem isFn {c : WfIRContext OpCode} {o : OperationPtr} (h : o.getOpType! c.raw = .llvm .func) : (FunctionOp.of? o c.raw).isSome := by
  unfold FunctionOp.of?
  split
  · rfl
  · rename_i h1
    rw [h] at h1
    cases h1

theorem mapM_asFn_some {c : WfIRContext OpCode} : ∀ {fs : List (String × OperationPtr)},
    (∀ q ∈ fs, q.2.InBounds c.raw ∧ q.2.getOpType! c.raw = .llvm .func) → ∃ fs', fs.mapM (asFn c) = some fs'
  | [], _ => ⟨[], rfl⟩
  | q :: fs, h => by
    obtain ⟨fs', h1⟩ := mapM_asFn_some fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h2 := h q List.mem_cons_self
    have h3 : asFn c q = some (q.1, ⟨q.2, h2.1, isFn h2.2⟩) := dite_eq_left ⟨h2.1, isFn h2.2⟩
    exact ⟨(q.1, ⟨q.2, h2.1, isFn h2.2⟩) :: fs', by simp [List.mapM_cons, h1, h3]⟩

/-- **A part of a module that builds, builds.** -/
theorem prune_builds {m : MModule} {b : Built} (h : buildModule m = some b) (roots : List String) :
    ∃ b', buildModule (pruneMod roots m) = some b' := by
  unfold buildModule at h ⊢
  split at h
  · rename_i hnd
    split at h
    · rename_i c mop hc
      split at h
      · rename_i mb hmb
        split at h
        · rename_i c1 fs hfs
          obtain ⟨c1', fs', h1⟩ := buildFuncs_total (mb' := mb) (fun f => (usedNames roots m).contains f.name) hfs (below_create hc)
            (firstBlock_in hmb)
          obtain ⟨fs2, h2⟩ := mapM_asFn_some (buildFuncs_fn h1)
          have hnd' : ((pruneMod roots m).funcs.map (·.name)).Nodup := by
            rw [pruneMod_funcs]
            exact hnd.sublist (List.filter_sublist.map _)
          rw [ite_eq_left hnd', pruneMod_funcs, h1]
          dsimp only
          rw [h2]
          exact ⟨_, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

end Middle.Inline.Checks
