import Middle.RouteRR.RcM.Module

/-!
# What the builder makes of a function, operation by operation

The theorems of `RcM/Module.lean` give the shape of a built function. Here is all of it: `buildModule_is` says that the function of the built module with
the symbol of `fn` is `FnIs`, with a list of names and a list of labels.

* `OpsIs`, `BlockIs`, `FnIs`: the operations from one on, the block, the function.
* `buildOps_is`, `fillBlocks_is`, `buildFunc_is`, `buildFuncs_is`: the steps of the builder.
* `KeepLast`: a later step changes the last operation of no block but that of the module.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Checks

/-! ## More names -/

theorem valOf_mono {L L' : Names} (hle : L.Le L') {a : MArg} {p : ValuePtr} (h : valOf L a = some p) : valOf L' a = some p := by
  simp [valOf, hle _ _ (valOf_lookup h)]

theorem mapM_valOf_mono {L L' : Names} (hle : L.Le L') : ∀ {as : List MArg} {ps : List ValuePtr},
    as.mapM (valOf L) = some ps → as.mapM (valOf L') = some ps
  | [], _, h => h
  | a :: as, ps, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨p, hp, qs, hq, rfl⟩ := h
    exact ⟨p, valOf_mono hle hp, qs, mapM_valOf_mono hle hq, rfl⟩

theorem opD_mono {L L' : Names} (hle : L.Le L') {o : MOp} {d : OpD} (h : opD L o = some d) : opD L' o = some d := by
  have hv : ∀ {a p}, valOf L a = some p → valOf L' a = some p := valOf_mono hle
  have hm : ∀ {as ps}, List.mapM (valOf L) as = some ps → List.mapM (valOf L') as = some ps := mapM_valOf_mono hle
  cases o with
  | const r t v => cases t <;> exact h
  | binop r op t a b => cases t <;> simp only [opD] at h ⊢ <;> grind
  | icmp r p t a b => cases t <;> simp only [opD] at h ⊢ <;> grind
  | cast r op s t a => simp only [opD] at h ⊢; grind
  | gep r b i => simp only [opD] at h ⊢; grind
  | gepDyn r b i => simp only [opD] at h ⊢; grind
  | load r t p => simp only [opD] at h ⊢; grind
  | store v t p => simp only [opD] at h ⊢; grind
  | call r t f as => simp only [opD] at h ⊢; grind
  | callInd r t f as => simp only [opD] at h ⊢; grind
  | addressof r s => exact h
  | alloca r n => simp only [opD] at h ⊢; grind
  | memcpy a b n => simp only [opD] at h ⊢; grind

theorem termD_mono {L L' : Names} {P : Labels} (hle : L.Le L') {t : MTerm} {d : OpD} (h : termD L P t = some d) :
    termD L' P t = some d := by
  have hv : ∀ {a p}, valOf L a = some p → valOf L' a = some p := valOf_mono hle
  have hm : ∀ {as ps}, List.mapM (valOf L) as = some ps → List.mapM (valOf L') as = some ps := mapM_valOf_mono hle
  unfold termD at h ⊢
  grind

/-! ## The operations of a block -/

/-- The operations from `o` on are those of `ops` and `t`, and the last one is the last of the block `β`. -/
def OpsIs (c : WfIRContext OpCode) (L : Names) (P : Labels) (β : BlockPtr) (t : MTerm) : List MOp → OperationPtr → Prop
  | [], o => (∃ d, termD L P t = some d ∧ IsOp c o d List.nil) ∧ β.getLastOp! c.raw = some o
  | op :: ops, o => (∃ d, opD L op = some d ∧ IsOp c o d List.nil ∧ ResBound L o d) ∧
      ∃ o', o.getNextOp! c.raw = some o' ∧ OpsIs c L P β t ops o'

theorem OpsIs.ext {c c' : WfIRContext OpCode} {L L' : Names} {P : Labels} {β : BlockPtr} {t : MTerm} (e : Ext c c') (hle : L.Le L')
    (hlast : β.getLastOp! c'.raw = β.getLastOp! c.raw) : ∀ {ops : List MOp} {o : OperationPtr},
      OpsIs c L P β t ops o → OpsIs c' L' P β t ops o
  | [], _, ⟨⟨d, hd, hi⟩, hl⟩ => ⟨⟨d, termD_mono hle hd, hi.ext e⟩, hlast.trans hl⟩
  | _ :: _, _, ⟨⟨d, hd, hi, hr⟩, o', hn, h⟩ =>
    ⟨⟨d, opD_mono hle hd, hi.ext e, fun r u hu => hle _ _ (hr r u hu)⟩, o', (e.op hi.inb).next _ hn, h.ext e hle hlast⟩

theorem buildOps_is {β : BlockPtr} {P : Labels} {t : MTerm} {c' : WfIRContext OpCode} {L' : Names} :
    ∀ {ops : List MOp} {c : WfIRContext OpCode} {L : Names}, buildOps β P t ops c L = some (c', L') → β.InBounds c.raw → NOk c L →
      ∃ o0, (β.getLastOp! c.raw = none → β.getFirstOp! c'.raw = some o0) ∧
          (∀ p, β.getLastOp! c.raw = some p → p.getNextOp! c'.raw = some o0) ∧ OpsIs c' L' P β t ops o0
  | [], c, L, h, hβ, hL => by
    simp only [buildOps] at h
    split at h
    · rename_i d hd
      split at h
      · rename_i c1 o he
        cases h
        have E := emit_spec he
        exact ⟨o, E.first, fun p hp => (E.link p hp).2, ⟨d, hd, E.isOp⟩, E.last⟩
      · cases h
    · cases h
  | op :: ops, c, L, h, hβ, hL => by
    simp only [buildOps] at h
    split at h
    · rename_i d hd
      split at h
      · rename_i c1 o he
        split at h
        · rename_i L1 hb
          have E := emit_spec he
          obtain ⟨hL1, hle1, hr⟩ := bindRes_spec hb (hL.ext E.ext) E.isOp (hL.ne_result E.fresh)
          obtain ⟨e2, hL2, hle2, -, -⟩ := buildOps_spec h (E.ext.blk hβ) hL1
          obtain ⟨o1, -, hnext, his⟩ := buildOps_is h (E.ext.blk hβ) hL1
          exact ⟨o, fun hn => e2.first (E.ext.blk hβ) o (E.first hn),
            fun p hp => (e2.op (E.ext.op (E.link p hp).1).inb).next o (E.link p hp).2,
            ⟨d, opD_mono (hle1.trans hle2) hd, E.isOp.ext e2, fun r u hu => hle2 _ _ (hr r u hu)⟩, o1, hnext o E.last, his⟩
        · cases h
      · cases h
    · cases h

/-! ## The blocks of a function -/

/-- The block `β` has the operations of `b`. -/
def BlockIs (c : WfIRContext OpCode) (L : Names) (P : Labels) (b : MBlock) (β : BlockPtr) : Prop :=
  ∃ o0, β.getFirstOp! c.raw = some o0 ∧ OpsIs c L P β b.term b.ops.toList o0

theorem fillBlocks_other {P : Labels} {c' : WfIRContext OpCode} {L' : Names} : ∀ {bs : List MBlock} {c : WfIRContext OpCode} {L : Names},
    fillBlocks P bs c L = some (c', L') → NOk c L → POk c P → ∀ β, (∀ b ∈ bs, ∀ ts, P.lookup b.label ≠ some (β, ts)) →
      β.getLastOp! c'.raw = β.getLastOp! c.raw
  | [], c, L, h, _, _, β, _ => by cases h; rfl
  | b :: bs, c, L, h, hL, hP, β, hn => by
    simp only [fillBlocks] at h
    split at h
    · rename_i β1 ts hβ
      split at h
      · rename_i c1 L1 hb
        obtain ⟨e1, hL1, hle1, hoth, -⟩ := buildOps_spec hb (hP.inb hβ) hL
        have hne : β ≠ β1 := fun e => hn b List.mem_cons_self ts (e ▸ hβ)
        exact (fillBlocks_other h hL1 (hP.ext e1) β fun b' hb' => hn b' (List.mem_cons_of_mem _ hb')).trans (hoth β hne)
      · cases h
    · cases h

theorem fillBlocks_is {P : Labels} {c' : WfIRContext OpCode} {L' : Names} : ∀ {bs : List MBlock} {c : WfIRContext OpCode} {L : Names},
    fillBlocks P bs c L = some (c', L') → NOk c L → POk c P → (bs.map (·.label)).Nodup →
      (∀ b ∈ bs, ∀ β ts, P.lookup b.label = some (β, ts) → β.getLastOp! c.raw = none) →
        ∀ b ∈ bs, ∀ β ts, P.lookup b.label = some (β, ts) → BlockIs c' L' P b β
  | [], _, _, _, _, _, _, _ => by simp
  | b :: bs, c, L, h, hL, hP, hnd, hem => by
    simp only [fillBlocks] at h
    split at h
    · rename_i β ts hβ
      split at h
      · rename_i c1 L1 hb
        obtain ⟨e1, hL1, hle1, hoth, -⟩ := buildOps_spec hb (hP.inb hβ) hL
        obtain ⟨o0, hfirst, -, his⟩ := buildOps_is hb (hP.inb hβ) hL
        rw [List.map_cons, List.nodup_cons] at hnd
        have hem' : ∀ b' ∈ bs, ∀ β' ts', P.lookup b'.label = some (β', ts') → β'.getLastOp! c1.raw = none := fun b' hb' β' ts' hl => by
          have hne : β' ≠ β := by
            rintro rfl
            exact hnd.1 (List.mem_map.2 ⟨b', hb', hP.inj hl hβ⟩)
          exact (hoth β' hne).trans (hem b' (List.mem_cons_of_mem _ hb') β' ts' hl)
        obtain ⟨e2, hL2, hle2, -⟩ := fillBlocks_spec h hL1 (hP.ext e1) hnd.2 hem'
        intro b' hb' β' ts' hl
        rcases List.mem_cons.1 hb' with rfl | hb'
        · rw [hβ] at hl
          cases hl
          refine ⟨o0, e2.first (e1.blk (hP.inb hβ)) o0 (hfirst (hem _ (List.mem_cons_self ..) _ _ hβ)), his.ext e2 hle2 ?_⟩
          exact fillBlocks_other h hL1 (hP.ext e1) β fun b2 hb2 ts2 hl2 => hnd.1 (List.mem_map.2 ⟨b2, hb2, hP.inj hl2 hβ⟩)
        · exact fillBlocks_is h hL1 (hP.ext e1) hnd.2 hem' b' hb' β' ts' hl
      · cases h
    · cases h

/-- The labels are those of the blocks. -/
theorem buildBlocks_labels {rg : RegionPtr} {c' : WfIRContext OpCode} {L' : Names} {P' : Labels} :
    ∀ {bs : List MBlock} {c : WfIRContext OpCode} {L : Names} {P : Labels}, buildBlocks rg bs c L P = some (c', L', P') →
      ∀ l q, P'.lookup l = some q → (∃ b ∈ bs, b.label = l) ∨ P.lookup l = some q
  | [], c, L, P, h, l, q, hl => by cases h; exact .inr hl
  | b :: bs, c, L, P, h, l, q, hl => by
    simp only [buildBlocks] at h
    split at h
    · split at h
      · cases h
      · split at h
        · split at h
          · rcases buildBlocks_labels h l q hl with ⟨b', hb', e⟩ | hl'
            · exact .inl ⟨b', List.mem_cons_of_mem _ hb', e⟩
            · by_cases hs : l = b.label
              · exact .inl ⟨b, List.mem_cons_self, hs.symm⟩
              · right
                simpa [List.lookup, beq_eq_false_iff_ne.2 hs] using hl'
          · cases h
        · cases h
    · cases h

/-- The blocks are new. -/
theorem buildBlocks_last {rg : RegionPtr} {c' : WfIRContext OpCode} {L' : Names} {P' : Labels} :
    ∀ {bs : List MBlock} {c : WfIRContext OpCode} {L : Names} {P : Labels}, buildBlocks rg bs c L P = some (c', L', P') →
      ∀ β : BlockPtr, β.InBounds c.raw → β.InBounds c'.raw ∧ β.getLastOp! c'.raw = β.getLastOp! c.raw ∧
        ∀ l ts, P'.lookup l = some (β, ts) → P.lookup l = some (β, ts)
  | [], c, L, P, h, β, hβ => by cases h; exact ⟨hβ, rfl, fun _ _ h => h⟩
  | b :: bs, c, L, P, h, β, hβ => by
    simp only [buildBlocks] at h
    split at h
    · split at h
      · cases h
      · split at h
        · rename_i c1 β1 hc
          split at h
          · have hts : (b.args.map fun a => Tm a.2) = (b.args.map (·.2)).map Tm := by simp
            simp only [hts] at hc
            have B := ext_createBlock hc
            obtain ⟨h1, h2, h3⟩ := buildBlocks_last h β (B.ext.blk hβ)
            refine ⟨h1, h2.trans (B.other β hβ), fun l ts hl => ?_⟩
            have h4 := h3 l ts hl
            by_cases hs : l = b.label
            · subst hs
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h4
              exact absurd (h4.1 ▸ hβ) B.fresh
            · simpa [List.lookup, beq_eq_false_iff_ne.2 hs] using h4
          · cases h
        · cases h
    · cases h

/-! ## The functions -/

/-- **The function `fn` in the context `c`**, with its names and labels. -/
structure FnIs (c : WfIRContext OpCode) (fn : MFunc) (o : OperationPtr) (L : Names) (P : Labels) : Prop where
  names : NOk c L
  labs : POk c P
  blocks : ∀ b ∈ fn.blocks, ∃ β, HasBlock L P b β ∧ BlockIs c L P b β
  only : ∀ l q, P.lookup l = some q → ∃ b ∈ fn.blocks, b.label = l
  regs : o.getNumRegions! c.raw = 1
  first : ∀ b0 more, fn.blocks = b0 :: more → ∃ β0, HasBlock L P b0 β0 ∧ (o.getRegion! c.raw 0).getFirstBlock! c.raw = some β0

/-- The last operations of the blocks but `mb` stay. -/
def KeepLast (mb : BlockPtr) (c c' : WfIRContext OpCode) : Prop :=
  ∀ β : BlockPtr, β.InBounds c.raw → β ≠ mb → β.getLastOp! c'.raw = β.getLastOp! c.raw

theorem FnIs.ext {mb : BlockPtr} {c c' : WfIRContext OpCode} {fn : MFunc} {o : OperationPtr} {L : Names} {P : Labels}
    (h : FnIs c fn o L P) (ho : o.InBounds c.raw) (hr : (o.getRegion! c.raw 0).InBounds c.raw) (e : Ext c c') (hk : KeepLast mb c c')
    (hmb : ∀ l ts, P.lookup l ≠ some (mb, ts)) : FnIs c' fn o L P := by
  have s := e.op ho
  refine ⟨h.names.ext e, h.labs.ext e, fun b hb => ?_, h.only, s.numRegs.trans h.regs, fun b0 more hbs => ?_⟩
  · obtain ⟨β, h1, o0, h2, h3⟩ := h.blocks b hb
    have hin := h.labs.inb h1.1
    exact ⟨β, h1, o0, e.first hin _ h2, h3.ext e (.refl _) (hk β hin fun e' => hmb _ _ (e' ▸ h1.1))⟩
  · obtain ⟨β0, h1, h2⟩ := h.first b0 more hbs
    exact ⟨β0, h1, by rw [s.region]; exact e.rfirst hr _ h2⟩

theorem buildFunc_is {mb : BlockPtr} {fn : MFunc} {c c' : WfIRContext OpCode} {o : OperationPtr} (h : buildFunc mb fn c = some (c', o))
    (hmb : mb.InBounds c.raw) :
    KeepLast mb c c' ∧ mb.InBounds c'.raw ∧ ∃ L P, FnIs c' fn o L P ∧ (∀ l ts, P.lookup l ≠ some (mb, ts)) ∧
      o.InBounds c'.raw ∧ (o.getRegion! c'.raw 0).InBounds c'.raw := by
  simp only [buildFunc] at h
  split at h
  · split at h
    · rename_i c1 rg hr
      split at h
      · rename_i c2 L P hb
        split at h
        · rename_i c3 L3 hf
          obtain ⟨e1, hrin, hrf, hl1⟩ := ext_createRegion hr
          obtain ⟨e2, hL, hP, _, _, hem, hall, hnd, _, hfst⟩ := buildBlocks_spec hb .nil .nil (by simp)
          have hem' : ∀ b ∈ fn.blocks, ∀ β ts, P.lookup b.label = some (β, ts) → β.getLastOp! c2.raw = none :=
            fun b _ β ts hl => hem _ β ts hl
          obtain ⟨e3, hL3, hle3, -⟩ := fillBlocks_spec hf hL hP hnd hem'
          have his := fillBlocks_is hf hL hP hnd hem'
          have E := emit_spec h
          have hreg := E.isOp.region rg rfl
          have hnew : ∀ β : BlockPtr, β.InBounds c.raw → ∀ l ts, P.lookup l ≠ some (β, ts) := fun β hβ l ts hl => by
            have := (buildBlocks_last hb β (e1.blk hβ)).2.2 l ts hl
            simp at this
          have hP4 := (hP.ext e3).ext E.ext
          have e24 := e3.trans E.ext
          refine ⟨fun β hβ hne => ?_, (e1.trans (e2.trans e24)).blk hmb, L3, P,
            ⟨hL3.ext E.ext, hP4, fun b hbm => ?_, fun l q hl => ?_, by rw [E.isOp.numRegs]; rfl, fun b0 more hbs => ?_⟩, hnew mb hmb,
            E.isOp.inb, by rw [hreg]; exact (e2.trans e24).reg hrin⟩
          · rw [E.other β hne, fillBlocks_other hf hL hP β fun b _ ts => hnew β hβ _ _, (buildBlocks_last hb β (e1.blk hβ)).2.1, hl1]
          · obtain ⟨β, hβ⟩ := hall b hbm
            obtain ⟨o0, h1, h2⟩ := his b hbm β _ hβ.1
            exact ⟨β, ⟨hβ.1, fun j hj => hle3 _ _ (hβ.2 j hj)⟩, o0, E.ext.first (e3.blk (hP.inb hβ.1)) _ h1,
              h2.ext E.ext (.refl _) (E.other β fun e => hnew mb hmb _ _ (e ▸ hβ.1))⟩
          · rcases buildBlocks_labels hb l q hl with h | h
            · exact h
            · simp at h
          · obtain ⟨β0, hb0, hf0⟩ := hfst b0 more hbs hrf
            exact ⟨β0, ⟨hb0.1, fun j hj => hle3 _ _ (hb0.2 j hj)⟩, by rw [hreg]; exact e24.rfirst (e2.reg hrin) β0 hf0⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem buildFuncs_is {mb : BlockPtr} {c' : WfIRContext OpCode} : ∀ {fns : List MFunc} {c : WfIRContext OpCode}
    {fs : List (String × OperationPtr)}, buildFuncs mb fns c = some (c', fs) → mb.InBounds c.raw →
      KeepLast mb c c' ∧ ∀ fn ∈ fns, fn.blocks ≠ [] → ∃ o, (fn.name, o) ∈ fs ∧ ∃ L P, FnIs c' fn o L P
  | [], c, fs, h, hmb => by cases h; exact ⟨fun _ _ _ => rfl, by simp⟩
  | fn :: fns, c, fs, h, hmb => by
    simp only [buildFuncs] at h
    split at h
    · rename_i c1 o hf
      split at h
      · rename_i c2 fs2 hr
        cases h
        obtain ⟨k1, hmb1, L, P, h1, h2, h3, h4⟩ := buildFunc_is hf hmb
        obtain ⟨k2, h5⟩ := buildFuncs_is hr hmb1
        have e1 := (buildFunc_spec hf).1
        have e2 := (buildFuncs_spec hr).1
        refine ⟨fun β hβ hne => (k2 β (e1.blk hβ) hne).trans (k1 β hβ hne), fun fn' hm hne => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · have : fn'.blocks.isEmpty = false := by simpa using hne
          exact ⟨o, by simp [this], L, P, h1.ext h3 h4 e2 k2 h2⟩
        · obtain ⟨o', ho', hs⟩ := h5 fn' hm hne
          refine ⟨o', ?_, hs⟩
          split
          · exact ho'
          · exact List.mem_cons_of_mem _ ho'
      · cases h
    · cases h

theorem firstBlock_in {c : WfIRContext OpCode} {r : RegionPtr} {mb : BlockPtr} (h : r.getFirstBlock! c.raw = some mb) :
    mb.InBounds c.raw := by
  by_cases hr : r.InBounds c.raw
  · have := c.wellFormed
    grind
  · exfalso
    simp only [RegionPtr.InBounds] at hr
    change (c.raw.regions[r]!).firstBlock = _ at h
    rw [getElem!_neg _ _ hr] at h
    cases h

/-- **What the built module has for a function with a body**: all of it, not only the shape. -/
theorem buildModule_is {m : MModule} {b : Built} (h : buildModule m = some b) : ∀ fn ∈ m.funcs, fn.blocks ≠ [] →
    ∃ f : FnOp b.ctx, b.functions[sym fn.name]? = some f ∧ ∃ L P, FnIs b.ctx fn f.1 L P := by
  have h0 := h
  unfold buildModule at h
  split at h
  · split at h
    · split at h
      · rename_i mb hmb
        split at h
        · rename_i c' fs hfs
          split at h
          · rename_i fs' hfs'
            cases h
            obtain ⟨-, h3⟩ := buildFuncs_is hfs (firstBlock_in hmb)
            have hm := mapM_asFn hfs'
            intro fn hf hne
            obtain ⟨o, ho, hs⟩ := h3 fn hf hne
            rw [← hm] at ho
            obtain ⟨⟨s, f⟩, hq, he⟩ := List.mem_map.1 ho
            cases he
            exact ⟨f, Built.lookup_mem h0 hq, hs⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

end Middle.Inline.Checks
