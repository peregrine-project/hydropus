import Middle.RouteRR.RcM.Func
import PureVeir.Proof.RcLink.Typed

/-!
# What the builder leaves: the chains of the blocks and of the operations, up to their ends

`RcM.buildFunc_spec` gives the shapes of a built function as propositions. The checks that the emitter computes on the built module (`rcParsedL`, `ownShapesB`, `partB`)
read the chains themselves, so they need where a chain ends and that no name is bound without being in the text.

* `More S R c c'`: `Ext`, the blocks of a region keep their successors, blocks outside `S` keep their last operation and regions outside `R` their last block.
* `OpsAre c L P o ops t l`: the chain of operations from `o` to `l` is `ops` and `t`.
* `BlksAre c β βs l`: the chain of blocks from `β` to `l`.
* **`FnAre c fn o`**: `o` is the function `fn`. `buildFunc_are`; `FnAre.more`: it holds in the later contexts.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam)
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Accept

variable {c c' c'' : WfIRContext OpCode} {L L' : Names} {P P' : Labels}

/-! ## The steps -/

/-- What a step keeps. -/
structure More (S : BlockPtr → Prop) (R : RegionPtr → Prop) (c c' : WfIRContext OpCode) : Prop where
  ext : Ext c c'
  nextB : ∀ {β : BlockPtr}, β.InBounds c.raw → ∀ β', β.getNextBlock! c.raw = some β' → β.getNextBlock! c'.raw = some β'
  lastO : ∀ {β : BlockPtr}, β.InBounds c.raw → ¬ S β → β.getLastOp! c'.raw = β.getLastOp! c.raw
  lastB : ∀ {r : RegionPtr}, r.InBounds c.raw → ¬ R r → r.getLastBlock! c'.raw = r.getLastBlock! c.raw

variable {S S' : BlockPtr → Prop} {R R' : RegionPtr → Prop}

theorem More.refl (c : WfIRContext OpCode) : More S R c c := ⟨.refl c, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

theorem More.trans (h : More S R c c') (h' : More S' R' c' c'') (hS : ∀ β : BlockPtr, β.InBounds c.raw → S' β → S β)
    (hR : ∀ r : RegionPtr, r.InBounds c.raw → R' r → R r) : More S R c c'' :=
  ⟨h.ext.trans h'.ext, fun hb β' hn => h'.nextB (h.ext.blk hb) β' (h.nextB hb β' hn),
    fun hb hs => (h'.lastO (h.ext.blk hb) fun hs' => hs (hS _ hb hs')).trans (h.lastO hb hs),
    fun hr hs => (h'.lastB (h.ext.reg hr) fun hs' => hs (hR _ hr hs')).trans (h.lastB hr hs)⟩

theorem More.mono (h : More S R c c') (hS : ∀ β : BlockPtr, β.InBounds c.raw → S β → S' β) (hR : ∀ r : RegionPtr, r.InBounds c.raw → R r → R' r) :
    More S' R' c c' := (More.refl (S := S') (R := R') c).trans h hS hR

theorem more_emit {β : BlockPtr} {d : OpD} {rs : List RegionPtr} {o : OperationPtr} (h : RouteRR.RcM.emit c β d rs = some (c', o)) :
    More (· = β) (fun _ => False) c c' := by
  have E := emit_spec h
  refine ⟨E.ext, fun {b} _ b' hb => ?_, fun _ hn => E.other _ hn, fun {r} _ _ => ?_⟩
  all_goals
    unfold RouteRR.RcM.emit at h
    split at h
    · split at h
      · split at h
        · split at h
          · first
            | (rw [BlockPtr.getNextBlock!_WfRewriter_createOp h]; exact hb)
            | exact RegionPtr.getLastBlock!_WfRewriter_createOp h
          · cases h
        · cases h
      · cases h
    · cases h

theorem more_createRegion {r : RegionPtr} (h : WfRewriter.createRegion c = some (c', r)) : More (fun _ => False) (fun _ => False) c c' := by
  obtain ⟨h1, _, _, h2⟩ := ext_createRegion h
  simp only [WfRewriter.createRegion] at h
  refine ⟨h1, fun {b} hi b' hb => ?_, fun _ _ => h2 _, fun {q} hq _ => ?_⟩
  all_goals grind

/-- A new region is empty. -/
theorem lastBlock_createRegion {r : RegionPtr} (h : WfRewriter.createRegion c = some (c', r)) : r.getLastBlock! c'.raw = none := by
  simp only [WfRewriter.createRegion] at h
  grind

/-- A new block at the end of the region `rg`. -/
theorem more_createBlock {rg : RegionPtr} {ts : List MTy} {β : BlockPtr} {hip}
    (h : WfRewriter.createBlock c (ts.map Tm).toArray (some (.atEnd rg)) hip = some (c', β)) :
    More (fun _ => False) (· = rg) c c' ∧ rg.getLastBlock! c'.raw = some β ∧
      ∀ p, rg.getLastBlock! c.raw = some p → p.InBounds c.raw ∧ p.getNextBlock! c'.raw = some β := by
  have B := ext_createBlock h
  obtain ⟨x, wf⟩ := c
  obtain ⟨y, wf'⟩ := c'
  simp only [WfRewriter.createBlock] at h
  split at h
  · cases h
  · rename_i y0 b0 hc
    obtain ⟨rfl, rfl⟩ : y0 = y ∧ b0 = β := by simpa using h
    simp only [Rewriter.createBlock] at hc
    split at hc
    · cases hc
    · rename_i x1 b1 ha
      simp only [Option.bind_eq_bind, Option.bind] at hc
      split at hc
      · cases hc
      · rename_i x2 hi
        obtain ⟨rfl, rfl⟩ : x2 = y0 ∧ b1 = b0 := by simpa using hc
        have hold : ¬ b1.InBounds x := BlockPtr.allocEmpty_not_inBounds ha
        have hrg : rg.InBounds x := by simpa [Option.maybe, BlockInsertPoint.InBounds] using hip
        obtain ⟨arr, harr⟩ := wf.blockChain _ hrg
        have h1 := harr.first
        have h2 := harr.last
        have hlast : ∀ p, rg.getLastBlock! x = some p → p.InBounds x ∧ p.getNextBlock! x = none := by
          intro p hp
          rw [h2] at hp
          obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.1 hp
          refine ⟨harr.arrayInBounds (Array.getElem_mem hlt), ?_⟩
          rw [harr.next hlt]
          exact Array.getElem?_eq_none (by omega)
        refine ⟨⟨B.ext, fun {b} hb b' hn => ?_, fun hb _ => B.other _ hb, fun {r} hr hne => ?_⟩, ?_, fun p hp => ⟨(hlast p hp).1, ?_⟩⟩
        · show b.getNextBlock! x2 = some b'
          have hbn : ¬ rg.getLastBlock! x = some b := fun hl => by
            have := (hlast b hl).2
            rw [show b.getNextBlock! x = some b' from hn] at this
            cases this
          have hbb : b ≠ b1 := fun e => hold (e ▸ hb)
          grind
        · show r.getLastBlock! x2 = r.getLastBlock! x
          grind
        · show rg.getLastBlock! x2 = some b1
          grind
        · show p.getNextBlock! x2 = some b1
          grind

/-! ## The operations of a block -/

/-- The operation `o` with the operands of the names `L₀`, which `L` has too. -/
structure IsTerm (c : WfIRContext OpCode) (L : Names) (P : Labels) (o : OperationPtr) (t : MTerm) : Prop where
  ex : ∃ L₀ d, L₀.Le L ∧ termD L₀ P t = some d ∧ IsOp c o d []

/-- The operation `o` is `op`, and its result has its name. -/
structure IsMOp (c : WfIRContext OpCode) (L : Names) (o : OperationPtr) (op : MOp) : Prop where
  ex : ∃ L₀ d, L₀.Le L ∧ opD L₀ op = some d ∧ IsOp c o d [] ∧ ResBound L o d

/-- **The chain from `o` to `l` is `ops` and `t`.** -/
def OpsAre (c : WfIRContext OpCode) (L : Names) (P : Labels) : OperationPtr → List MOp → MTerm → OperationPtr → Prop
  | o, [], t, l => l = o ∧ IsTerm c L P o t
  | o, op :: ops, t, l => IsMOp c L o op ∧ ∃ o', o.getNextOp! c.raw = some o' ∧ OpsAre c L P o' ops t l

theorem OpsAre.ext (e : Ext c c') (hle : L.Le L') : ∀ {ops : List MOp} {o l : OperationPtr} {t : MTerm}, OpsAre c L P o ops t l →
    OpsAre c' L' P o ops t l
  | [], _, _, _, ⟨h1, ⟨L₀, d, h2, h3, h4⟩⟩ => ⟨h1, ⟨L₀, d, h2.trans hle, h3, h4.ext e⟩⟩
  | _ :: _, _, _, _, ⟨⟨L₀, d, h1, h2, h3, h4⟩, o', h5, h6⟩ =>
    ⟨⟨L₀, d, h1.trans hle, h2, h3.ext e, fun r t hr => hle _ _ (h4 r t hr)⟩, o', (e.op h3.inb).next o' h5, h6.ext e hle⟩

theorem OpsAre.last_inb : ∀ {ops : List MOp} {o l : OperationPtr} {t : MTerm}, OpsAre c L P o ops t l → l.InBounds c.raw
  | [], _, _, _, ⟨h1, ⟨_, _, _, _, h4⟩⟩ => h1 ▸ h4.inb
  | _ :: _, _, _, _, ⟨_, _, _, h6⟩ => h6.last_inb

/-- `opD` binds the name that the operation defines. -/
theorem opD_res {L : Names} {op : MOp} {d : OpD} (h : opD L op = some d) : d.res = opDef op := by
  unfold opD at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | cases h

theorem bind_keys {r : String} {p : ValuePtr} {t : MTy} (h : RouteRR.RcM.bind L r p t = some L') (hn : (L.map (·.1)).Nodup) :
    L'.map (·.1) = r :: L.map (·.1) ∧ (L'.map (·.1)).Nodup := by
  unfold RouteRR.RcM.bind at h
  split at h
  · cases h
  · rename_i hr
    cases h
    refine ⟨rfl, ?_⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hn⟩
    obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
    rw [List.lookup_eq_none_iff] at hr
    have := hr q hq
    simp [he] at this

/-- The names of `L'` are those of `L` and `ks`, each once. -/
def Keys (L : Names) (ks : List String) (L' : Names) : Prop :=
  (L.map (·.1)).Nodup → (L'.map (·.1)).Nodup ∧ (L'.map (·.1)).Perm (ks ++ L.map (·.1))

theorem Keys.nil : Keys L [] L := fun h => ⟨h, .refl _⟩

theorem Keys.trans {L'' : Names} {k k' : List String} (h : Keys L k L') (h' : Keys L' k' L'') : Keys L (k ++ k') L'' := fun hn => by
  obtain ⟨h1, h2⟩ := h hn
  obtain ⟨h3, h4⟩ := h' h1
  refine ⟨h3, h4.trans ((h2.append_left k').trans ?_)⟩
  rw [← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem bind_keys' {r : String} {p : ValuePtr} {t : MTy} (h : RouteRR.RcM.bind L r p t = some L') : Keys L [r] L' := fun hn => by
  obtain ⟨h1, h2⟩ := bind_keys h hn
  exact ⟨h2, by rw [h1]; exact .refl _⟩

theorem bindRes_keys {o : OperationPtr} {x : Option (String × MTy)} (h : bindRes L o x = some L') : Keys L (x.toList.map (·.1)) L' := by
  cases x with
  | none => cases h; exact .nil
  | some q => exact bind_keys' h

/-- The names that the operations define. -/
def opsK (ops : List MOp) : List String := (ops.filterMap opDef).map (·.1)

theorem opsK_cons (op : MOp) (ops : List MOp) : opsK (op :: ops) = (opDef op).toList.map (·.1) ++ opsK ops := by
  unfold opsK
  cases h : opDef op <;> simp [h]

theorem buildOps_are {β : BlockPtr} {t : MTerm} : ∀ {ops : List MOp} {c : WfIRContext OpCode} {L : Names},
    buildOps β P t ops c L = some (c', L') → β.InBounds c.raw → NOk c L →
      More (· = β) (fun _ => False) c c' ∧ L.Le L' ∧ NOk c' L' ∧ Keys L (opsK ops) L' ∧
        ∃ o0 l, (β.getLastOp! c.raw = none → β.getFirstOp! c'.raw = some o0) ∧
          (∀ p, β.getLastOp! c.raw = some p → p.getNextOp! c'.raw = some o0) ∧ OpsAre c' L' P o0 ops t l ∧ β.getLastOp! c'.raw = some l
  | [], c, L, h, hβ, hL => by
    simp only [buildOps] at h
    split at h
    · rename_i d hd
      split at h
      · rename_i c1 o he
        cases h
        have E := emit_spec he
        exact ⟨more_emit he, .refl _, hL.ext E.ext, .nil, o, o, E.first, fun p hp => (E.link p hp).2, ⟨rfl, ⟨_, d, .refl _, hd, E.isOp⟩⟩, E.last⟩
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
          obtain ⟨m2, hle2, hL2, hk, o1, l, _, hnext, hops, hl⟩ := buildOps_are h (E.ext.blk hβ) hL1
          have hk1 := bindRes_keys hb
          rw [opD_res hd] at hk1
          refine ⟨(more_emit he).trans m2 (fun _ _ h => h) (fun _ _ h => h), hle1.trans hle2, hL2, by rw [opsK_cons]; exact hk1.trans hk, o, l,
            fun hn => m2.ext.first (E.ext.blk hβ) o (E.first hn), fun p hp => (m2.ext.op (E.ext.op (E.link p hp).1).inb).next o (E.link p hp).2,
            ⟨⟨L, d, hle1.trans hle2, hd, E.isOp.ext m2.ext, fun r u hru => hle2 _ _ (hr r u hru)⟩, o1, hnext o E.last, hops⟩, hl⟩
        · cases h
      · cases h
    · cases h

/-! ## The blocks -/

/-- The chain of the blocks `βs` after `β`, up to `l`. -/
def BlksAre (c : WfIRContext OpCode) : BlockPtr → List BlockPtr → BlockPtr → Prop
  | β, [], l => l = β
  | β, β' :: βs, l => β.getNextBlock! c.raw = some β' ∧ BlksAre c β' βs l

theorem BlksAre.more (m : More S R c c') : ∀ {βs : List BlockPtr} {β l : BlockPtr}, (∀ b ∈ β :: βs, b.InBounds c.raw) → BlksAre c β βs l →
    BlksAre c' β βs l
  | [], _, _, _, h => h
  | _ :: _, _, _, hi, ⟨h1, h2⟩ => ⟨m.nextB (hi _ (List.mem_cons_self ..)) _ h1, h2.more m fun b hb => hi b (List.mem_cons_of_mem _ hb)⟩

/-- The built blocks of the blocks `bs`, in order. -/
def BlkArgs (L : Names) (P : Labels) (bs : List MBlock) (βs : List BlockPtr) : Prop := List.Forall₂ (HasBlock L P) bs βs

theorem BlkArgs.mem : ∀ {bs : List MBlock} {βs : List BlockPtr}, BlkArgs L P bs βs → ∀ {b : MBlock}, b ∈ bs → ∃ β ∈ βs, HasBlock L P b β
  | [], _, _, _, hb => by simp at hb
  | _ :: _, _ :: _, .cons hx hF, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hx⟩
    · obtain ⟨y, hy, hy'⟩ := BlkArgs.mem hF hb
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

theorem HasBlock.mono (hL : L.Le L') (hP : P.Le P') {b : MBlock} {β : BlockPtr} (h : HasBlock L P b β) : HasBlock L' P' b β :=
  ⟨hP _ _ h.1, fun j hj => hL _ _ (h.2 j hj)⟩

theorem bindArgs_keys {β : BlockPtr} : ∀ {as : List MArg} {i : Nat} {L : Names}, RouteRR.RcM.bindArgs β i as L = some L' →
    Keys L (as.map (·.1)) L'
  | [], _, _, h => by cases h; exact .nil
  | (a, t) :: as, i, L, h => by
    simp only [RouteRR.RcM.bindArgs] at h
    split at h
    · rename_i L1 hb
      exact (bind_keys' hb).trans (bindArgs_keys h)
    · cases h

/-- The names of the arguments of the blocks. -/
def argsK (bs : List MBlock) : List String := bs.flatMap fun b => b.args.map (·.1)

/-- **The blocks of a function**, made at the end of the region `rg`. -/
theorem buildBlocks_are {rg : RegionPtr} : ∀ {bs : List MBlock} {c : WfIRContext OpCode} {L : Names} {P : Labels},
    buildBlocks rg bs c L P = some (c', L', P') → NOk c L → POk c P → (∀ l β ts, P.lookup l = some (β, ts) → β.getLastOp! c.raw = none) →
      rg.InBounds c.raw →
      More (fun _ => False) (· = rg) c c' ∧ Keys L (argsK bs) L' ∧ P'.map (·.1) = (bs.map (·.label)).reverse ++ P.map (·.1) ∧
        ∃ βs, BlkArgs L' P' bs βs ∧ (∀ b ∈ βs, b.InBounds c'.raw ∧ ¬ b.InBounds c.raw) ∧
          (∀ β rest, βs = β :: rest → ∃ l, BlksAre c' β rest l ∧ rg.getLastBlock! c'.raw = some l ∧
            (rg.getFirstBlock! c.raw = none → rg.getFirstBlock! c'.raw = some β) ∧
            ∀ p, rg.getLastBlock! c.raw = some p → p.getNextBlock! c'.raw = some β)
  | [], c, L, P, h, _, _, _, _ => by
    cases h
    exact ⟨.refl _, .nil, rfl, [], .nil, by simp, by simp⟩
  | b :: bs, c, L, P, h, hL, hP, hem, hrg => by
    simp only [buildBlocks] at h
    rw [dite_eq_left hrg] at h
    · split at h
      · cases h
      · rename_i hlab
        split at h
        · rename_i c1 β hc
          split at h
          · rename_i L1 hb
            have hts : (b.args.map fun a => Tm a.2) = (b.args.map (·.2)).map Tm := by simp
            simp only [hts] at hc
            have B := ext_createBlock hc
            obtain ⟨m1, hl1, hn1⟩ := more_createBlock hc
            have hlen : (b.args.map (·.2)).length = b.args.length := by simp
            obtain ⟨hL1, hle1, hargs⟩ := bindArgs_spec hb (hL.ext B.ext)
              (fun j hj => by simpa using B.argIn j (by simpa using hj))
              (fun j hj => by simpa using B.argTy j b.args[j].2 (by simp [hj]))
              (fun j _ s q u hl he => by
                have := hL.inb hl
                subst he
                apply B.fresh
                grind [BlockPtr.getArgument_def])
            have hlk : ∀ l, List.lookup l ((b.label, β, b.args.map (·.2)) :: P) =
                if l = b.label then some (β, b.args.map (·.2)) else P.lookup l := by
              intro l
              by_cases hs : l = b.label
              · simp [List.lookup, hs]
              · simp [List.lookup, hs, beq_eq_false_iff_ne.2 hs]
            have hne : ∀ l ts, P.lookup l ≠ some (β, ts) := fun l ts hl => B.fresh (hP.inb hl)
            have hP1' := hP.ext B.ext
            have hP1 : POk c1 ((b.label, β, b.args.map (·.2)) :: P) := by
              refine ⟨fun {l β' ts} hl => ?_, fun {l β' ts} hl => ?_, fun {l β' ts} hl => ?_, fun {l β' ts} hl => ?_,
                fun {l l' β' ts ts'} hl hl' => ?_⟩
              · rw [hlk] at hl
                split at hl
                · cases hl; exact B.inb
                · exact hP1'.inb hl
              · rw [hlk] at hl
                split at hl
                · cases hl; exact B.nargs
                · exact hP1'.nargs hl
              · rw [hlk] at hl
                split at hl
                · cases hl; exact B.argIn
                · exact hP1'.argIn hl
              · rw [hlk] at hl
                split at hl
                · cases hl; exact B.argTy
                · exact hP1'.argTy hl
              · rw [hlk] at hl hl'
                split at hl <;> split at hl'
                · rename_i h1 h2; rw [h1, h2]
                · cases hl; exact absurd hl' (hne _ _)
                · cases hl'; exact absurd hl (hne _ _)
                · exact hP.inj hl hl'
            have hem1 : ∀ l β' ts, List.lookup l ((b.label, β, b.args.map (·.2)) :: P) = some (β', ts) →
                β'.getLastOp! c1.raw = none := by
              intro l β' ts hl
              rw [hlk] at hl
              split at hl
              · cases hl; exact B.noOp
              · exact (B.other β' (hP.inb hl)).trans (hem l β' ts hl)
            obtain ⟨m2, hk, hpk, βs, hF, hin, hch⟩ := buildBlocks_are h hL1 hP1 hem1 (B.ext.reg hrg)
            obtain ⟨e2, _, _, hle2, hPle2, _, _, _, _, _⟩ := buildBlocks_spec h hL1 hP1 hem1
            have hb0 : HasBlock L' P' b β := ⟨hPle2 _ _ (by simp [hlk]), fun j hj => hle2 _ _ (by simpa using hargs j hj)⟩
            refine ⟨m1.trans m2 (fun _ _ h => h) (fun _ _ h => h), (bindArgs_keys hb).trans hk, by rw [hpk]; simp, β :: βs, .cons hb0 hF, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · exact ⟨m2.ext.blk B.inb, B.fresh⟩
              · exact ⟨(hin x hx).1, fun hx' => (hin x hx).2 (B.ext.blk hx')⟩
            · intro β' rest he
              cases he
              have hfst : rg.getFirstBlock! c.raw = none → rg.getFirstBlock! c'.raw = some β := fun hf => m2.ext.rfirst (B.ext.reg hrg) β (B.first hf)
              have hnx : ∀ p, rg.getLastBlock! c.raw = some p → p.getNextBlock! c'.raw = some β := fun p hp =>
                m2.nextB (B.ext.blk (hn1 p hp).1) β (hn1 p hp).2
              cases βs with
              | nil =>
                cases hF
                cases h
                exact ⟨β, rfl, hl1, hfst, hnx⟩
              | cons β2 rest =>
                obtain ⟨l, h1, h2, _, h4⟩ := hch β2 rest rfl
                exact ⟨l, ⟨h4 β hl1, h1⟩, h2, hfst, hnx⟩
          · cases h
        · cases h

/-- The operations of the block `b` are those of `β`, with the last one. -/
def OpsIn (c : WfIRContext OpCode) (L : Names) (P : Labels) (b : MBlock) (β : BlockPtr) : Prop :=
  ∃ o0 l, β.getFirstOp! c.raw = some o0 ∧ OpsAre c L P o0 b.ops.toList b.term l ∧ β.getLastOp! c.raw = some l

/-- The names that the operations of the blocks define. -/
def defsK (bs : List MBlock) : List String := bs.flatMap fun b => opsK b.ops.toList

theorem fillBlocks_are : ∀ {bs : List MBlock} {c : WfIRContext OpCode} {L : Names},
    fillBlocks P bs c L = some (c', L') → NOk c L → POk c P → (bs.map (·.label)).Nodup →
      (∀ b ∈ bs, ∀ β ts, P.lookup b.label = some (β, ts) → β.getLastOp! c.raw = none) →
      More (fun β => ∃ b ∈ bs, ∃ ts, P.lookup b.label = some (β, ts)) (fun _ => False) c c' ∧ L.Le L' ∧ NOk c' L' ∧ Keys L (defsK bs) L' ∧
        ∀ b ∈ bs, ∀ β ts, P.lookup b.label = some (β, ts) → OpsIn c' L' P b β
  | [], c, L, h, hL, _, _, _ => by
    cases h
    exact ⟨.refl _, .refl _, hL, .nil, by simp⟩
  | b :: bs, c, L, h, hL, hP, hnd, hem => by
    simp only [fillBlocks] at h
    split at h
    · rename_i β ts hβ
      split at h
      · rename_i c1 L1 hb
        obtain ⟨m1, hle1, hL1, hk1, o0, l, hfirst, _, hops, hl⟩ := buildOps_are hb (hP.inb hβ) hL
        rw [List.map_cons, List.nodup_cons] at hnd
        have hneq : ∀ b' ∈ bs, ∀ β' ts', P.lookup b'.label = some (β', ts') → β' ≠ β := by
          rintro b' hb' β' ts' hl' rfl
          exact hnd.1 (List.mem_map.2 ⟨b', hb', hP.inj hl' hβ⟩)
        obtain ⟨m2, hle2, hL2, hk2, hall⟩ := fillBlocks_are h hL1 (hP.ext m1.ext) hnd.2
          (fun b' hb' β' ts' hl' => (m1.lastO (hP.inb hl') (hneq b' hb' β' ts' hl')).trans (hem b' (List.mem_cons_of_mem _ hb') β' ts' hl'))
        refine ⟨(m1.mono (S' := fun β => ∃ b' ∈ b :: bs, ∃ ts, P.lookup b'.label = some (β, ts)) (R' := fun _ => False) ?_ (fun _ _ h => h)).trans m2 ?_
            (fun _ _ h => h), hle1.trans hle2, hL2, hk1.trans hk2, fun b' hb' β' ts' hl' => ?_⟩
        · rintro _ _ rfl
          exact ⟨b, List.mem_cons_self .., ts, hβ⟩
        · rintro x _ ⟨b', hb', h⟩
          exact ⟨b', List.mem_cons_of_mem _ hb', h⟩
        · rcases List.mem_cons.1 hb' with rfl | hb'
          · rw [hβ] at hl'
            cases hl'
            refine ⟨o0, l, m2.ext.first (m1.ext.blk (hP.inb hβ)) o0 (hfirst (hem _ (List.mem_cons_self ..) _ _ hβ)), hops.ext m2.ext hle2, ?_⟩
            refine (m2.lastO (m1.ext.blk (hP.inb hβ)) ?_).trans hl
            rintro ⟨b', hb', ts', h'⟩
            exact hneq b' hb' _ ts' h' rfl
          · exact hall b' hb' β' ts' hl'
      · cases h
    · cases h

/-! ## The function -/

/-- **The operation `o` is the function `fn`**: `L` has the values of the names, `P` the blocks of the labels and `βs` the blocks in the order of the text. -/
structure FnAre (c : WfIRContext OpCode) (fn : MFunc) (o : OperationPtr) (L : Names) (P : Labels) (β0 : BlockPtr) (βs : List BlockPtr) : Prop where
  isOp : IsOp c o (funcD fn) [o.getRegion! c.raw 0]
  entry : entryOK fn = true
  names : NOk c L
  labels : POk c P
  keysN : (L.map (·.1)).Nodup
  keys : (L.map (·.1)).Perm (argsK fn.blocks ++ defsK fn.blocks)
  keysP : ∀ s, s ∈ P.map (·.1) ↔ s ∈ fn.blocks.map (·.label)
  nodupL : (fn.blocks.map (·.label)).Nodup
  inb : ∀ β ∈ β0 :: βs, β.InBounds c.raw
  args : BlkArgs L P fn.blocks (β0 :: βs)
  ops : ∀ b ∈ fn.blocks, ∀ β ts, P.lookup b.label = some (β, ts) → OpsIn c L P b β
  regIn : (o.getRegion! c.raw 0).InBounds c.raw
  first : (o.getRegion! c.raw 0).getFirstBlock! c.raw = some β0
  chain : ∃ l, BlksAre c β0 βs l ∧ (o.getRegion! c.raw 0).getLastBlock! c.raw = some l

/-- **It holds in every later context** in which the last operations of its blocks and its last block are the same. -/
theorem FnAre.more {fn : MFunc} {o : OperationPtr} {β0 : BlockPtr} {βs : List BlockPtr} (h : FnAre c fn o L P β0 βs) (m : More S R c c')
    (hS : ∀ β ∈ β0 :: βs, ¬ S β) (hR : ¬ R (o.getRegion! c.raw 0)) : FnAre c' fn o L P β0 βs := by
  have hreg : o.getRegion! c'.raw 0 = o.getRegion! c.raw 0 := (m.ext.op h.isOp.inb).region
  obtain ⟨l, hc, hl⟩ := h.chain
  refine ⟨by rw [hreg]; exact h.isOp.ext m.ext, h.entry, h.names.ext m.ext, h.labels.ext m.ext, h.keysN, h.keys, h.keysP, h.nodupL,
    fun β hβ => m.ext.blk (h.inb β hβ), h.args, fun b hb β ts hl' => ?_, by rw [hreg]; exact m.ext.reg h.regIn,
    by rw [hreg]; exact m.ext.rfirst h.regIn _ h.first, ⟨l, hc.more m h.inb, by rw [hreg, m.lastB h.regIn hR]; exact hl⟩⟩
  obtain ⟨o0, l', h1, h2, h3⟩ := h.ops b hb β ts hl'
  have hmem : β ∈ β0 :: βs := by
    obtain ⟨β', hβ', hb'⟩ := h.args.mem hb
    have := hb'.1
    rw [hl'] at this
    cases this
    exact hβ'
  have hin := h.labels.inb hl'
  exact ⟨o0, l', m.ext.first hin _ h1, h2.ext m.ext (.refl _), (m.lastO hin (hS β hmem)).trans h3⟩

theorem buildFunc_are {mb : BlockPtr} {fn : MFunc} {o : OperationPtr} (h : buildFunc mb fn c = some (c', o)) (hmb : mb.InBounds c.raw) :
    More (· = mb) (fun _ => False) c c' ∧
      (fn.blocks ≠ [] → ∃ L P β0 βs, FnAre c' fn o L P β0 βs ∧ ∀ β ∈ β0 :: βs, β ≠ mb) := by
  simp only [buildFunc] at h
  split at h
  · rename_i hen
    split at h
    · rename_i c1 rg hr
      split at h
      · rename_i c2 L P hb
        split at h
        · rename_i c3 L3 hf
          obtain ⟨e1, hrin, hrf, _⟩ := ext_createRegion hr
          have m1 := more_createRegion hr
          have hrl := lastBlock_createRegion hr
          have hrn : ¬ rg.InBounds c.raw := WfRewriter.createRegion_new_not_inBounds hr
          obtain ⟨m2, hk2, hpk, βs, hF, hin, hch⟩ := buildBlocks_are hb .nil .nil (by simp) hrin
          obtain ⟨e2, hL, hP, _, _, hem, hall, hnd, _, _⟩ := buildBlocks_spec hb .nil .nil (by simp)
          obtain ⟨m3, hle3, hL3, hk3, hfill⟩ := fillBlocks_are hf hL hP hnd (fun b _ β ts hl => hem _ β ts hl)
          have E := emit_spec h
          have m4 := more_emit h
          have hreg := E.isOp.region rg rfl
          have hmbn : ∀ β ∈ βs, β ≠ mb := fun β hβ he => (hin β hβ).2 (he ▸ e1.blk hmb)
          have hin' : ∀ b ∈ fn.blocks, ∀ β ts, P.lookup b.label = some (β, ts) → ¬ β.InBounds c1.raw ∧ β ≠ mb := by
            intro b hbm β ts hl
            have : β ∈ βs := by
              obtain ⟨β', hβ', hb'⟩ := hF.mem hbm
              have h1 := hb'.1
              rw [hl] at h1
              cases h1
              exact hβ'
            exact ⟨(hin β this).2, hmbn β this⟩
          have m12 : More (· = mb) (fun _ => False) c c2 := (m1.mono (fun _ _ h => h.elim) (fun _ _ h => h)).trans m2
            (fun _ _ h => h.elim) (fun r hr' he => hrn (he ▸ hr'))
          have m13 : More (· = mb) (fun _ => False) c c3 := m12.trans m3
            (fun β hβ ⟨b, hbm, ts, hl⟩ => absurd (e1.blk hβ) (hin' b hbm β ts hl).1) (fun _ _ h => h)
          refine ⟨m13.trans m4 (fun _ _ h => h) (fun _ _ h => h), fun hne => ?_⟩
          cases βs with
          | nil =>
            unfold BlkArgs at hF
            cases hbs : fn.blocks with
            | nil => exact absurd hbs hne
            | cons b bs => rw [hbs] at hF; cases hF
          | cons β0 βs =>
            obtain ⟨l, hc, hl, hf0, _⟩ := hch β0 βs rfl
            obtain ⟨hkn, hkp⟩ := (hk2.trans hk3) (by simp)
            refine ⟨L3, P, β0, βs, ⟨by rw [hreg]; exact E.isOp, hen, hL3.ext E.ext, (hP.ext m3.ext).ext E.ext, hkn, ?_, fun s => ?_, hnd,
              fun β hβ => E.ext.blk (m3.ext.blk (hin β hβ).1), ?_, fun b hbm β ts hlk => ?_, by rw [hreg]; exact E.ext.reg (m3.ext.reg (m2.ext.reg hrin)),
              ?_, ⟨l, ?_, ?_⟩⟩, hmbn⟩
            · simpa using hkp
            · rw [hpk]; simp
            · exact List.Forall₂.imp (fun b β hx => HasBlock.mono hle3 (fun _ _ h => h) hx) hF
            · obtain ⟨o0, l', h1, h2, h3⟩ := hfill b hbm β ts hlk
              have hβi := m3.ext.blk (hP.inb hlk)
              exact ⟨o0, l', E.ext.first hβi _ h1, h2.ext E.ext (.refl _), (m4.lastO hβi (hin' b hbm β ts hlk).2).trans h3⟩
            · rw [hreg]
              exact E.ext.rfirst (m3.ext.reg (m2.ext.reg hrin)) _ (m3.ext.rfirst (m2.ext.reg hrin) _ (hf0 hrf))
            · exact (hc.more m3 fun b hb => (hin b hb).1).more m4 fun b hb => m3.ext.blk (hin b hb).1
            · rw [hreg, m4.lastB (m3.ext.reg (m2.ext.reg hrin)) (fun h => h), m3.lastB (m2.ext.reg hrin) (fun h => h)]
              exact hl
        · cases h
      · cases h
    · cases h
  · cases h

end Middle.Inline.Accept
