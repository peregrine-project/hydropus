import Middle.RouteRR.RcM.Chain

/-!
# The blocks of a function and the function

* `buildBlocks_spec`: every emitted block has its VeIR block, with its arguments bound; the first one is the first of
  the region.
* `fillBlocks_spec`: every block has the operations of the emitted one.
* `buildFunc_spec`: the built function has all shapes of `FuncShapedC` except the lookup by symbol (`FnShape`), in
  every later context.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)

namespace Middle.RouteRR.RcM

variable {c c' c'' : WfIRContext OpCode} {L L' L'' : Names} {P P' : Labels}

/-! ## Blocks and their arguments -/

theorem bindArgs_spec {β : BlockPtr} : ∀ {as : List MArg} {i : Nat} {L : Names},
    bindArgs β i as L = some L' → NOk c L →
      (∀ j, j < as.length → (ValuePtr.blockArgument (β.getArgument (i + j))).InBounds c.raw) →
      (∀ j (h : j < as.length), (ValuePtr.blockArgument (β.getArgument (i + j))).getType! c.raw = Tm as[j].2) →
      (∀ j, i ≤ j → ∀ s q u, L.lookup s = some (q, u) → q ≠ .blockArgument (β.getArgument j)) →
      NOk c L' ∧ L.Le L' ∧
        ∀ j (h : j < as.length), L'.lookup as[j].1 = some (.blockArgument (β.getArgument (i + j)), as[j].2)
  | [], i, L, h, hL, _, _, _ => by
    cases h
    exact ⟨hL, .refl _, fun j hj => absurd hj (by simp)⟩
  | (a, t) :: as, i, L, h, hL, hin, hty, hnew => by
    simp only [bindArgs] at h
    split at h
    · rename_i L1 hb
      obtain ⟨h1, h2, h3, h4⟩ := bind_spec hb hL (hin 0 (by simp)) (hty 0 (by simp)) (hnew i (Nat.le_refl i))
      obtain ⟨g1, g2, g3⟩ := bindArgs_spec h h1
        (fun j hj => by have := hin (j + 1) (by simpa using hj); rwa [show i + (j + 1) = i + 1 + j by omega] at this)
        (fun j hj => by have := hty (j + 1) (by simpa using hj); rwa [show i + (j + 1) = i + 1 + j by omega] at this)
        (fun j hj s q u hl => by
          rcases h4 s q u hl with rfl | hl
          · intro he
            have : i = j := by simpa [BlockPtr.getArgument_def] using he
            omega
          · exact hnew j (by omega) s q u hl)
      refine ⟨g1, h2.trans g2, fun j hj => ?_⟩
      cases j with
      | zero => exact g2 _ _ h3
      | succ j => have := g3 j (by simpa using hj); rwa [show i + 1 + j = i + (j + 1) by omega] at this
    · cases h

/-- The labels of `P` are in `P'` with the same blocks. -/
def Labels.Le (P P' : Labels) : Prop := ∀ l q, P.lookup l = some q → P'.lookup l = some q

/-- The block of an emitted block, with its arguments bound. -/
def HasBlock (L : Names) (P : Labels) (b : MBlock) (β : BlockPtr) : Prop :=
  P.lookup b.label = some (β, b.args.map (·.2)) ∧
    ∀ j (h : j < b.args.length), L.lookup b.args[j].1 = some (.blockArgument (β.getArgument j), b.args[j].2)

theorem buildBlocks_spec {rg : RegionPtr} : ∀ {bs : List MBlock} {c : WfIRContext OpCode} {L : Names} {P : Labels},
    buildBlocks rg bs c L P = some (c', L', P') → NOk c L → POk c P →
      (∀ l β ts, P.lookup l = some (β, ts) → β.getLastOp! c.raw = none) →
      Ext c c' ∧ NOk c' L' ∧ POk c' P' ∧ L.Le L' ∧ P.Le P' ∧
        (∀ l β ts, P'.lookup l = some (β, ts) → β.getLastOp! c'.raw = none) ∧
        (∀ b ∈ bs, ∃ β, HasBlock L' P' b β) ∧ (bs.map (·.label)).Nodup ∧ (∀ b ∈ bs, P.lookup b.label = none) ∧
        ∀ b more, bs = b :: more → rg.getFirstBlock! c.raw = none →
          ∃ β, HasBlock L' P' b β ∧ rg.getFirstBlock! c'.raw = some β
  | [], c, L, P, h, hL, hP, hem => by
    cases h
    exact ⟨.refl _, hL, hP, .refl _, fun _ _ h => h, hem, by simp, by simp, by simp, by simp⟩
  | b :: bs, c, L, P, h, hL, hP, hem => by
    simp only [buildBlocks] at h
    split at h
    · rename_i hrg
      split at h
      · cases h
      · rename_i hlab
        split at h
        · rename_i c1 β hc
          split at h
          · rename_i L1 hb
            have hts : (b.args.map fun a => Tm a.2) = (b.args.map (·.2)).map Tm := by simp
            simp only [hts] at hc
            have B := ext_createBlock hc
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
            have hP1le : P.Le ((b.label, β, b.args.map (·.2)) :: P) := by
              intro l q hl
              rw [hlk]
              split
              · rename_i he; rw [he, hlab] at hl; cases hl
              · exact hl
            have hem1 : ∀ l β' ts, List.lookup l ((b.label, β, b.args.map (·.2)) :: P) = some (β', ts) →
                β'.getLastOp! c1.raw = none := by
              intro l β' ts hl
              rw [hlk] at hl
              split at hl
              · cases hl; exact B.noOp
              · exact (B.other β' (hP.inb hl)).trans (hem l β' ts hl)
            obtain ⟨e2, hL2, hP2, hle2, hPle2, hem2, hall, hnd, hnew, _⟩ := buildBlocks_spec h hL1 hP1 hem1
            have hb0 : HasBlock L' P' b β :=
              ⟨hPle2 _ _ (by simp [hlk]), fun j hj => hle2 _ _ (by simpa using hargs j hj)⟩
            refine ⟨B.ext.trans e2, hL2, hP2, hle1.trans hle2, fun l q hl => hPle2 _ _ (hP1le l q hl), hem2, ?_, ?_, ?_,
              ?_⟩
            · intro b' hb'
              rcases List.mem_cons.1 hb' with rfl | hb'
              · exact ⟨β, hb0⟩
              · exact hall b' hb'
            · rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, hnd⟩
              obtain ⟨b', hb', he⟩ := List.mem_map.1 hm
              have := hnew b' hb'
              rw [hlk, he] at this
              simp at this
            · intro b' hb'
              rcases List.mem_cons.1 hb' with rfl | hb'
              · exact hlab
              · cases hl : P.lookup b'.label with
                | none => rfl
                | some q => have := hP1le _ _ hl; rw [hnew b' hb'] at this; cases this
            · intro b' more he hf
              cases he
              exact ⟨β, hb0, e2.rfirst (B.ext.reg hrg) β (B.first hf)⟩
          · cases h
        · cases h
    · cases h

/-! ## The operations of all blocks -/

/-- The block `β` has the operations of the emitted block `b`, in all later contexts. -/
def Filled (c' : WfIRContext OpCode) (L' : Names) (P : Labels) (b : MBlock) (β : BlockPtr) : Prop :=
  ∃ o0, β.getFirstOp! c'.raw = some o0 ∧ OpsLater c' L' P o0 b.ops.toList b.term

theorem fillBlocks_spec : ∀ {bs : List MBlock} {c : WfIRContext OpCode} {L : Names},
    fillBlocks P bs c L = some (c', L') → NOk c L → POk c P → (bs.map (·.label)).Nodup →
      (∀ b ∈ bs, ∀ β ts, P.lookup b.label = some (β, ts) → β.getLastOp! c.raw = none) →
      Ext c c' ∧ NOk c' L' ∧ L.Le L' ∧
        ∀ b ∈ bs, ∀ β ts, P.lookup b.label = some (β, ts) → Filled c' L' P b β
  | [], c, L, h, hL, _, _, _ => by
    cases h
    exact ⟨.refl _, hL, .refl _, by simp⟩
  | b :: bs, c, L, h, hL, hP, hnd, hem => by
    simp only [fillBlocks] at h
    split at h
    · rename_i β ts hβ
      split at h
      · rename_i c1 L1 hb
        obtain ⟨e1, hL1, hle1, hoth, o0, hfirst, _, hlater⟩ :=
          buildOps_spec hb (hP.inb hβ) hL
        rw [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨e2, hL2, hle2, hall⟩ := fillBlocks_spec h hL1 (hP.ext e1) hnd.2
          (fun b' hb' β' ts' hl => by
            have hne : β' ≠ β := by
              rintro rfl
              exact hnd.1 (List.mem_map.2 ⟨b', hb', hP.inj hl hβ⟩)
            exact (hoth β' hne).trans (hem b' (List.mem_cons_of_mem _ hb') β' ts' hl))
        refine ⟨e1.trans e2, hL2, hle1.trans hle2, fun b' hb' β' ts' hl => ?_⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · rw [hβ] at hl
          cases hl
          exact ⟨o0, e2.first (e1.blk (hP.inb hβ)) o0 (hfirst (hem _ (List.mem_cons_self ..) _ _ hβ)),
            fun c'' L'' e hle => hlater c'' L'' (e2.trans e) (hle2.trans hle)⟩
        · exact hall b' hb' β' ts' hl
      · cases h
    · cases h

/-! ## The function -/

/-- The facts of `FuncShapedC` about the operation `o` of the function `fn`, without the lookup by symbol. -/
def FnShape (ty : ByteArray → Option MTy) (c : WfIRContext OpCode) (fn : MFunc) (o : OperationPtr) : Prop :=
  ∃ (vm : VMap) (ptr : String → Option BlockPtr) (b0 : MBlock) (more : List MBlock) (β0 : BlockPtr),
    vm.Inj ∧ (∀ call, OracleConforms Tm ty call → BlocksShapedA (vctx := c) Tm call vm fn.blocks ptr) ∧
    o.getNumRegions! c.raw = 1 ∧ fn.blocks = b0 :: more ∧ ptr b0.label = some β0 ∧ β0.InBounds c.raw ∧
    (o.getRegion! c.raw 0).getFirstBlock! c.raw = some β0 ∧
    ∀ j (h : j < fn.params.length), (ValuePtr.blockArgument (β0.getArgument j)).getType! c.raw = Tm fn.params[j]

/-- The calls of `fn` have the result types that `ty` gives. -/
def FnCallTy (ty : ByteArray → Option MTy) (fn : MFunc) : Prop :=
  ∀ b ∈ fn.blocks, ∀ op ∈ b.ops.toList, CallTy ty op

/-- The names of the arguments of a block differ. -/
theorem HasBlock.nodup {b : MBlock} {β : BlockPtr} (h : HasBlock L P b β) : (b.args.map (·.1)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij he
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at he
  have h1 := h.2 i hi
  have h2 := h.2 j hj
  rw [he, h2] at h1
  have : j = i := by
    have := (Prod.mk.inj (Option.some.inj h1)).1
    simpa [BlockPtr.getArgument_def] using this
  omega

theorem buildFunc_spec {mb : BlockPtr} {fn : MFunc} {o : OperationPtr} (h : buildFunc mb fn c = some (c', o)) :
    Ext c c' ∧ IsOp c' o (funcD fn) [o.getRegion! c'.raw 0] ∧
      (fn.blocks ≠ [] → ∀ c'', Ext c' c'' → ∀ ty, FnCallTy ty fn → FnShape ty c'' fn o) := by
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
          obtain ⟨e2, hL, hP, _, _, hem, hall, hnd, _, hfst⟩ :=
            buildBlocks_spec hb .nil .nil (by simp)
          obtain ⟨e3, hL3, hle3, hfill⟩ := fillBlocks_spec hf hL hP hnd (fun b _ β ts hl => hem _ β ts hl)
          have E := emit_spec h
          have hreg := E.isOp.region rg rfl
          refine ⟨((e1.trans e2).trans e3).trans E.ext, by rw [hreg]; exact E.isOp,
            fun hne c'' e ty hct => ?_⟩
          have e4 := E.ext.trans e
          have e24 := e3.trans e4
          have hL'' := hL3.ext e4
          have hP'' := hP.ext e24
          cases hbs : fn.blocks with
          | nil => exact absurd hbs hne
          | cons b0 more =>
            obtain ⟨β0, hb0, hf0⟩ := hfst b0 more hbs hrf
            have hi := E.isOp.ext e
            refine ⟨L3.vm, P.ptr, b0, more, β0, hL''.vm_inj, fun call hcall => ?_, by rw [hi.numRegs]; rfl, hbs,
              by simp [Labels.ptr, hb0.1], hP''.inb hb0.1, ?_, fun j hj => ?_⟩
            · intro l b hl
              have hmem : b ∈ fn.blocks := List.mem_of_find?_eq_some hl
              have hlb : b.label = l := by simpa using List.find?_some hl
              subst hlb
              obtain ⟨β, hβ⟩ := hall b hmem
              obtain ⟨o0, hfo, hlater⟩ := hfill b hmem β _ hβ.1
              have hβin := hP''.inb hβ.1
              refine ⟨β, by simp [Labels.ptr, hβ.1], hβin, ⟨by simpa using hP''.nargs hβ.1, fun j hj => ?_⟩, hβ.nodup,
                o0, ?_, hlater c'' L3 e4 (.refl _) hL'' hP'' ty (hct b hmem) call hcall⟩
              · simp [Names.vm, hle3 _ _ (hβ.2 j hj)]
              · rw [← BlockPtr.getFirstOp!_eq_getFirstOp hβin]
                exact e4.first ((hP.ext e3).inb hβ.1) o0 hfo
            · rw [hi.region rg rfl]
              exact e24.rfirst (e2.reg hrin) β0 hf0
            · have hp : b0.args.map (·.2) = fn.params := by
                have := hen
                simp only [entryOK, hbs, decide_eq_true_eq] at this
                exact this
              exact hP''.argTy hb0.1 j _ (by rw [hp]; simp [hj])
        · cases h
      · cases h
    · cases h
  · cases h

end Middle.RouteRR.RcM
