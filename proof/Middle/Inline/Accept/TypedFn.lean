import Middle.Inline.Accept.TypedGen
import PureVeir.Proof.Gate.TextLit

/-!
# The generated functions pass the check `fnW`, with and without loops, and with the inline path of `pg_dec`

* `OrdF f`: each name that the text reads is defined before, in the order of the text. `FnG.ordF`: a generated function has it.
* `FnP.of`: `FnP` from the types (`TyF`, `WtF`), the order and the distinct names.
* **`FnG.fnP`**, **`FnG.loop_fnP`**: a generated function has `FnP`, and so has its form with loops.
* **`FnP.inl`**: the inline path of `pg_dec` keeps `FnP`.
-/

open PureVeir.Impure
open PureVeir.Compiler hiding opReads
open PureVeir.Proof PureVeir.Proof.Loop
open PureVeir.Proof.RcLink (opDef gam)
open PureVeir.Proof.RcMain.Gate

namespace Middle.Inline.Accept

variable {S : String → Option (List MTy × MTy)} {f : MFunc} {M : LT}

/-! ## The order of the names -/

/-- Each name that the block reads is in `A` or is defined in the block before. -/
def OrdB (A : Av) (b : MBlock) : Prop :=
  (∀ pre o post, b.ops.toList = pre ++ o :: post → ∀ s ∈ opReads o, s ∈ (opsG A pre).map (·.1)) ∧
    ∀ s ∈ termReads b.term, s ∈ (opsG A b.ops.toList).map (·.1)

/-- **Each name that the text reads is defined before.** -/
def OrdF (f : MFunc) : Prop := ∀ pre b post, f.blocks = pre ++ b :: post → OrdB (blksG (argsG f.blocks) pre) b

theorem opsP_iff {P : String → List MTy → Prop} {t : MTerm} {os : List MOp} {A : Av} :
    opsP P t os A ↔ (∀ pre o post, os = pre ++ o :: post → opP (· ∈ opsG A pre) o) ∧ tmP (· ∈ opsG A os) t ∧ jmP P t := by
  have := opsP_append (P := P) (t := t) (os := os) (os' := List.nil) (A := A)
  rw [List.append_nil] at this; exact this

theorem blksP_iff {P : String → List MTy → Prop} : ∀ {bs : List MBlock} {A : Av},
    blksP P bs A ↔ ∀ pre b post, bs = pre ++ b :: post → opsP P b.term b.ops.toList (blksG A pre)
  | [], A => ⟨fun _ pre b post h => by simp at h, fun _ => trivial⟩
  | c :: bs, A => by
    constructor
    · rintro ⟨h1, h2⟩ pre b post he
      cases pre with
      | nil => cases he; exact h1
      | cons a pre => cases he; exact blksP_iff.1 h2 pre b post rfl
    · exact fun h => ⟨h List.nil c bs rfl, blksP_iff.2 fun pre b post he => h (c :: pre) b post (by rw [he]; rfl)⟩

theorem mem_names {A G : Av} (hc : Cons G) (hA : A ⊆ G) {a : MArg} (ha : a ∈ G) (h : a.1 ∈ A.map (·.1)) : a ∈ A := by
  obtain ⟨q, h1, h2⟩ := List.mem_map.1 h
  obtain ⟨s, t⟩ := a
  obtain ⟨s', t'⟩ := q
  dsimp only at h2
  subst h2
  rw [hc _ _ _ ha (hA h1)]; exact h1

theorem jmP_of {bs : List MBlock} {G : Av} (hc : Cons G) {rt : MTy} {t : MTerm} (h : TermT (JmpT bs G) G rt t) (h1 : tmP (· ∈ G) t)
    (h2 : ∀ l ∈ termTargets t, l ∈ bs.map (·.label)) : jmP (labP bs) t := by
  have key : ∀ l ∈ termTargets t, ∀ args : List MArg, (∀ a ∈ args, a ∈ G) → JmpT bs G l args → labP bs l (args.map (·.2)) := by
    intro l hl args ha hj
    obtain ⟨b, hb, h3⟩ := List.mem_map.1 (h2 l hl)
    refine ⟨b, hb, h3, ?_⟩
    have h4 := hj b hb h3
    generalize b.args.map (·.2) = ts at h4
    clear hj
    induction h4 with
    | nil => rfl
    | cons h5 _ ih =>
      rw [List.map_cons, ih fun a h => ha a (List.mem_cons_of_mem _ h), hc _ _ _ (ha _ List.mem_cons_self) h5]
  cases t with
  | ret v => trivial
  | br l args => exact key l (by simp [termTargets]) args h1 h
  | condBr c t ta e ea =>
    cases ta <;> cases ea
    · exact ⟨key t (by simp [termTargets]) _ (by simp) h.1, key e (by simp [termTargets]) _ (by simp) h.2⟩
    all_goals exact h1.elim
  | «switch» v ty d cs =>
    exact ⟨key d (by simp [termTargets]) _ (by simp) h.1, fun q hq => key q.2 (by
      simp only [termTargets, List.mem_cons, List.mem_map]; exact .inr ⟨q, hq, rfl⟩) _ (by simp) (h.2 q hq)⟩
  | unreachable => trivial

theorem opsG_gam {pre : List MBlock} {b : MBlock} {post : List MBlock} (hb : f.blocks = pre ++ b :: post) :
    opsG (blksG (argsG f.blocks) pre) b.ops.toList ⊆ gam f := fun p hp => by
  rw [mem_gam_iff, mem_blksG]
  rw [mem_opsG, mem_blksG] at hp
  rw [hb]
  rcases hp with (hp | ⟨d, hd, hp⟩) | hp
  · exact .inl (hb ▸ hp)
  · exact .inr ⟨d, by simp [hd], hp⟩
  · exact .inr ⟨b, by simp, hp⟩

/-- **The check from the types, the order and the distinct names.** -/
theorem FnP.of (hT : TyF S f) (hW : WtF f) (hO : OrdF f) (hl : (f.blocks.map (·.label)).Nodup) (hn : ((gam f).map (·.1)).Nodup) : FnP f := by
  refine ⟨?_, hl, hn, blksP_iff.2 fun pre b post hb => opsP_iff.2 ?_⟩
  · obtain ⟨b, bs, h1, h2⟩ := hT.entry
    unfold Middle.RouteRR.RcM.entryOK; rw [h1]; exact decide_eq_true h2
  have hbm : b ∈ f.blocks := by rw [hb]; simp
  have hG := opsG_gam hb
  obtain ⟨h1, h2⟩ := hO pre b post hb
  refine ⟨fun opre o opost ho => ?_, ?_, jmP_of hT.cons (hT.term b hbm) (hW.term b hbm) (hW.tgt b hbm)⟩
  · have h3 : opsG (blksG (argsG f.blocks) pre) opre ⊆ gam f := fun p hp => hG (by
      rw [ho, opsG_append]; exact mem_opsG.2 (.inl hp))
    exact (hW.ops b hbm o (by rw [ho]; simp)).imp fun a ha hm => mem_names hT.cons h3 hm (h1 opre o opost ho _ ha)
  · exact (hW.term b hbm).imp fun a ha hm => mem_names hT.cons hG hm (h2 _ ha)

/-! ## A generated function -/

theorem blksG_append (A : Av) (bs bs' : List MBlock) : blksG A (bs ++ bs') = blksG (blksG A bs) bs' := by simp [blksG]

/-- The names that are set at the start of a block are defined before it. -/
theorem FnG.before (h : FnG S f M) : ∀ c ∈ f.blocks, ∀ ts D, (c.label, ts, D) ∈ M → ∀ p ∈ D,
    ∀ pre post, f.blocks = pre ++ c :: post → p ∈ blksG (argsG f.blocks) pre := by
  refine h.ind (fun c p => ∀ pre post, f.blocks = pre ++ c :: post → p ∈ blksG (argsG f.blocks) pre) ?_
  intro c hc e he te De hM ht p hp ih pre post hb
  obtain ⟨pre', post', h5⟩ := List.append_of_mem he
  obtain ⟨-, -, -, -, h8⟩ := h.blks pre' e post' h5
  have h9 := split_pos (hb.symm.trans h5) fun h10 => h8 _ ht (by
    have := List.mem_map_of_mem (f := (·.label)) h10; simpa using this)
  obtain ⟨r, rfl⟩ : ∃ r, pre = pre' ++ e :: r := by
    have h10 := hb.symm.trans h5
    rcases List.append_eq_append_iff.1 h10 with ⟨x, h11, -⟩ | ⟨x, h11, h12⟩
    · rw [h11, List.length_append] at h9; omega
    · cases x with
      | nil => rw [h11, List.length_append] at h9; simp at h9
      | cons y x => cases h12; exact ⟨x, h11⟩
  have h1 := availG_defs _ _ hp
  simp only [List.mem_append] at h1
  rw [mem_blksG]
  rcases h1 with (h1 | h1) | h1
  · exact .inl (List.mem_flatMap.2 ⟨e, he, h1⟩)
  · rcases mem_blksG.1 (ih h1 pre' post' h5) with h2 | ⟨d, hd, h2⟩
    · exact .inl h2
    · exact .inr ⟨d, List.mem_append_left _ hd, h2⟩
  · exact .inr ⟨e, by simp, h1⟩

/-- **A generated function defines each name before its use.** -/
theorem FnG.ordF (h : FnG S f M) : OrdF f := by
  intro pre b post hb
  have hbm : b ∈ f.blocks := by rw [hb]; simp
  obtain ⟨D, h1, h2, h3, -⟩ := h.blks pre b post hb
  have key : ∀ opre, availG (b.args ++ D) opre ⊆ opsG (blksG (argsG f.blocks) pre) opre := fun opre p hp => by
    have h4 := availG_defs _ _ hp
    simp only [List.mem_append] at h4
    rw [mem_opsG]
    rcases h4 with (h4 | h4) | h4
    · exact .inl (mem_blksG.2 (.inl (List.mem_flatMap.2 ⟨b, hbm, h4⟩)))
    · exact .inl (FnG.before h b hbm _ D h1 p h4 pre post hb)
    · exact .inr h4
  refine ⟨fun opre o opost ho s hs => ?_, fun s hs => ?_⟩
  · rw [ho, OpsG_append] at h2
    exact names_mono (key opre) (h2.2.1.1 s hs)
  · exact names_mono (key _) (termG_reads h3 s hs)

/-- **A generated function has `FnP`.** -/
theorem FnG.fnP (h : FnG S f M) (hW : WtF f) : FnP f := FnP.of h.tyF hW (FnG.ordF h) h.labs h.nodup

/-! ## The form with loops -/

theorem loopBlock_bDef_sub {self hd : String} {bs : List MBlock} {c : MBlock} : (bDef (loopBlock self hd bs c)).Sublist (bDef c) := by
  unfold loopBlock
  split
  · rename_i args ha
    obtain ⟨pre, r, ty, h4, h5, -⟩ := tailArgs_some ha
    unfold bDef; dsimp only
    rw [h4, h5, List.filterMap_append]
    exact List.Sublist.append_left (List.sublist_append_left _ _) _
  · exact List.Sublist.refl _

theorem flat_sub {g : MBlock → MBlock} (hg : ∀ c, (bDef (g c)).Sublist (bDef c)) : ∀ bs : List MBlock, ((bs.map g).flatMap bDef).Sublist (bs.flatMap bDef)
  | [] => List.Sublist.refl _
  | c :: bs => (hg c).append (flat_sub hg bs)

/-- **The form with loops has `FnP`.** -/
theorem FnG.loop_fnP (h : FnG S f M) (hW : WtF f) (hS : S f.name = some (f.params, f.ret)) (hn : f.name ≠ "pg_dec") : FnP (loopFn f) := by
  rcases loopFn_cases f with he | ⟨b, bs, hb, he⟩
  · rw [he]; exact FnG.fnP h hW
  have hT := h.loop_tyF hS
  have hbm : b ∈ f.blocks := by rw [hb]; simp
  have hblk : (loopFn f).blocks = { label := loopStart, args := loopArgs b.args, ops := #[], term := .br b.label (loopArgs b.args) } ::
      f.blocks.map (loopBlock f.name b.label f.blocks) := by rw [he]
  have hgam : gam (loopFn f) = loopArgs b.args ++ (f.blocks.map (loopBlock f.name b.label f.blocks)).flatMap bDef := by
    rw [he, gam_eq, List.flatMap_cons]; simp [bDef]
  have harg : argsG (loopFn f).blocks = loopArgs b.args ++ argsG f.blocks := by
    rw [hblk]; unfold argsG
    rw [List.flatMap_cons, List.flatMap_map]
    simp only [loopBlock_args]
  -- a name that is read stays
  have hstay : ∀ c ∈ f.blocks, ∀ s ∈ bReads (loopBlock f.name b.label f.blocks c), ∀ d ∈ f.blocks, ∀ p ∈ bDef d, p.1 = s →
      p ∈ bDef (loopBlock f.name b.label f.blocks d) := fun c hc s hs d hd p hp hps =>
    (loopBlock_keep (hd := b.label) hd hp).resolve_right fun h2 => h.rm_reads h2 hc (hps ▸ hs)
  have hkeep : ∀ c ∈ f.blocks, ∀ a : MArg, a.1 ∈ bReads (loopBlock f.name b.label f.blocks c) → a ∈ gam f → a ∈ gam (loopFn f) :=
    fun c hc a ha hm => by
      obtain ⟨d, hd, h1⟩ := List.mem_flatMap.1 hm
      rw [hgam]
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hd, hstay c hc _ ha d hd a h1 rfl⟩)
  have hlabs : (loopFn f).blocks.map (·.label) = loopStart :: f.blocks.map (·.label) := by
    rw [hblk, List.map_cons, List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => loopBlock_label _ _ _ _
  refine FnP.of hT ⟨fun c' hc' o ho => ?_, fun c' hc' => ?_, fun c' hc' l hl => ?_⟩ ?_ (h.loop_inlF hn).labs ?_
  · rw [hblk] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · simp at ho
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      exact (hW.ops c hc o (loopBlock_ops ho)).imp fun a ha hm => hkeep c hc a (List.mem_append_left _ (List.mem_flatMap.2 ⟨o, ho, ha⟩)) hm
  · rw [hblk] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact fun a ha => by rw [hgam]; exact List.mem_append_left _ ha
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      have hk := hkeep c hc
      unfold loopBlock at hk ⊢
      split at hk
      · rename_i args ha
        obtain ⟨pre, r, ty, h4, h5, -⟩ := tailArgs_some ha
        have h6 : opP (· ∈ gam f) (.call r ty f.name args) := hW.ops c hc _ (by rw [h4]; simp)
        exact fun a ha => hk a (List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) ha)) (h6 a ha)
      · exact (hW.term c hc).imp fun a ha hm => hk a (List.mem_append_right _ ha) hm
  · rw [hlabs]
    rw [hblk] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · rw [List.mem_singleton.1 hl]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hbm)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      rcases loopBlock_tgts hl with rfl | hl
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hbm)
      · exact List.mem_cons_of_mem _ (hW.tgt c hc l hl)
  · intro pre b' post hb'
    rw [harg]
    rw [hblk] at hb'
    cases pre with
    | nil =>
      cases hb'
      refine ⟨fun opre o opost ho => by simp at ho, fun s hs => ?_⟩
      refine names_mono (A := loopArgs b.args) (fun p hp => ?_) hs
      exact List.mem_append_left _ hp
    | cons a pre =>
      have hb2 := (List.cons.inj hb').2
      obtain rfl := (List.cons.inj hb').1
      obtain ⟨l1, l2, h1, rfl, h3⟩ := List.map_eq_append_iff.1 hb2
      obtain ⟨c, l3, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h3
      have hc : c ∈ f.blocks := by rw [h1]; simp
      obtain ⟨o1, o2⟩ := FnG.ordF h l1 c l3 h1
      have hA : ∀ s ∈ bReads (loopBlock f.name b.label f.blocks c), ∀ opre, s ∈ (opsG (blksG (argsG f.blocks) l1) opre).map (·.1) →
          s ∈ (opsG (blksG (loopArgs b.args ++ argsG f.blocks)
            ({ label := loopStart, args := loopArgs b.args, ops := #[], term := .br b.label (loopArgs b.args) } ::
              l1.map (loopBlock f.name b.label f.blocks))) opre).map (·.1) := by
        intro s hs opre hm
        obtain ⟨p, h4, h5⟩ := List.mem_map.1 hm
        refine List.mem_map.2 ⟨p, mem_opsG.2 ((mem_opsG.1 h4).imp (fun h4 => ?_) id), h5⟩
        rw [mem_blksG]
        rcases mem_blksG.1 h4 with h6 | ⟨d, hd, h6⟩
        · exact .inl (List.mem_append_right _ h6)
        · have hd' : d ∈ f.blocks := by rw [h1]; simp [hd]
          rcases List.mem_append.1 (hstay c hc s hs d hd' p (List.mem_append_right _ h6) h5) with h7 | h7
          · rw [loopBlock_args] at h7
            exact .inl (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd', h7⟩))
          · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hd), h7⟩
      have hr1 : ∀ o ∈ (loopBlock f.name b.label f.blocks c).ops.toList, ∀ s ∈ opReads o, s ∈ bReads (loopBlock f.name b.label f.blocks c) :=
        fun o ho s hs => List.mem_append_left _ (List.mem_flatMap.2 ⟨o, ho, hs⟩)
      have hr2 : ∀ s ∈ termReads (loopBlock f.name b.label f.blocks c).term, s ∈ bReads (loopBlock f.name b.label f.blocks c) :=
        fun s hs => List.mem_append_right _ hs
      generalize hc' : loopBlock f.name b.label f.blocks c = c' at hA hr1 hr2
      unfold loopBlock at hc'
      split at hc'
      · rename_i args ha
        obtain ⟨pre', r, ty, h4, h5, -⟩ := tailArgs_some ha
        have h6 : c'.ops.toList = pre' := by rw [← hc', ← h5]
        have h7 : c'.term = .br b.label args := by rw [← hc']
        refine ⟨fun opre o opost ho s hs => hA s (hr1 o (by rw [ho]; simp) s hs) opre (o1 opre o (opost ++ [.call r ty f.name args]) ?_ s hs),
          fun s hs => hA s (hr2 s hs) _ ?_⟩
        · rw [h4, ← h6, ho]; simp
        · rw [h6]
          rw [h7] at hs
          exact o1 pre' _ List.nil h4 s hs
      · subst hc'
        exact ⟨fun opre o opost ho s hs => hA s (hr1 o (by rw [ho]; simp) s hs) opre (o1 opre o opost ho s hs), fun s hs => hA s (hr2 s hs) _ (o2 s hs)⟩
  · rw [hgam, List.map_append, List.nodup_append]
    have h1 := flat_sub (g := loopBlock f.name b.label f.blocks) (fun _ => loopBlock_bDef_sub) f.blocks
    refine ⟨loopArgs_nodup b.args, h.nodup.sublist (h1.map _), fun x hx y hy hxy => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    have := h.defN _ (h1.subset hq)
    rw [← hxy, loopArgs_ls hx] at this; cases this

/-! ## The inline path of `pg_dec` -/

/-- **The blocks of a split keep the order and the types.** -/
theorem splitDec_blksP {all : List MBlock} {term : MTerm} : ∀ (ops : List MOp) (k : Nat) (lbl : String) (args : List MArg) (acc : List MOp) (A : Av),
    (∀ q ∈ (splitDec term k lbl args acc ops).2, q ∈ all) → opsP (labP all) term (acc.reverse ++ ops) A →
      blksP (labP all) (splitDec term k lbl args acc ops).2 A ∧ opsG A (acc.reverse ++ ops) ⊆ blksG A (splitDec term k lbl args acc ops).2
  | [], k, lbl, args, acc, A, _, h => by
    rw [splitDec_nil]
    rw [List.append_nil] at h ⊢
    exact ⟨⟨by simpa [mkBlock] using h, trivial⟩, by simp [blksG, mkBlock]⟩
  | o :: rest, k, lbl, args, acc, A, hq, h => by
    cases ho : isDecCall o with
    | false =>
      rw [splitDec_cons_other term k lbl args acc ho] at hq ⊢
      have := splitDec_blksP rest k lbl args (o :: acc) A hq (by simpa using h)
      simpa using this
    | true =>
      obtain ⟨r, p, rfl⟩ := isDecCall_eq ho
      rw [splitDec_cons_dec] at hq ⊢
      obtain ⟨h1, h2, h3⟩ := opsP_append.1 h
      have hp : (p, .ptr) ∈ opsG A acc.reverse := h2 _ (List.mem_singleton.2 rfl)
      simp only [List.mem_cons] at hq
      have l1 : labP all (decPre k ++ "obj") [] := ⟨_, hq _ (.inr (.inl rfl)), rfl, rfl⟩
      have l2 : labP all (decPre k ++ "decr") [] := ⟨_, hq _ (.inr (.inr (.inl rfl))), rfl, rfl⟩
      have l3 : labP all (decPre k ++ "low") [] := ⟨_, hq _ (.inr (.inr (.inr (.inl rfl)))), rfl, rfl⟩
      have l4 : labP all (decPre k ++ "slow") [] := ⟨_, hq _ (.inr (.inr (.inr (.inr (.inl rfl))))), rfl, rfl⟩
      have l5 : labP all (decPre k ++ "done") [] := by
        obtain ⟨q, qs, h4, h5, h6⟩ := splitDec_head term (k + 1) (decPre k ++ "done") [] [] rest
        exact ⟨q, hq q (.inr (.inr (.inr (.inr (.inr (by rw [h4]; simp)))))), h5, by rw [h6]; rfl⟩
      -- the names after each block
      generalize hA1 : opsG A acc.reverse = A1 at *
      have e0 : opsG A (acc.reverse ++ decTest (decPre k) p) = opsG A1 (decTest (decPre k) p) := by rw [opsG_append, hA1]
      generalize hA2 : opsG A1 (decTest (decPre k) p) = A2 at *
      have s1 : A1 ⊆ A2 := fun x hx => hA2 ▸ mem_opsG.2 (.inl hx)
      generalize hA3 : opsG A2 (decObjB (decPre k) p).ops.toList = A3
      have s2 : A2 ⊆ A3 := fun x hx => hA3 ▸ mem_opsG.2 (.inl hx)
      have m1 : (decPre k ++ "rc", MTy.i 32) ∈ A3 := by rw [← hA3]; simp [mem_opsG, decObjB, mkBlock, opDef]
      have m2 : (decPre k ++ "o32", MTy.i 32) ∈ A3 := by rw [← hA3]; simp [mem_opsG, decObjB, mkBlock, opDef]
      generalize hA4 : opsG A3 (decDecrB (decPre k) p).ops.toList = A4
      have s3 : A3 ⊆ A4 := fun x hx => hA4 ▸ mem_opsG.2 (.inl hx)
      generalize hA5 : opsG A4 (decLowB (decPre k)).ops.toList = A5
      have s4 : A4 ⊆ A5 := fun x hx => hA5 ▸ mem_opsG.2 (.inl hx)
      generalize hA6 : opsG A5 (decSlowB (decPre k) r p).ops.toList = A6
      have s5 : A5 ⊆ A6 := fun x hx => hA6 ▸ mem_opsG.2 (.inl hx)
      have s6 : opG A1 (.call r .ptr "pg_dec" [(p, .ptr)]) ⊆ A6 := fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · rw [← hA6]; exact mem_opsG.2 (.inr (by simpa [decSlowB, mkBlock, opDef] using hx))
        · exact s5 (s4 (s3 (s2 (s1 hx))))
      obtain ⟨i1, i2⟩ := splitDec_blksP rest (k + 1) (decPre k ++ "done") [] [] A6
        (fun q h => hq q (.inr (.inr (.inr (.inr (.inr h)))))) (h3.mono (fun _ _ _ h => h) s6)
      have hG : ∀ tl, blksG A (mkBlock lbl args (acc.reverse ++ decTest (decPre k) p)
            (.condBr (decPre k ++ "s") (decPre k ++ "done") [] (decPre k ++ "obj") []) ::
          decObjB (decPre k) p :: decDecrB (decPre k) p :: decLowB (decPre k) :: decSlowB (decPre k) r p :: tl) = blksG A6 tl := fun tl => by
        show blksG (opsG (opsG (opsG (opsG (opsG A _) _) _) _) _) tl = _
        rw [show (mkBlock lbl args (acc.reverse ++ decTest (decPre k) p)
            (.condBr (decPre k ++ "s") (decPre k ++ "done") [] (decPre k ++ "obj") [])).ops.toList = acc.reverse ++ decTest (decPre k) p from by simp [mkBlock],
          e0, hA3, hA4, hA5, hA6]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show opsP _ _ (acc.reverse ++ decTest (decPre k) p).toArray.toList A
        refine opsP_append.2 ⟨h1, ?_⟩
        rw [hA1]
        refine ⟨⟨⟨rfl, rfl⟩, hp⟩, trivial, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ?_, l5, l1⟩ <;> simp [opG, opDef, tmP, mkBlock]
      · show blksP _ (_ :: _) (opsG A (acc.reverse ++ decTest (decPre k) p).toArray.toList)
        rw [show opsG A (acc.reverse ++ decTest (decPre k) p).toArray.toList = A2 from e0]
        refine ⟨⟨s1 hp, trivial, ⟨rfl, ?_, ?_⟩, ?_, l2, l3⟩, ?_⟩
        · simp [opG, opDef]
        · simp [opG, opDef]
        · simp [opG, opDef, tmP, mkBlock, decObjB]
        show blksP _ (_ :: _) (opsG A2 (decObjB (decPre k) p).ops.toList)
        rw [hA3]
        refine ⟨⟨⟨rfl, m1, m2⟩, ⟨?_, ?_⟩, (by simp [tmP, decDecrB, mkBlock]), l5⟩, ?_⟩
        · simp [opG, opDef]
        · exact List.mem_append_right _ (s2 (s1 hp))
        show blksP _ (_ :: _) (opsG A3 (decDecrB (decPre k) p).ops.toList)
        rw [hA4]
        refine ⟨⟨⟨rfl, s3 m1, s3 m2⟩, ?_, l4, l5⟩, ?_⟩
        · simp [tmP, opG, opDef, mkBlock, decLowB]
        show blksP _ (_ :: _) (opsG A4 (decLowB (decPre k)).ops.toList)
        rw [hA5]
        refine ⟨⟨fun a ha => ?_, (by simp [tmP, decSlowB, mkBlock]), l5⟩, ?_⟩
        · rw [List.mem_singleton] at ha; subst ha; exact s4 (s3 (s2 (s1 hp)))
        show blksP _ _ (opsG A5 (decSlowB (decPre k) r p).ops.toList)
        rw [hA6]; exact i1
      · rw [hG, opsG_append, hA1]
        exact fun x hx => i2 (opsG_mono s6 rest hx)

/-- The names of a split: those of the block and new ones. -/
theorem splitDec_names {term : MTerm} : ∀ (ops : List MOp) (k : Nat) (lbl : String) (args : List MArg) (acc : List MOp),
    ∃ N : Av, ((splitDec term k lbl args acc ops).2.flatMap bDef).Perm (args ++ (acc.reverse ++ ops).filterMap opDef ++ N) ∧ (N.map (·.1)).Nodup ∧
      ∀ p ∈ N, Rg k (splitDec term k lbl args acc ops).1 p.1
  | [], k, lbl, args, acc => ⟨List.nil, by rw [splitDec_nil]; simp [bDef, mkBlock], by simp, by simp⟩
  | o :: rest, k, lbl, args, acc => by
    cases ho : isDecCall o with
    | false =>
      rw [splitDec_cons_other term k lbl args acc ho]
      have := splitDec_names (term := term) rest k lbl args (o :: acc)
      simpa using this
    | true =>
      obtain ⟨r, p, rfl⟩ := isDecCall_eq ho
      rw [splitDec_cons_dec]
      obtain ⟨N, h1, h2, h3⟩ := splitDec_names (term := term) rest (k + 1) (decPre k ++ "done") [] []
      have h4 := (splitDec_shape (term := term) rest (k + 1) (decPre k ++ "done") [] []).1
      refine ⟨(pathTy.map fun q => (decPre k ++ q.1, q.2)) ++ N, ?_, ?_, fun q hq => ?_⟩
      · letI : BEq (String × MTy) := instBEqOfDecidableEq
        rw [List.perm_iff_count]
        intro a
        have h5 := h1.count_eq a
        simp only [List.reverse_nil, List.nil_append, List.count_append] at h5
        simp only [List.flatMap_cons, List.count_append, h5, bDef, mkBlock, decObjB, decDecrB, decLowB, decSlowB, decTest, List.filterMap_append,
          List.filterMap_cons, List.filterMap_nil, opDef, pathTy, List.map_cons, List.map_nil, List.count_cons, List.count_nil, List.nil_append]
        omega
      · rw [List.map_append, List.nodup_append]
        refine ⟨?_, h2, fun x hx y hy hxy => ?_⟩
        · have h5 : (pathTy.map (·.1)).Nodup := by decide
          rw [List.map_map, show ((fun x : String × MTy => x.1) ∘ fun q : String × MTy => (decPre k ++ q.1, q.2)) = (decPre k ++ ·) ∘ (·.1) from rfl,
            ← List.map_map]
          exact List.Pairwise.map _ (fun _ _ h => decPre_append_ne h) h5
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
          exact Rg.ne (k := k) (k' := k + 1) ⟨k, u.1, Nat.le_refl _, by omega, rfl⟩ (h3 v hv) (Nat.le_refl _) hxy
      · rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq
          exact ⟨k, u.1, Nat.le_refl _, by dsimp only; omega, rfl⟩
        · exact (h3 q hq).mono (by omega) (Nat.le_refl _)

theorem inl_names : ∀ (bs : List MBlock) (st : Nat × List MBlock), st.1 ≤ (bs.foldl inlStep st).1 ∧
    ∃ N : Av, ((bs.foldl inlStep st).2.flatMap bDef).Perm (st.2.flatMap bDef ++ bs.flatMap bDef ++ N) ∧ (N.map (·.1)).Nodup ∧
      ∀ p ∈ N, Rg st.1 (bs.foldl inlStep st).1 p.1
  | [], st => ⟨Nat.le_refl _, List.nil, by simp, by simp, by simp⟩
  | b :: bs, st => by
    obtain ⟨N, h1, h2, h3⟩ := splitDec_names (term := b.term) b.ops.toList st.1 b.label b.args []
    have h4 := (splitDec_shape (term := b.term) b.ops.toList st.1 b.label b.args []).1
    obtain ⟨g4, N', g1, g2, g3⟩ := inl_names bs (inlStep st b)
    refine ⟨Nat.le_trans h4 g4, N ++ N', ?_, ?_, fun q hq => ?_⟩
    · letI : BEq (String × MTy) := instBEqOfDecidableEq
      rw [List.perm_iff_count]
      intro a
      have h5 := h1.count_eq a
      have g5 := g1.count_eq a
      simp only [inlStep, List.flatMap_append, List.count_append, List.reverse_nil, List.nil_append] at h5 g5
      simp only [List.foldl_cons, inlStep, List.flatMap_cons, List.count_append, bDef] at g5 ⊢
      omega
    · rw [List.map_append, List.nodup_append]
      refine ⟨h2, g2, fun x hx y hy hxy => ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      exact Rg.ne (h3 u hu) (g3 v hv) (Nat.le_refl _) hxy
    · rcases List.mem_append.1 hq with hq | hq
      · exact (h3 q hq).mono (Nat.le_refl _) g4
      · exact (g3 q hq).mono h4 (Nat.le_refl _)

theorem inl_blksP {all : List MBlock} {B : Av} : ∀ (bs : List MBlock) (st : Nat × List MBlock) (A : Av), (∀ q ∈ (bs.foldl inlStep st).2, q ∈ all) →
    blksP (labP all) st.2 B → A ⊆ blksG B st.2 → blksP (labP all) bs A → blksP (labP all) (bs.foldl inlStep st).2 B
  | [], _, _, _, h, _, _ => h
  | b :: bs, st, A, hq, h, hA, hb => by
    have h1 : ∀ q ∈ (splitDec b.term st.1 b.label b.args [] b.ops.toList).2, q ∈ all := fun q h =>
      hq q (foldl_inlStep_mono bs (inlStep st b) q (List.mem_append_right _ h))
    obtain ⟨h2, h3⟩ := splitDec_blksP b.ops.toList st.1 b.label b.args [] (blksG B st.2) h1 (hb.1.mono (fun _ _ _ h => h) hA)
    refine inl_blksP bs (inlStep st b) (opsG A b.ops.toList) hq (blksP_append.2 ⟨h, h2⟩) (fun p hp => ?_) hb.2
    show p ∈ blksG B (st.2 ++ _)
    rw [blksG_append]
    exact h3 (opsG_mono hA _ hp)

/-- **The inline path of `pg_dec` keeps the check.** -/
theorem FnP.inl (h : FnP f) (hI : InlF f) : FnP (inlineDec f) := by
  have hmem := inlineDec_mem f hI.name
  have hP : ∀ l ts, labP f.blocks l ts → labP (inlineDec f).blocks l ts := by
    rintro l ts ⟨b, hb, rfl, rfl⟩
    obtain ⟨k, h1⟩ := hmem b hb
    obtain ⟨q, qs, h2, h3, h4⟩ := splitDec_head b.term k b.label b.args [] b.ops.toList
    exact ⟨q, h1 q (by rw [h2]; simp), h3, by rw [h4]⟩
  have hA : argsG f.blocks ⊆ argsG (inlineDec f).blocks := fun p hp => by
    obtain ⟨b, hb, h0⟩ := List.mem_flatMap.1 hp
    obtain ⟨k, h1⟩ := hmem b hb
    obtain ⟨q, qs, h2, -, h4⟩ := splitDec_head b.term k b.label b.args [] b.ops.toList
    exact List.mem_flatMap.2 ⟨q, h1 q (by rw [h2]; simp), h4 ▸ h0⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := h.entry
    unfold Middle.RouteRR.RcM.entryOK at h1 ⊢
    cases hb : f.blocks with
    | nil => rw [inlineDec_blocks_eq f hI.name, hb]; rfl
    | cons b bs =>
      rw [hb] at h1
      obtain ⟨rest, h3⟩ := inlineDec_head f hI.name hb
      obtain ⟨q, qs, h4, -, h5⟩ := splitDec_head b.term 0 b.label b.args [] b.ops.toList
      rw [h3, h4]
      show decide (q.args.map (·.2) = f.params) = true
      rw [h5]; exact h1
  · rw [inlineDec_blocks_eq f hI.name]
    exact foldl_inl_nodup f.blocks (0, []) (by simp) (by simp) h.labs fun b hb => ⟨hI.labN b hb, by simp⟩
  · obtain ⟨-, N, h1, h2, h3⟩ := inl_names f.blocks (0, [])
    rw [gam_eq, inlineDec_blocks_eq f hI.name]
    refine ((h1.map (·.1)).nodup_iff).2 ?_
    simp only [List.flatMap_nil, List.nil_append]
    rw [List.map_append, List.nodup_append]
    refine ⟨h.names, h2, fun x hx y hy hxy => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
    have h4 := hI.names u hu
    rw [hxy, freshB_of (h3 v hv).fresh] at h4; cases h4
  · have hq : ∀ q ∈ (f.blocks.foldl inlStep (0, [])).2, q ∈ (inlineDec f).blocks := fun q hq => by rw [inlineDec_blocks_eq f hI.name]; exact hq
    have := inl_blksP (B := argsG (inlineDec f).blocks) f.blocks (0, []) (argsG f.blocks) hq trivial hA (h.blks.mono (fun _ _ l _ ts h => hP l ts h) fun _ h => h)
    rw [← inlineDec_blocks_eq f hI.name] at this
    exact this

end Middle.Inline.Accept
