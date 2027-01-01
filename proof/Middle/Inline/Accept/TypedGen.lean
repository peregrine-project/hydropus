import Middle.Inline.Accept.TypedOps

/-!
# The generated text is typed

`FnG` (`PureVeir/Proof/Gate`) says that the names of a generated function are distinct and set before their use, and gives types to the arguments of
calls and jumps. The rest is here: each operand of an operation or of a terminator has the type of its use, and each jump goes to a block.

* `TR o o' J A g W Q`: the rule for a piece of the generator. `o` and `o'` say if a block is open before and after it, `J` holds of the labels that later
  code defines, `A` are names that are known, `W` labels that the piece defines, `Q` is what holds of the result and of the names after it.
* `genCode_ty`, **`compileDecl_ty`**: a compiled declaration has `WtF`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure
open PureVeir.Compiler hiding opReads
open PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam)
open PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Gate
open PureVeir.Proof.RcMain.Live.Bor (initK pfT)
open PureVeir.Proof.RcMain.Live.Reu (Sp OSyn JCtx)

namespace Middle.Inline.Accept

variable {ctx : FnCtx} {α β : Type} {o o₁ o' : Bool} {J : String → Prop} {A : Av} {W W₁ W₂ : List String}

/-! ## The rules -/

/-- The label has a block, or it is the label of the open block. -/
def LbAt (o : Bool) (fs : FnState) (l : String) : Prop := l ∈ finS fs ∨ (o = true ∧ l = fs.cur)

/-- The state is typed. -/
structure WT (J : String → Prop) (o : Bool) (fs : FnState) : Prop where
  blk : ∀ b ∈ fs.blocks.toList, (∀ x ∈ b.ops.toList, opP (· ∈ defsS fs) x) ∧ tmP (· ∈ defsS fs) b.term ∧
    ∀ l ∈ termTargets b.term, J l ∨ LbAt o fs l
  ops : ∀ x ∈ fs.ops.toList, opP (· ∈ defsS fs) x
  dead : o = false → Dead fs

/-- **The rule for a piece of the generator.** -/
def TR (ctx : FnCtx) (o o' : Bool) (J : String → Prop) (A : Av) (g : GenM α) (W : List String) (Q : α → Av → Prop) : Prop :=
  ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → WT J o fs → A ⊆ defsS fs →
    WT J o' fs' ∧ defsS fs ⊆ defsS fs' ∧ (∀ l, LbAt o fs l → LbAt o' fs' l) ∧ (∀ l ∈ W, LbAt o' fs' l) ∧ Q a (defsS fs')

theorem TR.pure {a : α} {Q : α → Av → Prop} (h : ∀ A', A ⊆ A' → Q a A') : TR ctx o o J A (Pure.pure a : GenM α) [] Q := by
  intro fs ms b fs' ms' hr hi hA
  rw [pure_run] at hr; cases hr
  exact ⟨hi, fun _ h => h, fun _ h => h, (fun _ h => by cases h), h _ hA⟩

theorem TR.bind {g : GenM α} {k : α → GenM β} {Q : α → Av → Prop} {R : β → Av → Prop} (hg : TR ctx o o₁ J A g W₁ Q)
    (hk : ∀ a A', A ⊆ A' → Q a A' → TR ctx o₁ o' J A' (k a) W₂ R) : TR ctx o o' J A (g >>= k) (W₁ ++ W₂) R := by
  intro fs ms b fs' ms' hr hi hA
  obtain ⟨a, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  obtain ⟨i1, s1, l1, w1, q1⟩ := hg _ _ _ _ _ h1 hi hA
  obtain ⟨i2, s2, l2, w2, q2⟩ := hk a _ (fun _ h => s1 (hA h)) q1 _ _ _ _ _ h2 i1 fun _ h => h
  exact ⟨i2, fun _ h => s2 (s1 h), fun l h => l2 l (l1 l h), fun l h => (List.mem_append.1 h).elim (fun h => l2 l (w1 l h)) (w2 l), q2⟩

theorem TR.imp {g : GenM α} {Q R : α → Av → Prop} (hg : TR ctx o o' J A g W Q) (hW : W₁ ⊆ W) (h : ∀ a A', Q a A' → R a A') :
    TR ctx o o' J A g W₁ R := by
  intro fs ms b fs' ms' hr hi hA
  obtain ⟨i1, s1, l1, w1, q1⟩ := hg _ _ _ _ _ hr hi hA
  exact ⟨i1, s1, l1, fun l h => w1 l (hW h), h _ _ q1⟩

theorem TR.wk {A' : Av} {g : GenM α} {Q : α → Av → Prop} (hg : TR ctx o o' J A g W Q) (h : A ⊆ A') : TR ctx o o' J A' g W Q :=
  fun fs ms b fs' ms' hr hi hA => hg fs ms b fs' ms' hr hi fun _ h1 => hA (h h1)

theorem TR.of_run_eq {g g' : GenM α} {Q : α → Av → Prop} (he : g ctx = g' ctx) (h : TR ctx o o' J A g' W Q) : TR ctx o o' J A g W Q := by
  unfold TR; rw [he]; exact h

/-- A generator that changes nothing. -/
theorem TR.det {g : GenM α} {a : α} {Q : α → Av → Prop} (hg : ∀ fs ms, g ctx fs ms = .ok ((a, fs), ms)) (h : ∀ A', A ⊆ A' → Q a A') :
    TR ctx o o J A g [] Q := by
  intro fs ms b fs' ms' hr hi hA
  rw [hg] at hr; cases hr
  exact ⟨hi, fun _ h => h, fun _ h => h, (fun _ h => by cases h), h _ hA⟩

theorem TR.modifyMod (f : ModState → ModState) : TR ctx o o J A (modifyThe ModState f : GenM Unit) [] fun _ _ => True := by
  intro fs ms b fs' ms' hr hi hA
  cases hr
  exact ⟨hi, fun _ h => h, fun _ h => h, (fun _ h => by cases h), trivial⟩

theorem WT.imp {J' : String → Prop} {fs : FnState} (h : WT J o fs) (hJ : ∀ l, J l → J' l ∨ LbAt o fs l) : WT J' o fs :=
  ⟨fun b hb => ⟨(h.blk b hb).1, (h.blk b hb).2.1, fun l hl => ((h.blk b hb).2.2 l hl).elim (hJ l) .inr⟩, h.ops, h.dead⟩

/-- New labels, which the code after it defines. -/
theorem TR.labs {g : GenM α} {k : α → GenM β} {P : Nat → α → Nat → Prop} {N : α → List String} {R : β → Av → Prop} (hg : CountG ctx g P)
    (hk : ∀ n a n', P n a n' → TR ctx o o' (fun l => l ∈ N a ∨ J l) A (k a) W R) (hN : ∀ n a n', P n a n' → N a ⊆ W) :
    TR ctx o o' J A (g >>= k) W R := by
  intro fs ms b fs' ms' hr hi hA
  obtain ⟨a, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  obtain ⟨-, e1, p1⟩ := hg _ _ _ _ _ h1
  rw [e1] at h2
  obtain ⟨i2, s2, l2, w2, q2⟩ := hk _ _ _ p1 { fs with next := fs1.next } _ _ _ _ h2
    ⟨fun b hb => ⟨(hi.blk b hb).1, (hi.blk b hb).2.1, fun l hl => ((hi.blk b hb).2.2 l hl).imp .inr id⟩, hi.ops, hi.dead⟩ hA
  exact ⟨i2.imp fun l h => h.elim (fun h => .inr (w2 l (hN _ _ _ p1 h))) .inl, s2, l2, w2, q2⟩

/-- A generator that only counts. -/
theorem TR.count {g : GenM α} {P : Nat → α → Nat → Prop} (hg : CountG ctx g P) : TR ctx o o J A g [] fun a _ => ∃ n n', P n a n' := by
  intro fs ms b fs' ms' hr hi hA
  obtain ⟨-, e1, p1⟩ := hg _ _ _ _ _ hr
  rw [e1]
  exact ⟨⟨hi.blk, hi.ops, hi.dead⟩, fun _ h => h, fun _ h => h, (fun _ h => by cases h), _, _, p1⟩

theorem TR.fresh (p : String) : TR ctx o o J A (PureVeir.Compiler.fresh p) [] fun _ _ => True := by
  intro fs ms b fs' ms' hr hi hA
  cases hr
  exact ⟨⟨hi.blk, hi.ops, hi.dead⟩, fun _ h => h, fun _ h => h, (fun _ h => by cases h), trivial⟩

theorem defsS_push {fs : FnState} {x : MOp} : defsS { fs with ops := fs.ops.push x } = defsS fs ++ (opDef x).toList := by
  unfold defsS
  simp only [Array.toList_push, List.filterMap_append, List.append_assoc]
  congr 3

/-- An operation. -/
theorem TR.emit {x : MOp} (hx : opP (· ∈ A) x) : TR ctx true true J A (PureVeir.Compiler.emit x) [] fun _ A' => (opDef x).toList ⊆ A' := by
  intro fs ms b fs' ms' hr hi hA
  cases hr
  have h1 : defsS fs ⊆ defsS { fs with ops := fs.ops.push x } := by rw [defsS_push]; exact List.subset_append_left _ _
  refine ⟨⟨fun b hb => ⟨fun y hy => ((hi.blk b hb).1 y hy).mono h1, (hi.blk b hb).2.1.mono h1, (hi.blk b hb).2.2⟩, fun y hy => ?_, (by simp)⟩,
    h1, fun _ h => h, (fun _ h => by cases h), ?_⟩
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact (hi.ops y hy).mono h1
    · exact hx.mono fun _ h => h1 (hA h)
  · show _ ⊆ defsS { fs with ops := fs.ops.push x }
    rw [defsS_push]; exact List.subset_append_right _ _

/-- The end of a block. -/
theorem TR.term {t : MTerm} (ht : tmP (· ∈ A) t) (hJ : ∀ l ∈ termTargets t, J l) :
    TR ctx true false J A (PureVeir.Compiler.terminate t) [] fun _ _ => True := by
  intro fs ms b fs' ms' hr hi hA
  rw [terminate_run] at hr; cases hr
  have e1 : defsS { fs with
      blocks := fs.blocks.push ({ label := fs.cur, args := fs.curArgs, ops := fs.ops, term := t } : MBlock),
      ops := #[], cur := "dead", curArgs := [] } = defsS fs := by
    simp [defsS, bDef]
  have e2 : ∀ l, LbAt true fs l → LbAt false { fs with
      blocks := fs.blocks.push ({ label := fs.cur, args := fs.curArgs, ops := fs.ops, term := t } : MBlock),
      ops := #[], cur := "dead", curArgs := [] } l := by
    intro l h
    refine .inl ?_
    simp only [finS, Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
    exact h.imp id And.right
  refine ⟨⟨fun b hb => ?_, (fun y hy => by simp at hy), fun _ => ⟨rfl, rfl⟩⟩, by rw [e1], e2, (fun _ h => by cases h), trivial⟩
  rw [e1]
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
  rcases hb with hb | rfl
  · exact ⟨(hi.blk b hb).1, (hi.blk b hb).2.1, fun l hl => ((hi.blk b hb).2.2 l hl).imp id (e2 l)⟩
  · exact ⟨hi.ops, ht.mono hA, fun l hl => .inl (hJ l hl)⟩

/-- The start of a block. -/
theorem TR.start (l : String) (args : List MArg) : TR ctx false true J A (PureVeir.Compiler.startBlock l args) [l] fun _ A' => args ⊆ A' := by
  intro fs ms b fs' ms' hr hi hA
  rw [startBlock_run] at hr; cases hr
  obtain ⟨d1, d2⟩ := hi.dead rfl
  have e1 : defsS { fs with cur := l, curArgs := args, ops := #[] } = defsS fs ++ args := by simp [defsS, d1, d2]
  have h1 : defsS fs ⊆ defsS { fs with cur := l, curArgs := args, ops := #[] } := by rw [e1]; exact List.subset_append_left _ _
  have e2 : ∀ x, LbAt false fs x → LbAt true { fs with cur := l, curArgs := args, ops := #[] } x := fun x h => h.imp id fun h => by cases h.1
  refine ⟨⟨fun b hb => ⟨fun y hy => ((hi.blk b hb).1 y hy).mono h1, (hi.blk b hb).2.1.mono h1, fun x hx => ((hi.blk b hb).2.2 x hx).imp id (e2 x)⟩,
    (fun y hy => by simp at hy), (by simp)⟩, h1, e2, fun x hx => .inr ⟨rfl, List.mem_singleton.1 hx⟩, ?_⟩
  show args ⊆ defsS { fs with cur := l, curArgs := args, ops := #[] }
  rw [e1]; exact List.subset_append_right _ _

/-- Every element of a list. -/
theorem TR.mapM {f : α → GenM β} {Q : α → β → Av → Prop} (hm : ∀ a b A' A'', A' ⊆ A'' → Q a b A' → Q a b A'') :
    ∀ (l : List α) {A : Av}, (∀ a ∈ l, ∀ A', A ⊆ A' → TR ctx o o J A' (f a) [] (Q a)) →
      TR ctx o o J A (l.mapM f) [] fun bs A' => All2 (fun a b => Q a b A') l bs
  | [], _, _ => by rw [List.mapM_nil]; exact TR.pure fun _ _ => .nil
  | a :: l, A, h => by
    rw [List.mapM_cons]
    refine TR.bind (W₁ := []) (h a (by simp) A fun _ h => h) fun b A1 h1 q1 => ?_
    refine TR.bind (W₁ := []) (TR.mapM hm l fun c hc A' hA' => h c (by simp [hc]) A' fun _ hx => hA' (h1 hx)) fun bs A2 h2 q2 => ?_
    exact TR.pure fun A3 h3 => .cons (hm _ _ _ _ (fun _ h => h3 (h2 h)) q1) (q2.imp fun _ _ h => hm _ _ _ _ h3 h)

theorem TR.forL {f : α → PUnit → GenM (ForInStep PUnit)} : ∀ (l : List α) {A : Av},
    (∀ a ∈ l, ∀ A', A ⊆ A' → TR ctx o o J A' (f a PUnit.unit) [] fun _ _ => True) → TR ctx o o J A (forIn l PUnit.unit f) [] fun _ _ => True
  | [], _, _ => by rw [List.forIn_nil]; exact TR.pure fun _ _ => trivial
  | a :: l, A, h => by
    rw [List.forIn_cons]
    refine TR.bind (W₁ := []) (h a (by simp) A fun _ h => h) fun r A1 h1 _ => ?_
    cases r with
    | done b => exact TR.pure fun _ _ => trivial
    | yield b => exact TR.forL l fun c hc A' hA' => h c (by simp [hc]) A' fun _ hx => hA' (h1 hx)

theorem TR.forRange {n : Nat} {f : (k : Nat) → k ∈ [0:n] → PUnit → GenM (ForInStep PUnit)}
    (hf : ∀ k (hk : k ∈ [0:n]), ∀ A', A ⊆ A' → TR ctx o o J A' (f k hk PUnit.unit) [] fun _ _ => True) :
    TR ctx o o J A (forIn' [0:n] PUnit.unit f) [] fun _ _ => True := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  suffices h : ∀ (len s : Nat) (A : Av) (g : (k : Nat) → k ∈ List.range' s len → PUnit → GenM (ForInStep PUnit)),
      (∀ k (hk : k ∈ List.range' s len), ∀ A', A ⊆ A' → TR ctx o o J A' (g k hk PUnit.unit) [] fun _ _ => True) →
      TR ctx o o J A (forIn' (List.range' s len) PUnit.unit g) [] fun _ _ => True from
    h _ _ _ _ fun k hk => hf k _
  intro len
  induction len with
  | zero => intro s A g _; simp only [List.range'_zero, List.forIn'_nil]; exact TR.pure fun _ _ => trivial
  | succ len ih =>
    intro s A g hg
    simp only [List.range'_succ, List.forIn'_cons]
    refine TR.bind (W₁ := []) (hg s (by simp) A fun _ h => h) fun r A1 h1 _ => ?_
    cases r with
    | done b => exact TR.pure fun _ _ => trivial
    | yield b =>
      cases b
      exact ih (s + 1) _ _ fun k hk A' hA' =>
        hg k (by simp only [List.mem_range'_1] at hk ⊢; omega) A' fun _ hx => hA' (h1 hx)

/-! ## Straight code -/

variable {Q : β → Av → Prop}

/-- An operation with a new result, and the code after it. -/
theorem TR.opk {p : String} {f : String → MOp} {t : MTy} (hd : ∀ r, opDef (f r) = some (r, t)) (ho : ∀ r, opP (· ∈ A) (f r)) {k : String → GenM β}
    (hk : ∀ r A', A ⊆ A' → (r, t) ∈ A' → TR ctx true o' J A' (k r) W Q) :
    TR ctx true o' J A (PureVeir.Compiler.fresh p >>= fun r => PureVeir.Compiler.emit (f r) >>= fun _ => k r) W Q :=
  TR.bind (W₁ := []) (TR.fresh p) fun r _ s1 _ => TR.bind (W₁ := []) (TR.emit ((ho r).mono s1)) fun _ A2 s2 h2 =>
    hk r A2 (fun _ h => s2 (s1 h)) (h2 (by rw [hd]; simp))

theorem tr_constI (w : Nat) (v : Int) : TR ctx true true J A (constI w v) [] fun r A' => (r, .i w) ∈ A' := by
  unfold PureVeir.Compiler.constI
  exact TR.opk (f := fun r => .const r (.i w) v) (fun _ => rfl) (fun _ => trivial) fun r A' _ h => TR.pure fun _ h1 => h1 h

theorem tr_boxConst (k : Nat) : TR ctx true true J A (boxConst k) [] fun r A' => (r, .ptr) ∈ A' := by
  unfold PureVeir.Compiler.boxConst
  refine TR.bind (W₁ := []) (tr_constI _ _) fun c A1 _ h1 => ?_
  exact TR.opk (f := fun r => .cast r "inttoptr" (.i 64) .ptr c) (fun _ => rfl) (fun _ => ⟨⟨rfl, rfl⟩, h1⟩) fun r A' _ h => TR.pure fun _ h1 => h1 h

theorem tr_at {p : String} (hp : (p, .ptr) ∈ A) (off : Nat) : TR ctx true true J A (at_ p off) [] fun r A' => (r, .ptr) ∈ A' := by
  unfold PureVeir.Compiler.at_
  split
  · exact TR.pure fun _ h => h hp
  · exact TR.opk (f := fun r => .gep r p off) (fun _ => rfl) (fun _ => hp) fun r A' _ h => TR.pure fun _ h1 => h1 h

theorem tr_loadAt (ty : MTy) {p : String} (hp : (p, .ptr) ∈ A) (off : Nat) : TR ctx true true J A (loadAt ty p off) [] fun r A' => (r, ty) ∈ A' := by
  unfold PureVeir.Compiler.loadAt
  refine TR.bind (W₁ := []) (tr_at hp _) fun q A1 _ h1 => ?_
  exact TR.opk (f := fun r => .load r ty q) (fun _ => rfl) (fun _ => h1) fun r A' _ h => TR.pure fun _ h1 => h1 h

theorem TR.store {v p : String} {ty : MTy} (hv : (v, ty) ∈ A) (hp : (p, .ptr) ∈ A) :
    TR ctx true true J A (PureVeir.Compiler.emit (.store v ty p)) [] fun _ _ => True := (TR.emit (x := .store v ty p) ⟨hv, hp⟩).imp (fun _ h => h) fun _ _ _ => trivial

theorem tr_storeAt {v p : String} {ty : MTy} (hv : (v, ty) ∈ A) (hp : (p, .ptr) ∈ A) (off : Nat) :
    TR ctx true true J A (storeAt v ty p off) [] fun _ _ => True := by
  unfold PureVeir.Compiler.storeAt
  exact TR.bind (W₁ := []) (tr_at hp _) fun q A1 h h1 => TR.store (h hv) h1

theorem tr_allocObj (bytes tag other : Nat) : TR ctx true true J A (allocObj bytes tag other) [] fun r A' => (r, .ptr) ∈ A' := by
  unfold PureVeir.Compiler.allocObj
  refine TR.bind (W₁ := []) (tr_constI _ _) fun n A1 _ h1 => ?_
  refine TR.opk (f := fun p => .call p .ptr "pg_alloc" [(n, .i 64)]) (fun _ => rfl) (fun _ a ha => by rw [List.mem_singleton] at ha; exact ha ▸ h1)
    fun p A2 _ h2 => ?_
  refine TR.bind (W₁ := []) (tr_constI _ _) fun h A3 s3 h3 => ?_
  exact TR.bind (W₁ := []) (TR.store h3 (s3 h2)) fun _ A4 s4 _ => TR.pure fun _ s5 => s5 (s4 (s3 h2))

/-! ## Values -/

variable {Pg : IProg} {F : Name → List Bool} {Cs Bs : List Name} {sp : Name → Option Sp} {Γ : TEnv} {env : PureVeir.Compiler.Env}

theorem tr_argA (h : EnvA Γ env A) {x : FVarId} {t : RTy} (hx : Γ.find x = some t) :
    TR ctx o o J A (argAs env (.fvar x) t) [] fun r A' => (r, t.mty) ∈ A' := by
  obtain ⟨s, h1, h2⟩ := h.var hx
  unfold PureVeir.Compiler.argAs argOf
  rw [h2, pure_bind]
  dsimp only
  rw [coerce_self]
  exact TR.pure fun _ h3 => h3 h1

theorem all2_right {R : α → β → Prop} {P : β → Prop} {l : List α} {bs : List β} (h : All2 R l bs) (hP : ∀ a b, R a b → P b) : ∀ b ∈ bs, P b := by
  induction h with
  | nil => exact fun _ h => by cases h
  | cons h1 _ ih => exact fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ hP _ _ h1) (ih b)

theorem tr_fap (hQ : ∀ f, ctx.prog.decl? f = Pg.decl? f) (hE : EnvA Γ env A) {f : Name} {args : Array (Arg .impure)} {d : Decl .impure}
    {xs : List FVarId} {ps : List RTy} {rt : RTy} (hs : FSig Pg f d ps rt) (ha : args.toList = xs.map Arg.fvar) (hx : xs.map Γ.find = ps.map some) :
    TR ctx true true J A (genLet env (.fap f args) rt) [] fun r A' => (r, rt.mty) ∈ A' := by
  have hl : ps.length = args.size := by
    have h1 := congrArg List.length ha
    have h2 := congrArg List.length hx
    simp only [Array.length_toList, List.length_map] at h1 h2
    omega
  simp only [genLet]
  refine TR.bind (W₁ := []) (TR.det (Q := fun a _ => a = (ps, rt)) (sigOf_ok hQ hs) fun _ _ => rfl) fun a A0 s0 h0 => ?_
  subst h0
  simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false, coerce_self]
  refine TR.bind (W₁ := []) (TR.mapM (Q := fun (_ : Arg .impure × RTy) (v : MArg) A' => v ∈ A') (fun _ _ _ _ h h1 => h h1)
    _ fun p hp A' hA' => ?_) fun vs A1 s1 h1 => ?_
  · obtain ⟨i, hi, hp⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip] at hp
    simp only [List.length_zip] at hi
    obtain ⟨a, t⟩ := p
    obtain ⟨h1, h2⟩ := Prod.mk.inj hp
    have h3 : i < xs.length := by have := congrArg List.length hx; simp only [List.length_map] at this; omega
    have h4 : a = .fvar xs[i] := by rw [← h1]; simp only [ha, List.getElem_map]
    have h5 : Γ.find xs[i] = some t := by
      have := congrArg (·[i]?) hx
      simp only [List.getElem?_map, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem (show i < ps.length by omega),
        Option.map_some, Option.some.injEq] at this
      rw [this, h2]
    dsimp only
    rw [h4]
    exact TR.bind (W₁ := []) (tr_argA ((hE.mono s0).mono hA') h5) fun _ _ _ h => TR.pure fun _ h1 => h1 h
  · refine TR.bind (W₁ := []) (TR.modifyMod _) fun _ A2 s2 _ => ?_
    exact TR.opk (f := fun x => .call x rt.mty (mangle (nameStr f)) vs) (fun _ => rfl) (fun _ a ha => s2 (all2_right (P := (· ∈ A1)) h1 (fun _ _ h => h) a ha))
      fun r A' _ h => TR.pure fun _ h1 => h1 h

theorem tr_argsA {args : Array (Arg .impure)} {xs : List FVarId} (hE : EnvA Γ env A) (ha : args.toList = xs.map Arg.fvar)
    (hx : ∀ x ∈ xs, Γ.find x = some .obj) : ∀ a ∈ args.toList, ∀ A', A ⊆ A' →
      TR ctx o o J A' (argAs env a .obj) [] fun r A'' => (r, .ptr) ∈ A'' := by
  intro a h A' hA'
  rw [ha] at h
  obtain ⟨x, h1, rfl⟩ := List.mem_map.1 h
  exact tr_argA (hE.mono hA') (hx x h1)

theorem tr_genLet (hQ : ∀ f, ctx.prog.decl? f = Pg.decl? f) (hN : ctx.applyN = false) (hE : EnvA Γ env A)
    {pf : Name → Option (List Bool)} {v : LetValue .impure} {t : RTy} (h : LetOK Pg pf Cs Bs Γ v t) :
    TR ctx true true J A (genLet env v t) [] fun r A' => (r, t.mty) ∈ A' := by
  cases h with
  | oproj i x hx =>
    obtain ⟨s, h1, h2⟩ := hE.var hx
    simp only [genLet, coerce_self]
    rw [h2, pure_bind]
    exact TR.bind (W₁ := []) (tr_loadAt _ h1 _) fun _ _ _ h => TR.pure fun _ h1 => h1 h
  | ctor ci args xs ha hx hl _ _ hp hu hs =>
    have hsz : args.size = ci.size := by
      have := congrArg List.length ha; simp only [Array.length_toList, List.length_map] at this; omega
    have h0 : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = false := by
      have : (ci.size == 0) = false := by simp; omega
      simp [this]
    simp only [genLet, hsz, bne_self_eq_false, Bool.false_eq_true, ite_false, h0, coerce_self]
    refine TR.bind (W₁ := []) (tr_allocObj _ _ _) fun p A1 s1 h1 => TR.bind (W₁ := []) (TR.forRange fun k hk A2 s2 => ?_) fun _ A3 s3 _ =>
      TR.pure fun _ s4 => s4 (s3 h1)
    exact TR.bind (W₁ := []) (tr_argsA hE ha hx _ (by simp) _ fun _ h => s2 (s1 h)) fun _ _ s5 h5 =>
      TR.bind (W₁ := []) (tr_storeAt h5 (s5 (s2 h1)) _) fun _ _ _ _ => TR.pure fun _ _ => trivial
  | ctor0 ci args ha hz hu hs _ =>
    have hsz : args.size = 0 := by simpa using congrArg List.length ha
    simp only [genLet, hsz, hz, hu, hs, bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.and_self,
      ite_true]
    exact tr_boxConst _
  | erased => exact tr_boxConst 0
  | lit n hn => simp only [genLet, litOf, hn, ite_true]; exact tr_boxConst n
  | slit l n w hl =>
    have hg : genLet env (.lit l) (.u w) = constI w n := by
      cases l <;> simp only [litUInt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;>
        obtain ⟨rfl, rfl⟩ := hl <;> simp [genLet, litOf, coerce]
    rw [hg]; exact tr_constI _ _
  | call f args xs fd ps fl ha hx hs hp hl =>
    refine tr_fap hQ hE (.inl hs) ha ?_
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_map, hx _ (List.getElem_mem _), hp _ (List.getElem_mem _)]
  | prim f args xs ps rt ha _ hx hb hs =>
    exact tr_fap (d := default) hQ hE (.inr hs) ha hx
  | pap g args xs fd ps ha hx _ hs hl =>
    have hsz : ¬ args.size ≥ ps.length := by
      have := congrArg List.length ha; simp only [Array.length_toList, List.length_map] at this; omega
    simp only [genLet]
    refine TR.bind (W₁ := []) (TR.det (Q := fun a _ => a = (ps, .obj)) (sigOf_ok hQ (.inl hs)) fun _ _ => rfl) fun a A0 s0 h0 => ?_
    subst h0
    dsimp only
    rw [ite_eq_right hsz]
    simp only [coerce_self]
    refine TR.bind (W₁ := []) (TR.modifyMod _) fun _ A1 s1 _ => TR.bind (W₁ := []) (TR.modifyMod _) fun _ A2 s2 _ =>
      TR.bind (W₁ := []) (tr_allocObj _ _ _) fun p A3 s3 h3 => ?_
    refine TR.opk (f := fun fn => .addressof fn (mangle (nameStr g) ++ "._clo")) (fun _ => rfl) (fun _ => trivial) fun fn A4 s4 h4 => ?_
    refine TR.bind (W₁ := []) (tr_storeAt h4 (s4 h3) _) fun _ A5 s5 _ => TR.bind (W₁ := []) (tr_constI _ _) fun c A6 s6 h6 =>
      TR.bind (W₁ := []) (tr_storeAt h6 (s6 (s5 (s4 h3))) _) fun _ A7 s7 _ => TR.bind (W₁ := []) (tr_constI _ _) fun c' A8 s8 h8 =>
      TR.bind (W₁ := []) (tr_storeAt h8 (s8 (s7 (s6 (s5 (s4 h3))))) _) fun _ A9 s9 _ =>
      TR.bind (W₁ := []) (TR.forRange fun k hk A' s' => ?_) fun _ A'' s'' _ =>
        TR.pure fun _ s => s (s'' (s9 (s8 (s7 (s6 (s5 (s4 h3)))))))
    have hs9 : A3 ⊆ A9 := fun _ h => s9 (s8 (s7 (s6 (s5 (s4 h)))))
    exact TR.bind (W₁ := []) (tr_argsA hE ha hx _ (by simp) _ fun _ h => s' (hs9 (s3 (s2 (s1 (s0 h)))))) fun _ _ sx hx =>
      TR.bind (W₁ := []) (tr_storeAt hx (sx (s' (hs9 h3))) _) fun _ _ _ _ => TR.pure fun _ _ => trivial
  | app h x hh hx =>
    refine TR.of_run_eq (genLet_fvar hN env h #[.fvar x]) ?_
    obtain ⟨s, h1, h2⟩ := hE.var hh
    rw [h2, pure_bind]
    dsimp only
    simp only [coerce_self, pure_bind]
    simp only [List.forIn_cons, List.forIn_nil, chainStep, bind_assoc, pure_bind]
    refine TR.bind (W₁ := []) (tr_argA hE hx) fun y A1 s1 h3 => ?_
    exact TR.opk (f := fun r => .call r .ptr "pg_apply_1" [(s, .ptr), (y, .ptr)]) (fun _ => rfl)
      (fun _ a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact s1 h1
        · exact h3)
      fun r A' _ h => TR.pure fun _ h1 => h1 h

/-! ## Code -/

/-- The code of a body: it ends its block, and nothing is known of its result. -/
abbrev TC (ctx : FnCtx) (J : String → Prop) (A : Av) (g : GenM α) (W : List String) : Prop := TR ctx true false J A g W fun _ _ => True

theorem tr_varG {k : String × RTy → GenM β} (hE : EnvA Γ env A) {x : FVarId} {t : RTy} (hx : Γ.find x = some t)
    (hk : ∀ s, (s, t.mty) ∈ A → TC ctx J A (k (s, t)) W) : TC ctx J A (env.var x >>= k) W := by
  obtain ⟨s, h1, h2⟩ := hE.var hx
  rw [h2, pure_bind]; exact hk s h1

theorem tr_times {n : Nat} {f : String} {p : String} (hp : (p, .ptr) ∈ A) :
    TR ctx true true J A (forIn [0:n] PUnit.unit fun _ _ => PureVeir.Compiler.fresh "v" >>= fun r =>
      PureVeir.Compiler.emit (.call r .ptr f [(p, .ptr)]) >>= fun _ => Pure.pure (ForInStep.yield PUnit.unit)) [] fun _ _ => True := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine TR.forL _ fun a _ A' hA' => ?_
  exact TR.opk (f := fun r => .call r .ptr f [(p, .ptr)]) (fun _ => rfl) (fun _ a ha => by rw [List.mem_singleton] at ha; exact ha ▸ hA' hp)
    fun _ _ _ _ => TR.pure fun _ _ => trivial

theorem tr_inc (hE : EnvA Γ env A) {x : FVarId} (hx : Γ.find x = some .obj) {n : Nat} {cc pp : Bool} {k : Code .impure} {h : Purity.impure = .impure}
    (hk : ∀ A', A ⊆ A' → TC ctx J A' (genCode env k) W) : TC ctx J A (genCode env (.inc x n cc pp k h)) W := by
  rw [genCode]
  refine tr_varG hE hx fun s hs => ?_
  dsimp only
  rw [ite_eq_left (show (RTy.obj == RTy.obj) = true from rfl)]
  split
  · exact TR.bind (W₁ := []) (tr_constI _ _) fun w A1 s1 h1 => TR.bind (W₁ := []) (TR.store h1 (s1 hs)) fun _ A2 s2 _ => hk _ fun _ h => s2 (s1 h)
  · exact TR.bind (W₁ := []) (tr_times hs) fun _ A1 s1 _ => hk _ s1

theorem tr_dec (hE : EnvA Γ env A) {x : FVarId} (hx : Γ.find x = some .obj) {n : Nat} {cc pp : Bool} {u : Option Nat} {k : Code .impure}
    {h : Purity.impure = .impure} (hk : ∀ A', A ⊆ A' → TC ctx J A' (genCode env k) W) : TC ctx J A (genCode env (.dec x n cc pp u k h)) W := by
  rw [genCode]
  refine tr_varG hE hx fun s hs => ?_
  dsimp only
  rw [ite_eq_left (show (RTy.obj == RTy.obj) = true from rfl)]
  exact TR.bind (W₁ := []) (tr_times hs) fun _ A1 s1 _ => hk _ s1

theorem tr_let (hl : ctx.loop = none) {d : LetDecl .impure} {k : Code .impure} {t : RTy}
    (ht : rtyOf d.type = .ok t) (hv : TR ctx true true J A (genLet env d.value t) [] fun r A' => (r, t.mty) ∈ A')
    (hk : ∀ (r : String) (env' : PureVeir.Compiler.Env) (A' : Av), A ⊆ A' → (r, t.mty) ∈ A' →
      env'.vars = env.vars.insert d.fvarId (r, t) → env'.jps = env.jps → TC ctx J A' (genCode env' k) W) :
    TC ctx J A (genCode env (.let d k)) W := by
  rw [genCode]
  refine TR.bind (W₁ := []) (TR.det (Q := fun a _ => a = ctx) (fun _ _ => rfl) fun _ _ => rfl) fun a A0 s0 h0 => ?_
  subst h0
  simp only [hl]
  split
  · rename_i heq; simp at heq
  · simp only [rty, ht, pure_bind]
    refine TR.bind (W₁ := []) (hv.wk s0) fun r A1 s1 h1 => ?_
    split
    all_goals exact hk r _ _ (fun _ h => s1 (s0 h)) h1 rfl rfl

/-- One new label. -/
theorem TR.lab {p : String} (hp : PfxOK p) {k : String → GenM β} (hk : ∀ l, TR ctx o o' (fun x => x = l ∨ J x) A (k l) (l :: W) Q) :
    TR ctx o o' J A (PureVeir.Compiler.fresh p >>= k) W Q := by
  intro fs ms b fs' ms' hr hi hA
  obtain ⟨l, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  cases h1
  obtain ⟨i2, s2, l2, w2, q2⟩ := hk _ { fs with next := fs.next + 1 } _ _ _ _ h2
    ⟨fun b hb => ⟨(hi.blk b hb).1, (hi.blk b hb).2.1, fun l hl => ((hi.blk b hb).2.2 l hl).imp .inr id⟩, hi.ops, hi.dead⟩ hA
  exact ⟨i2.imp fun x h => h.elim (fun h => .inr (w2 x (h ▸ List.mem_cons_self))) .inl, s2, l2, fun x hx => w2 x (List.mem_cons_of_mem _ hx), q2⟩

/-- The tag of an object. -/
theorem tr_objTag {p : String} (hp : (p, .ptr) ∈ A) {k : String → GenM β}
    (hk : ∀ t A' (J' : String → Prop), (∀ l, J l → J' l) → A ⊆ A' → (t, .i 64) ∈ A' → TC ctx J' A' (k t) W) : TC ctx J A (objTag p >>= k) W := by
  unfold PureVeir.Compiler.objTag
  simp only [bind_assoc, pure_bind]
  refine TR.opk (f := fun r => .cast r "ptrtoint" .ptr (.i 64) p) (fun _ => rfl) (fun _ => ⟨⟨rfl, rfl⟩, hp⟩) fun i A1 s1 h1 =>
    TR.bind (W₁ := []) (tr_constI _ _) fun one A2 s2 h2 => ?_
  refine TR.opk (f := fun r => .binop r "and" (.i 64) i one) (fun _ => rfl) (fun _ => ⟨rfl, s2 h1, h2⟩) fun lo A3 s3 h3 => ?_
  refine TR.opk (f := fun r => .icmp r 0 (.i 64) lo one) (fun _ => rfl) (fun _ => ⟨rfl, h3, s3 h2⟩) fun isS A4 s4 h4 => ?_
  refine TR.lab pfx_sc fun lS => TR.lab pfx_ob fun lO => TR.lab pfx_tag fun lT => ?_
  refine TR.imp (W := [] ++ ([lS] ++ ([] ++ ([lO] ++ ([] ++ ([] ++ ([lT] ++ W))))))) (TR.bind (TR.term (t := .condBr isS lS [] lO []) h4
    fun l hl => ?_) fun _ A5 s5 _ => TR.bind (TR.start lS []) fun _ A6 s6 _ => ?_) (fun x hx => ?_) fun _ _ h => h
  · simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with h | h <;> simp [h]
  rotate_left
  · simp only [List.mem_cons, List.mem_append, List.nil_append] at hx ⊢; tauto
  have k1 : A2 ⊆ A6 := fun _ h => s6 (s5 (s4 (s3 h)))
  refine TR.opk (f := fun r => .binop r "lshr" (.i 64) i one) (fun _ => rfl) (fun _ => ⟨rfl, k1 (s2 h1), k1 h2⟩) fun t1 A7 s7 h7 => ?_
  refine TR.bind (TR.term (t := .br lT [(t1, .i 64)]) (fun a ha => by rw [List.mem_singleton] at ha; exact ha ▸ h7) fun l hl => ?_) fun _ A8 s8 _ =>
    TR.bind (TR.start lO []) fun _ A9 s9 _ => ?_
  · simp only [termTargets, List.mem_singleton] at hl; exact .inl hl
  have k2 : A ⊆ A9 := fun _ h => s9 (s8 (s7 (k1 (s2 (s1 h)))))
  refine TR.bind (W₁ := []) (tr_loadAt _ (k2 hp) _) fun b A10 s10 h10 => ?_
  refine TR.opk (f := fun r => .cast r "zext" (.i 8) (.i 64) b) (fun _ => rfl) (fun _ => ⟨.inl rfl, h10, rfl⟩) fun t2 A11 s11 h11 => ?_
  refine TR.bind (TR.term (t := .br lT [(t2, .i 64)]) (fun a ha => by rw [List.mem_singleton] at ha; exact ha ▸ h11) fun l hl => ?_) fun _ A12 s12 _ =>
    TR.bind (W₁ := []) (TR.fresh _) fun t A13 s13 _ => TR.bind (TR.start lT [(t, .i 64)]) fun _ A14 s14 h14 => ?_
  · simp only [termTargets, List.mem_singleton] at hl; exact .inl hl
  exact hk t _ _ (fun l h => .inr (.inr (.inr h))) (fun _ h => s14 (s13 (s12 (s11 (s10 (k2 h)))))) (h14 List.mem_cons_self)

/-! ## `cases` -/

theorem tr_altLoop {gen : Code .impure → GenM Unit} {cs : Cases .impure}
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size) (A' : Av), A ⊆ A' → TC ctx J A' (gen cs.alts[j].getCode) List.nil) :
    ∀ (E : List (Nat × String × Nat)) {A' : Av}, A ⊆ A' → (∀ e ∈ E, e.2.2 < cs.alts.size) →
      TR ctx false false J A' (forIn E PUnit.unit (altStep gen cs)) (E.map (·.2.1)) fun _ _ => True
  | [], _, _, _ => by rw [List.forIn_nil]; exact TR.pure fun _ _ => trivial
  | (k, l, j) :: E, A', hA, hj => by
    have hj' : j < cs.alts.size := hj (k, l, j) List.mem_cons_self
    rw [List.forIn_cons]
    simp only [altStep, dif_pos hj', bind_assoc, pure_bind]
    refine TR.bind (W₁ := [l]) (TR.start l []) fun _ A1 s1 _ => TR.bind (W₁ := []) (hgen j hj' _ fun _ h => s1 (hA h)) fun _ A2 s2 _ => ?_
    exact tr_altLoop hgen E (fun _ h => s2 (s1 (hA h))) fun e he => hj e (List.mem_cons_of_mem _ he)

theorem tr_casesTail {gen : Code .impure → GenM Unit} {cs : Cases .impure} {tag : String} {w : Nat} (ht : (tag, .i w) ∈ A)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size) (A' : Av) (J' : String → Prop), (∀ l, J l → J' l) → A ⊆ A' → TC ctx J' A' (gen cs.alts[j].getCode) List.nil) :
    TC ctx J A (casesTail gen cs tag w) List.nil := by
  unfold casesTail
  refine TR.imp (W := [] ++ []) ?_ (fun _ h => h) fun _ _ h => h
  intro fs ms b fs' ms' hr hi hA
  obtain ⟨s, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  obtain ⟨-, e1, p1, -⟩ := plan_count cs _ _ _ _ _ h1
  rw [e1] at h2
  have key : TC ctx (fun l => l ∈ s.2.1.toList.map (·.2.1) ∨ J l) A (do
      let ld ← PureVeir.Compiler.fresh "dflt"
      terminate (.switch tag (.i w) ld (s.2.1.toList.map fun (k, l, _) => (k, l)))
      forIn s.2.1 PUnit.unit (altStep gen cs)
      startBlock ld []
      match s.2.2 with
      | some j => if h : j < cs.alts.size then gen cs.alts[j].getCode else Pure.pure ()
      | none => terminate .unreachable) (s.2.1.toList.map (·.2.1)) := by
    refine TR.lab pfx_dflt fun ld => ?_
    refine TR.imp (W := [] ++ (s.2.1.toList.map (·.2.1) ++ ([ld] ++ []))) (TR.bind (TR.term ⟨ht, fun q hq => ?_⟩ fun l hl => ?_) fun _ A1 s1 _ => ?_)
      (fun x hx => ?_) fun _ _ h => h
    · obtain ⟨e, h4, rfl⟩ := List.mem_map.1 hq
      exact hw _ _ (p1.idx e h4).2
    · simp only [termTargets, List.mem_cons, List.map_map] at hl
      exact hl.imp id .inl
    · rw [← Array.forIn_toList]
      refine TR.bind (tr_altLoop (A := A1) (fun j h A' hA' => hgen j h A' _ (fun l h => .inr (.inr h)) fun _ h => hA' (s1 h)) s.2.1.toList (fun _ h => h)
        fun e he => (p1.idx e he).1) fun _ A2 s2 _ => TR.bind (TR.start ld []) fun _ A3 s3 _ => ?_
      split
      · rename_i jd hjd
        have : jd < cs.alts.size := by have := p1.dflt; rw [hjd] at this; exact this.1
        rw [dif_pos this]
        exact hgen jd this _ _ (fun l h => .inr (.inr h)) fun _ h => s3 (s2 (s1 h))
      · exact TR.term trivial fun l hl => by cases hl
    · simp only [List.mem_cons, List.mem_append, List.nil_append, List.append_nil] at hx ⊢; tauto
  obtain ⟨i2, s2, l2, w2, q2⟩ := key { fs with next := fs1.next } _ _ _ _ h2
    ⟨fun b hb => ⟨(hi.blk b hb).1, (hi.blk b hb).2.1, fun l hl => ((hi.blk b hb).2.2 l hl).imp .inr id⟩, hi.ops, hi.dead⟩ hA
  exact ⟨i2.imp fun l h => h.elim (fun h => .inr (w2 l h)) .inl, s2, l2, (fun _ h => by cases h), q2⟩

/-! ## The generator -/

/-- The labels of the join points in scope. -/
def JpsJ (env : PureVeir.Compiler.Env) (J : String → Prop) : Prop :=
  ∀ (j : FVarId) l ps, env.jps[j]? = some (l, ps) → (∀ t ∈ ps, t = RTy.obj) ∧ J l

theorem JpsJ.mono {J' : String → Prop} (h : JpsJ env J) (hJ : ∀ l, J l → J' l) : JpsJ env J' :=
  fun j l ps h1 => ⟨(h j l ps h1).1, hJ l (h j l ps h1).2⟩

theorem tr_initK (hE : EnvA Γ env A) {v : LetValue .impure} {y : FVarId} {k : Code .impure}
    (t : RTy) (hy : Γ.find y = some t) (ht : ∀ w, RC.initHdr v = some w → t = .obj)
    (hk : ∀ A', A ⊆ A' → TC ctx J A' (genCode env k) W) : TC ctx J A (genCode env (initK v y k)) W := by
  unfold initK
  split
  · rename_i w hw; rw [ht w hw] at hy; exact tr_inc hE hy hk
  · exact hk _ fun _ h => h

/-- **The generated code is typed** on code that passes the ownership check. -/
theorem genCode_ty (hQ : ∀ f, ctx.prog.decl? f = Pg.decl? f) (hN : ctx.applyN = false)
    (hl : ctx.loop = none) (hr : ctx.selfRet = .obj) {Y : List FVarId} {K : JCtx} {O V : List FVarId}
    {X : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat} {c : Code .impure} (h : OSyn Pg F Cs Bs sp Y K Γ O V X Z σ δ c) :
    ∀ {A : Av} {J : String → Prop} {env : PureVeir.Compiler.Env}, EnvA Γ env A → JpsJ env J → TC ctx J A (genCode env c) List.nil := by
  induction h with
  | ret K Γ V Z σ δ x hx =>
    intro A J env hE _
    rw [genCode]
    refine tr_varG hE hx fun s hs => ?_
    refine TR.bind (W₁ := []) (TR.det (Q := fun a _ => a = ctx) (fun _ _ => rfl) fun _ _ => rfl) fun a A0 s0 h0 => ?_
    subst h0
    simp only [hr, coerce_self, pure_bind]
    exact TR.term (s0 hs) fun l h => by cases h
  | inc K Γ O V W Z σ δ x N cc pp k hh hx _ _ _ _ ih => intro A J env hE hJ; exact tr_inc hE hx fun A' h => ih (hE.mono h) hJ
  | dec K Γ O O' V W Z σ δ x N cc pp o k hh hx _ _ ih => intro A J env hE hJ; exact tr_dec hE hx fun A' h => ih (hE.mono h) hJ
  | decTok K Γ O V W W' Z σ δ x n cc pp o k hh hx _ _ ih => intro A J env hE hJ; exact tr_dec hE hx fun A' h => ih (hE.mono h) hJ
  | «let» K Γ O V O' V' W Z σ δ a d k t _ hv ht _ _ _ _ _ _ _ _ ih =>
    intro A J env hE hJ
    refine tr_let hl ht (tr_genLet hQ hN hE hv) fun r env' A' hA hr' h1 h2 => ?_
    have hE' : EnvA ((d.fvarId, t) :: _) env' A' := (hE.mono hA).insert h1 hr'
    exact tr_initK hE' t (by rw [TEnv.find_cons]; simp) (initHdr_obj hv) fun A'' h => ih (hE'.mono h) (by unfold JpsJ; rw [h2]; exact hJ)
  | reset K Γ O V O' zs W Z σ δ n M d k f x fd hv _ hs ht hx _ _ _ _ _ _ _ _ _ _ ih =>
    intro A J env hE hJ
    refine tr_let hl ht ?_ fun r env' A' hA hr' h1 h2 => ih ((hE.mono hA).insert h1 hr') (by unfold JpsJ; rw [h2]; exact hJ)
    rw [hv]
    exact tr_fap (xs := [x]) hQ hE (.inl hs) rfl (by simp [hx])
  | reuse K Γ O V O' ys W W' Z σ δ tg n d k f args w fd ps hv _ hs hp hy ha ht hx _ _ _ _ _ _ _ _ _ _ ih =>
    intro A J env hE hJ
    refine tr_let hl ht ?_ fun r env' A' hA hr' h1 h2 => ih ((hE.mono hA).insert h1 hr') (by unfold JpsJ; rw [h2]; exact hJ)
    rw [hv]
    refine tr_fap hQ hE (.inl hs) ha (List.ext_getElem (by simp [hy]) fun i h1 h2 => ?_)
    rw [List.getElem_map, List.getElem_map, hx _ (List.getElem_mem _), hp _ (List.getElem_mem _)]
  | casesO K Γ O V W Z σ δ cs hx _ hw _ ih =>
    intro A J env hE hJ
    rw [genCode_cases]
    refine tr_varG hE hx fun s hs => ?_
    dsimp only
    refine tr_objTag hs fun t A' J' hJ' hA ht => ?_
    exact tr_casesTail ht hw fun j h A2 J2 h2 h3 => ih _ (by simp) (hE.mono fun _ h => h3 (hA h)) (hJ.mono fun l h => h2 l (hJ' l h))
  | casesS K Γ O V W Z σ δ cs w hx hw _ ih =>
    intro A J env hE hJ
    rw [genCode_cases]
    refine tr_varG hE hx fun s hs => ?_
    exact tr_casesTail hs hw fun j h A2 J2 h2 h3 => ih _ (by simp) (hE.mono h3) (hJ.mono h2)
  | jp K Γ O V own W Wj Z σ δ c d k ps hps ho _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro A J env hE hJ
    have hlp : ps.length = d.params.size := by
      have := mapM_rtyOf_length _ _ hps
      simpa using this
    rw [genCode]
    refine TR.lab pfx_jp fun l => ?_
    refine TR.bind (W₁ := []) (TR.det (Q := fun a _ => a = ps) (mapM_rty_runT _ _ hps) fun _ _ => rfl) fun ps' A1 s1 h1 => ?_
    subst h1
    refine TR.bind (W₁ := []) (ihk (env := { env with jps := env.jps.insert d.fvarId (l, ps') }) (hE.mono s1) fun j l' ps h => ?_) fun _ A2 s2 _ => ?_
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      · cases h; exact ⟨ho, .inl rfl⟩
      · exact ⟨(hJ j l' ps h).1, .inr (hJ j l' ps h).2⟩
    · refine TR.bind (W₁ := []) (TR.count (CountG.freshL pfx_p d.params.toList)) fun names A3 s3 ⟨n, n', h1, _⟩ => ?_
      refine TR.bind (W₁ := [l]) (TR.start l _) fun _ A4 s4 h4 => ?_
      refine ihb ((hE.params (by simp [h1]) hlp ho rfl).mono fun x hx => ?_) (hJ.mono fun _ h => .inr h)
      rcases List.mem_append.1 hx with hx | hx
      · exact h4 hx
      · exact s4 (s3 (s2 (s1 hx)))
  | jmp K Γ O V W Z σ δ j args xs ha hx =>
    intro A J env hE hJ
    rw [genCode]
    cases hj : env.jps[j]? with
    | none => intro fs ms a fs' ms' h; cases h
    | some e =>
      obtain ⟨l, ps⟩ := e
      obtain ⟨h1, h2⟩ := hJ j l ps hj
      dsimp only
      by_cases h3 : ps.length = args.size
      rotate_left
      · intro fs ms a fs' ms' h
        rw [ite_eq_left (by simpa using h3)] at h; cases h
      · simp only [h3, bne_self_eq_false, Bool.false_eq_true, ite_false]
        refine TR.bind (W₁ := []) (TR.mapM (Q := fun (_ : Arg .impure × RTy) (v : MArg) A' => v ∈ A')
          (fun _ _ _ _ h h1 => h h1) _ fun p hp A' hA' => ?_) fun vs A1 s1 h4 =>
            TR.term (t := .br l vs) (all2_right (P := (· ∈ A1)) h4 fun _ _ h => h) fun x hx => ?_
        · obtain ⟨a, t⟩ := p
          have h4 := List.of_mem_zip hp
          dsimp only
          rw [h1 t h4.2]
          exact TR.bind (W₁ := []) (tr_argsA hE ha hx a h4.1 _ hA') fun _ _ _ h => TR.pure fun _ h1 => h1 h
        · simp only [termTargets, List.mem_singleton] at hx; exact hx ▸ h2

/-- Each operand of the function has its type, and each jump goes to a block. -/
structure WtF (fn : MFunc) : Prop where
  ops : ∀ b ∈ fn.blocks, ∀ x ∈ b.ops.toList, opP (· ∈ gam fn) x
  term : ∀ b ∈ fn.blocks, tmP (· ∈ gam fn) b.term
  tgt : ∀ b ∈ fn.blocks, ∀ l ∈ termTargets b.term, l ∈ fn.blocks.map (·.label)

/-- **A compiled declaration is typed.** -/
theorem compileDecl_ty {Q : IProg} (hQ : ∀ f, Q.decl? f = Pg.decl? f) {d : Decl .impure} {b : Code .impure} {ts : List RTy}
    (hb : d.value = .code b) (hts : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ts) (ho : ∀ t ∈ ts, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hs : hasSelfTail d.name b = false) {Y : List FVarId} {O V : List FVarId}
    {X : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat}
    (h : OSyn Pg F Cs Bs sp Y [] (tParams [] (declParams d)) O V X Z σ δ b) {ms ms' : ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl Q ms d = .ok (fn, ms')) : WtF fn := by
  have hlt : ts.length = d.params.size := by have := mapM_rtyOf_length _ _ hts; simpa using this
  unfold PureVeir.Compiler.compileDecl at hc
  simp only [hb, hts, hr, hs, Bool.false_eq_true, ite_false, runFn] at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  rename_i r heq
  cases hc
  split at heq
  · cases heq
  rename_i r' hrun
  cases heq
  obtain ⟨⟨u, fs'⟩, ms1⟩ := r'
  obtain ⟨names, fs1, ms2, h1, h2⟩ := GenM.bind_ok hrun
  rw [mapM_fresh_run] at h1; cases h1
  have hn : (List.range ts.length).map (fun k => toString "x" ++ toString k) = (List.range' 0 ts.length).map (nm "x") := by
    rw [List.range_eq_range']; rfl
  dsimp only at h2
  rw [hn] at h2
  generalize hnm : (List.range' 0 ts.length).map (nm "x") = names at h2
  have hl : names.length = ts.length := by rw [← hnm]; simp
  have hE : EnvA (tParams [] (declParams d)) { vars := foldVars (d.params.toList.zip (names.zip ts)) ∅ }
      (names.zip (ts.map RTy.mty)) := by
    have := EnvA.params (Γ := []) (env := {}) (A := []) (fun x t hx => by cases hx) (by omega : names.length = d.params.size)
      hlt ho (env' := { vars := foldVars (d.params.toList.zip (names.zip ts)) ∅ }) rfl
    rwa [List.append_nil] at this
  obtain ⟨i, -, -, -, -⟩ := genCode_ty (J := fun _ => False) hQ rfl rfl rfl h hE (fun j l ps h => by simp at h) _ _ _ _ _ h2
    ⟨fun b hb => by simp at hb, fun x hx => by simp at hx, fun h => by cases h⟩ (fun x hx => by simpa [defsS] using hx)
  obtain ⟨d1, d2⟩ := i.dead rfl
  have e1 : defsS fs' = fs'.blocks.toList.flatMap bDef := by simp [defsS, d1, d2]
  have hi := i.blk
  rw [e1] at hi
  exact ⟨fun b hb => (hi b hb).1, fun b hb => (hi b hb).2.1, fun b hb l hl => ((hi b hb).2.2 l hl).elim False.elim fun h =>
    h.elim id fun h => by cases h.1⟩

end Middle.Inline.Accept
