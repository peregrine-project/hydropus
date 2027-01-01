import Middle.Inline.Accept.ModShapes
import PureVeir.Proof.Used.End

/-!
# One function, built in two modules

`funcSameB K n f f'` (PureVeir) compares two functions of VeIR modules by the order of their blocks and operations. **`FnAre.same`: it is true of a function `fn` that
the builder made in two contexts**, if the names in `fn` are in `K` and `n` is greater than the number of blocks and of operations in a block.

* `OpD.Rel`: two operations with the same data, up to the values and blocks. `opD_rel`, `termD_rel`: the operation that `opD` makes from two tables of names.
* `Pairs`: what the lists of the pairs of values and of blocks have to give.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam)
open PureVeir.Proof.Used
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Accept

variable {c c' : WfIRContext OpCode} {L L' L₀ L₀' : Names} {P P' : Labels} {K : List ByteArray} {V : List (ValuePtr × ValuePtr)} {B : List (BlockPtr × BlockPtr)}

/-! ## One operation -/

/-- The lists `V` and `B` have the values and the blocks of the same names. -/
structure Pairs (L L' : Names) (P P' : Labels) (V : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr)) : Prop where
  val : ∀ {s p p' t t'}, L.lookup s = some (p, t) → L'.lookup s = some (p', t') → (p, p') ∈ V
  blk : ∀ {l β β' ts ts'}, P.lookup l = some (β, ts) → P'.lookup l = some (β', ts') → (β, β') ∈ B

/-- The same operation, up to the values and the blocks. -/
structure OpDRel (K : List ByteArray) (V : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr)) (d d' : OpD) : Prop where
  ex : ∃ as bs, d' = { d with args := as, succs := bs } ∧ allPairs (fun v v' => decide ((v, v') ∈ V)) d.args as = true ∧
    allPairs (fun b b' => decide ((b, b') ∈ B)) d.succs bs = true
  keep : keepOp (.llvm d.code) = true
  callee : calleeInB K (.llvm d.code) d.props = true

theorem Pairs.valOf (h : Pairs L L' P P' V B) (h1 : L₀.Le L) (h2 : L₀'.Le L') {a : MArg} {p p' : ValuePtr} (hp : valOf L₀ a = some p) (hp' : valOf L₀' a = some p') :
    (p, p') ∈ V := h.val (h1 _ _ (valOf_lookup hp)) (h2 _ _ (valOf_lookup hp'))

theorem Pairs.mapM (h : Pairs L L' P P' V B) (h1 : L₀.Le L) (h2 : L₀'.Le L') : ∀ {as : List MArg} {ps ps' : List ValuePtr},
    as.mapM (Middle.RouteRR.RcM.valOf L₀) = some ps → as.mapM (Middle.RouteRR.RcM.valOf L₀') = some ps' → allPairs (fun v v' => decide ((v, v') ∈ V)) ps ps' = true
  | [], ps, ps', hp, hp' => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at hp hp'
    subst hp hp'
    rfl
  | a :: as, ps, ps', hp, hp' => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp hp'
    obtain ⟨p, e1, qs, e2, rfl⟩ := hp
    obtain ⟨p', e1', qs', e2', rfl⟩ := hp'
    simp only [allPairs, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.valOf h1 h2 e1 e1', h.mapM h1 h2 e2 e2'⟩

theorem blkOf_lookup {l : String} {ts : List MTy} {β : BlockPtr} (h : blkOf P l ts = some β) : ∃ ts', P.lookup l = some (β, ts') := by
  unfold blkOf at h
  split at h
  · rename_i β1 ts1 hl
    split at h
    · cases h; exact ⟨_, hl⟩
    · cases h
  · cases h

theorem Pairs.blkOf (h : Pairs L L' P P' V B) {l : String} {ts : List MTy} {β β' : BlockPtr} (hp : blkOf P l ts = some β) (hp' : blkOf P' l ts = some β') :
    (β, β') ∈ B := by
  obtain ⟨_, h1⟩ := blkOf_lookup hp
  obtain ⟨_, h2⟩ := blkOf_lookup hp'
  exact h.blk h1 h2

theorem Pairs.mapB (h : Pairs L L' P P' V B) : ∀ {cs : List (Nat × String)} {bs bs' : List BlockPtr},
    cs.mapM (fun q => Middle.RouteRR.RcM.blkOf P q.2 []) = some bs → cs.mapM (fun q => Middle.RouteRR.RcM.blkOf P' q.2 []) = some bs' →
      allPairs (fun v v' => decide ((v, v') ∈ B)) bs bs' = true
  | [], ps, ps', hp, hp' => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at hp hp'
    subst hp hp'
    rfl
  | a :: as, ps, ps', hp, hp' => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp hp'
    obtain ⟨p, e1, qs, e2, rfl⟩ := hp
    obtain ⟨p', e1', qs', e2', rfl⟩ := hp'
    simp only [allPairs, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.blkOf e1 e1', h.mapB e2 e2'⟩

theorem keep_binop {k : Llvm} {pr : propertiesOf (OpCode.llvm k)} (h : binopProps k = some pr) : keepOp (.llvm k) = true ∧ ∀ q, calleeInB K (.llvm k) q = true := by
  cases k <;> first | (cases h; done) | exact ⟨rfl, fun _ => rfl⟩

theorem callee_ref {f : String} {r : FlatSymbolRefAttr} (h : refOf f = some r) (hf : sym f ∈ K) :
    (match r.getName? with | some s => decide (s ∈ K) | none => true) = true := by
  rw [refOf_getName h]; exact decide_eq_true hf

/-- **The operation made from two tables of names.** -/
theorem opD_rel (hV : Pairs L L' P P' V B) (h1 : L₀.Le L) (h2 : L₀'.Le L') {op : MOp} {d d' : OpD} (hd : opD L₀ op = some d) (hd' : opD L₀' op = some d')
    (hK : ∀ s ∈ op.refs, sym s ∈ K) : OpDRel K V B d d' := by
  cases op with
  | const r t v => cases t <;> cases hd; cases hd'; exact ⟨⟨_, _, rfl, rfl, rfl⟩, rfl, rfl⟩
  | binop r op t a b =>
    cases t with
    | ptr => cases hd
    | i w =>
      simp only [opD] at hd hd'
      split at hd
      · rename_i k hk
        rw [hk] at hd'
        dsimp only at hd'
        split at hd
        · rename_i pr p q hpr hp hq
          cases hd
          rw [hpr] at hd'
          split at hd'
          · rename_i pr' p' q' hpr' hp' hq'
            cases hd'; cases hpr'
            exact ⟨⟨[p', q'], [], rfl, by simp [allPairs, hV.valOf h1 h2 hp hp', hV.valOf h1 h2 hq hq'], rfl⟩, (keep_binop (K := K) hpr).1, (keep_binop hpr).2 _⟩
          · cases hd'
        · cases hd
      · cases hd
  | icmp r pred t a b =>
    cases t with
    | ptr => cases hd
    | i w =>
      simp only [opD] at hd hd'
      split at hd
      · rename_i pr p q hpr hp hq
        cases hd
        rw [hpr] at hd'
        split at hd'
        · rename_i pr' p' q' hpr' hp' hq'
          cases hd'; cases hpr'
          exact ⟨⟨[p', q'], [], rfl, by simp [allPairs, hV.valOf h1 h2 hp hp', hV.valOf h1 h2 hq hq'], rfl⟩, rfl, rfl⟩
        · cases hd'
      · cases hd
  | cast r op src dst a =>
    simp only [opD] at hd hd'
    split at hd
    · rename_i p hp
      split at hd'
      · rename_i p' hp'
        have hv := hV.valOf h1 h2 hp hp'
        cases src <;> cases dst <;> simp only at hd hd'
        · split at hd
          · rename_i hop
            rw [ite_eq_left hop] at hd'
            cases hd; cases hd'
            exact ⟨⟨[p'], [], rfl, by simp [allPairs, hv], rfl⟩, rfl, rfl⟩
          · rename_i hop
            rw [ite_eq_right hop] at hd'
            split at hd
            · rename_i hop'
              rw [ite_eq_left hop'] at hd'
              cases hd; cases hd'
              exact ⟨⟨[p'], [], rfl, by simp [allPairs, hv], rfl⟩, rfl, rfl⟩
            · cases hd
        · split at hd
          · rename_i hop
            rw [ite_eq_left hop] at hd'
            cases hd; cases hd'
            exact ⟨⟨[p'], [], rfl, by simp [allPairs, hv], rfl⟩, rfl, rfl⟩
          · cases hd
        · split at hd
          · rename_i hop
            rw [ite_eq_left hop] at hd'
            cases hd; cases hd'
            exact ⟨⟨[p'], [], rfl, by simp [allPairs, hv], rfl⟩, rfl, rfl⟩
          · cases hd
        · cases hd
      · cases hd'
    · cases hd
  | gep r b off =>
    simp only [opD] at hd hd'
    split at hd
    · rename_i p hp
      split at hd'
      · rename_i p' hp'
        split at hd
        · rename_i ho
          rw [ite_eq_left ho] at hd'
          cases hd; cases hd'
          exact ⟨⟨[p'], [], rfl, by simp [allPairs, hV.valOf h1 h2 hp hp'], rfl⟩, rfl, rfl⟩
        · cases hd
      · cases hd'
    · cases hd
  | gepDyn r b i =>
    simp only [opD] at hd hd'
    split at hd
    · rename_i p q hp hq
      split at hd'
      · rename_i p' q' hp' hq'
        cases hd; cases hd'
        exact ⟨⟨[p', q'], [], rfl, by simp [allPairs, hV.valOf h1 h2 hp hp', hV.valOf h1 h2 hq hq'], rfl⟩, rfl, rfl⟩
      · cases hd'
    · cases hd
  | load r ty p =>
    simp only [opD] at hd hd'
    split at hd
    · rename_i p hp
      split at hd'
      · rename_i p' hp'
        cases hd; cases hd'
        exact ⟨⟨[p'], [], rfl, by simp [allPairs, hV.valOf h1 h2 hp hp'], rfl⟩, rfl, rfl⟩
      · cases hd'
    · cases hd
  | store v ty p =>
    simp only [opD] at hd hd'
    split at hd
    · rename_i p q hp hq
      split at hd'
      · rename_i p' q' hp' hq'
        cases hd; cases hd'
        exact ⟨⟨[p', q'], [], rfl, by simp [allPairs, hV.valOf h1 h2 hp hp', hV.valOf h1 h2 hq hq'], rfl⟩, rfl, rfl⟩
      · cases hd'
    · cases hd
  | call r rty f args =>
    simp only [opD] at hd hd'
    split at hd
    · rename_i ps ref hp hr
      rw [hr] at hd'
      split at hd'
      · rename_i ps' ref' hp' hr'
        cases hd; cases hd'; cases hr'
        exact ⟨⟨ps', [], rfl, hV.mapM h1 h2 hp hp', rfl⟩, rfl, callee_ref hr (hK f (by simp [MOp.refs]))⟩
      · cases hd'
    · cases hd
  | callInd r rty fp args =>
    simp only [opD] at hd hd'
    split at hd
    · rename_i p ps hp hps
      split at hd'
      · rename_i p' ps' hp' hps'
        cases hd; cases hd'
        exact ⟨⟨p' :: ps', [], rfl, by simp [allPairs, hV.valOf h1 h2 hp hp', hV.mapM h1 h2 hps hps'], rfl⟩, rfl, rfl⟩
      · cases hd'
    · cases hd
  | addressof r s =>
    simp only [opD] at hd hd'
    split at hd
    · rename_i ref hr
      rw [hr] at hd'
      cases hd; cases hd'
      exact ⟨⟨[], [], rfl, rfl, rfl⟩, rfl, callee_ref hr (hK s (by simp [MOp.refs]))⟩
    · cases hd
  | alloca r n =>
    simp only [opD] at hd hd'
    split at hd
    · rename_i p hp
      split at hd'
      · rename_i p' hp'
        cases hd; cases hd'
        exact ⟨⟨[p'], [], rfl, by simp [allPairs, hV.valOf h1 h2 hp hp'], rfl⟩, rfl, rfl⟩
      · cases hd'
    · cases hd
  | memcpy d s n =>
    simp only [opD] at hd hd'
    split at hd
    · rename_i p q u hp hq hu
      split at hd'
      · rename_i p' q' u' hp' hq' hu'
        cases hd; cases hd'
        exact ⟨⟨[p', q', u'], [], rfl, by simp [allPairs, hV.valOf h1 h2 hp hp', hV.valOf h1 h2 hq hq', hV.valOf h1 h2 hu hu'], rfl⟩, rfl, rfl⟩
      · cases hd'
    · cases hd

/-- **The same for a terminator**, which has no result. -/
theorem termD_rel (hV : Pairs L L' P P' V B) (h1 : L₀.Le L) (h2 : L₀'.Le L') {t : MTerm} {d d' : OpD} (hd : termD L₀ P t = some d) (hd' : termD L₀' P' t = some d') :
    OpDRel K V B d d' ∧ d.res = none := by
  cases t with
  | ret v =>
    simp only [termD] at hd hd'
    split at hd
    · rename_i p hp
      split at hd'
      · rename_i p' hp'
        cases hd; cases hd'
        exact ⟨⟨⟨[p'], [], rfl, by simp [allPairs, hV.valOf h1 h2 hp hp'], rfl⟩, rfl, rfl⟩, rfl⟩
      · cases hd'
    · cases hd
  | br l args =>
    simp only [termD] at hd hd'
    split at hd
    · rename_i ps β hp hb
      split at hd'
      · rename_i ps' β' hp' hb'
        cases hd; cases hd'
        exact ⟨⟨⟨ps', [β'], rfl, hV.mapM h1 h2 hp hp', by simp [allPairs, hV.blkOf hb hb']⟩, rfl, rfl⟩, rfl⟩
      · cases hd'
    · cases hd
  | condBr cnd t ta f fa =>
    cases ta with
    | cons _ _ => cases hd
    | nil =>
      cases fa with
      | cons _ _ => cases hd
      | nil =>
        simp only [termD] at hd hd'
        split at hd
        · rename_i p β γ hp hb hg
          split at hd'
          · rename_i p' β' γ' hp' hb' hg'
            cases hd; cases hd'
            exact ⟨⟨⟨[p'], [β', γ'], rfl, by simp [allPairs, hV.valOf h1 h2 hp hp'], by simp [allPairs, hV.blkOf hb hb', hV.blkOf hg hg']⟩, rfl, rfl⟩, rfl⟩
          · cases hd'
        · cases hd
  | switch v ty dl cs =>
    cases ty with
    | ptr => cases hd
    | i w =>
      simp only [termD] at hd hd'
      split at hd
      · rename_i p β bs hp hb hbs
        split at hd'
        · rename_i p' β' bs' hp' hb' hbs'
          split at hd
          · rename_i hw
            rw [ite_eq_left hw] at hd'
            cases hd; cases hd'
            exact ⟨⟨⟨[p'], β' :: bs', rfl, by simp [allPairs, hV.valOf h1 h2 hp hp'], by simp [allPairs, hV.blkOf hb hb', hV.mapB hbs hbs']⟩, rfl, rfl⟩, rfl⟩
          · cases hd
        · cases hd'
      · cases hd
  | unreachable => cases hd; cases hd'; exact ⟨⟨⟨[], [], rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩

/-- **The check of one operation.** -/
theorem opSameB_of {o o' : OperationPtr} {d d' : OpD} (h : IsOp c o d []) (h' : IsOp c' o' d' []) (hr : OpDRel K V B d d')
    (hres : ∀ q, d.res = some q → (ValuePtr.opResult (o.getResult 0), ValuePtr.opResult (o'.getResult 0)) ∈ V) : opSameB c c' K V B o o' = true := by
  obtain ⟨as, bs, rfl, ha, hb⟩ := hr.ex
  have hp : o'.getProperties! c'.raw (o.getOpType! c.raw) = o.getProperties! c.raw (o.getOpType! c.raw) := by rw [h.type, h.props]; exact h'.props
  have hc : calleeInB K (o.getOpType! c.raw) (o.getProperties! c.raw (o.getOpType! c.raw)) = true := by rw [h.type, h.props]; exact hr.callee
  simp only [opSameB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.inb, h'.inb⟩, h'.type.trans h.type.symm⟩, by rw [h.type]; exact hr.keep⟩, hp⟩, h'.resTypes.trans h.resTypes.symm⟩, h'.numRes.trans h.numRes.symm⟩, ?_⟩,
    by rw [h.operands, h'.operands]; exact ha⟩, by rw [h.succs, h'.succs]; exact hb⟩, hc⟩
  refine List.all_eq_true.2 fun i hi => decide_eq_true ?_
  rw [List.mem_range, h.numRes] at hi
  cases hq : d.res with
  | none => rw [hq] at hi; simp at hi
  | some q =>
    rw [hq] at hi
    obtain rfl : i = 0 := by simpa using hi
    exact hres q hq

/-! ## The operations of a block -/

/-- The last operation of a block has no next one. -/
theorem last_next {β : BlockPtr} {o : OperationPtr} (hβ : β.InBounds c.raw) (h : β.getLastOp! c.raw = some o) : o.getNextOp! c.raw = none := by
  obtain ⟨x, wf⟩ := c
  obtain ⟨arr, harr⟩ := wf.opChain _ hβ
  have h2 := harr.last
  have h : β.getLastOp! x = some o := h
  rw [h2] at h
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.1 h
  show OperationPtr.getNextOp! _ x = none
  rw [harr.next hlt]
  exact Array.getElem?_eq_none (by omega)

theorem last_nextB {r : RegionPtr} {β : BlockPtr} (hr : r.InBounds c.raw) (h : r.getLastBlock! c.raw = some β) : β.getNextBlock! c.raw = none := by
  obtain ⟨x, wf⟩ := c
  obtain ⟨arr, harr⟩ := wf.blockChain _ hr
  have h2 := harr.last
  have h : r.getLastBlock! x = some β := h
  rw [h2] at h
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.1 h
  show BlockPtr.getNextBlock! _ x = none
  rw [harr.next hlt]
  exact Array.getElem?_eq_none (by omega)

/-- **The check of the operations of a block.** -/
theorem OpsAre.same (hV : Pairs L L' P P' V B) : ∀ {ops : List MOp} {o l o' l' : OperationPtr} {t : MTerm} {n : Nat}, OpsAre c L P o ops t l → OpsAre c' L' P' o' ops t l' →
    l.getNextOp! c.raw = none → l'.getNextOp! c'.raw = none → ops.length < n → (∀ op ∈ ops, ∀ s ∈ op.refs, sym s ∈ K) → chainSameB c c' K V B n o o' = true
  | _, _, _, _, _, _, 0, _, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | [], o, _, o', _, t, n + 1, ⟨rfl, ⟨L₀, d, h1, h2, h3⟩⟩, ⟨rfl, ⟨L₀', d', h1', h2', h3'⟩⟩, hl, hl', _, _ => by
    obtain ⟨hr, hn⟩ := termD_rel (K := K) hV h1 h1' h2 h2'
    simp only [chainSameB, hl, hl', Bool.and_true]
    exact opSameB_of h3 h3' hr fun q hq => by rw [hn] at hq; cases hq
  | op :: ops, o, _, o', _, t, n + 1, ⟨⟨L₀, d, h1, h2, h3, h4⟩, q, h5, h6⟩, ⟨⟨L₀', d', h1', h2', h3', h4'⟩, q', h5', h6'⟩, hl, hl', hn, hK => by
    have hr := opD_rel hV h1 h1' h2 h2' (hK op (List.mem_cons_self ..))
    simp only [chainSameB, h5, h5', Bool.and_eq_true]
    refine ⟨opSameB_of h3 h3' hr fun x hx => ?_, h6.same hV h6' hl hl' (by simpa using hn) fun y hy => hK y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨as, bs, rfl, -, -⟩ := hr.ex
    exact hV.val (h4 x.1 x.2 hx) (h4' x.1 x.2 hx)

/-! ## The pairs of values -/

/-- A name with its two values. -/
abbrev Trip := List (String × ValuePtr × ValuePtr)

/-- The two values are those of the name, with one type. -/
def TripOK (L L' : Names) (W : Trip) : Prop := ∀ x ∈ W, ∃ t, L.lookup x.1 = some (x.2.1, t) ∧ L'.lookup x.1 = some (x.2.2, t)

theorem TripOK.append {W W' : Trip} (h : TripOK L L' W) (h' : TripOK L L' W') : TripOK L L' (W ++ W') := fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)

/-- The pairs of the results of two operations, as `valPairs` has them. -/
def resPairs (c : WfIRContext OpCode) (o : OperationPtr × OperationPtr) : List (ValuePtr × ValuePtr) :=
  (List.range (o.1.getNumResults! c.raw)).map fun i => (ValuePtr.opResult (o.1.getResult i), ValuePtr.opResult (o.2.getResult i))

theorem OpsAre.trip : ∀ {ops : List MOp} {o l o' l' : OperationPtr} {t : MTerm} {n : Nat}, OpsAre c L P o ops t l → OpsAre c' L' P' o' ops t l' →
    l.getNextOp! c.raw = none → l'.getNextOp! c'.raw = none → ops.length < n →
      ∃ W : Trip, W.map (·.2) = ((opsFrom c.raw n (some o)).zip (opsFrom c'.raw n (some o'))).flatMap (resPairs c) ∧ W.map (·.1) = opsK ops ∧ TripOK L L' W
  | _, _, _, _, _, _, 0, _, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | [], o, _, o', _, t, n + 1, ⟨rfl, ⟨L₀, d, h1, h2, h3⟩⟩, ⟨rfl, ⟨L₀', d', h1', h2', h3'⟩⟩, hl, hl', _ => by
    refine ⟨[], ?_, rfl, fun x hx => by cases hx⟩
    have hn : d.res = none := by
      cases t with
      | ret v => simp only [termD] at h2; split at h2 <;> cases h2; rfl
      | br l args => simp only [termD] at h2; split at h2 <;> cases h2; rfl
      | condBr cnd t ta f fa =>
        cases ta <;> cases fa <;> try cases h2
        simp only [termD] at h2; split at h2 <;> cases h2; rfl
      | switch v ty dl cs =>
        cases ty with
        | ptr => cases h2
        | i w =>
          simp only [termD] at h2
          split at h2
          · split at h2 <;> cases h2; rfl
          · cases h2
      | unreachable => cases h2; rfl
    have e : ∀ (x : WfIRContext OpCode) (k : Nat), opsFrom x.raw k none = [] := fun x k => by cases k <;> rfl
    rw [opsFrom, opsFrom, hl, hl', e, e]
    simp [resPairs, h3.numRes, hn]
  | op :: ops, o, _, o', _, t, n + 1, ⟨⟨L₀, d, h1, h2, h3, h4⟩, q, h5, h6⟩, ⟨⟨L₀', d', h1', h2', h3', h4'⟩, q', h5', h6'⟩, hl, hl', hn => by
    obtain ⟨W, g1, g2, g3⟩ := h6.trip h6' hl hl' (n := n) (by simpa using hn)
    have e1 := opD_res h2
    have e2 := opD_res h2'
    refine ⟨((opDef op).map fun x => (x.1, ValuePtr.opResult (o.getResult 0), ValuePtr.opResult (o'.getResult 0))).toList ++ W, ?_, ?_, TripOK.append ?_ g3⟩
    · rw [opsFrom, opsFrom, h5, h5', List.zip_cons_cons, List.flatMap_cons, List.map_append, g1]
      congr 1
      unfold resPairs
      rw [h3.numRes, e1]
      cases opDef op <;> rfl
    · rw [List.map_append, g2, opsK_cons]
      congr 1
      cases opDef op <;> rfl
    · intro x hx
      cases hq : opDef op with
      | none => rw [hq] at hx; simp at hx
      | some y =>
        rw [hq] at hx
        obtain rfl : x = _ := by simpa using hx
        exact ⟨y.2, h4 y.1 y.2 (by rw [e1, hq]), h4' y.1 y.2 (by rw [e2, hq])⟩

/-! ## The blocks -/

/-- The blocks of the text with the two built ones. -/
theorem BlkArgs.zip3 : ∀ {bs : List MBlock} {βs βs' : List BlockPtr}, BlkArgs L P bs βs → BlkArgs L' P' bs βs' →
    ∃ Z : List (MBlock × BlockPtr × BlockPtr), Z.map (·.1) = bs ∧ Z.map (·.2) = βs.zip βs' ∧ ∀ x ∈ Z, HasBlock L P x.1 x.2.1 ∧ HasBlock L' P' x.1 x.2.2
  | [], [], [], _, _ => ⟨[], rfl, rfl, fun x hx => by cases hx⟩
  | b :: bs, β :: βs, β' :: βs', .cons h hF, .cons h' hF' => by
    obtain ⟨Z, g1, g2, g3⟩ := BlkArgs.zip3 hF hF'
    refine ⟨(b, β, β') :: Z, by simp [g1], by simp [g2], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h, h'⟩
    · exact g3 x hx

theorem blocksFrom_none (x : IRContext OpCode) (k : Nat) : blocksFrom x k none = [] := by cases k <;> rfl

theorem BlksAre.fromN : ∀ {βs : List BlockPtr} {β l : BlockPtr} {n : Nat}, BlksAre c β βs l → l.getNextBlock! c.raw = none → βs.length < n →
    blocksFrom c.raw n (some β) = β :: βs
  | _, _, _, 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | [], β, _, n + 1, rfl, hl, _ => by rw [blocksFrom, hl, blocksFrom_none]
  | β' :: βs, β, _, n + 1, ⟨h1, h2⟩, hl, hn => by rw [blocksFrom, h1, h2.fromN hl (by simpa using hn)]

/-- The pairs of the values of two blocks, as `valPairs` has them. -/
def blkPairs (c c' : WfIRContext OpCode) (n : Nat) (p : BlockPtr × BlockPtr) : List (ValuePtr × ValuePtr) :=
  (List.range (p.1.getNumArguments! c.raw)).map (fun i => (ValuePtr.blockArgument (p.1.getArgument i), ValuePtr.blockArgument (p.2.getArgument i))) ++
    ((opsFrom c.raw n (p.1.getFirstOp! c.raw)).zip (opsFrom c'.raw n (p.2.getFirstOp! c'.raw))).flatMap (resPairs c)

/-- What is known of a block in both modules. -/
structure BlkBoth (c c' : WfIRContext OpCode) (L L' : Names) (P P' : Labels) (x : MBlock × BlockPtr × BlockPtr) : Prop where
  has : HasBlock L P x.1 x.2.1
  has' : HasBlock L' P' x.1 x.2.2
  ops : OpsIn c L P x.1 x.2.1
  ops' : OpsIn c' L' P' x.1 x.2.2

theorem BlkBoth.trip {n : Nat} {x : MBlock × BlockPtr × BlockPtr} (hP : POk c P) (hP' : POk c' P') (h : BlkBoth c c' L L' P P' x) (hn : x.1.ops.size < n) :
    ∃ W : Trip, W.map (·.2) = blkPairs c c' n x.2 ∧ W.map (·.1) = x.1.args.map (·.1) ++ opsK x.1.ops.toList ∧ TripOK L L' W := by
  obtain ⟨o0, l, h1, h2, h3⟩ := h.ops
  obtain ⟨o0', l', h1', h2', h3'⟩ := h.ops'
  obtain ⟨W, g1, g2, g3⟩ := h2.trip h2' (last_next (hP.inb h.has.1) h3) (last_next (hP'.inb h.has'.1) h3') (n := n) (by simpa using hn)
  refine ⟨(x.1.args.zipIdx.map fun (a, i) => (a.1, ValuePtr.blockArgument (x.2.1.getArgument i), ValuePtr.blockArgument (x.2.2.getArgument i))) ++ W, ?_, ?_, TripOK.append ?_ g3⟩
  · unfold blkPairs
    rw [List.map_append, g1, h1, h1', hP.nargs h.has.1]
    congr 1
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i hi hi' => by simp
  · rw [List.map_append, g2]
    congr 1
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i hi hi' => by simp
  · intro y hy
    obtain ⟨⟨a, i⟩, ha, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hi, rfl⟩ : ∃ h : i < x.1.args.length, x.1.args[i] = a := by
      have := List.mem_zipIdx' ha
      exact ⟨this.1, this.2.symm⟩
    exact ⟨_, h.has.2 i hi, h.has'.2 i hi⟩

theorem trip_blocks {n : Nat} (hP : POk c P) (hP' : POk c' P') : ∀ {Z : List (MBlock × BlockPtr × BlockPtr)}, (∀ x ∈ Z, BlkBoth c c' L L' P P' x ∧ x.1.ops.size < n) →
    ∃ W : Trip, W.map (·.2) = (Z.map (·.2)).flatMap (blkPairs c c' n) ∧ (W.map (·.1)).Perm (argsK (Z.map (·.1)) ++ defsK (Z.map (·.1))) ∧ TripOK L L' W
  | [], _ => ⟨[], rfl, .refl _, fun x hx => by cases hx⟩
  | x :: Z, h => by
    obtain ⟨W1, a1, a2, a3⟩ := (h x (List.mem_cons_self ..)).1.trip hP hP' (h x (List.mem_cons_self ..)).2
    obtain ⟨W2, b1, b2, b3⟩ := trip_blocks (n := n) hP hP' fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨W1 ++ W2, by simp [a1, b1], ?_, a3.append b3⟩
    rw [List.map_append, a2]
    refine (b2.append_left _).trans ?_
    simp only [argsK, defsK, List.map_cons, List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-! ## The function -/

variable {fn : MFunc} {o o' : OperationPtr} {β0 β0' : BlockPtr} {βs βs' : List BlockPtr}

/-- **A function that the builder made in two contexts passes the comparison.** -/
theorem FnAre.same {f : Fn c} {f' : Fn c'} {n : Nat} (h : FnAre c fn f.1 L P β0 βs) (h' : FnAre c' fn f'.1 L' P' β0' βs')
    (hK : ∀ s ∈ fn.refs, sym s ∈ K) (hb : fn.blocks.length ≤ n) (hn : ∀ b ∈ fn.blocks, b.ops.size < n) : funcSameB K n f f' = true := by
  obtain ⟨Z, z1, z2, z3⟩ := BlkArgs.zip3 h.args h'.args
  have hlen : fn.blocks.length = βs.length + 1 := by simpa using List.Forall₂.length_eq h.args
  have hlen' : fn.blocks.length = βs'.length + 1 := by simpa using List.Forall₂.length_eq h'.args
  obtain ⟨l, hc, hl⟩ := h.chain
  obtain ⟨l', hc', hl'⟩ := h'.chain
  have r1 : ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! c.raw = some β0 := h.first
  have r1' : ((ModuleEnv.funcOp f').getFunctionBody!).getFirstBlock! c'.raw = some β0' := h'.first
  have eB : blockPairs n f f' = Z.map (·.2) := by
    unfold blockPairs
    rw [r1, r1', hc.fromN (last_nextB h.regIn hl) (by omega), hc'.fromN (last_nextB h'.regIn hl') (by omega), z2]
  have hZ : ∀ x ∈ Z, BlkBoth c c' L L' P P' x ∧ x.1.ops.size < n ∧ x.1 ∈ fn.blocks := fun x hx => by
    have hm : x.1 ∈ fn.blocks := by rw [← z1]; exact List.mem_map_of_mem hx
    obtain ⟨g1, g2⟩ := z3 x hx
    exact ⟨⟨g1, g2, h.ops _ hm _ _ g1.1, h'.ops _ hm _ _ g2.1⟩, hn _ hm, hm⟩
  obtain ⟨W, w1, w2, w3⟩ := trip_blocks (n := n) h.labels h'.labels fun x hx => ⟨(hZ x hx).1, (hZ x hx).2.1⟩
  have eV : valPairs n f f' = W.map (·.2) := by
    unfold valPairs
    rw [eB, w1]
    rfl
  rw [z1] at w2
  have hP : Pairs L L' P P' (W.map (·.2)) (Z.map (·.2)) := by
    refine ⟨fun {s p p' t t'} hs hs' => ?_, fun {l β β' ts ts'} hs hs' => ?_⟩
    · have hm : s ∈ W.map (·.1) := by
        rw [w2.mem_iff, ← h.keys.mem_iff]
        exact List.mem_map.2 ⟨_, lookup_mem hs, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
      obtain ⟨t1, g1, g2⟩ := w3 x hx
      rw [hs] at g1
      rw [hs'] at g2
      cases g1; cases g2
      exact List.mem_map.2 ⟨x, hx, rfl⟩
    · have hm := (h.keysP l).1 (List.mem_map.2 ⟨_, lookup_mem hs, rfl⟩)
      rw [← z1, List.map_map] at hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
      obtain ⟨g1, g2⟩ := z3 x hx
      have g1 := hs.symm.trans g1.1
      have g2 := hs'.symm.trans g2.1
      cases g1; cases g2
      exact List.mem_map.2 ⟨x, hx, rfl⟩
  have hW : (W.map (·.1)).Nodup := (w2.nodup_iff).2 h.names_nodup
  unfold funcSameB
  rw [eV, eB]
  unfold funcSameLB
  rw [r1, r1']
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [valsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨?_, ?_⟩, fun p hp => ?_⟩
    · have := nodup_values (L1 := W.map fun x => (x.1, x.2.1)) h.names.vm_inj (fun s p hp => ?_) (by simpa [List.map_map, Function.comp_def] using hW)
      · simpa [List.map_map, Function.comp_def] using this
      · obtain ⟨x, hx, he⟩ := List.mem_map.1 hp
        cases he
        obtain ⟨t, g1, -⟩ := w3 x hx
        simp [Names.vm, g1]
    · have := nodup_values (L1 := W.map fun x => (x.1, x.2.2)) h'.names.vm_inj (fun s p hp => ?_) (by simpa [List.map_map, Function.comp_def] using hW)
      · simpa [List.map_map, Function.comp_def] using this
      · obtain ⟨x, hx, he⟩ := List.mem_map.1 hp
        cases he
        obtain ⟨t, -, g2⟩ := w3 x hx
        simp [Names.vm, g2]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      obtain ⟨t, g1, g2⟩ := w3 x hx
      exact (h'.names.ty g2).trans (h.names.ty g1).symm
  · refine List.all_eq_true.2 fun p hp => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    obtain ⟨g, hsz, hm⟩ := hZ x hx
    obtain ⟨o0, l, h1, h2, h3⟩ := g.ops
    obtain ⟨o0', l', h1', h2', h3'⟩ := g.ops'
    have i1 := h.labels.inb g.has.1
    have i2 := h'.labels.inb g.has'.1
    have a1 := h.labels.nargs g.has.1
    have a2 := h'.labels.nargs g.has'.1
    unfold blockSameB
    rw [h1, h1']
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨i1, i2⟩, a2.trans a1.symm⟩, List.all_eq_true.2 fun i hi => decide_eq_true ?_⟩, h2.same hP h2' (last_next i1 h3) (last_next i2 h3') (by simpa using hsz) ?_⟩
    · rw [List.mem_range, a1, List.length_map] at hi
      exact hP.val (g.has.2 i hi) (g.has'.2 i hi)
    · exact fun op hop s hs => hK s (List.mem_flatMap.2 ⟨x.1, hm, List.mem_flatMap.2 ⟨op, hop, hs⟩⟩)
  · rw [← OperationPtr.getNumRegions!_eq_getNumRegions f.2.1, h.isOp.numRegs]; rfl
  · rw [← OperationPtr.getNumRegions!_eq_getNumRegions f'.2.1, h'.isOp.numRegs]; rfl
  · rw [z2]; simp

end Middle.Inline.Accept
