import Middle.Inline.Checks.BuildIs
import PureVeir.Compiler.Used
import PureVeir.Proof.Used.End

/-!
# The same function, built in two modules, is the same up to pointers

`build_same`: a function that is in two modules that build passes pure-veir's comparison `funcSameLB` in the two built modules, for some bound and some
pairs of values and blocks. There is no bound on its size, where the check `usedB` has one.

* `pairsOf`: the pairs of values with the same name, and of blocks with the same label.
* `opD_pair`, `termD_pair`: the descriptions of one operation from two lists of names differ only in such pairs (`DSame`).
* `fnSame`: the comparison for a function that is `FnIs` in both contexts.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Checks

/-! ## The pairs of names and of labels -/

/-- The things of the same key with the same data. -/
def pairsOf {α β : Type} [DecidableEq α] [DecidableEq β] (L L' : List (String × α × β)) : List (α × α) :=
  (L.filterMap fun q => match L.lookup q.1, L'.lookup q.1 with
    | some (p, t), some (p', t') => if t = t' then some (p, p') else none
    | _, _ => none).dedup

theorem lookup_mem_key {α : Type} : ∀ {L : List (String × α)} {s : String} {q : α}, L.lookup s = some q → (s, q) ∈ L
  | [], _, _, h => by cases h
  | (k, v) :: L, s, q, h => by
    by_cases hs : s = k
    · subst hs
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · simp only [List.lookup, beq_eq_false_iff_ne.2 hs] at h
      exact List.mem_cons_of_mem _ (lookup_mem_key h)

theorem mem_pairsOf {α β : Type} [DecidableEq α] [DecidableEq β] {L L' : List (String × α × β)} {p p' : α} :
    (p, p') ∈ pairsOf L L' ↔ ∃ s t, L.lookup s = some (p, t) ∧ L'.lookup s = some (p', t) := by
  unfold pairsOf
  rw [List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨⟨s, q⟩, -, h⟩
    dsimp only at h
    split at h
    · rename_i a t a' t' h1 h2
      split at h
      · rename_i ht
        cases h; subst ht
        exact ⟨s, _, h1, h2⟩
      · cases h
    · cases h
  · rintro ⟨s, t, h1, h2⟩
    exact ⟨(s, p, t), lookup_mem_key h1, by simp [h1, h2]⟩

theorem pairs_valsB {c c' : WfIRContext OpCode} {L L' : Names} (h : NOk c L) (h' : NOk c' L') : Used.valsB c c' (pairsOf L L') = true := by
  have hd : (pairsOf L L').Nodup := List.nodup_dedup _
  simp only [Used.valsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨List.Nodup.map_on ?_ hd, List.Nodup.map_on ?_ hd⟩, ?_⟩
  · rintro ⟨a, a'⟩ ha ⟨b, b'⟩ hb e
    cases (show a = b from e)
    obtain ⟨s, t, h1, h2⟩ := mem_pairsOf.1 ha
    obtain ⟨s', t', h3, h4⟩ := mem_pairsOf.1 hb
    obtain rfl := h.inj h1 h3
    rw [h2] at h4; cases h4; rfl
  · rintro ⟨a, a'⟩ ha ⟨b, b'⟩ hb e
    cases (show a' = b' from e)
    obtain ⟨s, t, h1, h2⟩ := mem_pairsOf.1 ha
    obtain ⟨s', t', h3, h4⟩ := mem_pairsOf.1 hb
    obtain rfl := h'.inj h2 h4
    rw [h1] at h3; cases h3; rfl
  · rintro ⟨a, a'⟩ ha
    obtain ⟨s, t, h1, h2⟩ := mem_pairsOf.1 ha
    rw [h.ty h1, h'.ty h2]

/-- Membership in a list of pairs, as the check has it. -/
abbrev inB {α : Type} [DecidableEq α] (V : List (α × α)) (a b : α) : Bool := decide ((a, b) ∈ V)

theorem valOf_pair {L L' : Names} {a : MArg} {p p' : ValuePtr} (h : valOf L a = some p) (h' : valOf L' a = some p') :
    (p, p') ∈ pairsOf L L' := mem_pairsOf.2 ⟨_, _, valOf_lookup h, valOf_lookup h'⟩

theorem mapM_valOf_pair {L L' : Names} : ∀ {as : List MArg} {ps ps' : List ValuePtr}, as.mapM (valOf L) = some ps →
    as.mapM (valOf L') = some ps' → Used.allPairs (inB (pairsOf L L')) ps ps' = true
  | [], ps, ps', h, h' => by
    obtain rfl : ps = List.nil := by simpa using h.symm
    obtain rfl : ps' = List.nil := by simpa using h'.symm
    rfl
  | a :: as, ps, ps', h, h' => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h h'
    obtain ⟨p, hp, qs, hq, rfl⟩ := h
    obtain ⟨p', hp', qs', hq', rfl⟩ := h'
    simp [Used.allPairs, valOf_pair hp hp', mapM_valOf_pair hq hq']

theorem blkOf_pair {P P' : Labels} {l : String} {ts : List MTy} {β β' : BlockPtr} (h : blkOf P l ts = some β) (h' : blkOf P' l ts = some β') :
    (β, β') ∈ pairsOf P P' := mem_pairsOf.2 ⟨_, _, blkOf_lookup h, blkOf_lookup h'⟩

theorem mapM_blkOf_pair {P P' : Labels} : ∀ {cs : List (Nat × String)} {ps ps' : List BlockPtr},
    cs.mapM (fun q => blkOf P q.2 List.nil) = some ps → cs.mapM (fun q => blkOf P' q.2 List.nil) = some ps' →
      Used.allPairs (inB (pairsOf P P')) ps ps' = true
  | [], ps, ps', h, h' => by
    obtain rfl : ps = List.nil := by simpa using h.symm
    obtain rfl : ps' = List.nil := by simpa using h'.symm
    rfl
  | a :: as, ps, ps', h, h' => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h h'
    obtain ⟨p, hp, qs, hq, rfl⟩ := h
    obtain ⟨p', hp', qs', hq', rfl⟩ := h'
    simp [Used.allPairs, blkOf_pair hp hp', mapM_blkOf_pair hq hq']

/-! ## The descriptions of one operation -/

/-- What is the same in the descriptions of one operation from two name lists. -/
structure DSame (V : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr)) (K : List ByteArray) (d d' : OpD) : Prop where
  eq : d' = { d with args := d'.args, succs := d'.succs }
  args : Used.allPairs (inB V) d.args d'.args = true
  succs : Used.allPairs (inB B) d.succs d'.succs = true
  keep : Used.keepOp (.llvm d.code) = true
  callee : Used.calleeInB K (.llvm d.code) d.props = true

theorem binopCode_keep {op : String} {c : Llvm} (h : binopCode op = some c) :
    Used.keepOp (.llvm c) = true ∧ ∀ K p, Used.calleeInB K (.llvm c) p = true := by
  unfold binopCode at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨rfl, fun _ _ => rfl⟩)

theorem opD_pair {L L' : Names} {B : List (BlockPtr × BlockPtr)} {K : List ByteArray} {o : MOp} {d d' : OpD} (h : opD L o = some d)
    (h' : opD L' o = some d') (hK : ∀ r ∈ o.refs, sym r ∈ K) : DSame (pairsOf L L') B K d d' := by
  have hv : ∀ {a p p'}, valOf L a = some p → valOf L' a = some p' → (p, p') ∈ pairsOf L L' := valOf_pair
  have hm : ∀ {as ps ps'}, List.mapM (valOf L) as = some ps → List.mapM (valOf L') as = some ps' →
    Used.allPairs (inB (pairsOf L L')) ps ps' = true := mapM_valOf_pair
  cases o with
  | const r t v =>
    cases t with
    | ptr => cases h
    | i w => cases h; cases h'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | binop r op t a b =>
    cases t with
    | ptr => cases h
    | i w =>
      simp only [opD] at h h'
      split at h
      · rename_i c hc
        rw [hc] at h'
        obtain ⟨k1, k2⟩ := binopCode_keep hc
        dsimp only at h h'
        split at h
        · rename_i pr p q e1 e2 e3
          split at h'
          · rename_i pr' p' q' e1' e2' e3'
            rw [e1] at e1'; cases e1'
            cases h; cases h'
            exact ⟨rfl, by simp [Used.allPairs, hv e2 e2', hv e3 e3'], rfl, k1, k2 _ _⟩
          · cases h'
        · cases h
      · cases h
  | icmp r pred t a b =>
    cases t with
    | ptr => cases h
    | i w =>
      simp only [opD] at h h'
      split at h
      · rename_i pr p q e1 e2 e3
        split at h'
        · rename_i pr' p' q' e1' e2' e3'
          rw [e1] at e1'; cases e1'
          cases h; cases h'
          exact ⟨rfl, by simp [Used.allPairs, hv e2 e2', hv e3 e3'], rfl, rfl, rfl⟩
        · cases h'
      · cases h
  | cast r op src dst a =>
    simp only [opD] at h h'
    split at h
    · rename_i p e
      split at h'
      · rename_i p' e'
        have hp := hv e e'
        cases src <;> cases dst <;> dsimp only at h h' <;> repeat' split at h
        all_goals first
          | (cases h; done)
          | (simp_all only [and_self, ite_true, ite_false, Option.some.injEq]
             subst h; subst h'
             exact ⟨rfl, by simp [Used.allPairs, hp], rfl, rfl, rfl⟩)
      · cases h'
    · cases h
  | gep r b off =>
    simp only [opD] at h h'
    split at h
    · rename_i p e
      split at h'
      · rename_i p' e'
        split at h
        · rename_i ho
          rw [ite_eq_left ho] at h'
          cases h; cases h'
          exact ⟨rfl, by simp [Used.allPairs, hv e e'], rfl, rfl, rfl⟩
        · cases h
      · cases h'
    · cases h
  | gepDyn r b i =>
    simp only [opD] at h h'
    split at h
    · rename_i p q e1 e2
      split at h'
      · rename_i p' q' e1' e2'
        cases h; cases h'
        exact ⟨rfl, by simp [Used.allPairs, hv e1 e1', hv e2 e2'], rfl, rfl, rfl⟩
      · cases h'
    · cases h
  | load r t p =>
    simp only [opD] at h h'
    split at h
    · rename_i p e
      split at h'
      · rename_i p' e'
        cases h; cases h'
        exact ⟨rfl, by simp [Used.allPairs, hv e e'], rfl, rfl, rfl⟩
      · cases h'
    · cases h
  | store v t p =>
    simp only [opD] at h h'
    split at h
    · rename_i p q e1 e2
      split at h'
      · rename_i p' q' e1' e2'
        cases h; cases h'
        exact ⟨rfl, by simp [Used.allPairs, hv e1 e1', hv e2 e2'], rfl, rfl, rfl⟩
      · cases h'
    · cases h
  | call r t f as =>
    simp only [opD] at h h'
    split at h
    · rename_i ps ref e1 e2
      split at h'
      · rename_i ps' ref' e1' e2'
        rw [e2] at e2'; cases e2'
        cases h; cases h'
        refine ⟨rfl, hm e1 e1', rfl, rfl, ?_⟩
        simp only [Used.calleeInB, refOf_getName e2, decide_eq_true_eq]
        exact hK f (by simp [MOp.refs])
      · cases h'
    · cases h
  | callInd r t f as =>
    simp only [opD] at h h'
    split at h
    · rename_i p ps e1 e2
      split at h'
      · rename_i p' ps' e1' e2'
        cases h; cases h'
        exact ⟨rfl, by simp only [Used.allPairs, inB, hv e1 e1', decide_true, Bool.true_and]; exact hm e2 e2', rfl, rfl, rfl⟩
      · cases h'
    · cases h
  | addressof r s =>
    simp only [opD] at h h'
    split at h
    · rename_i ref e
      rw [e] at h'
      cases h; cases h'
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      simp only [Used.calleeInB, refOf_getName e, decide_eq_true_eq]
      exact hK s (by simp [MOp.refs])
    · cases h
  | alloca r n =>
    simp only [opD] at h h'
    split at h
    · rename_i p e
      split at h'
      · rename_i p' e'
        cases h; cases h'
        exact ⟨rfl, by simp [Used.allPairs, hv e e'], rfl, rfl, rfl⟩
      · cases h'
    · cases h
  | memcpy a b n =>
    simp only [opD] at h h'
    split at h
    · rename_i p q s e1 e2 e3
      split at h'
      · rename_i p' q' s' e1' e2' e3'
        cases h; cases h'
        exact ⟨rfl, by simp [Used.allPairs, hv e1 e1', hv e2 e2', hv e3 e3'], rfl, rfl, rfl⟩
      · cases h'
    · cases h

theorem termD_pair {L L' : Names} {P P' : Labels} {K : List ByteArray} {t : MTerm} {d d' : OpD} (h : termD L P t = some d)
    (h' : termD L' P' t = some d') : DSame (pairsOf L L') (pairsOf P P') K d d' ∧ d.res = none := by
  match t, h, h' with
  | .ret v, h, h' =>
    simp only [termD] at h h'
    split at h
    · rename_i p e
      split at h'
      · rename_i p' e'
        cases h; cases h'
        exact ⟨⟨rfl, by simp [Used.allPairs, valOf_pair e e'], rfl, rfl, rfl⟩, rfl⟩
      · cases h'
    · cases h
  | .br l args, h, h' =>
    simp only [termD] at h h'
    split at h
    · rename_i ps β e1 e2
      split at h'
      · rename_i ps' β' e1' e2'
        cases h; cases h'
        exact ⟨⟨rfl, mapM_valOf_pair e1 e1', by simp [Used.allPairs, blkOf_pair e2 e2'], rfl, rfl⟩, rfl⟩
      · cases h'
    · cases h
  | .condBr b t .nil f .nil, h, h' =>
    simp only [termD] at h h'
    split at h
    · rename_i p βt βf e1 e2 e3
      split at h'
      · rename_i p' βt' βf' e1' e2' e3'
        cases h; cases h'
        exact ⟨⟨rfl, by simp [Used.allPairs, valOf_pair e1 e1'], by simp [Used.allPairs, blkOf_pair e2 e2', blkOf_pair e3 e3'], rfl, rfl⟩, rfl⟩
      · cases h'
    · cases h
  | .condBr _ _ (_ :: _) _ _, h, _ => cases h
  | .condBr _ _ .nil _ (_ :: _), h, _ => cases h
  | .switch v (.i w) dl cs, h, h' =>
    simp only [termD] at h h'
    split at h
    · rename_i p βd βs e1 e2 e3
      split at h'
      · rename_i p' βd' βs' e1' e2' e3'
        split at h
        · rename_i hk
          rw [ite_eq_left hk] at h'
          cases h; cases h'
          exact ⟨⟨rfl, by simp [Used.allPairs, valOf_pair e1 e1'],
            by simp only [Used.allPairs, inB, blkOf_pair e2 e2', decide_true, Bool.true_and]; exact mapM_blkOf_pair e3 e3', rfl, rfl⟩, rfl⟩
        · cases h
      · cases h'
    · cases h
  | .switch _ .ptr _ _, h, _ => cases h
  | .unreachable, h, h' => cases h; cases h'; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-! ## The comparison of pure-veir -/

/-- Two operations with the same description pass the check. -/
theorem opSame {c c' : WfIRContext OpCode} {V : List (ValuePtr × ValuePtr)} {B : List (BlockPtr × BlockPtr)} {K : List ByteArray}
    {o o' : OperationPtr} {d d' : OpD} (h : IsOp c o d List.nil) (h' : IsOp c' o' d' List.nil) (hs : DSame V B K d d')
    (hr : ∀ r t, d.res = some (r, t) → (ValuePtr.opResult (o.getResult 0), ValuePtr.opResult (o'.getResult 0)) ∈ V) :
    Used.opSameB c c' K V B o o' = true := by
  obtain ⟨code, props, args, res, succs⟩ := d
  obtain ⟨code', props', args', res', succs'⟩ := d'
  have he := hs.eq
  simp only [OpD.mk.injEq] at he
  obtain ⟨rfl, he, -, rfl, -⟩ := he
  cases he
  have ht := h.type
  have ht' := h'.type
  have hp := h.props
  have hp' := h'.props
  have h1 := hs.args
  have h2 := hs.succs
  have h3 := hs.keep
  have h4 := hs.callee
  dsimp only at ht ht' hp hp' h1 h2 h3 h4
  simp only [Used.opSameB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.inb, h'.inb⟩, ht'.trans ht.symm⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, fun i hi => ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [ht]; exact h3
  · rw [ht, hp, hp']
  · rw [h.resTypes, h'.resTypes]
  · rw [h.numRes, h'.numRes]
  · rw [h.numRes] at hi
    cases res' with
    | none => simp at hi
    | some q =>
      obtain rfl : i = 0 := by simpa using hi
      exact hr q.1 q.2 rfl
  · rw [h.operands, h'.operands]; exact h1
  · rw [h.succs, h'.succs]; exact h2
  · rw [ht, hp]; exact h4

theorem lastOp_next {c : WfIRContext OpCode} {β : BlockPtr} {o : OperationPtr} (hβ : β.InBounds c.raw) (ho : o.InBounds c.raw)
    (h : β.getLastOp! c.raw = some o) : o.getNextOp! c.raw = none :=
  ((IRContext.WellFormed.lastOp!_eq_some_iff hβ ho c.wellFormed).1 h).2

/-- The operations of a block. -/
theorem opsSame {c c' : WfIRContext OpCode} {L L' : Names} {P P' : Labels} {β β' : BlockPtr} {t : MTerm} {K : List ByteArray}
    (hβ : β.InBounds c.raw) (hβ' : β'.InBounds c'.raw) : ∀ {ops : List MOp} {o o' : OperationPtr} {n : Nat}, ops.length < n →
      (∀ op ∈ ops, ∀ r ∈ op.refs, sym r ∈ K) → OpsIs c L P β t ops o → OpsIs c' L' P' β' t ops o' →
        Used.chainSameB c c' K (pairsOf L L') (pairsOf P P') n o o' = true
  | [], o, o', n + 1, _, _, ⟨⟨d, hd, hi⟩, hl⟩, ⟨⟨d', hd', hi'⟩, hl'⟩ => by
    obtain ⟨hs, hn⟩ := termD_pair (K := K) hd hd'
    simp only [Used.chainSameB, opSame hi hi' hs (fun r t h => by rw [hn] at h; cases h), lastOp_next hβ hi.inb hl,
      lastOp_next hβ' hi'.inb hl', Bool.and_self]
  | op :: ops, o, o', n + 1, hlen, hK, ⟨⟨d, hd, hi, hr⟩, o1, hn, h⟩, ⟨⟨d', hd', hi', hr'⟩, o1', hn', h'⟩ => by
    have hs : DSame (pairsOf L L') (pairsOf P P') K d d' := opD_pair hd hd' (hK op List.mem_cons_self)
    have ih := opsSame hβ hβ' (n := n) (by simpa using hlen) (fun x hx => hK x (List.mem_cons_of_mem _ hx)) h h'
    simp only [Used.chainSameB, hn, hn', ih, Bool.and_true]
    refine opSame hi hi' hs fun r t e => ?_
    have e' : d'.res = some (r, t) := by rw [hs.eq]; exact e
    exact mem_pairsOf.2 ⟨r, t, hr r t e, hr' r t e'⟩
  | _, _, _, 0, h, _, _, _ => absurd h (Nat.not_lt_zero _)

/-- **The function `fn` in two contexts passes the comparison of pure-veir**, with the pairs of names and labels. -/
theorem fnSame {c c' : WfIRContext OpCode} {fn : MFunc} {f : FnOp c} {f' : FnOp c'} {L L' : Names} {P P' : Labels} {K : List ByteArray}
    (h : FnIs c fn f.1 L P) (h' : FnIs c' fn f'.1 L' P') (hne : fn.blocks ≠ []) (hK : ∀ r ∈ fn.refs, sym r ∈ K) {n : Nat}
    (hn : ∀ b ∈ fn.blocks, b.ops.size < n) : Used.funcSameLB K n (pairsOf L L') (pairsOf P P') f f' = true := by
  simp only [Used.funcSameLB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨pairs_valsB h.names h'.names, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨β, β'⟩ hm
    obtain ⟨l, ts, h1, h2⟩ := mem_pairsOf.1 hm
    obtain ⟨b, hb, rfl⟩ := h.only l _ h1
    obtain ⟨β1, hb1, o, hf, ho⟩ := h.blocks b hb
    obtain ⟨β2, hb2, o', hf', ho'⟩ := h'.blocks b hb
    have e1 := hb1.1
    rw [h1] at e1; cases e1
    have e2 := hb2.1
    rw [h2] at e2; cases e2
    have hβ := h.labs.inb h1
    have hβ' := h'.labs.inb h2
    simp only [Used.blockSameB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨hβ, hβ'⟩, by rw [h'.labs.nargs h2, h.labs.nargs h1]⟩, fun i hi => ?_⟩, ?_⟩
    · rw [h.labs.nargs h1, List.length_map] at hi
      exact mem_pairsOf.2 ⟨_, _, hb1.2 i hi, hb2.2 i hi⟩
    · rw [hf, hf']
      refine opsSame hβ hβ' (by simpa using hn b hb) (fun op hop r hr => hK r ?_) ho ho'
      exact List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨op, hop, hr⟩⟩
  · rw [← OperationPtr.getNumRegions!_eq_getNumRegions f.2.1]; exact h.regs
  · rw [← OperationPtr.getNumRegions!_eq_getNumRegions f'.2.1]; exact h'.regs
  · cases hbs : fn.blocks with
    | nil => exact absurd hbs hne
    | cons b0 more =>
      obtain ⟨β, h1, h2⟩ := h.first b0 more hbs
      obtain ⟨β', h1', h2'⟩ := h'.first b0 more hbs
      have e : ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! c.raw = some β := h2
      have e' : ((ModuleEnv.funcOp f').getFunctionBody!).getFirstBlock! c'.raw = some β' := h2'
      rw [e, e']
      exact decide_eq_true (mem_pairsOf.2 ⟨_, _, h1.1, h1'.1⟩)

theorem size_le_sum : ∀ {bs : List MBlock} {b : MBlock}, b ∈ bs → b.ops.size ≤ (bs.map (·.ops.size)).sum
  | b' :: bs, b, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (size_le_sum h) (Nat.le_add_left _ _)

/-- **The same function in two built modules**, without a bound on its size. -/
theorem build_same {m m' : MModule} {b b' : Built} (h : buildModule m = some b) (h' : buildModule m' = some b') {fn : MFunc}
    (hf : fn ∈ m.funcs) (hf' : fn ∈ m'.funcs) (hne : fn.blocks ≠ []) {K : List ByteArray} (hK : ∀ r ∈ fn.refs, sym r ∈ K)
    {f : FnOp b.ctx} {f' : FnOp b'.ctx} (e : b.functions[sym fn.name]? = some f) (e' : b'.functions[sym fn.name]? = some f') :
    ∃ n V B, Used.funcSameLB K n V B f f' = true := by
  obtain ⟨g, hg, L, P, hs⟩ := buildModule_is h fn hf hne
  obtain ⟨g', hg', L', P', hs'⟩ := buildModule_is h' fn hf' hne
  rw [e] at hg; cases hg
  rw [e'] at hg'; cases hg'
  refine ⟨(fn.blocks.map (·.ops.size)).sum + 1, _, _, fnSame hs hs' hne hK fun b hb => ?_⟩
  exact Nat.lt_succ_of_le (size_le_sum hb)

end Middle.Inline.Checks
