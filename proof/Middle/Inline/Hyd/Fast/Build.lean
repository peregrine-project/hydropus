import Middle.Inline.Hyd.Fast.Chain
import Middle.RouteRR.RcM.Check
import PureVeir.Proof.InlineDec.Basic

/-!
# VeIR's module from the emitted module, with tables

`buildModule` looks up the value of each operand in the list of all names of the function, and the block of each label in the list of the labels. Here
the names and the labels are in hash tables. An operation gets the short list of the names that it reads (`opD_congr`, `termD_congr`), so `opD` and
`termD` stay as they are.

* `buildModule_csimp`: `buildModule` is `buildModuleF`.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Middle.RouteRR.RcM

namespace Middle.Inline.Hyd.Fast

/-! ## An operation reads only its operands -/

/-- The pairs of the names `xs` in a table. -/
def sel {β : Type} (T : Std.HashMap String β) (xs : List String) : List (String × β) := xs.filterMap fun x => T[x]?.map fun v => (x, v)

theorem sel_lookup {β : Type} (T : Std.HashMap String β) {x : String} : ∀ {xs : List String}, x ∈ xs → (sel T xs).lookup x = T[x]?
  | [], h => nomatch h
  | y :: xs, h => by
    rw [sel, List.filterMap_cons]
    by_cases hy : y = x
    · subst hy
      cases hT : T[y]? with
      | none =>
        simp only [Option.map_none]
        by_cases hx : y ∈ xs
        · exact (sel_lookup T hx).trans hT
        · refine List.lookup_eq_none_iff.2 fun p hp => ?_
          obtain ⟨z, hz, hz1⟩ := List.mem_filterMap.1 hp
          obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hz1
          simp only [bne_iff_ne]
          rintro rfl
          exact hx hz
      | some v => simp
    · have h' := (List.mem_cons.1 h).resolve_left (Ne.symm hy)
      cases hT : T[y]? with
      | none => exact sel_lookup T h'
      | some v =>
        simp only [Option.map_some, List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm hy)]
        exact sel_lookup T h'

theorem valOf_congr {L L' : Names} {a : MArg} (h : L.lookup a.1 = L'.lookup a.1) : valOf L a = valOf L' a := by
  unfold valOf; rw [h]

theorem vals_congr {L L' : Names} {args : List MArg} (h : ∀ x ∈ args.map (·.1), L.lookup x = L'.lookup x) :
    args.mapM (valOf L) = args.mapM (valOf L') := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    rw [List.mapM_cons, List.mapM_cons, valOf_congr (h a.1 (by simp)), ih fun x hx => h x (by simp at hx ⊢; exact .inr hx)]

theorem blkOf_congr {P P' : Labels} {l : String} (ts : List MTy) (h : P.lookup l = P'.lookup l) : blkOf P l ts = blkOf P' l ts := by
  unfold blkOf; rw [h]

theorem opD_congr {L L' : Names} (o : MOp) (h : ∀ x ∈ opReads o, L.lookup x = L'.lookup x) : opD L o = opD L' o := by
  have v : ∀ (x : String) (t : MTy), x ∈ opReads o → valOf L (x, t) = valOf L' (x, t) := fun x t hx => valOf_congr (h x hx)
  cases o with
  | const r ty _ => cases ty <;> rfl
  | binop r op ty a b => cases ty <;> simp only [opD, v a _ (by simp [opReads]), v b _ (by simp [opReads])]
  | icmp r p ty a b => cases ty <;> simp only [opD, v a _ (by simp [opReads]), v b _ (by simp [opReads])]
  | cast r op s d a => simp only [opD, v a _ (by simp [opReads])]
  | gep r b off => simp only [opD, v b _ (by simp [opReads])]
  | gepDyn r b i => simp only [opD, v b _ (by simp [opReads]), v i _ (by simp [opReads])]
  | load r ty p => simp only [opD, v p _ (by simp [opReads])]
  | store a ty p => simp only [opD, v a _ (by simp [opReads]), v p _ (by simp [opReads])]
  | call r ty f args => simp only [opD, vals_congr (args := args) fun x hx => h x hx]
  | callInd r ty fp args =>
    simp only [opD, v fp _ (by simp [opReads]), vals_congr (args := args) fun x hx => h x (List.mem_cons_of_mem _ hx)]
  | addressof r s => rfl
  | alloca r n => simp only [opD, v n _ (by simp [opReads])]
  | memcpy d s n => simp only [opD, v d _ (by simp [opReads]), v s _ (by simp [opReads]), v n _ (by simp [opReads])]

theorem termD_congr {L L' : Names} {P P' : Labels} (t : MTerm) (h : ∀ x ∈ termReads t, L.lookup x = L'.lookup x)
    (hP : ∀ l ∈ termTargets t, P.lookup l = P'.lookup l) : termD L P t = termD L' P' t := by
  cases t with
  | ret v => simp only [termD, valOf_congr (h v.1 (by simp [termReads]))]
  | br l args => simp only [termD, vals_congr (args := args) fun x hx => h x hx, blkOf_congr _ (hP l (by simp [termTargets]))]
  | condBr c t ta f fa =>
    cases ta with
    | cons _ _ => rfl
    | nil => cases fa with
      | cons _ _ => rfl
      | nil =>
        simp only [termD, valOf_congr (a := (c, .i 1)) (h c (by simp [termReads])), blkOf_congr _ (hP t (by simp [termTargets])),
          blkOf_congr _ (hP f (by simp [termTargets]))]
  | switch v ty d cs =>
    cases ty with
    | ptr => rfl
    | i w =>
      have hc : (cs.mapM fun q => blkOf P q.2 List.nil) = cs.mapM fun q => blkOf P' q.2 List.nil := by
        have hc : ∀ q ∈ cs, blkOf P q.2 List.nil = blkOf P' q.2 List.nil := fun q hq =>
          blkOf_congr _ (hP _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq)))
        clear hP h
        induction cs with
        | nil => rfl
        | cons q cs ih => rw [List.mapM_cons, List.mapM_cons, hc q (by simp), ih fun q hq => hc q (List.mem_cons_of_mem _ hq)]
      simp only [termD, valOf_congr (a := (v, .i w)) (h v (by simp [termReads])), blkOf_congr _ (hP d (by simp [termTargets])), hc]
  | unreachable => rfl

/-! ## The operations of a function -/

/-- The names in scope, in a table. -/
abbrev NTab := Std.HashMap String (ValuePtr × MTy)

/-- The labels, in a table. -/
abbrev LTab := Std.HashMap String (BlockPtr × List MTy)

/-- The table has the pairs of the list. -/
def OfL {β : Type} (T : Std.HashMap String β) (L : List (String × β)) : Prop := ∀ x, T[x]? = L.lookup x

/-- The two results are the same, with a table in place of the list. -/
def SameR {α β : Type} : Option (α × Std.HashMap String β) → Option (α × List (String × β)) → Prop
  | some (c, T), some (c', L) => c = c' ∧ OfL T L
  | none, none => True
  | some _, none => False
  | none, some _ => False

/-- `bind` on a table. -/
def bindF (T : NTab) (r : String) (p : ValuePtr) (t : MTy) : Option NTab := if T.contains r then none else some (T.insert r (p, t))

theorem OfL.cons {β : Type} {T : Std.HashMap String β} {L : List (String × β)} (h : OfL T L) (r : String) (v : β) : OfL (T.insert r v) ((r, v) :: L) := by
  intro x
  rw [Std.HashMap.getElem?_insert, List.lookup_cons, h x, Bool.beq_comm]
  cases x == r <;> rfl

theorem OfL.contains {β : Type} {T : Std.HashMap String β} {L : List (String × β)} (h : OfL T L) (r : String) : T.contains r = (L.lookup r).isSome := by
  rw [← h r, Std.HashMap.contains_eq_isSome_getElem?]

/-- A result of `bind` and one of `bindF`. -/
def SameB : Option NTab → Option Names → Prop
  | some T, some L => OfL T L
  | none, none => True
  | some _, none => False
  | none, some _ => False

theorem bindF_same {T : NTab} {L : Names} (h : OfL T L) (r : String) (p : ValuePtr) (t : MTy) : SameB (bindF T r p t) (bind L r p t) := by
  unfold bindF Middle.RouteRR.RcM.bind
  rw [h.contains r]
  cases L.lookup r with
  | none => exact h.cons r (p, t)
  | some _ => trivial

/-- `bindRes` on a table. -/
def bindResF (T : NTab) (o : OperationPtr) : Option (String × MTy) → Option NTab
  | some (r, t) => bindF T r (.opResult (o.getResult 0)) t
  | none => some T

theorem bindResF_same {T : NTab} {L : Names} (h : OfL T L) (o : OperationPtr) (r : Option (String × MTy)) : SameB (bindResF T o r) (bindRes L o r) := by
  cases r with
  | none => exact h
  | some q => exact bindF_same h _ _ _

/-- `buildOps` on tables. -/
def buildOpsF (β : BlockPtr) (P : LTab) (t : MTerm) : List MOp → WfIRContext OpCode → NTab → Option (WfIRContext OpCode × NTab)
  | [], c, T =>
    match termD (sel T (termReads t)) (sel P (termTargets t)) t with
    | some d =>
      match emit c β d with
      | some (c', _) => some (c', T)
      | none => none
    | none => none
  | o :: os, c, T =>
    match opD (sel T (opReads o)) o with
    | some d =>
      match emit c β d with
      | some (c', p) =>
        match bindResF T p d.res with
        | some T' => buildOpsF β P t os c' T'
        | none => none
      | none => none
    | none => none

theorem buildOpsF_same {β : BlockPtr} {P : LTab} {P' : Labels} (hP : OfL P P') (t : MTerm) :
    ∀ (os : List MOp) (c : WfIRContext OpCode) (T : NTab) (L : Names), OfL T L → SameR (buildOpsF β P t os c T) (buildOps β P' t os c L)
  | [], c, T, L, h => by
    rw [buildOpsF, buildOps, termD_congr (L' := L) (P' := P') t (fun x hx => (sel_lookup T hx).trans (h x))
      fun x hx => (sel_lookup P hx).trans (hP x)]
    cases termD L P' t with
    | none => trivial
    | some d =>
      dsimp only
      cases emit c β d with
      | none => trivial
      | some q => exact ⟨rfl, h⟩
  | o :: os, c, T, L, h => by
    rw [buildOpsF, buildOps, opD_congr (L' := L) o fun x hx => (sel_lookup T hx).trans (h x)]
    cases opD L o with
    | none => trivial
    | some d =>
      dsimp only
      cases emit c β d with
      | none => trivial
      | some q =>
        obtain ⟨c', p⟩ := q
        dsimp only
        have hb := bindResF_same h p d.res
        cases h1 : bindResF T p d.res <;> cases h2 : bindRes L p d.res <;> rw [h1, h2] at hb
        · trivial
        · exact hb.elim
        · exact hb.elim
        · exact buildOpsF_same hP t os c' _ _ hb

/-- `bindArgs` on a table. -/
def bindArgsF (β : BlockPtr) : Nat → List MArg → NTab → Option NTab
  | _, [], T => some T
  | i, (a, t) :: as, T =>
    match bindF T a (.blockArgument (β.getArgument i)) t with
    | some T' => bindArgsF β (i + 1) as T'
    | none => none

theorem bindArgsF_same (β : BlockPtr) : ∀ (i : Nat) (as : List MArg) (T : NTab) (L : Names), OfL T L → SameB (bindArgsF β i as T) (bindArgs β i as L)
  | _, [], _, _, h => h
  | i, (a, t) :: as, T, L, h => by
    rw [bindArgsF, Middle.RouteRR.RcM.bindArgs]
    have hb := bindF_same h a (.blockArgument (β.getArgument i)) t
    cases h1 : bindF T a (.blockArgument (β.getArgument i)) t <;> cases h2 : bind L a (.blockArgument (β.getArgument i)) t <;> rw [h1, h2] at hb
    · trivial
    · exact hb.elim
    · exact hb.elim
    · exact bindArgsF_same β (i + 1) as _ _ hb

/-- `buildBlocks` on tables. -/
def buildBlocksF (rg : RegionPtr) : List MBlock → WfIRContext OpCode → NTab → LTab → Option (WfIRContext OpCode × NTab × LTab)
  | [], c, T, P => some (c, T, P)
  | b :: bs, c, T, P =>
    if h : rg.InBounds c.raw then
      if P.contains b.label then none else
        match WfRewriter.createBlock c (b.args.map fun a => E2E.Tm a.2).toArray (some (.atEnd rg))
            (by simpa [Option.maybe, BlockInsertPoint.InBounds] using h) with
        | some (c', β) =>
          match bindArgsF β 0 b.args T with
          | some T' => buildBlocksF rg bs c' T' (P.insert b.label (β, b.args.map (·.2)))
          | none => none
        | none => none
    else none

/-- The two results are the same, with tables in place of the lists. -/
def SameBl : Option (WfIRContext OpCode × NTab × LTab) → Option (WfIRContext OpCode × Names × Labels) → Prop
  | some (c, T, P), some (c', L, P') => c = c' ∧ OfL T L ∧ OfL P P'
  | none, none => True
  | some _, none => False
  | none, some _ => False

theorem buildBlocksF_same (rg : RegionPtr) : ∀ (bs : List MBlock) (c : WfIRContext OpCode) (T : NTab) (L : Names) (P : LTab) (P' : Labels),
    OfL T L → OfL P P' → SameBl (buildBlocksF rg bs c T P) (buildBlocks rg bs c L P')
  | [], _, _, _, _, _, h, hP => ⟨rfl, h, hP⟩
  | b :: bs, c, T, L, P, P', h, hP => by
    rw [buildBlocksF, buildBlocks]
    split
    · rw [hP.contains]
      cases P'.lookup b.label with
      | some _ => trivial
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        generalize WfRewriter.createBlock c _ _ _ = r
        rcases r with _ | ⟨c', β⟩
        · trivial
        · dsimp only
          have hb := bindArgsF_same β 0 b.args T L h
          cases h1 : bindArgsF β 0 b.args T <;> cases h2 : Middle.RouteRR.RcM.bindArgs β 0 b.args L <;> rw [h1, h2] at hb
          · trivial
          · exact hb.elim
          · exact hb.elim
          · exact buildBlocksF_same rg bs c' _ _ _ _ hb (hP.cons _ _)
    · trivial

/-- `fillBlocks` on tables. -/
def fillBlocksF (P : LTab) : List MBlock → WfIRContext OpCode → NTab → Option (WfIRContext OpCode × NTab)
  | [], c, T => some (c, T)
  | b :: bs, c, T =>
    match P[b.label]? with
    | some (β, _) =>
      match buildOpsF β P b.term b.ops.toList c T with
      | some (c', T') => fillBlocksF P bs c' T'
      | none => none
    | none => none

theorem fillBlocksF_same {P : LTab} {P' : Labels} (hP : OfL P P') : ∀ (bs : List MBlock) (c : WfIRContext OpCode) (T : NTab) (L : Names),
    OfL T L → SameR (fillBlocksF P bs c T) (fillBlocks P' bs c L)
  | [], _, _, _, h => ⟨rfl, h⟩
  | b :: bs, c, T, L, h => by
    rw [fillBlocksF, fillBlocks, hP]
    cases P'.lookup b.label with
    | none => trivial
    | some q =>
      obtain ⟨β, ts⟩ := q
      dsimp only
      have hb := buildOpsF_same (β := β) hP b.term b.ops.toList c T L h
      cases h1 : buildOpsF β P b.term b.ops.toList c T <;> cases h2 : buildOps β P' b.term b.ops.toList c L <;> rw [h1, h2] at hb
      · trivial
      · exact hb.elim
      · exact hb.elim
      · rename_i p q
        obtain ⟨c1, T1⟩ := p
        obtain ⟨c2, L2⟩ := q
        obtain ⟨rfl, h'⟩ := hb
        exact fillBlocksF_same hP bs c1 T1 L2 h'

/-- `buildFunc` on tables. -/
def buildFuncF (mb : BlockPtr) (fn : MFunc) (c : WfIRContext OpCode) : Option (WfIRContext OpCode × OperationPtr) :=
  if entryOK fn then
    match WfRewriter.createRegion c with
    | some (c1, rg) =>
      match buildBlocksF rg fn.blocks c1 {} {} with
      | some (c2, T, P) =>
        match fillBlocksF P fn.blocks c2 T with
        | some (c3, _) => emit c3 mb (funcD fn) (List.cons rg List.nil)
        | none => none
      | none => none
    | none => none
  else none

@[csimp] theorem buildFunc_csimp : @buildFunc = @buildFuncF := by
  funext mb fn c
  unfold buildFunc buildFuncF
  split
  · rcases WfRewriter.createRegion c with _ | ⟨c1, rg⟩
    · rfl
    · dsimp only
      have h := buildBlocksF_same rg fn.blocks c1 {} List.nil {} List.nil (fun _ => by simp) (fun _ => by simp)
      cases h1 : buildBlocksF rg fn.blocks c1 {} {} <;> cases h2 : buildBlocks rg fn.blocks c1 List.nil List.nil <;> rw [h1, h2] at h
      · exact h.elim
      · exact h.elim
      · rename_i p q
        obtain ⟨c2, T, P⟩ := p
        obtain ⟨c2', L, P'⟩ := q
        obtain ⟨rfl, hT, hP⟩ := h
        dsimp only
        have h := fillBlocksF_same hP fn.blocks c2 T L hT
        cases h1 : fillBlocksF P fn.blocks c2 T <;> cases h2 : fillBlocks P' fn.blocks c2 L <;> rw [h1, h2] at h
        · exact h.elim
        · exact h.elim
        · rename_i p q
          obtain ⟨c3, T3⟩ := p
          obtain ⟨c3', L3⟩ := q
          obtain ⟨rfl, -⟩ := h
          rfl
  · rfl

/-- `buildFuncs` with the fast `buildFunc`. -/
def buildFuncsF (mb : BlockPtr) : List MFunc → WfIRContext OpCode → Option (WfIRContext OpCode × List (String × OperationPtr))
  | [], c => some (c, List.nil)
  | fn :: fns, c =>
    match buildFunc mb fn c with
    | some (c', o) =>
      match buildFuncsF mb fns c' with
      | some (c'', fs) => some (c'', if fn.blocks.isEmpty then fs else (fn.name, o) :: fs)
      | none => none
    | none => none

@[csimp] theorem buildFuncs_csimp : @buildFuncs = @buildFuncsF := by
  funext mb fns
  induction fns with
  | nil => rfl
  | cons fn fns ih => funext c; rw [buildFuncs, buildFuncsF, ih]; rfl

/-- `buildModule` with tables. -/
def buildModuleF (m : MModule) : Option Built :=
  if nodupF (m.funcs.map (·.name)) {} then
    match WfIRContext.create OpCode with
    | some (c, mop) =>
      match (mop.getRegion! c.raw 0).getFirstBlock! c.raw with
      | some mb =>
        match buildFuncs mb m.funcs c with
        | some (c', fs) =>
          match fs.mapM (asFn c') with
          | some fs' => some ⟨c', mop, fs'⟩
          | none => none
        | none => none
      | none => none
    | none => none
  else none

@[csimp] theorem buildModule_csimp : @buildModule = @buildModuleF := by
  funext m
  unfold buildModule buildModuleF
  rw [nodupF_eq]
  simp only [decide_eq_true_eq]
  rfl

end Middle.Inline.Hyd.Fast
