import Hydropus.Print.RenameRun
import Hydropus.Print.Labels
import Middle.Inline.Checks.Part

/-!
# The module that is printed as LLVM IR has the runs of the module of the theorems

The third part. `RenameRun.lean` compares two modules of VeIR. Here they are the ones that are built from a module and from the module with other symbols and labels.

* `renFn`, `renMod`: other symbols (`r`) in the whole module, and other labels in each function (`rl`).
* `fn_ren`, `mod_ren`: the built modules are `ModRen`.
* `mod_alike`: **the runs are the same but for the symbols of the memory**, in both directions. `llvmModule_alike`: this for `llvmModule`.
* `startMem_rel`: a memory to start from: that of the module, with the functions at the same addresses under their new symbols.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Used Middle.RouteRR.RcM Middle.Inline.Checks
open E2E (Tm)

namespace Hydropus.Rename

/-! ## Descriptions of operations -/

/-- The blocks of the labels `l` and `rl l` with the same types of arguments. -/
def lblPairs (rl : String → String) (P P' : Labels) : List (BlockPtr × BlockPtr) :=
  P.filterMap fun q => match P.lookup q.1, P'.lookup (rl q.1) with
    | some (p, t), some (p', t') => if t = t' then some (p, p') else none
    | _, _ => none

theorem mem_lblPairs {rl : String → String} {P P' : Labels} {p p' : BlockPtr} :
    (p, p') ∈ lblPairs rl P P' ↔ ∃ s t, P.lookup s = some (p, t) ∧ P'.lookup (rl s) = some (p', t) := by
  unfold lblPairs
  rw [List.mem_filterMap]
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

/-- What is the same in the descriptions of an operation and of the one with other symbols and labels. -/
structure DRen (S : List (ByteArray × ByteArray)) (V : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr)) (d d' : OpD) : Prop where
  eq : ∃ p', d' = { d with props := p', args := d'.args, succs := d'.succs } ∧ PropRen S (.llvm d.code) d.props p'
  args : allPairs (inB V) d.args d'.args = true
  succs : allPairs (inB B) d.succs d'.succs = true

variable {S : List (ByteArray × ByteArray)}

theorem prop_refl {c : Llvm} (h : plainCode c = true) (p : propertiesOf (OpCode.llvm c)) : PropRen S (.llvm c) p p := by
  cases c <;> first | exact ⟨rfl, rfl⟩ | (exact absurd h (by decide))

theorem binopCode_plain {op : String} {c : Llvm} (h : binopCode op = some c) : plainCode c = true := by
  unfold binopCode at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem opD_prop {L : Names} {o : MOp} {d : OpD} (h : opD L o = some d) (ho : o.refs = .nil) : PropRen S (.llvm d.code) d.props d.props := by
  cases o <;> first | (cases ho; done) | skip
  case binop r op t a b =>
    cases t with
    | ptr => cases h
    | i w =>
      simp only [opD] at h
      split at h
      · rename_i c hc
        split at h
        · cases h; exact prop_refl (binopCode_plain hc) _
        · cases h
      · cases h
  case callInd =>
    simp only [opD] at h
    split at h
    · cases h; exact .inl ⟨rfl, rfl⟩
    · cases h
  case const r t v => cases t <;> cases h; exact ⟨rfl, rfl⟩
  case icmp r p t a b =>
    cases t with
    | ptr => cases h
    | i w =>
      simp only [opD] at h
      split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
  all_goals
    simp only [opD] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)

theorem opSyms_self {r : String → String} {o : MOp} (ho : o.refs = .nil) : opSyms r o = o := by
  cases o <;> first | rfl | (cases ho; done)

theorem opD_ren {r : String → String} {L L' : Names} {B : List (BlockPtr × BlockPtr)} {o : MOp} {d d' : OpD} (h : opD L o = some d)
    (h' : opD L' (opSyms r o) = some d') (hS : ∀ n ∈ o.refs, (sym n, sym (r n)) ∈ S) : DRen S (pairsOf L L') B d d' := by
  have key : o.refs = .nil → DRen S (pairsOf L L') B d d' := fun ho => by
    rw [opSyms_self ho] at h'
    have hs : DSame (pairsOf L L') B (o.refs.map sym) d d' := opD_pair h h' fun n hn => List.mem_map.2 ⟨n, hn, rfl⟩
    exact ⟨⟨d.props, hs.eq, opD_prop h ho⟩, hs.args, hs.succs⟩
  cases o with
  | call x t f as =>
    simp only [opSyms, opD] at h h'
    split at h
    · rename_i ps ref e1 e2
      split at h'
      · rename_i ps' ref' e1' e2'
        cases h; cases h'
        exact ⟨⟨_, rfl, .inr ⟨ref, ref', _, _, hS f (by simp [MOp.refs]), rfl, refOf_getName e2, refOf_getName e2', rfl⟩⟩, mapM_valOf_pair e1 e1', rfl⟩
      · cases h'
    · cases h
  | addressof x s =>
    simp only [opSyms, opD] at h h'
    split at h
    · rename_i ref e
      split at h'
      · rename_i ref' e'
        cases h; cases h'
        exact ⟨⟨_, rfl, _, _, hS s (by simp [MOp.refs]), refOf_getName e, refOf_getName e'⟩, rfl, rfl⟩
      · cases h'
    · cases h
  | _ => exact key rfl

theorem blkOf_ren {rl : String → String} {P P' : Labels} {l : String} {ts : List MTy} {β β' : BlockPtr} (h : blkOf P l ts = some β) (h' : blkOf P' (rl l) ts = some β') :
    (β, β') ∈ lblPairs rl P P' := mem_lblPairs.2 ⟨_, _, blkOf_lookup h, blkOf_lookup h'⟩

theorem mapM_blkOf_ren {rl : String → String} {P P' : Labels} : ∀ {cs : List (Nat × String)} {ps ps' : List BlockPtr},
    cs.mapM (fun q => blkOf P q.2 List.nil) = some ps → (cs.map fun p => (p.1, rl p.2)).mapM (fun q => blkOf P' q.2 List.nil) = some ps' →
      allPairs (inB (lblPairs rl P P')) ps ps' = true
  | [], ps, ps', h, h' => by
    obtain rfl : ps = List.nil := by simpa using h.symm
    obtain rfl : ps' = List.nil := by simpa using h'.symm
    rfl
  | a :: as, ps, ps', h, h' => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h h'
    obtain ⟨p, hp, qs, hq, rfl⟩ := h
    obtain ⟨p', hp', qs', hq', rfl⟩ := h'
    simp [allPairs, blkOf_ren hp hp', mapM_blkOf_ren hq hq']

theorem switchProps_ren (rl : String → String) (w : Nat) (cs : List (Nat × String)) : switchProps w (cs.map fun p => (p.1, rl p.2)) = switchProps w cs := by
  unfold switchProps
  have h1 : (cs.map fun p => (p.1, rl p.2)).map (·.1) = cs.map (·.1) := by simp [Function.comp_def]
  have h2 : ((cs.map fun p => (p.1, rl p.2)).map fun _ => (0 : Int)) = cs.map fun _ => 0 := by simp [Function.comp_def]
  rw [h1, h2]
  match cs with
  | [] => rfl
  | [_] => rfl
  | a :: b :: cs => simp [Function.comp_def]

theorem termD_ren {rl : String → String} {L L' : Names} {P P' : Labels} {t : MTerm} {d d' : OpD} (h : termD L P t = some d)
    (h' : termD L' P' (termLabels rl t) = some d') : DRen S (pairsOf L L') (lblPairs rl P P') d d' ∧ d.res = none := by
  match t, h, h' with
  | .ret v, h, h' =>
    simp only [termLabels, termD] at h h'
    split at h
    · rename_i p e
      split at h'
      · rename_i p' e'
        cases h; cases h'
        exact ⟨⟨⟨_, rfl, rfl, rfl⟩, by simp [allPairs, valOf_pair e e'], rfl⟩, rfl⟩
      · cases h'
    · cases h
  | .br l args, h, h' =>
    simp only [termLabels, termD] at h h'
    split at h
    · rename_i ps β e1 e2
      split at h'
      · rename_i ps' β' e1' e2'
        cases h; cases h'
        exact ⟨⟨⟨_, rfl, rfl, rfl⟩, mapM_valOf_pair e1 e1', by simp [allPairs, blkOf_ren e2 e2']⟩, rfl⟩
      · cases h'
    · cases h
  | .condBr b t .nil f .nil, h, h' =>
    simp only [termLabels, termD] at h h'
    split at h
    · rename_i p βt βf e1 e2 e3
      split at h'
      · rename_i p' βt' βf' e1' e2' e3'
        cases h; cases h'
        exact ⟨⟨⟨_, rfl, rfl, rfl⟩, by simp [allPairs, valOf_pair e1 e1'], by simp [allPairs, blkOf_ren e2 e2', blkOf_ren e3 e3']⟩, rfl⟩
      · cases h'
    · cases h
  | .condBr _ _ (_ :: _) _ _, h, _ => cases h
  | .condBr _ _ .nil _ (_ :: _), h, _ => cases h
  | .switch v (.i w) dl cs, h, h' =>
    simp only [termLabels, termD] at h h'
    split at h
    · rename_i p βd βs e1 e2 e3
      split at h'
      · rename_i p' βd' βs' e1' e2' e3'
        split at h
        · split at h'
          · cases h; cases h'
            exact ⟨⟨⟨_, rfl, rfl, switchProps_ren rl w cs⟩, by simp [allPairs, valOf_pair e1 e1'],
              by simp only [allPairs, inB, blkOf_ren e2 e2', decide_true, Bool.true_and]; exact mapM_blkOf_ren e3 e3'⟩, rfl⟩
          · cases h'
        · cases h
      · cases h'
    · cases h
  | .switch _ .ptr _ _, h, _ => cases h
  | .unreachable, h, h' => cases h; cases h'; exact ⟨⟨⟨_, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩

/-! ## Operations, blocks and functions -/

theorem op_isRen {c c' : WfIRContext OpCode} {V : List (ValuePtr × ValuePtr)} {B : List (BlockPtr × BlockPtr)}
    {o o' : OperationPtr} {d d' : OpD} (h : IsOp c o d List.nil) (h' : IsOp c' o' d' List.nil) (hs : DRen S V B d d')
    (hr : ∀ r t, d.res = some (r, t) → (ValuePtr.opResult (o.getResult 0), ValuePtr.opResult (o'.getResult 0)) ∈ V) : OpRen c c' S V B o o' := by
  obtain ⟨code, props, args, res, succs⟩ := d
  obtain ⟨code', props', args', res', succs'⟩ := d'
  obtain ⟨⟨p', he, hp0⟩, h1, h2⟩ := hs
  simp only [OpD.mk.injEq] at he
  obtain ⟨rfl, he, -, rfl, -⟩ := he
  cases he
  have ht := h.type
  have ht' := h'.type
  have hp := h.props
  have hp' := h'.props
  dsimp only at ht ht' hp hp' h1 h2 hp0
  refine ⟨h.inb, h'.inb, ht'.trans ht.symm, ?_, by rw [h.resTypes, h'.resTypes], by rw [h.numRes, h'.numRes], fun i hi => ?_, ?_, ?_⟩
  · rw [ht, hp, hp']; exact hp0
  · rw [h.numRes] at hi
    cases res' with
    | none => simp at hi
    | some q =>
      obtain rfl : i = 0 := by simpa using hi
      exact hr q.1 q.2 rfl
  · rw [h.operands, h'.operands]; exact h1
  · rw [h.succs, h'.succs]
    obtain ⟨a1, a2⟩ := allPairs_get h2
    exact ⟨by simpa using a1, fun i β β' e e' => of_decide_eq_true (a2 i β β' (by simpa using e) (by simpa using e'))⟩

theorem ops_ren {r rl : String → String} {c c' : WfIRContext OpCode} {L L' : Names} {P P' : Labels} {β β' : BlockPtr} {t : MTerm}
    (hβ : β.InBounds c.raw) (hβ' : β'.InBounds c'.raw) : ∀ {ops : List MOp} {o o' : OperationPtr},
      (∀ op ∈ ops, ∀ n ∈ op.refs, (sym n, sym (r n)) ∈ S) → OpsIs c L P β t ops o → OpsIs c' L' P' β' (termLabels rl t) (ops.map (opSyms r)) o' →
        ChainRen c c' S (pairsOf L L') (lblPairs rl P P') o o'
  | [], o, o', _, ⟨⟨d, hd, hi⟩, hl⟩, ⟨⟨d', hd', hi'⟩, hl'⟩ => by
    obtain ⟨hs, hn⟩ := termD_ren (S := S) hd hd'
    exact .last (op_isRen hi hi' hs fun r t h => by rw [hn] at h; cases h) (lastOp_next hβ hi.inb hl) (lastOp_next hβ' hi'.inb hl')
  | op :: ops, o, o', hK, ⟨⟨d, hd, hi, hr⟩, o1, hn, h⟩, ⟨⟨d', hd', hi', hr'⟩, o1', hn', h'⟩ => by
    have hs : DRen S (pairsOf L L') (lblPairs rl P P') d d' := opD_ren hd hd' (hK op List.mem_cons_self)
    have ih := ops_ren hβ hβ' (fun x hx => hK x (List.mem_cons_of_mem _ hx)) h h'
    refine .cons (op_isRen hi hi' hs fun x t e => ?_) hn hn' ih
    have e' : d'.res = some (x, t) := by obtain ⟨⟨p', he, -⟩, -, -⟩ := hs; rw [he]; exact e
    exact mem_pairsOf.2 ⟨x, t, hr x t e, hr' x t e'⟩

/-- The function with other symbols and labels. -/
def renFn (r rl : String → String) (f : MFunc) : MFunc := funcSyms r (funcLabels rl f)

/-- The block with other symbols and labels. -/
def renBlk (r rl : String → String) (b : MBlock) : MBlock := { b with label := rl b.label, ops := b.ops.map (opSyms r), term := termLabels rl b.term }

theorem renFn_blocks (r rl : String → String) (f : MFunc) : (renFn r rl f).blocks = f.blocks.map (renBlk r rl) := by
  simp [renFn, funcSyms, funcLabels, renBlk, Function.comp_def]

theorem fn_ren {r rl : String → String} {c c' : WfIRContext OpCode} {fn : MFunc} {f : FnOp c} {f' : FnOp c'} {L L' : Names} {P P' : Labels}
    (h : FnIs c fn f.1 L P) (h' : FnIs c' (renFn r rl fn) f'.1 L' P') (hne : fn.blocks ≠ .nil) (hK : ∀ n ∈ fn.refs, (sym n, sym (r n)) ∈ S) : FnRen S f f' := by
  refine ⟨pairsOf L L', lblPairs rl P P', valsB_sound (pairs_valsB h.names h'.names), ?_, h.regs, h'.regs, ?_⟩
  · rintro ⟨β, β'⟩ hm
    obtain ⟨l, ts, h1, h2⟩ := mem_lblPairs.1 hm
    obtain ⟨b, hb, rfl⟩ := h.only l _ h1
    obtain ⟨β1, hb1, o, hf, ho⟩ := h.blocks b hb
    obtain ⟨β2, hb2, o', hf', ho'⟩ := h'.blocks (renBlk r rl b) (by rw [renFn_blocks]; exact List.mem_map.2 ⟨b, hb, rfl⟩)
    have e1 := hb1.1
    rw [h1] at e1; cases e1
    have e2 := hb2.1
    rw [show (renBlk r rl b).label = rl b.label from rfl, h2] at e2; cases e2
    have hβ := h.labs.inb h1
    have hβ' := h'.labs.inb h2
    refine ⟨hβ, hβ', by rw [h'.labs.nargs h2, h.labs.nargs h1], fun i hi => ?_, o, o', hf, hf', ?_⟩
    · rw [h.labs.nargs h1, List.length_map] at hi
      exact mem_pairsOf.2 ⟨_, _, hb1.2 i hi, hb2.2 i hi⟩
    · refine ops_ren (r := r) hβ hβ' (fun op hop n hn => hK n ?_) ho (by simpa [renBlk] using ho')
      exact List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨op, hop, hn⟩⟩
  · cases hbs : fn.blocks with
    | nil => exact absurd hbs hne
    | cons b0 more =>
      obtain ⟨β, h1, h2⟩ := h.first b0 more hbs
      obtain ⟨β', h1', h2'⟩ := h'.first (renBlk r rl b0) (more.map (renBlk r rl)) (by rw [renFn_blocks, hbs]; rfl)
      exact ⟨β, β', h2, h2', mem_lblPairs.2 ⟨_, _, h1.1, h1'.1⟩⟩

/-! ## Modules -/

/-- The module with other symbols, and with other labels in each function. -/
def renMod (r : String → String) (rl : MFunc → String → String) (m : MModule) : MModule := { m with funcs := m.funcs.map fun f => renFn r (rl f) f }

/-- The symbols `N` and their new names. -/
def symPairs (r : String → String) (N : List String) : List (ByteArray × ByteArray) := N.map fun n => (sym n, sym (r n))

theorem symPairs_ok {r : String → String} (hr : ∀ a b, r a = r b → a = b) (N : List String) : SOk (symPairs r N) := by
  constructor
  · intro a b b' h h'
    obtain ⟨n, -, h⟩ := List.mem_map.1 h
    obtain ⟨n', -, h'⟩ := List.mem_map.1 h'
    cases h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    rw [← h2, sym_inj h1]
  · intro a a' b h h'
    obtain ⟨n, -, h⟩ := List.mem_map.1 h
    obtain ⟨n', -, h'⟩ := List.mem_map.1 h'
    cases h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    rw [← h1, hr _ _ (sym_inj h2)]

/-- **The built modules are the same but for the symbols.** `N`: a list with every symbol that a function refers to. -/
theorem mod_ren {r : String → String} {rl : MFunc → String → String} {m : MModule} {b b' : Built} (hr : ∀ a b, r a = r b → a = b) (h : buildModule m = some b)
    (h' : buildModule (renMod r rl m) = some b') {N : List String} (hN : ∀ fn ∈ m.funcs, ∀ n ∈ fn.refs, n ∈ N) {ex ex'} :
    ModRen (symPairs r N) ({ functions := b.functions, externals := ex } : ModuleEnv b.ctx) ({ functions := b'.functions, externals := ex' } : ModuleEnv b'.ctx) := by
  intro s s' hs
  obtain ⟨t, ht, e⟩ := List.mem_map.1 hs
  cases e
  have hname : ∀ fn : MFunc, (renFn r (rl fn) fn).name = r fn.name := fun _ => rfl
  have hiff : b.functions[sym t]? = none ↔ b'.functions[sym (r t)]? = none := by
    rw [built_none_iff h, built_none_iff h']
    constructor
    · intro H fn hfn he
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hfn
      rw [renFn_blocks, H g hg (hr _ _ he)]; rfl
    · intro H fn hfn he
      have := H _ (List.mem_map.2 ⟨fn, hfn, rfl⟩) (by rw [hname, he])
      rw [renFn_blocks] at this
      simpa using this
  dsimp only
  cases e : b.functions[sym t]? with
  | none => rw [hiff.1 e]; trivial
  | some f =>
    cases e' : b'.functions[sym (r t)]? with
    | none => rw [hiff.2 e'] at e; cases e
    | some f' =>
      have hex : ¬ ∀ fn ∈ m.funcs, fn.name = t → fn.blocks = List.nil := fun H => by
        rw [(built_none_iff h t).2 H] at e; cases e
      push Not at hex
      obtain ⟨fn, hfn, rfl, hne⟩ := hex
      obtain ⟨g, hg, L, P, hs⟩ := buildModule_is h fn hfn hne
      obtain ⟨g', hg', L', P', hs'⟩ := buildModule_is h' (renFn r (rl fn) fn) (List.mem_map.2 ⟨fn, hfn, rfl⟩) (by rw [renFn_blocks]; simpa using hne)
      rw [e] at hg; cases hg
      rw [hname, e'] at hg'; cases hg'
      exact fn_ren hs hs' hne fun n hn => List.mem_map.2 ⟨n, hN fn hfn n hn, rfl⟩


/-! ## The other direction -/

def swapP {α : Type} (S : List (α × α)) : List (α × α) := S.map fun p => (p.2, p.1)

theorem mem_swapP {α : Type} {S : List (α × α)} {a b : α} : (b, a) ∈ swapP S ↔ (a, b) ∈ S := by
  unfold swapP
  rw [List.mem_map]
  exact ⟨fun ⟨⟨x, y⟩, h, e⟩ => by cases e; exact h, fun h => ⟨(a, b), h, rfl⟩⟩

theorem SOk.swap (h : SOk S) : SOk (swapP S) :=
  ⟨fun h1 h2 => h.right (mem_swapP.1 h1) (mem_swapP.1 h2), fun h1 h2 => h.left (mem_swapP.1 h1) (mem_swapP.1 h2)⟩

theorem MRel.swap (hS : SOk S) {m m' : MemoryState} (h : MRel S m m') : MRel (swapP S) m' m := by
  refine ⟨?_, fun s i e => ?_, fun s i e => ?_, h.ok' hS⟩
  · obtain ⟨G, rfl⟩ : ∃ G, m' = setG G m := ⟨_, h.eq⟩
    rfl
  · obtain ⟨a, h1, h2⟩ := h.back s i e
    exact ⟨a, mem_swapP.2 h1, h2⟩
  · obtain ⟨a, h1, h2⟩ := h.fwd s i e
    exact ⟨a, mem_swapP.2 h1, h2⟩

theorem MRel.unswap (hS : SOk S) {m m' : MemoryState} (h : MRel (swapP S) m' m) : MRel S m m' := by
  refine ⟨?_, fun s i e => ?_, fun s i e => ?_, h.ok' hS.swap⟩
  · obtain ⟨G, rfl⟩ : ∃ G, m = setG G m' := ⟨_, h.eq⟩
    rfl
  · obtain ⟨a, h1, h2⟩ := h.back s i e
    exact ⟨a, mem_swapP.1 h1, h2⟩
  · obtain ⟨a, h1, h2⟩ := h.fwd s i e
    exact ⟨a, mem_swapP.1 h1, h2⟩

theorem allPairs_swap {α : Type} [DecidableEq α] {V : List (α × α)} : ∀ {l l' : List α}, allPairs (inB V) l l' = true → allPairs (inB (swapP V)) l' l = true
  | [], [], _ => rfl
  | a :: l, a' :: l', h => by
    simp only [allPairs, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨mem_swapP.2 h.1, allPairs_swap h.2⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem prop_swap {o : OpCode} {p p' : propertiesOf o} (h : PropRen S o p p') : PropRen (swapP S) o p' p := by
  cases o with
  | llvm c =>
    by_cases h1 : c = .call
    · subst h1
      rcases h with ⟨rfl, hn⟩ | ⟨r, r', s, s', hs, e1, e2, e3, rfl⟩
      · exact .inl ⟨rfl, hn⟩
      · refine .inr ⟨r', r, s', s, mem_swapP.2 hs, rfl, e3, e2, ?_⟩
        obtain ⟨x, y⟩ := p
        cases e1; rfl
    · by_cases h2 : c = .mlir__addressof
      · subst h2
        obtain ⟨s, s', hs, e1, e2⟩ := h
        exact ⟨s', s, mem_swapP.2 hs, e2, e1⟩
      · obtain ⟨h3, rfl⟩ := prop_plain h1 h2 h
        exact prop_refl h3 _
  | _ => exact h.elim

variable {ctx ctx' : WfIRContext OpCode} {L : List (ValuePtr × ValuePtr)} {B : List (BlockPtr × BlockPtr)}

theorem OpRen.swap {o o' : OperationPtr} (h : OpRen ctx ctx' S L B o o') : OpRen ctx' ctx (swapP S) (swapP L) (swapP B) o' o := by
  refine ⟨h.i', h.i, h.ty.symm, ?_, h.res.symm, h.num.symm, fun i hi => mem_swapP.2 (h.ress i (h.num ▸ hi)), allPairs_swap h.ops, h.succ.1.symm,
    fun i β β' e e' => mem_swapP.2 (h.succ.2 i _ _ e' e)⟩
  rw [h.ty]; exact prop_swap h.props

theorem ChainRen.swap {o o' : OperationPtr} (h : ChainRen ctx ctx' S L B o o') : ChainRen ctx' ctx (swapP S) (swapP L) (swapP B) o' o := by
  induction h with
  | last h1 h2 h3 => exact .last h1.swap h3 h2
  | cons h1 h2 h3 _ ih => exact .cons h1.swap h3 h2 ih

theorem BlockRen.swap {b b' : BlockPtr} (h : BlockRen ctx ctx' S L B b b') : BlockRen ctx' ctx (swapP S) (swapP L) (swapP B) b' b := by
  obtain ⟨o, o', h1, h2, h3⟩ := h.ops
  exact ⟨h.i', h.i, h.num.symm, fun i hi => mem_swapP.2 (h.args i (h.num ▸ hi)), o', o, h2, h1, h3.swap⟩

theorem FnRen.swap {q : Fn ctx} {q' : Fn ctx'} (h : FnRen S q q') : FnRen (swapP S) q' q := by
  obtain ⟨L, B, hL, hB, h1, h2, b, b', h3, h4, h5⟩ := h
  refine ⟨swapP L, swapP B, ⟨fun e1 e2 => hL.right (mem_swapP.1 e1) (mem_swapP.1 e2), fun e1 e2 => hL.left (mem_swapP.1 e1) (mem_swapP.1 e2),
    fun e1 => (hL.ty (mem_swapP.1 e1)).symm⟩, ?_, h2, h1, b', b, h4, h3, mem_swapP.2 h5⟩
  rintro ⟨β, β'⟩ hp
  exact (hB _ (mem_swapP.1 hp)).swap

theorem ModRen.swap {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} (h : ModRen S M M') : ModRen (swapP S) M' M := by
  intro s' s hs
  have := h s s' (mem_swapP.1 hs)
  cases e : M.functions[s]? <;> cases e' : M'.functions[s']? <;> rw [e, e'] at this
  · trivial
  · exact this.elim
  · exact this.elim
  · exact FnRen.swap this

/-- **The same outcome**: both return, with related results; or both fail; or both have undefined behaviour at a named operation (`.ub (some _)`); or
both are `.ub none`. This last one is the outcome of a run without an end, and VeIR gives it also to a call of a symbol that neither the module nor the linked side has, so the relation does not
tell the two apart. -/
def Alike {α β : Type} (R : α → β → Prop) : Interp α → Interp β → Prop
  | .ok a, .ok b => R a b
  | .fail _, .fail _ => True
  | .ub (some _), .ub (some _) => True
  | .ub none, .ub none => True
  | _, _ => False

theorem alike_iff {α β : Type} {R : α → β → Prop} {x : Interp α} {y : Interp β} : Alike R x y ↔ OLe true R x y ∧ OLe true (fun b a => R a b) y x := by
  constructor
  · intro h
    rcases x with _ | (_ | _) | _ <;> rcases y with _ | (_ | _) | _ <;>
      first | (exact h.elim) | (exact ⟨trivial, trivial⟩) | (exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩) | (exact ⟨⟨_, rfl, h⟩, ⟨_, rfl, h⟩⟩)
  · rintro ⟨h1, h2⟩
    rcases x with _ | (_ | _) | _ <;> rcases y with _ | (_ | _) | _ <;>
      first
        | trivial
        | (obtain ⟨_, e, h⟩ := h1; cases e <;> exact h)
        | (obtain ⟨_, e⟩ := h1 rfl; cases e; done)
        | (obtain ⟨_, e, h⟩ := h2; cases e; done)
        | (obtain ⟨_, e⟩ := h2 rfl; cases e; done)

/-- **The linked functions are renamed alike**: on memories that are the same but for the paired symbols, the linked functions of paired symbols have the same outcomes. -/
def ExtAlike (S : List (ByteArray × ByteArray)) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : Prop :=
  ∀ s s', (s, s') ∈ S → M.functions[s]? = none → ∀ a m m', MRel S m m' → Alike (RRel S) (extO M s a m) (extO M' s' a m')

/-- `run_ren` without a property of the symbols. -/
theorem run_ren_any {f : Bool} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} (hS : SOk S) (h : ModRen S M M')
    (hE : ∀ s s', (s, s') ∈ S → M.functions[s]? = none → ∀ a m m', MRel S m m' → OLe f (RRel S) (extO M s a m) (extO M' s' a m'))
    {s s' : ByteArray} (hs : (s, s') ∈ S) (a : Array RuntimeValue) {m m' : MemoryState} (hm : MRel S m m') :
    OLe f (RRel S) (interpretSym M s a m) (interpretSym M' s' a m') :=
  (run_ren (P := fun _ => True) hS h (fun s s' hs e a m m' hm => (hE s s' hs e a m m' hm.toMRel).mono fun _ _ hr => ⟨⟨hr.1, trivial⟩, hr.2⟩) s s' hs a m m'
    ⟨hm, trivial⟩).mono fun _ _ hr => ⟨hr.1.toMRel, hr.2⟩

/-- **Two modules that are the same but for paired symbols have the same runs**, from memories that are the same but for paired symbols. -/
theorem run_alike {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} (hS : SOk S) (h : ModRen S M M') (hE : ExtAlike S M M') {s s' : ByteArray} (hs : (s, s') ∈ S)
    (a : Array RuntimeValue) {m m' : MemoryState} (hm : MRel S m m') : Alike (RRel S) (interpretSym M s a m) (interpretSym M' s' a m') := by
  refine alike_iff.2 ⟨run_ren_any hS h (fun s s' hs e a m m' hm => (alike_iff.1 (hE s s' hs e a m m' hm)).1) hs a hm, ?_⟩
  refine (run_ren_any (f := true) hS.swap h.swap (fun t' t ht e a m' m hm => ?_) (mem_swapP.2 hs) a (hm.swap hS)).mono
    fun r' r hr => ⟨MRel.unswap hS hr.1, hr.2.symm⟩
  have ht := mem_swapP.1 ht
  have e' : M.functions[t]? = none := by
    have := h t t' ht
    cases e1 : M.functions[t]? with
    | none => rfl
    | some q => rw [e1, e] at this; exact this.elim
  exact (alike_iff.1 (hE t t' ht e' a m m' (MRel.unswap hS hm))).2.mono fun r' r hr => ⟨hr.1.swap hS, hr.2.symm⟩

/-! ## The printed module -/

/-- **The module with other symbols and labels has the same runs as the module.** The linked functions are renamed alike (`ExtAlike`), and the memories differ only in the names of
the symbols (`MRel`). `N`: a list with every symbol that a function refers to, and the symbols that are called from outside. -/
theorem mod_alike {r : String → String} {rl : MFunc → String → String} {m : MModule} {b b' : Built} (hr : ∀ a b, r a = r b → a = b) (h : buildModule m = some b)
    (h' : buildModule (renMod r rl m) = some b') {N : List String} (hN : ∀ fn ∈ m.funcs, ∀ n ∈ fn.refs, n ∈ N) {ex ex'}
    (hE : ExtAlike (symPairs r N) ({ functions := b.functions, externals := ex } : ModuleEnv b.ctx) ({ functions := b'.functions, externals := ex' } : ModuleEnv b'.ctx))
    {n : String} (hn : n ∈ N) (a : Array RuntimeValue) {μ μ' : MemoryState} (hm : MRel (symPairs r N) μ μ') :
    Alike (RRel (symPairs r N)) (interpretSym ({ functions := b.functions, externals := ex } : ModuleEnv b.ctx) (sym n) a μ)
      (interpretSym ({ functions := b'.functions, externals := ex' } : ModuleEnv b'.ctx) (sym (r n)) a μ') :=
  run_alike (symPairs_ok hr N) (mod_ren hr h h' hN) hE (List.mem_map.2 ⟨n, hn, rfl⟩) a hm

/-- The new symbols of the module that is printed as LLVM IR. -/
def llvmSym (own : Bool) (m : MModule) : String → String := addTag (progSyms own (ownLabels own addDot m)).contains

theorem termLabels_id (t : MTerm) : termLabels id t = t := by
  cases t <;> simp [termLabels]

theorem funcLabels_id (f : MFunc) : funcLabels id f = f := by
  simp [funcLabels, termLabels_id]

theorem llvmModule_eq (own : Bool) (m : MModule) : llvmModule own m = renMod (llvmSym own m) (fun f => if own && ownName f.name then addDot else id) m := by
  unfold llvmModule renMod renFn
  rw [tagModule_eq]
  simp only [modSyms, ownLabels, List.map_map, Function.comp_def]
  refine congrArg (fun l => ({ funcs := l } : MModule)) (List.map_congr_left fun f _ => ?_)
  split
  · rfl
  · rw [funcLabels_id]; rfl

/-- The symbols that a module defines, declares or refers to. -/
def allSyms (m : MModule) : List String := (m.funcs.map (·.name) ++ m.funcs.flatMap (·.refs)).dedup

/-- **The module that is printed as LLVM IR has the same runs as the module of the theorems.** `b`, `b'` are the modules that VeIR has for the two (`buildModule`). Every function runs
from memories that are the same but for the symbols (`MRel`), with linked functions that are renamed alike (`ExtAlike`): if one run returns, so does the other, with the same results and
memories that are again the same but for the symbols; if one fails, has undefined behaviour at an operation, or is `.ub none` (no end, or a call
of an unknown symbol), so is the other (`Alike`). -/
theorem llvmModule_alike {own : Bool} {m : MModule} {b b' : Built} (h : buildModule m = some b) (h' : buildModule (llvmModule own m) = some b') {ex ex'}
    (hE : ExtAlike (symPairs (llvmSym own m) (allSyms m)) ({ functions := b.functions, externals := ex } : ModuleEnv b.ctx) ({ functions := b'.functions, externals := ex' } : ModuleEnv b'.ctx))
    {n : String} (hn : n ∈ allSyms m) (a : Array RuntimeValue) {μ μ' : MemoryState} (hm : MRel (symPairs (llvmSym own m) (allSyms m)) μ μ') :
    Alike (RRel (symPairs (llvmSym own m) (allSyms m))) (interpretSym ({ functions := b.functions, externals := ex } : ModuleEnv b.ctx) (sym n) a μ)
      (interpretSym ({ functions := b'.functions, externals := ex' } : ModuleEnv b'.ctx) (sym (llvmSym own m n)) a μ') := by
  rw [llvmModule_eq] at h'
  exact mod_alike (fun _ _ => addTag_inj) h h'
    (fun fn hfn n hn => List.mem_dedup.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨fn, hfn, hn⟩))) hE hn a hm

/-! ## The memory at the start -/

/-- The memory `μ` with the new names of its symbols. The functions keep their addresses. -/
def startMem (r : String → String) (N : List String) (μ : MemoryState) : MemoryState :=
  setG (Std.HashMap.ofList (N.filterMap fun n => (μ.globals[sym n]?).map (sym (r n), ·))) μ

/-- **There is a memory to start from**: if `N` has the symbols of `μ`, then `startMem r N μ` is `μ` but for the names. -/
theorem startMem_rel {r : String → String} (hr : ∀ a b, r a = r b → a = b) {N : List String} (hnd : N.Nodup) {μ : MemoryState} (hg : GlobalsOK μ)
    (hN : ∀ s i, μ.globals[s]? = some i → ∃ n ∈ N, sym n = s) : MRel (symPairs r N) μ (startMem r N μ) := by
  have hd : (N.filterMap fun n => (μ.globals[sym n]?).map (sym (r n), ·)).Pairwise fun a b => (a.1 == b.1) = false := by
    refine List.Pairwise.filterMap _ ?_ hnd
    intro n n' hne q hq q' hq'
    obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hq
    obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hq'
    exact beq_eq_false_iff_ne.2 fun e => hne (hr _ _ (sym_inj e))
  refine ⟨rfl, fun s i e => ?_, fun s' i e => ?_, hg⟩
  · obtain ⟨n, hn, rfl⟩ := hN s i e
    refine ⟨sym (r n), List.mem_map.2 ⟨n, hn, rfl⟩, ?_⟩
    exact Std.HashMap.getElem?_ofList_of_mem (k := sym (r n)) (k' := sym (r n)) (by simp) hd (List.mem_filterMap.2 ⟨n, hn, by rw [e]; rfl⟩)
  · by_cases hc : s' ∈ (N.filterMap fun n => (μ.globals[sym n]?).map (sym (r n), ·)).map Prod.fst
    · obtain ⟨⟨k, j⟩, hq, rfl⟩ := List.mem_map.1 hc
      have e' : (startMem r N μ).globals[k]? = some j := Std.HashMap.getElem?_ofList_of_mem (k := k) (k' := k) (by simp) hd hq
      have : j = i := Option.some.inj (e'.symm.trans e)
      subst this
      obtain ⟨n, hn, h1⟩ := List.mem_filterMap.1 hq
      obtain ⟨j', h2, h3⟩ := Option.map_eq_some_iff.1 h1
      cases h3
      exact ⟨sym n, List.mem_map.2 ⟨n, hn, rfl⟩, h2⟩
    · have : (startMem r N μ).globals[s']? = none := Std.HashMap.getElem?_ofList_of_contains_eq_false (by simpa using hc)
      rw [this] at e; cases e

end Hydropus.Rename
