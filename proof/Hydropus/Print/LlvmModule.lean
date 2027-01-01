import Hydropus.Print.LlvmTheorem

/-!
# `readLlvm (llvmText m) = some (signedConsts m)`

The theorem `readLlvm_llvmText`, for a module `m` with `printableB m`. The arguments of the edges are not on the lines of
the branches; the reader takes them from the `phi` lines of the target, and `edgeArgs_eq` shows that it gets them back.
-/

namespace Hydropus.Print

open PureVeir.Compiler

theorem toList_join (l : List String) : (String.join l).toList = l.flatMap String.toList := by
  simp [String.toList_join]

/-! ## The `phi` lines that the printer writes -/

/-- The incoming values of argument `k` of the block `l`. -/
def insOf (es : List (String × String × List MArg)) (l : String) (k : Nat) : List (String × String) :=
  (es.filter (·.1 == l)).map fun e => ((e.2.2[k]!).1, e.2.1)

def phisOf (es : List (String × String × List MArg)) (entry : String) (b : MBlock) : List Phi :=
  if b.label == entry then [] else b.args.zipIdx.map fun (a, k) => (a.1, a.2, insOf es b.label k)

def rawBlock (es : List (String × String × List MArg)) (entry : String) (b : MBlock) : RawBlock :=
  { label := b.label, phis := phisOf es entry b, ops := b.ops.toList.map signedConst, term := stripArgs b.term }

def blockChars (es : List (String × String × List MArg)) (entry : String) (b : MBlock) : List Char :=
  blockText b.label (phisOf es entry b) b.ops.toList b.term

/-! ## Edges -/

def edgesOf (b : MBlock) : List (String × String × List MArg) :=
  match b.term with
  | .br d args => [(d, b.label, args)]
  | .condBr _ t ta f fa => [(t, b.label, ta), (f, b.label, fa)]
  | _ => []

theorem edges_eq (bs : List MBlock) : edges bs = bs.flatMap edgesOf := rfl

theorem edgesOf_pred (b : MBlock) : ∀ e ∈ edgesOf b, e.2.1 = b.label := by
  intro e he
  unfold edgesOf at he
  split at he <;> simp at he
  · subst he; rfl
  · rcases he with rfl | rfl <;> rfl

theorem find?_congr_mem {α : Type} (p q : α → Bool) (l : List α) (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.find?_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- With distinct labels, the first edge from `b` to `d` is found among the edges of `b`. -/
theorem find_edge (bs : List MBlock) (hn : (bs.map (·.label)).Nodup) (b : MBlock) (hb : b ∈ bs) (d : String)
    (args : List MArg) (h : (edgesOf b).find? (fun e => e.1 == d) = some (d, b.label, args)) :
    ((edges bs).filter (·.1 == d)).find? (·.2.1 == b.label) = some (d, b.label, args) := by
  rw [List.find?_filter, edges_eq]
  induction bs with
  | nil => simp at hb
  | cons c bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.flatMap_cons, List.find?_append]
    rcases List.mem_cons.1 hb with rfl | hb'
    · have : (edgesOf b).find? (fun a => decide ((a.1 == d) = true ∧ (a.2.1 == b.label) = true)) = some (d, b.label, args) := by
        rw [← h]
        refine find?_congr_mem _ _ _ fun e he => ?_
        simp [edgesOf_pred b e he]
        rfl
      simp only [this, Option.some_or]
    · have hne : c.label ≠ b.label := by
        intro e; exact hn.1 (e ▸ List.mem_map_of_mem hb')
      have : (edgesOf c).find? (fun a => decide ((a.1 == d) = true ∧ (a.2.1 == b.label) = true)) = none := by
        rw [List.find?_eq_none]
        intro e he
        simp [edgesOf_pred c e he, hne]
      simp only [this, Option.none_or]
      exact ih hn.2 hb'

theorem mapM_eq_some {α β : Type} (f : α → Option β) (g : α → β) (l : List α) (h : ∀ x ∈ l, f x = some (g x)) :
    l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp [List.mapM_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- The arguments of an edge of `b` come back from the `phi` lines of its target. -/
theorem edgeArgs_eq (bs : List MBlock) (entry : String) (hn : (bs.map (·.label)).Nodup) (b : MBlock) (hb : b ∈ bs)
    (d : String) (args : List MArg) (he : (edgesOf b).find? (fun e => e.1 == d) = some (d, b.label, args))
    (hok : edgeOk bs entry d args = true) :
    edgeArgs (bs.map (rawBlock (edges bs) entry)) b.label d = some args := by
  simp only [edgeOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨hd, hany⟩, _⟩ := hok
  cases hf : bs.find? (·.label == d) with
  | none => simp [hf] at hany
  | some tb =>
    rw [hf] at hany
    simp only [Option.any_some] at hany
    have hany := eq_of_beq hany
    have hlab : tb.label = d := by simpa using List.find?_some hf
    have hf' : (bs.map (rawBlock (edges bs) entry)).find? (·.label == d) = some (rawBlock (edges bs) entry tb) := by
      rw [List.find?_map]
      have : ((fun x => x.label == d) ∘ rawBlock (edges bs) entry) = (fun x => x.label == d) := rfl
      rw [this, hf]; rfl
    have hfind := find_edge bs hn b hb d args he
    have hlen : args.length = tb.args.length := by simpa using congrArg List.length hany
    unfold edgeArgs
    rw [hf']
    simp only [Option.bind_eq_bind, Option.bind_some, rawBlock, phisOf, hlab, beq_iff_eq, hd, ↓reduceIte]
    rw [List.mapM_map, mapM_eq_some _ (fun x => (args[x.2]!))]
    · congr 1
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp [h2]
    · intro x hx
      obtain ⟨a, k⟩ := x
      obtain ⟨_, hk, ha⟩ := List.mem_zipIdx hx
      simp only [Nat.zero_add, Nat.sub_zero] at hk ha
      have hk' : k < args.length := by omega
      have h1 : (insOf (edges bs) d k).find? (·.2 == b.label) = some ((args[k]!).1, b.label) := by
        unfold insOf
        rw [List.find?_map]
        have : ((fun x => x.2 == b.label) ∘ fun e : String × String × List MArg => ((e.2.2[k]!).1, e.2.1))
            = (fun e => e.2.1 == b.label) := rfl
        rw [this, hfind]; rfl
      have h2 : a.2 = (args[k]!).2 := by
        have := congrArg (fun l => l[k]?) hany
        simp [hk', hk] at this
        rw [ha]; simp [hk', this]
      simp [h1, h2]

theorem fillTerm_eq (bs : List MBlock) (entry : String) (hn : (bs.map (·.label)).Nodup) (b : MBlock) (hb : b ∈ bs)
    (hok : termOk bs entry b.term = true) :
    fillTerm (bs.map (rawBlock (edges bs) entry)) b.label (stripArgs b.term) = some b.term := by
  have key := edgeArgs_eq bs entry hn b hb
  unfold edgesOf at key
  cases h : b.term with
  | ret v => rfl
  | br d args =>
    rw [h] at hok key
    have := key d args (by simp) hok
    simp [stripArgs, fillTerm, this]
  | condBr c t ta f fa =>
    rw [h] at hok key
    simp only [termOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨⟨_, ht⟩, hf⟩, hsame⟩ := hok
    have h1 := key t ta (by simp) ht
    have h2 := key f fa (by
      by_cases e : t = f
      · have : ta = fa := by
          rcases hsame with h | h
          · exact absurd e h
          · exact eq_of_beq h
        simp [e, this]
      · simp [e]) hf
    simp [stripArgs, fillTerm, h1, h2]
  | switch v t d cases => rfl
  | unreachable => rfl

theorem fillBlock_eq (bs : List MBlock) (entry : String) (hn : (bs.map (·.label)).Nodup) (b : MBlock) (hb : b ∈ bs)
    (hok : termOk bs entry b.term = true) :
    fillBlock (bs.map (rawBlock (edges bs) entry)) b.args (rawBlock (edges bs) entry b) = some (signedBlock b) := by
  have h := fillTerm_eq bs entry hn b hb hok
  simp only [fillBlock, rawBlock] at h ⊢
  rw [h]
  simp only [Option.bind_eq_bind, Option.bind_some, signedBlock, ← Array.toList_map, Array.toArray_toList]
  rfl

theorem edges_signed (bs : List MBlock) : edges (bs.map signedBlock) = edges bs := by
  rw [edges_eq, edges_eq, List.flatMap_map]
  rfl

theorem getD_eq_get! (l : List MArg) (k : Nat) : (l[k]?.map (·.1)).getD "" = (l[k]!).1 := by
  rw [List.getElem!_eq_getElem?_getD]
  cases l[k]? <;> rfl

theorem phisOk_rawBlock (es : List (String × String × List MArg)) (entry : String) (b : MBlock) :
    phisOk es (rawBlock es entry b) = true := by
  simp only [phisOk, rawBlock, phisOf]
  split
  · rfl
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨p, k⟩ := x
    obtain ⟨_, hk, hp⟩ := List.mem_zipIdx hx
    simp only [Nat.zero_add, Nat.sub_zero, List.length_map, List.length_zipIdx] at hk hp
    simp [hp, insOf, getD_eq_get!]

theorem assemble_eq (entry : MBlock) (others : List MBlock) (params : List MArg) (hparams : params = entry.args)
    (hn : ((entry :: others).map (·.label)).Nodup)
    (hok : ∀ b ∈ entry :: others, termOk (entry :: others) entry.label b.term = true) :
    assemble params ((entry :: others).map (rawBlock (edges (entry :: others)) entry.label))
      = some ((entry :: others).map signedBlock) := by
  subst hparams
  have he := fillBlock_eq (entry :: others) entry.label hn entry (by simp) (hok _ (by simp))
  have hne : ∀ b ∈ others, b.label ≠ entry.label := by
    intro b hb e
    simp only [List.map_cons, List.nodup_cons] at hn
    exact hn.1 (e ▸ List.mem_map_of_mem hb)
  have hargs : ∀ b ∈ others, (rawBlock (edges (entry :: others)) entry.label b).phis.map (fun (v, t, _) => (v, t)) = b.args := by
    intro b hb
    simp only [rawBlock, phisOf, beq_iff_eq, hne b hb, ↓reduceIte, List.map_map]
    conv => rhs; rw [← List.zipIdx_map_fst 0 b.args]
    rfl
  have hrest : (others.map (rawBlock (edges (entry :: others)) entry.label)).mapM
      (fun b => fillBlock ((entry :: others).map (rawBlock (edges (entry :: others)) entry.label))
        (b.phis.map fun (v, t, _) => (v, t)) b) = some (others.map signedBlock) := by
    rw [List.mapM_map]
    apply mapM_eq_some
    intro b hb
    simp only [Function.comp_apply]
    rw [hargs b hb]
    exact fillBlock_eq (entry :: others) entry.label hn b (by simp [hb]) (hok _ (by simp [hb]))
  have hentry : (rawBlock (edges (entry :: others)) entry.label entry).phis.isEmpty = true := by
    simp [rawBlock, phisOf]
  have hedges : edges (signedBlock entry :: others.map signedBlock) = edges (entry :: others) :=
    edges_signed (entry :: others)
  simp only [List.map_cons] at he hrest ⊢
  unfold assemble
  simp only [he, hrest, Option.bind_eq_bind, Option.bind_some, hentry, hedges, Bool.true_and]
  rw [if_pos]
  · rfl
  · rw [List.all_map, List.all_eq_true]
    intro b _
    exact phisOk_rawBlock _ _ b

/-! ## A function -/

theorem eq_of_nodup_label (bs : List MBlock) (hn : (bs.map (·.label)).Nodup) {a b : MBlock} (ha : a ∈ bs) (hb : b ∈ bs)
    (h : a.label = b.label) : a = b := by
  induction bs with
  | nil => simp at ha
  | cons c bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (h ▸ List.mem_map_of_mem hb') hn.1
    · exact absurd (h ▸ List.mem_map_of_mem ha') hn.1
    · exact ih hn.2 ha' hb'

theorem toList_phi (v : String) (t : MTy) (es : List (String × String × List MArg)) (l : String) (k : Nat) :
    ' ' :: ' ' :: ((s!"{llv v} = phi {t.ll} {", ".intercalate
      ((es.filter (·.1 == l)).map fun e => s!"[ {llv (e.2.2[k]!).1}, {llv e.2.1} ]")}").toList ++ ['\n'])
      = phiText (v, t, insOf es l k) := by
  have h : (", ".intercalate ((es.filter (·.1 == l)).map fun e => s!"[ {llv (e.2.2[k]!).1}, {llv e.2.1} ]")).toList
      = sepChars ", " incChars (insOf es l k) := by
    have e : ((es.filter (·.1 == l)).map fun e => s!"[ {llv (e.2.2[k]!).1}, {llv e.2.1} ]")
        = (insOf es l k).map fun i => s!"[ {llv i.1}, {llv i.2} ]" := by
      simp [insOf, List.map_map, Function.comp_def]
    rw [e, toList_intercalate_map]
    congr 1
    funext i
    simp [incChars, llv, toString]
  simp only [String.toList_append, toString, id_eq] at h ⊢
  rw [h]
  simp [phiText, llv]

theorem toList_block (es : List (String × String × List MArg)) (entry : String) (b : MBlock) :
    let phis := if b.label == entry then List.nil else b.args.zipIdx.map fun ((v, t), k) =>
      let ins := (es.filter (·.1 == b.label)).map fun e => s!"[ {llv (e.2.2[k]!).1}, {llv e.2.1} ]"
      s!"{llv v} = phi {t.ll} {", ".intercalate ins}"
    (s!"{b.label}:\n" ++ String.join ((phis ++ b.ops.toList.map llOp ++ [llTerm b.term]).map fun l => s!"  {l}\n")).toList
      = blockChars es entry b := by
  intro phis
  have hline : ∀ l : String, (s!"  {l}\n").toList = ' ' :: ' ' :: (l.toList ++ ['\n']) := by
    intro l; simp [toString]
  have hphi : (phis.map fun l => s!"  {l}\n").flatMap String.toList = (phisOf es entry b).flatMap phiText := by
    simp only [phis, phisOf]
    split
    · rfl
    · simp only [List.flatMap_map]
      congr 1
      funext x
      obtain ⟨⟨v, t⟩, k⟩ := x
      rw [hline]
      exact toList_phi v t es b.label k
  have hops : ((b.ops.toList.map llOp).map fun l => s!"  {l}\n").flatMap String.toList = b.ops.toList.flatMap opText := by
    simp only [List.flatMap_map]
    congr 1
    funext o
    rw [hline, toList_llOp]
  have hlab : (s!"{b.label}:\n").toList = b.label.toList ++ [':', '\n'] := by simp [toString]
  rw [String.toList_append, toList_join, hlab]
  simp only [List.map_append, List.flatMap_append, hphi, hops]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, hline]
  simp [blockChars, blockText, termText]

/-- The characters of a `define` with its blocks, or of a `declare`. -/
def funcChars (f : MFunc) : List Char :=
  match f.blocks with
  | [] => 'd' :: 'e' :: 'c' :: 'l' :: 'a' :: 'r' :: 'e' :: ' ' :: (f.ret.ll.toList ++ ' ' :: '@' :: '"' ::
      (f.name.toList ++ '"' :: '(' :: (sepChars ", " (·.ll.toList) f.params ++ [')', '\n'])))
  | entry :: _ => 'd' :: 'e' :: 'f' :: 'i' :: 'n' :: 'e' :: ' ' :: (f.ret.ll.toList ++ ' ' :: '@' :: '"' ::
      (f.name.toList ++ '"' :: '(' :: (sepChars ", " argChars entry.args ++ ')' :: ((llAttr f.name).toList ++ ' ' :: '{' :: '\n' ::
        (f.blocks.flatMap (blockChars (edges f.blocks) entry.label) ++ ['}', '\n'])))))

theorem toList_llFunc (f : MFunc) : (llFunc f).toList = funcChars f := by
  unfold llFunc funcChars
  split
  next h =>
    have : (", ".intercalate (f.params.map MTy.ll)).toList = sepChars ", " (·.ll.toList) f.params :=
      toList_intercalate_map _ _ _
    simp [MFunc.ll, h, llg, toString, this]
  next entry tail h =>
    have key : ∀ (es) (g : MBlock → String), (∀ b, (g b).toList = blockChars es entry.label b) → ∀ hdr : String,
        (hdr ++ String.join ((entry :: tail).map g) ++ "}\n").toList
          = hdr.toList ++ ((entry :: tail).flatMap (blockChars es entry.label) ++ ['}', '\n']) := by
      intro es g hg hdr
      have : (fun b => (g b).toList) = blockChars es entry.label := funext hg
      simp [toList_join, List.flatMap_map, this]
      exact hg entry
    rw [h]
    refine (key (edges (entry :: tail)) _ (fun b => toList_block _ _ b) _).trans ?_
    have : (s!"define {f.ret.ll} {llg f.name}({llArgs entry.args}){llAttr f.name} \{\n").toList = 'd' :: 'e' :: 'f' :: 'i' :: 'n' :: 'e' :: ' ' ::
        (f.ret.ll.toList ++ ' ' :: '@' :: '"' :: (f.name.toList ++ '"' :: '(' ::
          (sepChars ", " argChars entry.args ++ ')' :: ((llAttr f.name).toList ++ [' ', '{', '\n'])))) := by
      simp [llg, toString, toList_llArgs]
    rw [this]
    simp

def signedFunc (f : MFunc) : MFunc := { f with blocks := f.blocks.map signedBlock }

theorem symOk_of_edgeOk_names {bs : List MBlock} {entry d : String} {args : List MArg}
    (hl : ∀ b ∈ bs, valOk b.label = true) (h : edgeOk bs entry d args = true) : symOk d = true := by
  simp only [edgeOk, Bool.and_eq_true] at h
  obtain ⟨⟨_, hany⟩, _⟩ := h
  cases hf : bs.find? (·.label == d) with
  | none => simp [hf] at hany
  | some tb =>
    have hlab : tb.label = d := by simpa using List.find?_some hf
    exact hlab ▸ valOk_symOk (hl tb (List.mem_of_find?_eq_some hf))

theorem termNames_of_termOk {bs : List MBlock} {entry : String} {t : MTerm} (hl : ∀ b ∈ bs, valOk b.label = true)
    (h : termOk bs entry t = true) : termNames t = true := by
  cases t with
  | ret v => exact valOk_symOk h
  | br d a => exact symOk_of_edgeOk_names hl h
  | condBr c t ta f fa =>
    simp only [termOk, Bool.and_eq_true] at h
    simp [termNames, valOk_symOk h.1.1.1, symOk_of_edgeOk_names hl h.1.1.2, symOk_of_edgeOk_names hl h.1.2]
  | switch v t d cases =>
    simp only [termOk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨hv, _⟩, hd⟩, hc⟩ := h
    simp only [termNames, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨valOk_symOk hv, symOk_of_edgeOk_names hl hd⟩, fun c hcm => ?_⟩
    have := hc c hcm
    exact ⟨this.1, symOk_of_edgeOk_names hl this.2⟩
  | unreachable => rfl

theorem blockChars_ne_nil (es) (entry : String) (b : MBlock) : blockChars es entry b ≠ [] := by
  simp [blockChars, blockText]

theorem func_append (f : MFunc) (rest : List Char) (hf : funcOk f = true) :
    func (funcChars f ++ rest) = some (signedFunc f, rest) := by
  simp only [funcOk, Bool.and_eq_true] at hf
  obtain ⟨hname, hf⟩ := hf
  obtain ⟨name, params, ret, blocks⟩ := f
  simp only at hname hf
  replace hname := globOk_symOk hname
  cases blocks with
  | nil =>
    have hlen := length_le_sepChars ", " (fun t : MTy => t.ll.toList) params (by simp) (fun t _ => by
      obtain ⟨c, cs, h, _⟩ := ty_ll_head t
      simp [h])
    have hs := sepList_append ty (fun t : MTy => t.ll.toList) id ", " ")" ')' ',' [] [' '] (by simp) (by simp)
      (by decide) (by decide) params ('\n' :: rest)
      (sepChars ", " (fun t : MTy => t.ll.toList) params ++ ')' :: '\n' :: rest) (by simp only [List.length_append]; omega)
      (fun t _ r hr => ty_ll t r hr)
      (fun t _ r => by
        obtain ⟨c, cs, h, h'⟩ := ty_ll_head t
        rcases h' with rfl | rfl <;> simp [h, lit_def])
      (by simp [lit_def])
    have hs' : sepList ty ", " ")" (sepChars ", " (fun t : MTy => t.ll.toList) params ++ ')' :: '\n' :: rest)
        (sepChars ", " (fun t : MTy => t.ll.toList) params ++ ')' :: '\n' :: rest) = some (params, '\n' :: rest) := by
      simpa using hs
    simp [funcChars, func, lit_def, ty_ll ret _ (delim_sp _), glob_cons name _ hname, hs', signedFunc]
  | cons entry others =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hf
    obtain ⟨⟨hparams, hnodup⟩, hblocks⟩ := hf
    have hbl : ∀ b ∈ entry :: others, valOk b.label = true ∧ (∀ a ∈ b.args, valOk a.1 = true) ∧
        (∀ o ∈ b.ops.toList, opOk o = true) ∧ termOk (entry :: others) entry.label b.term = true := by
      intro b hb
      have := hblocks b hb
      simp only [blockOk, Bool.and_eq_true, List.all_eq_true] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
    have hlab : ∀ b ∈ entry :: others, valOk b.label = true := fun b hb => (hbl b hb).1
    -- the names of the incoming values of the `phi` lines
    have hedge : ∀ e ∈ edges (entry :: others), valOk e.2.1 = true ∧ ∀ a ∈ e.2.2, valOk a.1 = true := by
      intro e he
      rw [edges_eq] at he
      obtain ⟨b, hb, he⟩ := List.mem_flatMap.1 he
      have ht := (hbl b hb).2.2.2
      refine ⟨(edgesOf_pred b e he) ▸ hlab b hb, ?_⟩
      unfold edgesOf at he
      split at he
      next d args h =>
        rw [h] at ht
        simp only [List.mem_singleton] at he; subst he
        simp only [termOk, edgeOk, Bool.and_eq_true, List.all_eq_true] at ht
        exact ht.2
      next c t ta f fa h =>
        rw [h] at ht
        simp only [termOk, edgeOk, Bool.and_eq_true, List.all_eq_true] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ht.1.1.2.2
        · exact ht.1.2.2
      next => simp at he
    have hphi : ∀ b ∈ entry :: others, ∀ p ∈ phisOf (edges (entry :: others)) entry.label b, phiOk p = true := by
      intro b hb p hp
      unfold phisOf at hp
      split at hp
      · simp at hp
      · obtain ⟨⟨a, k⟩, hx, rfl⟩ := List.mem_map.1 hp
        have ha := (hbl b hb).2.1 a (by
          obtain ⟨_, _, h⟩ := List.mem_zipIdx hx
          exact h ▸ List.getElem_mem _)
        simp only [phiOk, Bool.and_eq_true, List.all_eq_true]
        refine ⟨valOk_symOk ha, fun i hi => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
        have he' := (List.mem_filter.1 he).1
        refine ⟨?_, valOk_symOk (hedge e he').1⟩
        rw [← getD_eq_get!]
        cases hk : e.2.2[k]? with
        | none =>
          exfalso
          -- an edge to `b` has as many arguments as `b`
          have hlabel : e.1 = b.label := by simpa using (List.mem_filter.1 he).2
          have hkb : k < b.args.length := by
            obtain ⟨_, h, _⟩ := List.mem_zipIdx hx
            omega
          have hlen : e.2.2.length = b.args.length := by
            rw [edges_eq] at he'
            obtain ⟨c, hc, hec⟩ := List.mem_flatMap.1 he'
            have ht := (hbl c hc).2.2.2
            have key : ∀ d args, edgeOk (entry :: others) entry.label d args = true → d = b.label →
                args.length = b.args.length := by
              intro d args h hd
              simp only [edgeOk, Bool.and_eq_true] at h
              have hany := h.1.2
              have hfind : (entry :: others).find? (·.label == d) = some b := by
                subst hd
                cases hf : (entry :: others).find? (·.label == b.label) with
                | none =>
                  have := (List.find?_eq_none.1 hf) b hb
                  simp at this
                | some tb =>
                  have h1 : tb.label = b.label := by simpa using List.find?_some hf
                  have h2 := List.mem_of_find?_eq_some hf
                  rw [eq_of_nodup_label _ hnodup h2 hb h1]
              rw [hfind] at hany
              simp only [Option.any_some, beq_iff_eq] at hany
              simpa using congrArg List.length hany
            unfold edgesOf at hec
            split at hec
            next d args h =>
              rw [h] at ht
              simp only [List.mem_singleton] at hec; subst hec
              exact key _ _ ht hlabel
            next c' t ta f fa h =>
              rw [h] at ht
              simp only [termOk, Bool.and_eq_true] at ht
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hec
              rcases hec with rfl | rfl
              · exact key _ _ ht.1.1.2 hlabel
              · exact key _ _ ht.1.2 hlabel
            next => simp at hec
          rw [List.getElem?_eq_none_iff] at hk
          omega
        | some a' =>
          simpa using valOk_symOk ((hedge e he').2 a' (List.mem_of_getElem? hk))
    have hblock : ∀ b ∈ entry :: others, ∀ r, block (blockChars (edges (entry :: others)) entry.label b ++ r)
        = some (rawBlock (edges (entry :: others)) entry.label b, r) := by
      intro b hb r
      exact block_append _ _ _ _ r (valOk_symOk (hlab b hb)) (hphi b hb) (hbl b hb).2.2.1
        (termNames_of_termOk hlab (hbl b hb).2.2.2)
    have hstop : block ('}' :: '\n' :: rest) = none := by
      have : isNameChar '}' = false := by decide
      simp [block, Hydropus.Print.name, this]
    have hmany : ∀ n : List Char, (entry :: others).length ≤ n.length →
        many block n ((entry :: others).flatMap (blockChars (edges (entry :: others)) entry.label) ++ '}' :: '\n' :: rest)
          = some ((entry :: others).map (rawBlock (edges (entry :: others)) entry.label), '}' :: '\n' :: rest) := by
      intro n hn
      exact many_flatMap_delim block _ _ _ (fun _ => True) (fun _ _ => trivial) trivial _ n hn
        (fun b hb r _ => hblock b hb r) hstop
    have hasm := assemble_eq entry others entry.args rfl hnodup (fun b hb => (hbl b hb).2.2.2)
    have hlenA := length_le_sepChars ", " argChars entry.args (by simp) (fun a _ => argChars_ne_nil a)
    have hlenB := length_le_flatMap (blockChars (edges (entry :: others)) entry.label) (entry :: others)
      (fun b _ => blockChars_ne_nil _ _ b)
    have e : funcChars ⟨name, params, ret, entry :: others⟩ ++ rest = 'd' :: 'e' :: 'f' :: 'i' :: 'n' :: 'e' :: ' ' ::
        (ret.ll.toList ++ ' ' :: '@' :: '"' :: (name.toList ++ '"' :: '(' :: (sepChars ", " argChars entry.args ++
          ')' :: ((llAttr name).toList ++ ' ' :: '{' :: '\n' :: ((entry :: others).flatMap (blockChars (edges (entry :: others)) entry.label) ++
            '}' :: '\n' :: rest))))) := by
      simp [funcChars]
    rw [e]
    generalize hB : (entry :: others).flatMap (blockChars (edges (entry :: others)) entry.label) = B at hmany hlenB
    have ha := fun (fuel : List Char) (h : entry.args.length ≤ fuel.length) =>
      args_append entry.args ((llAttr name).toList ++ ' ' :: '{' :: '\n' :: (B ++ '}' :: '\n' :: rest)) fuel h
        (fun a ha => valOk_symOk ((hbl entry (by simp)).2.1 a ha))
    unfold func
    simp only [lit_def, String.reduceToList, strip_cons_cons, Char.reduceEq, ↓reduceIte, strip_nil, Option.bind_eq_bind,
      Option.bind_some, ty_ll ret _ (delim_sp _), glob_cons name _ hname]
    rw [ha _ (by simp only [List.length_append, List.length_cons]; omega)]
    simp only [Option.bind_some, strip_append, strip_cons_cons, ↓reduceIte, strip_nil]
    rw [hmany _ (by simp only [List.length_append, List.length_cons] at hlenB ⊢; omega)]
    simp only [Option.bind_some, strip_cons_cons, ↓reduceIte, strip_nil, hasm, signedFunc, hparams]
    rfl

/-! ## The module -/

theorem funcChars_ne_nil (f : MFunc) : funcChars f ≠ [] := by
  unfold funcChars; split <;> simp

theorem toList_llvmText (m : MModule) : (llvmText m).toList = header.toList ++ m.funcs.flatMap funcChars := by
  have : (fun f => (llFunc f).toList) = funcChars := funext toList_llFunc
  simp [llvmText, header, toList_join, List.flatMap_map, this]

/-- **The reader takes the text of a printable module back**, with each constant in the signed range of its type. -/
theorem readLlvm_llvmText (m : MModule) (h : printableB m = true) : readLlvm (llvmText m) = some (signedConsts m) := by
  simp only [printableB, List.all_eq_true] at h
  have hlen := length_le_flatMap funcChars m.funcs (fun f _ => funcChars_ne_nil f)
  have hmany := many_flatMap func funcChars signedFunc [] m.funcs (m.funcs.flatMap funcChars) hlen
    (fun f hf r => func_append f r (h f hf)) (by simp [func, lit_def])
  rw [List.append_nil] at hmany
  unfold readLlvm
  rw [toList_llvmText]
  simp only [lit, strip_append, Option.bind_eq_bind, Option.bind_some, hmany, List.isEmpty_nil, ↓reduceIte]
  rfl

end Hydropus.Print
