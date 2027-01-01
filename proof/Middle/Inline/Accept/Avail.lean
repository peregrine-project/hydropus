import PureVeir.Proof.Gate.TextOk

/-!
# The availability iteration of the pass for the jumps is complete

`Loop.availF bs` computes, for each label that the entry of `bs` reaches, the names that are set on every way to it. It stops after `bs.length + 2` rounds.
`Loop.availB (availF bs) bs` is the check of the pass `loopFn` that every name is set before it is read.

**`availB_of_valid`**: if some table `V` of names passes the conditions of the check, then `availF bs` passes it. So the bound on the rounds is large enough
for every list of blocks: after `n` rounds the table is a fixed point, because a name that is not set on some way to a label is not set on a way
that passes each block once.
-/

open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Loop

namespace Middle.Inline.Accept

/-! ## Reading and writing -/

/-- The names that the operations write. -/
def wr (os : List MOp) : List String := os.flatMap fun o => (opWrites o).toList

/-- The names of the parameters of a block. -/
def argN (b : MBlock) : List String := b.args.map (·.1)

theorem scanO_nil (a : List String) : scanO a List.nil = some a := rfl

theorem scanO_cons (a : List String) (o : MOp) (os : List MOp) :
    scanO a (List.cons o os) = if ((PureVeir.Proof.opReads o).all a.contains && !isAlloca o) = true then scanO ((opWrites o).toList ++ a) os
      else none := rfl

/-- What the scan returns: the names before, and the names written. -/
theorem scanO_mem {os : List MOp} : ∀ {a c : List String}, scanO a os = some c → ∀ x, x ∈ c ↔ x ∈ a ∨ x ∈ wr os := by
  induction os with
  | nil => intro a c h x; cases h; simp [wr]
  | cons o os ih =>
    intro a c h x
    rw [scanO_cons] at h
    split at h
    · rw [ih h x]
      simp only [wr, List.flatMap_cons, List.mem_append]
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h
    · cases h

/-- The scan succeeds with more names. -/
theorem scanO_mono {os : List MOp} : ∀ {a a' c : List String}, (∀ x ∈ a, x ∈ a') → scanO a os = some c → ∃ c', scanO a' os = some c' := by
  induction os with
  | nil => intro a a' c _ _; exact ⟨a', rfl⟩
  | cons o os ih =>
    intro a a' c hs h
    rw [scanO_cons] at h
    split at h
    · rename_i ho
      rw [Bool.and_eq_true] at ho
      have h1 : ((PureVeir.Proof.opReads o).all a'.contains && !isAlloca o) = true := by
        rw [Bool.and_eq_true]
        refine ⟨List.all_eq_true.2 fun x hx => ?_, ho.2⟩
        have := List.all_eq_true.1 ho.1 x hx
        simp only [List.contains_iff_mem] at this ⊢
        exact hs x this
      rw [scanO_cons, ite_eq_left h1]
      refine ih (fun x hx => ?_) h
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (hs x hx)
    · cases h

/-! ## Tables -/

theorem at_cons (l l' : String) (o : List String) (A : Avail) :
    Avail.at (List.cons (l', o) A) l = if l' = l then some o else A.at l := by
  unfold Avail.at
  by_cases h : l' = l <;> simp [h]

/-- The table with the entry of `l'` replaced. -/
theorem at_map (l l' : String) (o : List String) (A : Avail) :
    Avail.at (A.map fun p => if (p.1 == l') = true then (l', o) else p) l = if l' = l then (A.at l).map (fun _ => o) else A.at l := by
  unfold Avail.at
  induction A with
  | nil => simp
  | cons p A ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    by_cases hp : p.1 = l'
    · by_cases h : l' = l
      · subst h; simp [hp]
      · have h' : (p.1 == l) = false := by simp [hp, h]
        have h'' : ((l' : String) == l) = false := by simp [h]
        simp only [hp, beq_self_eq_true, ite_true, h'']
        rw [hp] at h'
        rw [h'] at *
        exact ih
    · by_cases h : p.1 = l
      · have h' : l' ≠ l := fun e => hp (h.trans e.symm)
        have h1 : (p.1 == l') = false := by simp [hp]
        have h2 : (p.1 == l) = true := by simp [h]
        simp only [h1, h2, Bool.false_eq_true, ite_false, ite_eq_right h']
      · have h1 : (p.1 == l') = false := by simp [hp]
        have h2 : (p.1 == l) = false := by simp [h]
        simp only [h1, h2, Bool.false_eq_true, ite_false]
        exact ih

/-! ## One round -/

/-- The change at one target `l`. -/
def tgt (out : List String) (A : Avail) (l : String) : Avail :=
  match A.at l with
  | none => List.cons (l, out) A
  | some al => if al.all out.contains = true then A else A.map fun p => if (p.1 == l) = true then (l, al.filter out.contains) else p

/-- The names after a block, if `av` are those before it. -/
def outOf (b : MBlock) (av : List String) : List String := argN b ++ av ++ wr b.ops.toList

/-- The change at one block. -/
def blk (A : Avail) (b : MBlock) : Avail :=
  match A.at b.label with
  | none => A
  | some av => (termTargets b.term).foldl (tgt (outOf b av)) A

theorem availStep_eq (bs : List MBlock) (A : Avail) : availStep bs A = bs.foldl blk A := rfl

theorem mem_outOf {b : MBlock} {av : List String} {x : String} : x ∈ outOf b av ↔ x ∈ argN b ∨ x ∈ av ∨ x ∈ wr b.ops.toList := by
  simp [outOf]

/-- What the change at a target does to the table. -/
theorem tgt_at (out : List String) (A : Avail) (l m : String) :
    (l ≠ m → (tgt out A l).at m = A.at m) ∧
    (A.at l = none → (tgt out A l).at l = some out) ∧
    (∀ al, A.at l = some al → ∃ al', (tgt out A l).at l = some al' ∧ ∀ x, x ∈ al' ↔ x ∈ al ∧ x ∈ out) := by
  refine ⟨fun h => ?_, fun h => ?_, fun al h => ?_⟩
  · unfold tgt
    split
    · rw [at_cons, ite_eq_right h]
    · split
      · rfl
      · rw [at_map, ite_eq_right h]
  · unfold tgt
    rw [h]
    simp [at_cons]
  · unfold tgt
    rw [h]
    dsimp only
    split
    · rename_i ha
      refine ⟨al, h, fun x => ⟨fun hx => ⟨hx, ?_⟩, fun hx => hx.1⟩⟩
      simpa using List.all_eq_true.1 ha x hx
    · refine ⟨al.filter out.contains, ?_, fun x => ?_⟩
      · rw [at_map, ite_eq_left rfl, h]; rfl
      · simp

/-! ## Properties that a round keeps -/

/-- The label `l` has an entry, without the names of `X`. -/
def Good (X : Option String) (A : Avail) (l : String) : Prop := ∃ al, A.at l = some al ∧ ∀ y ∈ X, y ∉ al

theorem good_tgt {X : Option String} {out : List String} {A : Avail} {l m : String} (h : Good X A m) : Good X (tgt out A l) m := by
  obtain ⟨al, h1, h2⟩ := h
  by_cases e : l = m
  · subst e
    obtain ⟨al', h3, h4⟩ := (tgt_at out A l l).2.2 al h1
    exact ⟨al', h3, fun y hy hm => h2 y hy ((h4 y).1 hm).1⟩
  · exact ⟨al, ((tgt_at out A l m).1 e).trans h1, h2⟩

/-- The target itself has no name that is not set after the block. -/
theorem good_tgt_self {X : Option String} {out : List String} {A : Avail} {l : String} (h : ∀ y ∈ X, y ∉ out) : Good X (tgt out A l) l := by
  cases e : A.at l with
  | none => exact ⟨out, (tgt_at out A l l).2.1 e, h⟩
  | some al =>
    obtain ⟨al', h3, h4⟩ := (tgt_at out A l l).2.2 al e
    exact ⟨al', h3, fun y hy hm => h y hy ((h4 y).1 hm).2⟩

theorem good_tgts {X : Option String} {out : List String} {m : String} (ls : List String) :
    ∀ {A : Avail}, Good X A m → Good X (ls.foldl (tgt out) A) m := by
  induction ls with
  | nil => exact fun h => h
  | cons l ls ih => exact fun h => ih (good_tgt h)

theorem good_tgts_self {X : Option String} {out : List String} (h : ∀ y ∈ X, y ∉ out) (ls : List String) :
    ∀ {A : Avail}, ∀ l ∈ ls, Good X (ls.foldl (tgt out) A) l := by
  induction ls with
  | nil => intro A l hl; cases hl
  | cons m ls ih =>
    intro A l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact good_tgts ls (good_tgt_self h)
    · exact ih l hl

theorem good_blk {X : Option String} {A : Avail} {b : MBlock} {m : String} (h : Good X A m) : Good X (blk A b) m := by
  unfold blk
  split
  · exact h
  · exact good_tgts _ h

theorem good_step {X : Option String} {m : String} (bs : List MBlock) : ∀ {A : Avail}, Good X A m → Good X (bs.foldl blk A) m := by
  induction bs with
  | nil => exact fun h => h
  | cons b bs ih => exact fun h => ih (good_blk h)

/-- The block does not set the names of `X`. -/
def Avoid (X : Option String) (b : MBlock) : Prop := ∀ y ∈ X, y ∉ argN b ∧ y ∉ wr b.ops.toList

/-- **One round goes one block further.** -/
theorem good_next {X : Option String} {bs : List MBlock} {b : MBlock} (hb : b ∈ bs) (ha : Avoid X b) {l : String}
    (hl : l ∈ termTargets b.term) : ∀ {A : Avail}, Good X A b.label → Good X (bs.foldl blk A) l := by
  induction bs with
  | nil => cases hb
  | cons c bs ih =>
    intro A h
    rcases List.mem_cons.1 hb with rfl | hb
    · refine good_step bs ?_
      obtain ⟨av, h1, h2⟩ := h
      unfold blk
      rw [h1]
      refine good_tgts_self (fun y hy hm => ?_) _ l hl
      rcases mem_outOf.1 hm with hm | hm | hm
      · exact (ha y hy).1 hm
      · exact h2 y hy hm
      · exact (ha y hy).2 hm
    · exact ih hb (good_blk h)

/-! ## Ways -/

/-- A way from the entry `e` to `l` through blocks that do not set the names of `X`, with its labels, each once. -/
inductive Way (X : Option String) (bs : List MBlock) (e : String) : List String → String → Prop
  | start : Way X bs e (List.cons e List.nil) e
  | step {p : List String} {b : MBlock} {l : String} : Way X bs e p b.label → b ∈ bs → Avoid X b → l ∈ termTargets b.term → l ∉ p →
      Way X bs e (List.cons l p) l

variable {X : Option String} {bs : List MBlock} {e : String}

theorem way_nodup {p : List String} {l : String} (h : Way X bs e p l) : p.Nodup := by
  induction h with
  | start => simp
  | step _ _ _ _ hn ih => exact List.nodup_cons.2 ⟨hn, ih⟩

/-- A way passes only labels of blocks before its end. -/
theorem way_sub {p : List String} {l : String} (h : Way X bs e p l) : ∀ m ∈ p, m = l ∨ m ∈ bs.map (·.label) := by
  induction h with
  | start => intro m hm; exact .inl (by simpa using hm)
  | step _ hb _ _ _ ih =>
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .inl rfl
    · rcases ih m hm with rfl | h
      · exact .inr (List.mem_map.2 ⟨_, hb, rfl⟩)
      · exact .inr h

theorem nodup_len {p : List String} : ∀ {q : List String}, p.Nodup → (∀ m ∈ p, m ∈ q) → p.length ≤ q.length := by
  induction p with
  | nil => intro q _ _; exact Nat.zero_le _
  | cons a p ih =>
    intro q hn hs
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have ha := hs a List.mem_cons_self
    have h3 := ih (q := q.erase a) h2 fun m hm =>
      (List.mem_erase_of_ne (by rintro rfl; exact h1 hm)).2 (hs m (List.mem_cons_of_mem _ hm))
    rw [List.length_erase_of_mem ha] at h3
    have := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

theorem way_len {p : List String} {b : MBlock} (h : Way X bs e p b.label) (hb : b ∈ bs) : p.length ≤ bs.length := by
  have h1 : ∀ m ∈ p, m ∈ bs.map (·.label) := fun m hm => by
    rcases way_sub h m hm with rfl | h
    · exact List.mem_map.2 ⟨_, hb, rfl⟩
    · exact h
  simpa using nodup_len (way_nodup h) h1

/-- Each label on a way has a way. -/
theorem way_cut {p : List String} {l : String} (h : Way X bs e p l) : ∀ m ∈ p, ∃ q, Way X bs e q m := by
  induction h with
  | start => intro m hm; obtain rfl : m = e := by simpa using hm
             exact ⟨_, .start⟩
  | step hw hb ha hl hn ih =>
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, .step hw hb ha hl hn⟩
    · exact ih m hm

theorem way_next {b : MBlock} {l : String} (h : ∃ p, Way X bs e p b.label) (hb : b ∈ bs) (ha : Avoid X b) (hl : l ∈ termTargets b.term) :
    ∃ p, Way X bs e p l := by
  obtain ⟨p, h⟩ := h
  by_cases hm : l ∈ p
  · exact way_cut h l hm
  · exact ⟨_, .step h hb ha hl hm⟩

/-! ## The rounds -/

/-- `n` rounds. -/
def rnd (bs : List MBlock) : Nat → Avail → Avail
  | 0, A => A
  | n + 1, A => rnd bs n (bs.foldl blk A)

theorem rnd_fix {A : Avail} (h : bs.foldl blk A = A) : ∀ n, rnd bs n A = A
  | 0 => rfl
  | n + 1 => by rw [rnd, h]; exact rnd_fix h n

/-- The early stop changes nothing. -/
theorem availIter_eq (bs : List MBlock) : ∀ (n : Nat) (A : Avail), availIter bs n A = rnd bs n A
  | 0, _ => rfl
  | n + 1, A => by
    have e : availIter bs (n + 1) A = if (availStep bs A == A) = true then A else availIter bs n (availStep bs A) := rfl
    rw [e, rnd, ← availStep_eq]
    split
    · rename_i h
      have h := eq_of_beq h
      rw [h]
      exact (rnd_fix ((availStep_eq bs A).symm.trans h) n).symm
    · exact availIter_eq bs n _

theorem rnd_inv {M : Avail → Prop} (h : ∀ A, ∀ b ∈ bs, M A → M (blk A b)) : ∀ (n : Nat) {A : Avail}, M A → M (rnd bs n A)
  | 0, _, hA => hA
  | n + 1, A, hA => rnd_inv h n (by
      have : ∀ (cs : List MBlock) (A : Avail), (∀ b ∈ cs, b ∈ bs) → M A → M (cs.foldl blk A) := by
        intro cs
        induction cs with
        | nil => exact fun _ _ h => h
        | cons c cs ih => exact fun A hs hA => ih _ (fun b hb => hs b (List.mem_cons_of_mem _ hb)) (h A c (hs c List.mem_cons_self) hA)
      exact this bs A (fun _ h => h) hA)

theorem good_rnd {m : String} : ∀ (n : Nat) {A : Avail}, Good X A m → Good X (rnd bs n A) m
  | 0, _, h => h
  | n + 1, _, h => good_rnd n (good_step bs h)

theorem rnd_succ (n : Nat) : ∀ A : Avail, rnd bs (n + 1) A = bs.foldl blk (rnd bs n A) := by
  induction n with
  | zero => intro A; rfl
  | succ n ih => intro A; rw [rnd, ih, rnd]

/-- **After as many rounds as a way has steps its end is found**, without the names that the way does not set. -/
theorem good_way {p : List String} {l : String} (h : Way X bs e p l) {A : Avail} (hA : A.at e = some List.nil) :
    ∀ n, p.length ≤ n + 1 → Good X (rnd bs n A) l := by
  induction h with
  | start => exact fun n _ => good_rnd n ⟨_, hA, by simp⟩
  | step hw hb ha hl hn ih =>
    intro n hp
    rw [List.length_cons] at hp
    cases n with
    | zero => have := ih 0 (by omega); cases hw <;> simp at hp
    | succ n =>
      rw [rnd_succ]
      exact good_next hb ha hl (ih n (by omega))

/-! ## What an entry of the table means -/

/-- The entries of the table: an entry has a way, and a name that is not in it has a way that does not set it. -/
def Expl (bs : List MBlock) (e : String) (A : Avail) : Prop :=
  ∀ l al, A.at l = some al → (∃ p, Way none bs e p l) ∧ ∀ x, x ∉ al → ∃ p, Way (some x) bs e p l

theorem expl_blk {A : Avail} {b : MBlock} (hb : b ∈ bs) (h : Expl bs e A) : Expl bs e (blk A b) := by
  unfold blk
  split
  · exact h
  · rename_i av hav
    have hout : ∀ l ∈ termTargets b.term, (∃ p, Way none bs e p l) ∧ ∀ x, x ∉ outOf b av → ∃ p, Way (some x) bs e p l := by
      intro l hl
      obtain ⟨h1, h2⟩ := h _ _ hav
      refine ⟨way_next h1 hb (fun y hy => by cases hy) hl, fun x hx => ?_⟩
      rw [mem_outOf, not_or, not_or] at hx
      refine way_next (h2 x hx.2.1) hb (fun y hy => ?_) hl
      cases hy
      exact ⟨hx.1, hx.2.2⟩
    generalize outOf b av = out at hout
    generalize termTargets b.term = ls at hout
    clear hav
    induction ls generalizing A with
    | nil => exact h
    | cons m ls ih =>
      refine ih (A := tgt out A m) ?_ fun l hl => hout l (List.mem_cons_of_mem _ hl)
      intro l al hal
      by_cases em : m = l
      · subst em
        have hm := hout m List.mem_cons_self
        cases e' : A.at m with
        | none =>
          rw [(tgt_at out A m m).2.1 e'] at hal
          cases hal
          exact hm
        | some al₀ =>
          obtain ⟨al', h3, h4⟩ := (tgt_at out A m m).2.2 al₀ e'
          rw [h3] at hal
          cases hal
          refine ⟨hm.1, fun x hx => ?_⟩
          by_cases hx0 : x ∈ al₀
          · exact hm.2 x fun ho => hx ((h4 x).2 ⟨hx0, ho⟩)
          · exact (h m al₀ e').2 x hx0
      · rw [(tgt_at out A m l).1 em] at hal
        exact h l al hal

/-- **After the rounds of `availF` the table is a fixed point**: each target of a block with an entry has an entry, whose names are set after the block. -/
theorem rnd_closed {A : Avail} (hA : A.at e = some List.nil) (hE : Expl bs e A) {n : Nat} (hn : bs.length ≤ n) {b : MBlock} (hb : b ∈ bs)
    {av : List String} (hav : (rnd bs n A).at b.label = some av) {l : String} (hl : l ∈ termTargets b.term) :
    ∃ al, (rnd bs n A).at l = some al ∧ ∀ x ∈ al, x ∈ outOf b av := by
  have hE' : Expl bs e (rnd bs n A) := rnd_inv (M := Expl bs e) (fun _ _ hb h => expl_blk hb h) n hE
  have key : ∀ X : Option String, Avoid X b → (∃ p, Way X bs e p b.label) → Good X (rnd bs n A) l := by
    rintro X ha ⟨p, hp⟩
    have hlen := way_len hp hb
    have hpos : p.length ≠ 0 := by cases hp <;> simp
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [rnd_succ]
    exact good_next hb ha hl (good_way hp hA k (by omega))
  obtain ⟨h1, h2⟩ := hE' _ _ hav
  obtain ⟨al, hal, -⟩ := key none (fun y hy => by cases hy) h1
  refine ⟨al, hal, fun x hx => ?_⟩
  refine Classical.byContradiction fun hno => ?_
  rw [mem_outOf, not_or, not_or] at hno
  obtain ⟨al', hal', h3⟩ := key (some x) (fun y hy => by cases hy; exact ⟨hno.1, hno.2.2⟩) (h2 x hno.2.1)
  rw [hal] at hal'
  cases hal'
  exact h3 x rfl hx

/-! ## The check -/

/-- **The condition of the check at a block** with the names `v` before it, for a table `V`. -/
def BlockV (V : String → Option (List String)) (b : MBlock) (v : List String) : Prop :=
  ∃ c, scanO (argN b ++ v) b.ops.toList = some c ∧ (∀ s ∈ termReads b.term, s ∈ c) ∧
    ∀ l ∈ termTargets b.term, ∃ al, V l = some al ∧ ∀ s ∈ al, s ∈ c

/-- The table has at least the names of `V`. -/
def Above (V : String → Option (List String)) (A : Avail) : Prop := ∀ l al, A.at l = some al → ∃ v, V l = some v ∧ ∀ s ∈ v, s ∈ al

theorem above_blk {V : String → Option (List String)} {A : Avail} {b : MBlock} (hV : ∀ v, V b.label = some v → BlockV V b v)
    (h : Above V A) : Above V (blk A b) := by
  unfold blk
  split
  · exact h
  · rename_i av hav
    obtain ⟨v, hv, hs⟩ := h _ _ hav
    obtain ⟨c, hc, -, ht⟩ := hV v hv
    have hout : ∀ l ∈ termTargets b.term, ∃ v, V l = some v ∧ ∀ s ∈ v, s ∈ outOf b av := by
      intro l hl
      obtain ⟨al, h1, h2⟩ := ht l hl
      refine ⟨al, h1, fun s hs' => mem_outOf.2 ?_⟩
      rcases (scanO_mem hc s).1 (h2 s hs') with h3 | h3
      · rcases List.mem_append.1 h3 with h3 | h3
        · exact .inl h3
        · exact .inr (.inl (hs s h3))
      · exact .inr (.inr h3)
    generalize outOf b av = out at hout
    generalize termTargets b.term = ls at hout
    clear hav ht
    induction ls generalizing A with
    | nil => exact h
    | cons m ls ih =>
      refine ih (A := tgt out A m) ?_ fun l hl => hout l (List.mem_cons_of_mem _ hl)
      intro l al hal
      by_cases em : m = l
      · subst em
        obtain ⟨w, hw, hwo⟩ := hout m List.mem_cons_self
        cases e' : A.at m with
        | none =>
          rw [(tgt_at out A m m).2.1 e'] at hal
          cases hal
          exact ⟨w, hw, hwo⟩
        | some al₀ =>
          obtain ⟨al', h3, h4⟩ := (tgt_at out A m m).2.2 al₀ e'
          rw [h3] at hal
          cases hal
          obtain ⟨w', hw', hw0⟩ := h m al₀ e'
          rw [hw] at hw'
          cases hw'
          exact ⟨w, hw, fun s hs => (h4 s).2 ⟨hw0 s hs, hwo s hs⟩⟩
      · rw [(tgt_at out A m l).1 em] at hal
        exact h l al hal

/-- The entry keeps the empty list. -/
theorem entry_blk {A : Avail} {b : MBlock} (h : A.at e = some List.nil) : (blk A b).at e = some List.nil := by
  unfold blk
  split
  · exact h
  · rename_i av hav
    clear hav
    generalize outOf b av = out
    generalize termTargets b.term = ls
    induction ls generalizing A with
    | nil => exact h
    | cons m ls ih =>
      refine ih (A := tgt out A m) ?_
      by_cases em : m = e
      · subst em
        obtain ⟨al', h3, h4⟩ := (tgt_at out A m m).2.2 _ h
        rw [h3]
        congr 1
        exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using ((h4 x).1 hx).1
      · rw [(tgt_at out A m e).1 em]
        exact h

/-- **The computed table passes the check if any table does.** -/
theorem availB_of_valid {V : String → Option (List String)} {b₀ : MBlock} {bs : List MBlock} (h0 : V b₀.label = some List.nil)
    (hV : ∀ b ∈ List.cons b₀ bs, ∀ v, V b.label = some v → BlockV V b v) :
    availB (availF (List.cons b₀ bs)) (List.cons b₀ bs) = true := by
  have e1 : availF (List.cons b₀ bs) = rnd (List.cons b₀ bs) (bs.length + 2) (List.cons (b₀.label, List.nil) List.nil) := availIter_eq _ _ _
  have hA : Avail.at (List.cons (b₀.label, List.nil) List.nil) b₀.label = some List.nil := by rw [at_cons, ite_eq_left rfl]
  have hone : ∀ l al, Avail.at (List.cons (b₀.label, (List.nil : List String)) List.nil) l = some al → b₀.label = l ∧ al = List.nil := by
    intro l al h
    rw [at_cons] at h
    split at h
    · rename_i h'; cases h; exact ⟨h', rfl⟩
    · cases h
  have hE : Expl (List.cons b₀ bs) b₀.label (List.cons (b₀.label, List.nil) List.nil) := by
    intro l al h
    obtain ⟨rfl, rfl⟩ := hone l al h
    exact ⟨⟨_, .start⟩, fun x _ => ⟨_, .start⟩⟩
  have hAb : Above V (List.cons (b₀.label, List.nil) List.nil) := by
    intro l al h
    obtain ⟨rfl, rfl⟩ := hone l al h
    exact ⟨_, h0, fun _ h => h⟩
  have hAb' : Above V (availF (List.cons b₀ bs)) := by
    rw [e1]
    exact rnd_inv (M := Above V) (fun _ b hb h => above_blk (hV b hb) h) _ hAb
  have hent : (availF (List.cons b₀ bs)).at b₀.label = some List.nil := by
    rw [e1]
    exact rnd_inv (M := fun A => A.at b₀.label = some List.nil) (fun _ _ _ h => entry_blk h) _ hA
  unfold availB
  simp only [hent, decide_true, Bool.true_and]
  refine List.all_eq_true.2 fun b hb => ?_
  unfold blockOK
  split
  · rfl
  · rename_i av hav
    obtain ⟨v, hv, hs⟩ := hAb' _ _ hav
    obtain ⟨c, hc, hr, -⟩ := hV b hb v hv
    have hsub : ∀ x ∈ argN b ++ v, x ∈ argN b ++ av := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (hs x hx)
    obtain ⟨c', hc'⟩ := scanO_mono hsub hc
    have hcc : ∀ x ∈ c, x ∈ c' := fun x hx => (scanO_mem hc' x).2 (((scanO_mem hc x).1 hx).imp_left (hsub x))
    have hc'' : scanO (b.args.map (·.1) ++ av) b.ops.toList = some c' := hc'
    rw [hc'']
    simp only [Bool.and_eq_true]
    refine ⟨List.all_eq_true.2 fun s hs' => by simpa using hcc s (hr s hs'), List.all_eq_true.2 fun l hl => ?_⟩
    rw [e1] at hav ⊢
    obtain ⟨al, hal, hsa⟩ := rnd_closed hA hE (by simp) hb hav hl
    rw [hal]
    refine List.all_eq_true.2 fun x hx => ?_
    have h5 := (scanO_mem hc' x).2 (by
      rcases mem_outOf.1 (hsa x hx) with h | h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inl (List.mem_append_right _ h)
      · exact .inr h)
    simpa using h5

end Middle.Inline.Accept
