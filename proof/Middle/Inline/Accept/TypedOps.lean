import Middle.Inline.Accept.Scoped
import PureVeir.Proof.Gate.TextOk
import PureVeir.Compiler.Used

/-!
# The condition `fnW`, for proofs

`fnW` looks names up in a list. The proofs about the generator and the later passes use membership instead.

* `opP m`, `tmP m`: the operands of an operation and of a terminator, with their declared types, satisfy `m`.
* `opsP`, `blksP`: the text defines each name before its use. `FnP`: the whole function.
* `gepO`: an address offset fits in 32 bits. The class of programs does not bound the index of a projection, so this stays a check of the text (`gepB`).
* **`FnP.fnW`**: a function with `FnP`, small offsets and symbols without a backslash has `fnW`.
-/

open PureVeir.Compiler hiding opReads
open PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam)
open PureVeir.Proof.RcMain.Gate (Av Cons lookup_cons cons_of_nodup gam_eq bDef)

namespace Middle.Inline.Accept

/-- The operands satisfy `m`, and the operation is one that `buildModule` knows. -/
def opP (m : MArg → Prop) : MOp → Prop
  | .const _ (.i _) _ => True
  | .const _ .ptr _ => False
  | .binop _ op (.i w) a b => binW op = true ∧ m (a, .i w) ∧ m (b, .i w)
  | .binop _ _ .ptr _ _ => False
  | .icmp _ p (.i w) a b => (Veir.Data.LLVM.IntPred.fromNat p).isSome = true ∧ m (a, .i w) ∧ m (b, .i w)
  | .icmp _ _ .ptr _ _ => False
  | .cast _ op (.i s) (.i d) a => (op = "zext" ∨ op = "trunc") ∧ m (a, .i s) ∧ d = d
  | .cast _ op (.i w) .ptr a => (op = "inttoptr" ∧ w = 64) ∧ m (a, .i w)
  | .cast _ op .ptr (.i w) a => (op = "ptrtoint" ∧ w = 64) ∧ m (a, .ptr)
  | .cast _ _ .ptr .ptr _ => False
  | .gep _ b _ => m (b, .ptr)
  | .gepDyn _ b i => m (b, .ptr) ∧ m (i, .i 64)
  | .load _ _ p => m (p, .ptr)
  | .store v t p => m (v, t) ∧ m (p, .ptr)
  | .call _ _ _ args => ∀ a ∈ args, m a
  | .callInd _ _ fp args => m (fp, .ptr) ∧ ∀ a ∈ args, m a
  | .addressof _ _ => True
  | .alloca _ n => m (n, .i 64)
  | .memcpy d s n => m (d, .ptr) ∧ m (s, .ptr) ∧ m (n, .i 64)

/-- The operands of a terminator satisfy `m`. -/
def tmP (m : MArg → Prop) : MTerm → Prop
  | .ret v => m v
  | .br _ args => ∀ a ∈ args, m a
  | .condBr c _ [] _ [] => m (c, .i 1)
  | .condBr _ _ (_ :: _) _ _ => False
  | .condBr _ _ [] _ (_ :: _) => False
  | .switch v (.i w) _ cs => m (v, .i w) ∧ ∀ q ∈ cs, q.1 < 2 ^ w
  | .switch _ .ptr _ _ => False
  | .unreachable => True

/-- The jumps of a terminator go to known labels, with arguments of the declared types. -/
def jmP (P : String → List MTy → Prop) : MTerm → Prop
  | .ret _ => True
  | .br l args => P l (args.map (·.2))
  | .condBr _ t _ f _ => P t [] ∧ P f []
  | .switch _ _ d cs => P d [] ∧ ∀ q ∈ cs, P q.2 []
  | .unreachable => True

/-- An address offset fits in 32 bits. -/
def gepO : MOp → Bool
  | .gep _ _ off => decide (-2147483648 < off) && decide (off < 2147483648)
  | .const .. => true
  | .binop .. => true
  | .icmp .. => true
  | .cast .. => true
  | .gepDyn .. => true
  | .load .. => true
  | .store .. => true
  | .call .. => true
  | .callInd .. => true
  | .addressof .. => true
  | .alloca .. => true
  | .memcpy .. => true

/-- The address offsets of a function fit in 32 bits. -/
def gepF (fn : MFunc) : Bool := fn.blocks.all fun b => b.ops.toList.all gepO

/-- **The address offsets of a module fit in 32 bits.** -/
def gepB (m : MModule) : Bool := m.funcs.all gepF

theorem opP.imp {m m' : MArg → Prop} {o : MOp} (h : opP m o) (hm : ∀ a, a.1 ∈ opReads o → m a → m' a) : opP m' o := by
  cases o with
  | const _ t _ => cases t <;> exact h
  | binop _ _ t _ _ =>
    cases t
    · exact ⟨h.1, hm _ (by simp [opReads]) h.2.1, hm _ (by simp [opReads]) h.2.2⟩
    · exact h
  | icmp _ _ t _ _ =>
    cases t
    · exact ⟨h.1, hm _ (by simp [opReads]) h.2.1, hm _ (by simp [opReads]) h.2.2⟩
    · exact h
  | cast _ _ s d _ =>
    cases s <;> cases d
    · exact ⟨h.1, hm _ (by simp [opReads]) h.2.1, rfl⟩
    · exact ⟨h.1, hm _ (by simp [opReads]) h.2⟩
    · exact ⟨h.1, hm _ (by simp [opReads]) h.2⟩
    · exact h
  | gep _ _ _ => exact hm _ (by simp [opReads]) h
  | gepDyn _ _ _ => exact ⟨hm _ (by simp [opReads]) h.1, hm _ (by simp [opReads]) h.2⟩
  | load _ _ _ => exact hm _ (by simp [opReads]) h
  | store _ _ _ => exact ⟨hm _ (by simp [opReads]) h.1, hm _ (by simp [opReads]) h.2⟩
  | call _ _ _ args => exact fun a ha => hm a (by simp only [opReads]; exact List.mem_map_of_mem ha) (h a ha)
  | callInd _ _ _ args =>
    exact ⟨hm _ (by simp [opReads]) h.1, fun a ha => hm a (by simp only [opReads]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha)) (h.2 a ha)⟩
  | addressof _ _ => trivial
  | alloca _ _ => exact hm _ (by simp [opReads]) h
  | memcpy _ _ _ => exact ⟨hm _ (by simp [opReads]) h.1, hm _ (by simp [opReads]) h.2.1, hm _ (by simp [opReads]) h.2.2⟩

theorem opP.mono {A A' : Av} {o : MOp} (h : opP (· ∈ A) o) (hA : A ⊆ A') : opP (· ∈ A') o := h.imp fun _ _ h => hA h

theorem tmP.imp {m m' : MArg → Prop} {t : MTerm} (h : tmP m t) (hm : ∀ a, a.1 ∈ termReads t → m a → m' a) : tmP m' t := by
  cases t with
  | ret v => exact hm _ (by obtain ⟨v, ty⟩ := v; simp [termReads]) h
  | br l args => exact fun a ha => hm a (by simp only [termReads]; exact List.mem_map_of_mem ha) (h a ha)
  | condBr c t ta f fa =>
    cases ta <;> cases fa
    · exact hm (c, .i 1) (by simp [termReads]) h
    all_goals exact h
  | «switch» v ty d cs =>
    cases ty
    · exact ⟨hm (v, _) (by simp [termReads]) h.1, h.2⟩
    · exact h
  | unreachable => trivial

theorem tmP.mono {A A' : Av} {t : MTerm} (h : tmP (· ∈ A) t) (hA : A ⊆ A') : tmP (· ∈ A') t := h.imp fun _ _ h => hA h

theorem jmP.imp {P P' : String → List MTy → Prop} {t : MTerm} (h : jmP P t) (hP : ∀ l ∈ termTargets t, ∀ ts, P l ts → P' l ts) : jmP P' t := by
  cases t with
  | ret v => trivial
  | br l args => exact hP l (by simp [termTargets]) _ h
  | condBr c t ta f fa => exact ⟨hP t (by simp [termTargets]) _ h.1, hP f (by simp [termTargets]) _ h.2⟩
  | «switch» v ty d cs =>
    exact ⟨hP d (by simp [termTargets]) _ h.1, fun q hq => hP q.2 (by
      simp only [termTargets, List.mem_cons, List.mem_map]; exact .inr ⟨q, hq, rfl⟩) _ (h.2 q hq)⟩
  | unreachable => trivial

/-! ## The order of the text -/

/-- The operations and the terminator of a block, after the names `A`. -/
def opsP (P : String → List MTy → Prop) (t : MTerm) : List MOp → Av → Prop
  | [], A => tmP (· ∈ A) t ∧ jmP P t
  | o :: os, A => opP (· ∈ A) o ∧ opsP P t os (opG A o)

/-- The names after the operations. -/
def opsG (A : Av) (os : List MOp) : Av := os.foldl opG A

/-- The blocks in the order of the text. -/
def blksP (P : String → List MTy → Prop) : List MBlock → Av → Prop
  | [], _ => True
  | b :: bs, A => opsP P b.term b.ops.toList A ∧ blksP P bs (opsG A b.ops.toList)

theorem opsG_append (A : Av) (os os' : List MOp) : opsG A (os ++ os') = opsG (opsG A os) os' := by simp [opsG]

theorem mem_opsG {p : String × MTy} : ∀ {os : List MOp} {A : Av}, p ∈ opsG A os ↔ p ∈ A ∨ p ∈ os.filterMap opDef
  | [], A => by simp [opsG]
  | o :: os, A => by
    show p ∈ opsG (opG A o) os ↔ _
    rw [mem_opsG, opG, List.mem_append]
    cases h : opDef o with
    | none => simp [h]
    | some q => simp only [Option.toList, List.mem_singleton, List.filterMap_cons, h, List.mem_cons]; tauto

theorem opG_mono {A A' : Av} (h : A ⊆ A') (o : MOp) : opG A o ⊆ opG A' o := fun p hp => by
  rcases List.mem_append.1 hp with hp | hp
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ (h hp)

theorem opsG_mono {A A' : Av} (h : A ⊆ A') (os : List MOp) : opsG A os ⊆ opsG A' os := fun p hp => by
  rw [mem_opsG] at hp ⊢
  exact hp.imp (fun h1 => h h1) id

theorem opsP.mono {P P' : String → List MTy → Prop} {t : MTerm} (hP : ∀ l ∈ termTargets t, ∀ ts, P l ts → P' l ts) : ∀ {os : List MOp} {A A' : Av},
    A ⊆ A' → opsP P t os A → opsP P' t os A'
  | [], _, _, hA, h => ⟨h.1.mono hA, h.2.imp hP⟩
  | o :: _, _, _, hA, h => ⟨h.1.mono hA, h.2.mono hP (opG_mono hA o)⟩

theorem opsP_append {P : String → List MTy → Prop} {t : MTerm} : ∀ {os os' : List MOp} {A : Av},
    opsP P t (os ++ os') A ↔ (∀ pre o post, os = pre ++ o :: post → opP (· ∈ opsG A pre) o) ∧ opsP P t os' (opsG A os)
  | [], os', A => by simp [opsG]
  | o :: os, os', A => by
    show opP _ o ∧ opsP P t (os ++ os') _ ↔ _
    rw [opsP_append (os := os)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun pre x post he => ?_, h3⟩
      cases pre with
      | nil => cases he; exact h1
      | cons a pre => cases he; exact h2 pre x post rfl
    · rintro ⟨h1, h3⟩
      exact ⟨h1 List.nil o os rfl, fun pre x post he => h1 (o :: pre) x post (by rw [he]; rfl), h3⟩

theorem blksP_append {P : String → List MTy → Prop} : ∀ {bs bs' : List MBlock} {A : Av},
    blksP P (bs ++ bs') A ↔ blksP P bs A ∧ blksP P bs' (bs.foldl (fun A b => opsG A b.ops.toList) A)
  | [], _, _ => by simp [blksP]
  | b :: bs, bs', A => by
    show _ ∧ blksP P (bs ++ bs') _ ↔ (_ ∧ _) ∧ _
    rw [blksP_append (bs := bs), and_assoc]; rfl

theorem blksP.mono {P P' : String → List MTy → Prop} : ∀ {bs : List MBlock} {A A' : Av}, (∀ b ∈ bs, ∀ l ∈ termTargets b.term, ∀ ts, P l ts → P' l ts) →
    A ⊆ A' → blksP P bs A → blksP P' bs A'
  | [], _, _, _, _, _ => trivial
  | b :: _, _, _, hP, hA, h => ⟨h.1.mono (hP b List.mem_cons_self) hA, h.2.mono (fun c hc => hP c (List.mem_cons_of_mem _ hc)) (opsG_mono hA _)⟩

/-- The names after some blocks. -/
def blksG (A : Av) (bs : List MBlock) : Av := bs.foldl (fun A b => opsG A b.ops.toList) A

theorem mem_blksG {p : String × MTy} : ∀ {bs : List MBlock} {A : Av}, p ∈ blksG A bs ↔ p ∈ A ∨ ∃ b ∈ bs, p ∈ b.ops.toList.filterMap opDef
  | [], A => by simp [blksG]
  | b :: bs, A => by
    show p ∈ blksG (opsG A b.ops.toList) bs ↔ _
    rw [mem_blksG, mem_opsG]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-! ## The function -/

/-- The label of a block with arguments of these types. -/
def labP (bs : List MBlock) (l : String) (ts : List MTy) : Prop := ∃ b ∈ bs, b.label = l ∧ b.args.map (·.2) = ts

/-- **A function whose names are bound once and defined before their use, with the type of the use.** -/
structure FnP (fn : MFunc) : Prop where
  entry : Middle.RouteRR.RcM.entryOK fn = true
  labs : (fn.blocks.map (·.label)).Nodup
  names : ((gam fn).map (·.1)).Nodup
  blks : blksP (labP fn.blocks) fn.blocks (argsG fn.blocks)

theorem tyIs_of {G : Av} (h : Cons G) {a : MArg} (ha : a ∈ G) : tyIs G a = true := by
  unfold tyIs; rw [decide_eq_true_eq]; exact lookup_cons h ha

theorem opW_of {G : Av} (hc : Cons G) {o : MOp} (h : opP (· ∈ G) o) (hg : gepO o = true) (hs : ∀ s ∈ o.refs, symW s = true) : opW G o = true := by
  have hT : ∀ {a : MArg}, a ∈ G → tyIs G a = true := fun h => tyIs_of hc h
  cases o with
  | const _ t _ => cases t <;> first | rfl | exact h.elim
  | binop _ _ t _ _ => cases t <;> first | exact h.elim | simp only [opW, h.1, hT h.2.1, hT h.2.2, Bool.and_self]
  | icmp _ _ t _ _ => cases t <;> first | exact h.elim | simp only [opW, h.1, hT h.2.1, hT h.2.2, Bool.and_self]
  | cast _ op s d _ =>
    cases s <;> cases d
    · obtain ⟨h1 | h1, h2, -⟩ := h <;> simp [opW, h1, hT h2]
    · obtain ⟨⟨h1, h3⟩, h2⟩ := h; simp [opW, h1, h3, h3 ▸ hT h2]
    · obtain ⟨⟨h1, h3⟩, h2⟩ := h; simp [opW, h1, h3, hT h2]
    · exact h.elim
  | gep _ _ _ =>
    have h1 : tyIs G _ = true := hT h
    simp only [gepO, Bool.and_eq_true] at hg
    simp only [opW, h1, hg.1, hg.2, Bool.and_self]
  | gepDyn _ _ _ => simp only [opW, hT h.1, hT h.2, Bool.and_self]
  | load _ _ _ => exact hT h
  | store _ _ _ => simp only [opW, hT h.1, hT h.2, Bool.and_self]
  | call _ _ f args =>
    simp only [opW, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun a ha => hT (h a ha), hs f (by simp [MOp.refs])⟩
  | callInd _ _ _ args =>
    simp only [opW, Bool.and_eq_true, List.all_eq_true]
    exact ⟨hT h.1, fun a ha => hT (h.2 a ha)⟩
  | addressof _ s => exact hs s (by simp [MOp.refs])
  | alloca _ _ => exact hT h
  | memcpy _ _ _ => simp only [opW, hT h.1, hT h.2.1, hT h.2.2, Bool.and_self]

theorem labIs_of {bs : List MBlock} (hn : (bs.map (·.label)).Nodup) {l : String} {ts : List MTy} (h : labP bs l ts) : labIs (labsOf bs) l ts = true := by
  obtain ⟨b, hb, rfl, rfl⟩ := h
  unfold labIs
  rw [decide_eq_true_eq]
  induction bs with
  | nil => cases hb
  | cons c bs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    show List.lookup b.label ((c.label, c.args.map (·.2)) :: labsOf bs) = _
    rcases List.mem_cons.1 hb with rfl | hb
    · simp
    · have h1 : (b.label == c.label) = false := by
        rw [beq_eq_false_iff_ne]; exact fun e => hn.1 (e ▸ List.mem_map_of_mem (f := (·.label)) hb)
      rw [List.lookup_cons, h1]; exact ih hn.2 hb

theorem termW_of {G : Av} (hc : Cons G) {bs : List MBlock} (hn : (bs.map (·.label)).Nodup) {t : MTerm} (h : tmP (· ∈ G) t) (hj : jmP (labP bs) t) :
    termW G (labsOf bs) t = true := by
  cases t with
  | ret v => exact tyIs_of hc h
  | br l args =>
    simp only [termW, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun a ha => tyIs_of hc (h a ha), labIs_of hn hj⟩
  | condBr c t ta f fa =>
    cases ta <;> cases fa
    · have h1 : tyIs G (c, .i 1) = true := tyIs_of hc h
      simp only [termW, h1, labIs_of hn hj.1, labIs_of hn hj.2, Bool.and_self]
    all_goals exact h.elim
  | «switch» v ty d cs =>
    cases ty
    · simp only [termW, tyIs_of hc h.1, labIs_of hn hj.1, Bool.true_and, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact fun q hq => ⟨labIs_of hn (hj.2 q hq), h.2 q hq⟩
    · exact h.elim
  | unreachable => rfl

theorem cons_sub {A B : Av} (h : Cons B) (hs : A ⊆ B) : Cons A := fun s t t' h1 h2 => h s t t' (hs h1) (hs h2)

theorem opsW_of {B : Av} (hc : Cons B) {bs : List MBlock} (hn : (bs.map (·.label)).Nodup) {t : MTerm} : ∀ {os : List MOp} {A : Av}, opsG A os ⊆ B →
    opsP (labP bs) t os A → (∀ o ∈ os, gepO o = true ∧ ∀ s ∈ o.refs, symW s = true) → opsW (labsOf bs) t os A = true
  | [], A, hs, h, _ => termW_of (cons_sub hc hs) hn h.1 h.2
  | o :: os, A, hs, h, hg => by
    have h1 : A ⊆ B := fun p hp => hs (mem_opsG.2 (.inl hp))
    show (opW A o && opsW _ t os _) = true
    rw [opW_of (cons_sub hc h1) h.1 (hg o List.mem_cons_self).1 (hg o List.mem_cons_self).2, Bool.true_and]
    exact opsW_of hc hn hs h.2 fun x hx => hg x (List.mem_cons_of_mem _ hx)

theorem blksW_of {B : Av} (hc : Cons B) {bs : List MBlock} (hn : (bs.map (·.label)).Nodup) : ∀ {cs : List MBlock} {A : Av}, blksG A cs ⊆ B →
    blksP (labP bs) cs A → (∀ b ∈ cs, ∀ o ∈ b.ops.toList, gepO o = true ∧ ∀ s ∈ o.refs, symW s = true) → blksW (labsOf bs) cs A = true
  | [], _, _, _, _ => rfl
  | b :: cs, A, hs, h, hg => by
    show (opsW _ _ _ _ && blksW _ cs (opsG A b.ops.toList)) = true
    have h1 : opsG A b.ops.toList ⊆ B := fun p hp => hs (show p ∈ blksG (opsG A b.ops.toList) cs from mem_blksG.2 (.inl hp))
    rw [opsW_of hc hn h1 h.1 (hg b List.mem_cons_self), Bool.true_and]
    exact blksW_of hc hn hs h.2 fun c hc' => hg c (List.mem_cons_of_mem _ hc')

theorem mem_gam_iff {fn : MFunc} {p : String × MTy} : p ∈ gam fn ↔ p ∈ blksG (argsG fn.blocks) fn.blocks := by
  rw [mem_blksG, gam_eq]
  unfold argsG bDef
  simp only [List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨b, hb, h | h⟩
    · exact .inl ⟨b, hb, h⟩
    · exact .inr ⟨b, hb, h⟩
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact ⟨b, hb, .inl h⟩
    · exact ⟨b, hb, .inr h⟩

/-- **The check `fnW` accepts.** -/
theorem FnP.fnW {fn : MFunc} (h : FnP fn) (hg : gepF fn = true) (hs : ∀ s ∈ fn.refs, symW s = true) : fnW fn = true := by
  unfold Accept.fnW
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨h.entry, h.labs⟩, h.names⟩, ?_⟩
  refine blksW_of (cons_of_nodup h.names) h.labs (fun p hp => mem_gam_iff.2 hp) h.blks fun b hb o ho => ⟨?_, fun s hs' => hs s ?_⟩
  · exact List.all_eq_true.1 (List.all_eq_true.1 hg b hb) o ho
  · exact List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨o, ho, hs'⟩⟩

end Middle.Inline.Accept
