import Middle.RtHandlers.TypedGen
import PureVeir.Proof.RcLink.MainLink
import PureVeir.Proof.RcMain.GateP

/-!
# The operands and the jumps of the generator's output

The typed half of `rcTypB` for every checked program. The typing rules of `TypedGen` (`GenTy`) say
nothing of the arguments of a jump; the counted emitter emits `inc`, `dec` and jumps. Here a
scope `S` has the declared registers `S.D` and the labels of the blocks with the types of their arguments
`S.L`, and on every run of `genCode` whose output declares only what `S` has:

* the arguments of every direct call are in `S.D` (`opLoc` with no condition on the callee);
* the arguments of every jump are in `S.D`, and `S.L` has its label with their types (`termIn`).

`TypedGen`'s lemmas on the let values are used as they are.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure
open Middle.RtHandlers Middle.RtHandlers.TypedGen
open PureVeir.Proof.RcMain (MEff effL effC mem_effC_cases)

namespace Middle.RouteRR.Rc0.Typ

/-- The declared registers, and the labels with the types of the blocks' arguments. -/
structure Scope where
  D : Defs
  L : List (String × List MTy)

/-- The arguments of a jump are declared, and the block at the label takes their types. -/
def jIn (S : Scope) (l : String) (args : List MArg) : Prop :=
  (∀ a ∈ args, a ∈ S.D) ∧ (l, args.map (·.2)) ∈ S.L

/-- The typing of a terminator in a scope. -/
def termIn (S : Scope) (R : MTy) : MTerm → Prop
  | .ret (v, t) => (v, t) ∈ S.D ∧ t = R
  | .br l args => jIn S l args
  | .condBr _ t ta e ea => jIn S t ta ∧ jIn S e ea
  | .switch _ _ d cs => (d, List.nil) ∈ S.L ∧ ∀ c ∈ cs, (c.2, List.nil) ∈ S.L
  | .unreachable => True

/-- The typing of a block in a scope. -/
def blockIn (C : String → List MTy → Prop) (S : Scope) (R : MTy) (b : MBlock) : Prop :=
  (∀ op ∈ b.ops.toList, opLoc C S.D op) ∧ termIn S R b.term

/-- The label of a block with the types of its arguments. -/
def lab (b : MBlock) : String × List MTy := (b.label, b.args.map (·.2))

/-- What a block declares is in the scope. -/
def declIn (S : Scope) (b : MBlock) : Prop := blockDefs b ⊆ S.D ∧ lab b ∈ S.L

/-- **The typing invariant of a generator of blocks**, with jumps. -/
def GB (ctx : FnCtx) (K : CallsK ctx) (S : Scope) (R : MTy) (P : Prop) (g : GenM Unit) : Prop :=
  ∀ fs ms fs' ms', g ctx fs ms = .ok (((), fs'), ms') →
    ∃ (new : List MOp) (term : MTerm) (more : List MBlock),
      fs'.blocks = fs.blocks.push (closeBlock fs new term) ++ more.toArray ∧
      (P → opsDefs new ⊆ S.D → (∀ b ∈ more, declIn S b) →
        (∀ op ∈ new, opLoc K.C S.D op) ∧ termIn S R term ∧ ∀ b ∈ more, blockIn K.C S R b)

variable {ctx : FnCtx} {K : CallsK ctx} {S : Scope} {R : MTy}

theorem gb_conseq {P P' : Prop} {g : GenM Unit} (h : GB ctx K S R P g) (hP : P' → P) :
    GB ctx K S R P' g := by
  intro fs ms fs' ms' hr
  obtain ⟨new, term, more, e, k⟩ := h fs ms fs' ms' hr
  exact ⟨new, term, more, e, fun hp => k (hP hp)⟩

/-- A premise `X` of the typing, with the structure of the run known without it. -/
theorem gb_assume {P X : Prop} {g : GenM Unit}
    (hst : ∀ fs ms fs' ms', g ctx fs ms = .ok (((), fs'), ms') →
      ∃ (new : List MOp) (term : MTerm) (more : List MBlock),
        fs'.blocks = fs.blocks.push (closeBlock fs new term) ++ more.toArray)
    (h : X → GB ctx K S R P g) : GB ctx K S R (P ∧ X) g := by
  intro fs ms fs' ms' hr
  obtain ⟨new, term, more, e⟩ := hst fs ms fs' ms' hr
  refine ⟨new, term, more, e, fun hp => ?_⟩
  obtain ⟨new', term', more', e', k⟩ := h hp.2 fs ms fs' ms' hr
  obtain ⟨rfl, rfl, rfl⟩ := close_unique (e.symm.trans e')
  exact k hp.1

/-- The structure of the runs of `genCode`. -/
theorem genCode_blocks (env : PureVeir.Compiler.Env) (c : Code .impure) :
    ∀ fs ms fs' ms', genCode env c false ctx fs ms = .ok (((), fs'), ms') →
      ∃ (new : List MOp) (term : MTerm) (more : List MBlock),
        fs'.blocks = fs.blocks.push (closeBlock fs new term) ++ more.toArray :=
  gtc_struct (fun _ => default) (fun _ _ _ => .fail none) (genCode_struct _ env c)

theorem gb_bindS {α : Type} {P : Prop} {Q' : α → Prop} {g : GenM α} {k : α → GenM Unit}
    (hs : GenStraight ctx g) (hg : GenTy ctx K S.D P g Q') (hk : ∀ a, GB ctx K S R (Q' a) (k a)) :
    GB ctx K S R P (g >>= k) := by
  intro fs ms fs'' ms'' h
  obtain ⟨a, fs', ms', h1, h2⟩ := GenM.bind_ok h
  obtain ⟨hb, hc, hca, -, -⟩ := hs fs ms a fs' ms' h1
  obtain ⟨new1, e1, k1⟩ := hg fs ms a fs' ms' h1
  obtain ⟨new2, term, more, e2, k2⟩ := hk a fs' ms' fs'' ms'' h2
  refine ⟨new1 ++ new2, term, more, ?_, fun hp hd hm => ?_⟩
  · rw [e2, hb]; simp [closeBlock, hc, hca, e1]
  · rw [opsDefs_append] at hd
    obtain ⟨o1, q1⟩ := k1 hp fun x hx => hd (List.mem_append_left _ hx)
    obtain ⟨o2, t2, m2⟩ := k2 q1 (fun x hx => hd (List.mem_append_right _ hx)) hm
    exact ⟨fun op hop => (List.mem_append.mp hop).elim (o1 op) (o2 op), t2, m2⟩

theorem gb_terminate {P : Prop} (t : MTerm) (h : P → termIn S R t) : GB ctx K S R P (terminate t) := by
  intro fs ms fs' ms' hr
  rw [terminate_run] at hr
  cases hr
  exact ⟨List.nil, t, List.nil, by simp [closeBlock], fun hp _ _ => ⟨by simp, h hp, by simp⟩⟩

theorem gb_bind_read {P : Prop} {f : FnCtx → GenM Unit} (h : GB ctx K S R P (f ctx)) :
    GB ctx K S R P ((MonadReader.read : GenM FnCtx) >>= f) := fun fs ms fs' ms' hr => h fs ms fs' ms' hr

theorem gb_throwBind {α : Type} {P : Prop} (e : CompileError) (f : α → GenM Unit) :
    GB ctx K S R P ((throw e : GenM α) >>= f) := by
  intro fs ms fs' ms' h
  obtain ⟨_, _, _, h1, _⟩ := GenM.bind_ok h
  cases h1

theorem gb_throw {P : Prop} (e : CompileError) : GB ctx K S R P (throw e : GenM Unit) := by
  intro fs ms fs' ms' h; cases h

/-! ## `cases` -/

theorem chunksB (gen : Code .impure → GenM Unit) (cs : Cases .impure)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size), GB ctx K S R True (gen cs.alts[j].getCode)) :
    ∀ (L : List (Nat × String × Nat)), (∀ e ∈ L, e.2.2 < cs.alts.size) →
    ∀ fs ms fs' ms', forIn L PUnit.unit (altStep gen cs) ctx fs ms = .ok ((PUnit.unit, fs'), ms') →
      ∃ bl : List MBlock, fs'.blocks = fs.blocks ++ bl.toArray ∧
        (∀ e ∈ L, (e.2.1, List.nil) ∈ bl.map lab) ∧
        ((∀ b ∈ bl, declIn S b) → ∀ b ∈ bl, blockIn K.C S R b)
  | [], _, fs, ms, fs', ms', h => by
    simp only [List.forIn_nil] at h
    change Except.ok ((PUnit.unit, fs), ms) = _ at h
    cases h
    exact ⟨List.nil, by simp, fun e he => by (cases he), fun _ b hb => by cases hb⟩
  | (k, l, j) :: L, hL, fs, ms, fs'', ms'', h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, fs₂, ms₂, h1, h2⟩ := GenM.bind_ok h
    have hj : j < cs.alts.size := hL (k, l, j) (List.mem_cons_self ..)
    simp only [altStep] at h1
    obtain ⟨u, fs₁, ms₁, hs, h1⟩ := GenM.bind_ok h1
    rw [startBlock_run] at hs; cases hs
    rw [dite_eq_left hj] at h1
    obtain ⟨u', fs₂', ms₂', hg, h1⟩ := GenM.bind_ok h1
    rw [pure_run] at h1; cases h1
    obtain ⟨new, term, more, hb, k1⟩ := hgen j hj _ _ _ _ hg
    simp only at h2
    obtain ⟨bl, hb', hl, k2⟩ := chunksB gen cs hgen L (fun e he => hL e (by simp [he])) _ _ _ _ h2
    refine ⟨closeBlock { fs with cur := l, curArgs := List.nil, ops := #[] } new term :: more ++ bl,
      by rw [hb', hb]; simp, fun e he => ?_, fun hd b hb0 => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · have := hl e he
        simp only [List.cons_append, List.map_cons, List.map_append]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ this)
    · have hd0 := (hd _ List.mem_cons_self).1
      have hnew : opsDefs new ⊆ S.D := fun x hx => hd0 (by
        simp [blockDefs, closeBlock, opsDefs] at hx ⊢; exact hx)
      obtain ⟨o1, t1, m1⟩ := k1 trivial hnew fun b hb => hd b (by simp [hb])
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hb0
      rcases hb0 with rfl | hb0 | hb0
      · exact ⟨by simpa [closeBlock] using o1, t1⟩
      · exact m1 b hb0
      · exact k2 (fun b hb => hd b (by simp [hb])) b hb0

theorem gb_casesTail (gen : Code .impure → GenM Unit) (cs : Cases .impure) (tag : String) (w : Nat)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size), GB ctx K S R True (gen cs.alts[j].getCode)) :
    GB ctx K S R True (casesTail gen cs tag w) := by
  intro fs ms fs' ms' h
  unfold casesTail at h
  obtain ⟨s, fs1, ms1, hl1, h⟩ := GenM.bind_ok h
  obtain ⟨hfs1, -, hn1, hplan⟩ := plan_spec (ctx := ctx) cs fs.next fs ms s fs1 ms1 rfl hl1
  obtain ⟨ld, fs2, ms2, hfr, h⟩ := GenM.bind_ok h
  rw [fresh_run] at hfr; cases hfr
  obtain ⟨_, fs3, ms3, ht, h⟩ := GenM.bind_ok h
  rw [terminate_run] at ht; cases ht
  obtain ⟨_, fs4, ms4, hloop, h⟩ := GenM.bind_ok h
  rw [← Array.forIn_toList] at hloop
  obtain ⟨bl, hb4, hl4, k4⟩ := chunksB gen cs hgen s.2.1.toList
    (fun e he => by have := (hplan.idx e he).2; revert this; cases cs.alts[e.2.2]? with
      | none => intro h; cases h
      | some a => intro _; exact (hplan.idx e he).1) _ _ _ _ hloop
  obtain ⟨_, fs5, ms5, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  have hdef : ∃ dB moreD, fs'.blocks = fs4.blocks.push dB ++ moreD.toArray ∧
      lab dB = ("dflt" ++ toString fs1.next, List.nil) ∧
      ((∀ b ∈ dB :: moreD, declIn S b) → ∀ b ∈ dB :: moreD, blockIn K.C S R b) := by
    rcases hd : s.2.2 with _ | jd
    · rw [hd] at h
      simp only at h
      rw [terminate_run] at h; cases h
      refine ⟨{ label := "dflt" ++ toString fs1.next, args := List.nil, ops := #[], term := .unreachable },
        List.nil, by simp, rfl, fun _ b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      exact ⟨by simp, trivial⟩
    · rw [hd] at h
      have hjd : jd < cs.alts.size := by
        have := hplan.dflt; rw [hd] at this; have h3 := this.1; omega
      simp only [dite_eq_left hjd] at h
      obtain ⟨new, term, more, hb, k⟩ := hgen jd hjd _ _ _ _ h
      refine ⟨_, more, hb, rfl, fun hd' b hb0 => ?_⟩
      have hd0 := (hd' _ List.mem_cons_self).1
      have hnew : opsDefs new ⊆ S.D := fun x hx => hd0 (by
        simp [blockDefs, closeBlock, opsDefs] at hx ⊢; exact hx)
      obtain ⟨o1, t1, m1⟩ := k trivial hnew fun b hb => hd' b (by simp [hb])
      rcases List.mem_cons.mp hb0 with rfl | hb0
      · exact ⟨by simpa [closeBlock] using o1, t1⟩
      · exact m1 b hb0
  obtain ⟨dB, moreD, hbD, hlD, kD⟩ := hdef
  refine ⟨List.nil, .switch tag (.i w) ("dflt" ++ toString fs1.next)
    (s.2.1.toList.map fun (k, l, _) => (k, l)), bl ++ dB :: moreD, ?_, fun _ _ hm => ⟨by simp, ⟨?_, ?_⟩,
      fun b hb => ?_⟩⟩
  · rw [hbD, hb4, hfs1]; simp [closeBlock]
  · rw [← hlD]; exact (hm dB (by simp)).2
  · intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨b, hb, e'⟩ := List.mem_map.mp (hl4 e he)
    show (e.2.1, List.nil) ∈ S.L
    rw [← e']; exact (hm b (List.mem_append_left _ hb)).2
  · rcases List.mem_append.mp hb with hb | hb
    · exact k4 (fun b hb => hm b (List.mem_append_left _ hb)) b hb
    · exact kD (fun b hb => hm b (List.mem_append_right _ hb)) b hb

theorem gb_objCases (gen : Code .impure → GenM Unit) (cs : Cases .impure) (p : String)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size), GB ctx K S R True (gen cs.alts[j].getCode)) :
    GB ctx K S R ((p, .ptr) ∈ S.D) (objTag p >>= fun tg => casesTail gen cs tg 64) := by
  intro fs ms fs' ms' h
  obtain ⟨tg, fsT, msT, hT, h⟩ := GenM.bind_ok h
  rw [objTag_run] at hT; cases hT
  obtain ⟨new, term, more, hb, k⟩ := gb_casesTail gen cs (nm "t" (fs.next + 11)) 64 hgen _ _ _ _ h
  let tagB := closeBlock (objTagState p fs) new term
  refine ⟨tagOps p fs.next,
    .condBr (nm "v" (fs.next + 3)) (nm "sc" (fs.next + 4)) List.nil (nm "ob" (fs.next + 5)) List.nil,
    scBlock fs.next :: obBlock p fs.next :: tagB :: more, ?_, fun hp hd hm => ?_⟩
  · rw [hb]; simp [objTagState, closeBlock, tagB, scBlock, obBlock]
  · obtain ⟨hT, hTl⟩ := hm tagB (by simp)
    have hnew : opsDefs new ⊆ S.D := fun x hx => hT (by
      simp [tagB, blockDefs, closeBlock, objTagState, opsDefs] at hx ⊢; exact Or.inr hx)
    obtain ⟨o1, t1, m1⟩ := k trivial hnew fun b hb => hm b (by simp [hb])
    obtain ⟨hsc, hscl⟩ := hm (scBlock fs.next) (by simp)
    obtain ⟨hob, hobl⟩ := hm (obBlock p fs.next) (by simp)
    have dv : ∀ x, x ∈ opsDefs (tagOps p fs.next) → x ∈ S.D := hd
    have hl : (nm "tag" (fs.next + 6), MTy.i 64 :: List.nil) ∈ S.L := hTl
    refine ⟨?_, ⟨⟨by simp, hscl⟩, ⟨by simp, hobl⟩⟩, fun b hb0 => ?_⟩
    · intro op hop
      simp only [tagOps, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl | rfl | rfl
      · exact hp
      · trivial
      · exact ⟨dv _ (by simp [opsDefs, tagOps, defTyAll]), dv _ (by simp [opsDefs, tagOps, defTyAll])⟩
      · exact ⟨dv _ (by simp [opsDefs, tagOps, defTyAll]), dv _ (by simp [opsDefs, tagOps, defTyAll])⟩
    · simp only [List.mem_cons] at hb0
      rcases hb0 with rfl | rfl | rfl | hb0
      · refine ⟨fun op hop => ?_, fun a ha => ?_, hl⟩
        · simp only [scBlock, List.mem_singleton] at hop
          subst hop
          exact ⟨dv _ (by simp [opsDefs, tagOps, defTyAll]), dv _ (by simp [opsDefs, tagOps, defTyAll])⟩
        · simp only [List.mem_singleton] at ha
          subst ha
          exact hsc (by simp [blockDefs, scBlock, opsDefs, defTyAll])
      · refine ⟨fun op hop => ?_, fun a ha => ?_, hl⟩
        · simp only [obBlock, List.mem_cons, List.not_mem_nil, or_false] at hop
          rcases hop with rfl | rfl | rfl
          · trivial
          · trivial
          · exact hob (by simp [blockDefs, obBlock, opsDefs, defTyAll])
        · simp only [List.mem_singleton] at ha
          subst ha
          exact hob (by simp [blockDefs, obBlock, opsDefs, defTyAll])
      · exact ⟨by simpa [tagB, closeBlock, objTagState] using o1, t1⟩
      · exact m1 b hb0

/-! ## `genCode` -/

/-- The join points of an environment: representations of the generator, at a label of the scope. -/
def JpsIn (S : Scope) (env : PureVeir.Compiler.Env) : Prop :=
  ∀ (j : FVarId) (l : String) (ps : List RTy), env.jps[j]? = some (l, ps) →
    (∀ t ∈ ps, rtyOk t) ∧ (l, ps.map RTy.mty) ∈ S.L

/-- `n` calls of a counting function on a declared pointer. -/
theorem gt_count {P : Prop} (n : Nat) (f p : String) (hp : P → (p, MTy.ptr) ∈ S.D)
    (hC : ∀ g tys, K.C g tys) :
    GenTy ctx K S.D P (forIn [0:n] PUnit.unit fun _ _ => do
      let r ← PureVeir.Compiler.fresh
      PureVeir.Compiler.emit (.call r .ptr f ([(p, MTy.ptr)]))
      pure (ForInStep.yield PUnit.unit)) (fun _ => P) :=
  gt_forIn_range (fun _ => P) n PUnit.unit fun _ _ => gt_bind (gt_fresh _) fun r =>
    gt_bind (gt_emit' _ fun h => ⟨fun a ha => by
      simp only [List.mem_singleton] at ha; subst ha; exact hp h, hC _ _⟩) fun _ => gt_pure _ fun h => h.1

theorem mapM_len {α β ε : Type} {f : α → Except ε β} : ∀ {l : List α} {bs : List β},
    l.mapM f = .ok bs → bs.length = l.length
  | [], bs, h => by rw [List.mapM_nil] at h; cases h; rfl
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    match ha : f a with
    | .error e => rw [ha] at h; cases h
    | .ok b =>
      rw [ha] at h
      match hl : l.mapM f with
      | .error e => rw [hl] at h; cases h
      | .ok bs' => rw [hl] at h; cases h; simp [mapM_len hl]

/-- **The operands and the jumps of `genCode`'s output are typed**, `inc` and `dec` included. -/
theorem gb_genCode (hloop : ctx.loop = none) (hret : rtyOk ctx.selfRet) (hC : ∀ g tys, K.C g tys) :
    ∀ (env : PureVeir.Compiler.Env) (c : Code .impure), EnvOK S.D env → JpsIn S env →
      (∀ f, MEff.ref f ∈ effC c → FapSig ctx.prog f) → GB ctx K S ctx.selfRet.mty True (genCode env c)
  | env, .let d k, he, hj, hF => by
    rw [effC] at hF
    rw [genCode]
    refine gb_bind_read ?_
    dsimp only
    split
    · rename_i heq
      exact absurd (congrArg (·.2.2) heq) (by simp [hloop])
    · refine gb_bindS (gs_rty _) (gt_rty _) fun bt => ?_
      refine gb_bindS (genLet_straight _ _ _) (gt_assume (genLet_straight _ _ _) fun hb =>
        gt_genLet he d.value bt hb fun f args i e =>
          hF f (List.mem_append_left _ (by rw [e]; simp [effL]))) fun v => ?_
      refine gb_assume (genCode_blocks _ _) fun hv => ?_
      have he' : EnvOK S.D { env with vars := env.vars.insert d.fvarId (v, bt) } := by
        intro x v' t' hx
        simp only [Std.HashMap.getElem?_insert] at hx
        split at hx
        · cases hx; exact hv
        · exact he x v' t' hx
      have hFk : ∀ f, MEff.ref f ∈ effC k → FapSig ctx.prog f := fun f hf =>
        hF f (List.mem_append_right _ hf)
      split
      · exact gb_genCode hloop hret hC _ k he' hj hFk
      · exact gb_genCode hloop hret hC _ k he' hj hFk
  | env, .jp d k, he, hj, hF => by
    rw [effC] at hF
    intro fs ms fs' ms' h0
    rw [genCode] at h0
    obtain ⟨l, fs1, ms1, hl, h1⟩ := GenM.bind_ok h0
    rw [fresh_run] at hl; cases hl
    obtain ⟨ps, fs1', ms1', hpsr, h2⟩ := GenM.bind_ok h1
    obtain ⟨e1, e2, hps⟩ := mapM_rty_run_inv hpsr
    subst e1; subst e2
    obtain ⟨u, fs2, ms2, hk, h3⟩ := GenM.bind_ok h2
    obtain ⟨names, fs3, ms3, hn, h4⟩ := GenM.bind_ok h3
    rw [mapM_fresh_run] at hn; cases hn
    obtain ⟨u', fs4, ms4, hsb, h⟩ := GenM.bind_ok h4
    rw [startBlock_run] at hsb; cases hsb
    obtain ⟨newK, termK, moreK, hbK⟩ := genCode_blocks _ k _ _ _ _ hk
    obtain ⟨newB, termB, moreB, hbB⟩ := genCode_blocks _ d.value _ _ _ _ h
    let pnames := (List.range' fs2.next d.params.toList.length).map (nm "p")
    let jpB : MBlock := MBlock.mk ("jp" ++ toString fs.next) (pnames.zip (ps.map RTy.mty))
      (#[] ++ newB.toArray) termB
    refine ⟨newK, termK, moreK ++ jpB :: moreB, ?_, fun _ hd hm => ?_⟩
    · rw [hbB]; simp only at hbK ⊢; rw [hbK]; simp [closeBlock, jpB, pnames]
    · obtain ⟨hJ, hJl⟩ := hm jpB (by simp)
      have hty : (pnames.zip (ps.map RTy.mty)).map (·.2) = ps.map RTy.mty :=
        List.map_snd_zip (by simp [pnames, mapM_len hps])
      have hjl : ("jp" ++ toString fs.next, ps.map RTy.mty) ∈ S.L := by
        rw [← hty]; exact hJl
      have hj' : JpsIn S { env with jps := env.jps.insert d.fvarId ("jp" ++ toString fs.next, ps) } := by
        intro j l' ps' hx
        simp only [Std.HashMap.getElem?_insert] at hx
        split at hx
        · cases hx; exact ⟨mapM_rtyOf_ok hps, hjl⟩
        · exact hj j l' ps' hx
      have he'' : EnvOK S.D { vars := List.foldl (fun m (p, v) => m.insert p.fvarId v) env.vars (d.params.toList.zip (pnames.zip ps)), jps := env.jps, ctors := env.ctors } := by
        intro x v t hx
        refine envOK_foldl _ env.vars (fun x v t h => he x v t h) (fun q hq => hJ ?_) x v t hx
        simp only [blockDefs, jpB, List.mem_append]
        exact Or.inl (mem_zip_mty (List.of_mem_zip hq).2)
      obtain ⟨newK', termK', moreK', hbK', kK⟩ := gb_genCode hloop hret hC
        { vars := env.vars, jps := env.jps.insert d.fvarId ("jp" ++ toString fs.next, ps),
          ctors := env.ctors } k (fun x v t h => he x v t h) hj'
        (fun f hf => hF f (List.mem_append_left _ hf)) _ _ _ _ hk
      obtain ⟨rfl, rfl, rfl⟩ := close_unique (hbK.symm.trans hbK')
      obtain ⟨newB', termB', moreB', hbB', kB⟩ := gb_genCode hloop hret hC _ d.value he'' hj
        (fun f hf => hF f (List.mem_append_right _ hf)) _ _ _ _ h
      obtain ⟨rfl, rfl, rfl⟩ := close_unique (hbB.symm.trans hbB')
      obtain ⟨o1, t1, m1⟩ := kK trivial hd fun b hb => hm b (List.mem_append_left _ hb)
      have hnB : opsDefs newB ⊆ S.D := fun x hx => hJ (by
        simp [blockDefs, jpB, opsDefs] at hx ⊢; exact Or.inr hx)
      obtain ⟨o2, t2, m2⟩ := kB trivial hnB fun b hb => hm b (by simp [hb])
      refine ⟨o1, t1, fun b hb => ?_⟩
      simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact m1 b hb
      · exact ⟨by simpa [jpB] using o2, t2⟩
      · exact m2 b hb
  | env, .jmp j args, he, hj, _ => by
    rw [genCode]
    split
    · rename_i l ps hjp
      dsimp only
      split
      · exact gb_throwBind _ _
      · rename_i hlen
        have hlen' : ps.length = args.toList.length := by simpa using hlen
        obtain ⟨hok, hL⟩ := hj _ _ _ hjp
        refine gb_bindS (gs_mapM (fun _ => by repeat gs_step) _)
          (gt_mapM2 (R := fun m => m ∈ S.D) (·.2) (fun x : Arg .impure × RTy => x.2.mty) _ fun x hx => ?_)
          fun vs => gb_terminate _ fun h => ⟨h.2.1, ?_⟩
        · exact gt_bind (gt_argAs he _ _ fun _ => hok _ (List.of_mem_zip hx).2) fun a =>
            gt_pure _ fun h => ⟨h.1, h.2, rfl⟩
        · rw [h.2.2, map_zip_snd_mty hlen']; exact hL
    · exact gb_throw _
  | env, .cases cs, he, hj, hF => by
    have hF' : ∀ (j : Nat) (h : j < cs.alts.size), ∀ f, MEff.ref f ∈ effC cs.alts[j].getCode →
        FapSig ctx.prog f := fun j h f hf => hF f (mem_effC_cases.mpr ⟨j, h, hf⟩)
    rw [genCode_cases]
    refine gb_bindS (gs_var env _) (gt_var he _) fun xt => ?_
    obtain ⟨x, t⟩ := xt
    cases t with
    | u w => exact gb_conseq (gb_casesTail _ cs x w fun j h =>
        gb_genCode hloop hret hC env _ he hj (hF' j h)) fun _ => trivial
    | obj => exact gb_conseq (gb_objCases _ cs x fun j h =>
        gb_genCode hloop hret hC env _ he hj (hF' j h)) fun h => h.2
  | env, .return x, he, hj, _ => by
    rw [genCode]
    refine gb_bindS (gs_var env x) (gt_var he x) fun st => ?_
    obtain ⟨v, t⟩ := st
    dsimp only
    refine gb_bind_read ?_
    exact gb_bindS (gs_coerce _ _ _) (gt_coerce (P := True) v t ctx.selfRet fun _ => hret)
      fun r => gb_terminate _ fun h => ⟨h.2, rfl⟩
  | env, .unreach _, _, _, _ => by rw [genCode]; exact gb_terminate _ fun _ => trivial
  | env, .uset x i y k _, he, hj, hF => by
    rw [effC] at hF
    rw [genCode]
    refine gb_bindS (gs_var env x) (gt_var he x) fun st => ?_
    refine gb_bindS (gs_var env y) (gt_var he y) fun st' => ?_
    refine gb_bindS (gs_coerce _ _ _) (gt_conseq (gt_coerce (P := True) st'.1 st'.2 (.u 64)
      fun _ => Or.inr rfl) (fun h => ⟨trivial, h.2⟩) fun _ _ h => h) fun c => ?_
    exact gb_bindS (gs_storeAt _ _ _ _) (gt_storeAt _ _ _ _) fun _ =>
      gb_conseq (gb_genCode hloop hret hC env k he hj hF) fun _ => trivial
  | env, .sset x n off y ty k _, he, hj, hF => by
    rw [effC] at hF
    rw [genCode]
    refine gb_bindS (gs_var env x) (gt_var he x) fun st => ?_
    refine gb_bindS (gs_var env y) (gt_var he y) fun st' => ?_
    refine gb_bindS (gs_rty _) (gt_rty _) fun rt => ?_
    dsimp only
    split
    · rename_i w
      have key : GB ctx K S ctx.selfRet.mty ((True ∧ (st.1, st.2.mty) ∈ S.D) ∧ (st'.1, st'.2.mty) ∈ S.D ∧
          rtyOk (.u w)) (PureVeir.Compiler.coerce st'.1 st'.2 (.u w) >>= fun v =>
            PureVeir.Compiler.storeAt v (.i w) st.1 (ctorScalarOff n off) >>= fun _ => genCode env k) :=
        gb_bindS (gs_coerce _ _ _) (gt_conseq (gt_coerce (P := rtyOk (.u w)) st'.1 st'.2 (.u w) id)
          (fun h => ⟨h.2.2, h.2.1⟩) fun _ _ h => h) fun _ =>
        gb_bindS (gs_storeAt _ _ _ _) (gt_storeAt _ _ _ _) fun _ =>
          gb_conseq (gb_genCode hloop hret hC env k he hj hF) fun _ => trivial
      split
      · exact gb_bindS (gs_addWidth _ _ _) (gt_addWidth _ _ _) fun _ =>
          gb_conseq key fun h => ⟨h.1.1, h.1.2, h.2⟩
      · exact gb_conseq key fun h => ⟨h.1.1, h.1.2, h.2⟩
    · exact gb_throw _
  | env, .inc x n cc pp k _, he, hj, hF => by
    rw [effC] at hF
    have hk := fun {P : Prop} => gb_conseq (P' := P) (gb_genCode hloop hret hC env k he hj hF)
      fun _ => trivial
    rw [genCode]
    refine gb_bindS (gs_var env x) (gt_var he x) fun st => ?_
    obtain ⟨p, t⟩ := st
    dsimp only
    split
    · rename_i ht
      have ht' : t = .obj := by cases t with
        | obj => rfl
        | u w => cases ht
      subst ht'
      split
      · exact gb_bindS (gs_constI _ _) (gt_constI _ _) fun _ =>
          gb_bindS (gs_emit _) (gt_emit' _ fun _ => trivial) fun _ => hk
      · exact gb_bindS (by repeat gs_step) (gt_count n "pg_inc" p (fun h => h.2) hC) fun _ => hk
    · exact hk
  | env, .dec x n cc pp o k _, he, hj, hF => by
    rw [effC] at hF
    have hk := fun {P : Prop} => gb_conseq (P' := P) (gb_genCode hloop hret hC env k he hj hF)
      fun _ => trivial
    rw [genCode]
    refine gb_bindS (gs_var env x) (gt_var he x) fun st => ?_
    obtain ⟨p, t⟩ := st
    dsimp only
    split
    · rename_i ht
      have ht' : t = .obj := by cases t with
        | obj => rfl
        | u w => cases ht
      subst ht'
      exact gb_bindS (by repeat gs_step) (gt_count n "pg_dec" p (fun h => h.2) hC) fun _ => hk
    · exact hk
  | env, .fun _ _ p, _, _, _ => nomatch p
  | env, .oset .., _, _, _ => by rw [genCode]; exact gb_throw _
  | env, .setTag .., _, _, _ => by rw [genCode]; exact gb_throw _
  | env, .del .., _, _, _ => by rw [genCode]; exact gb_throw _
termination_by env c _ _ _ => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have h1 := Array.sizeOf_getElem cs.alts _ ‹_›
       have h2 := Alt.sizeOf_getCode_lt cs.alts[‹Nat›]
       have h3 := Cases.sizeOf_alts_lt cs
       omega)

end Middle.RouteRR.Rc0.Typ
