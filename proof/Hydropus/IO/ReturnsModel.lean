import Hydropus.IO.ReturnsCost
import PureVeir.Proof.RcFrontRT.ApplyFull

/-!
# A run of the model returns if the memory is large enough: the parts around the emitted code

* `model_mono`, `runObs_bounds`: the model is monotone in its four bounds.
* `alloc_cap`, `alloc_next`: the addresses end at `2^64` at every heap limit, and released memory is not used again.
* **`model_of_ideal`**: a driver that returns on the ideal model returns on the model of the module.
* **`runObs_total`**: the driver returns on a model whose calls return within a budget (`Total`).
* `goodLink_returns`: pure-veir's kernels return below every address.

That the emitted code of a program with closures is `Total` is not proved here. `RcRet.Tok.applySpecT_full` is the field `app` for a closure that gets its
last argument.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink
open PureVeir.Proof.Loop PureVeir.Proof.Ren
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.Inline.Big (NumLink tableB)
open PureVeir.Proof.RcEval (EvalKernels)

namespace Hydropus.IO

/-! ## Monotonicity in the four bounds of the model -/

/-- `x` is the failure without a cause, or it is `y`: the driver of one observation keeps this. -/
theorem fle_bind {α β : Type} {x y : Interp α} {f g : α → Interp β} (h : FLe x y) (hf : ∀ a, FLe (f a) (g a)) : FLe (x >>= f) (y >>= g) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · match x with
    | .ok a => exact hf a
    | .ub _ => exact .inr rfl
    | .fail _ => exact .inr rfl

theorem runObs_fle {E E' : CallOracle} (h : OFLe E E') : ∀ (a : Obs) (m : MemoryState), FLe (runObs E a m) (runObs E' a m)
  | .main, m => fle_bind (h _ _ m) fun _ => .inr rfl
  | .num _, _ => .inr rfl
  | .app f x, m => fle_bind (runObs_fle h f m) fun r => fle_bind (runObs_fle h x r.1) fun _ => fle_bind (h _ _ _) fun _ => .inr rfl

theorem fle_ok {α : Type} {x y : Interp α} {a : α} (h : FLe x y) (hx : x = .ok a) : y = .ok a := by
  subst hx
  rcases h with h | h
  · cases h
  · exact h.symm

theorem fle_trans {α : Type} {x y z : Interp α} (h : FLe x y) (h' : FLe y z) : FLe x z := by
  rcases h with h | rfl
  · exact .inl h
  · exact h'

/-- `knotP` in its run-time functions. -/
theorem knotP_rt {rt rt' : CallOracle} (h : OFLe rt rt') (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, OFLe (RcNumR.knotP rt T fi fns n) (RcNumR.knotP rt' T fi fns n)
  | 0 => fun _ _ _ => .inr rfl
  | n + 1 => by
    intro s a m
    refine Arena.limF_mono (fun h => Arena.rcGR_mono h) (fun h => Arena.rcGR_mono h) (fun d => ?_) s a m
    refine Arena.rcGR_le (Nat.le_refl fi) ?_ d
    intro s a m
    unfold Arena.tabR
    split
    · exact Arena.run_mono (knotP_rt h T fi fns n) (Nat.le_refl _) _ _ _
    · exact h s a m

/-- The runtime with the stubs of the primitives on arrays is monotone in its fuel. -/
theorem numRtA_mono {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} : RcNumR.MonoC (Middle.Inline.Big.numRtA M T) := fun h s a m => by
  unfold Middle.Inline.Big.numRtA Middle.Inline.Big.rtNA
  split
  · exact PureVeir.Proof.RcNumR.cntRuntime_fle _ h s a m
  · exact .inr rfl

/-- The runtime without the stubs is below the one with the stubs at a larger fuel. -/
theorem numRt_leA {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {F F' : Nat} (h : F ≤ F') :
    OFLe (Arena.numRt M T F) (Middle.Inline.Big.numRtA M T F') := fun s a m =>
  fle_trans (RcNumR.numRt_mono h s a m) (Middle.Inline.Big.numRt_le F' s a m)

/-- **The model is monotone in its four bounds.** -/
theorem model_mono {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {L : NumLink}
    {F F' fi fi' fuel fuel' lv lv' : Nat} (h1 : F ≤ F') (h2 : fi ≤ fi') (h3 : fuel ≤ fuel') (h4 : lv ≤ lv') :
    OFLe (model r ds C q L F fi fuel lv) (model r ds C q L F' fi' fuel' lv') := fun s a m =>
  fle_trans (knotP_rt (numRtA_mono h1) _ _ _ _ s a m) (Arena.knotR_mono h2 (Nat.add_le_add_right h3 4) h4 s a m)

/-- **A run of the model that returns, returns the same at all larger bounds.** -/
theorem runObs_bounds {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {L : NumLink}
    {F F' fi fi' fuel fuel' lv lv' : Nat} (h1 : F ≤ F') (h2 : fi ≤ fi') (h3 : fuel ≤ fuel') (h4 : lv ≤ lv') {a : Obs} {m : MemoryState}
    {x : MemoryState × RuntimeValue} (h : runObs (model r ds C q L F fi fuel lv) a m = .ok x) :
    runObs (model r ds C q L F' fi' fuel' lv') a m = .ok x :=
  fle_ok (runObs_fle (model_mono h1 h2 h3 h4) a m) h

/-! ## What no bound repairs -/

/-- **The addresses end at `2^64`, at every heap limit**: a request that goes over it fails. Released memory is not used again (`alloc_next`). -/
theorem alloc_cap (m : MemoryState) (n : UInt64) (fr : Option Nat) (l : Nat) (h : 2 ^ 64 < m.nextBase + n.toNat + 1) :
    ({ m with heapLimit := l } : MemoryState).alloc n fr = .fail none := by
  have e : ({ m with heapLimit := l } : MemoryState).nextBase = m.nextBase := rfl
  unfold MemoryState.alloc
  simp only [e]
  rw [ite_eq_left (.inl h)]

/-- Above `2^64` the heap limit has no effect on a request. -/
theorem alloc_sat (m : MemoryState) (n : UInt64) (fr : Option Nat) (l : Nat) (h : 2 ^ 64 ≤ l) :
    ({ m with heapLimit := l } : MemoryState).alloc n fr = .fail none ↔ 2 ^ 64 < m.nextBase + n.toNat + 1 := by
  refine ⟨fun h1 => ?_, alloc_cap m n fr l⟩
  have e : ({ m with heapLimit := l } : MemoryState).nextBase = m.nextBase := rfl
  unfold MemoryState.alloc at h1
  simp only [e] at h1
  split at h1
  · rename_i h2; omega
  · cases h1

/-- **Each request moves the first free address up by its size**, whatever was released before. So the requests of a run, added up, have to fit below
`2^64`. -/
theorem alloc_next {m m' : MemoryState} {n : UInt64} {fr : Option Nat} {p : Data.Pointer} (h : m.alloc n fr = .ok (m', p)) :
    m.nextBase + n.toNat + 1 ≤ m'.nextBase := by
  unfold MemoryState.alloc at h
  dsimp only at h
  split at h
  · cases h
  · rename_i h1
    cases h
    have h2 : m.nextBase.toUInt64.toNat = m.nextBase := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hA : MemoryState.objectAlignment.toNat = 16 := by decide
    generalize hb : m.nextBase = b at *
    simp only [MemoryState.nextBase, Array.foldl_push, h2, hA]
    omega

/-! ## From the ideal model to the model of the module, for a driver -/

/-- A driver on two models of which one gives what the other gives. -/
theorem runObs_con {c₁ c₂ : CallOracle} (h : Conv.RespC c₁ c₂) : ∀ (a : Obs) {m₁ m₂ : MemoryState}, MR id m₁ m₂ → ∀ {r₂ : MemoryState × RuntimeValue},
    runObs c₂ a m₂ = .ok r₂ → ∃ r₁, runObs c₁ a m₁ = .ok r₁ ∧ r₁.2 = r₂.2 ∧ MR id r₁.1 r₂.1 := by
  have hc : ∀ f a {m₁ m₂}, MR id m₁ m₂ → ∀ {r₂ : MemoryState × RuntimeValue}, call1 c₂ f a m₂ = .ok r₂ →
      ∃ r₁, call1 c₁ f a m₁ = .ok r₁ ∧ r₁.2 = r₂.2 ∧ MR id r₁.1 r₂.1 := by
    rintro f a m₁ m₂ hm ⟨m', v⟩ h2
    obtain ⟨⟨n₁, w⟩, e, hw, hr⟩ := h f id (fun _ _ h => h) a m₁ m₂ hm _ (call1_bind.1 h2)
    cases hw
    exact ⟨(n₁, v), call1_bind.2 e, rfl, hr.mr⟩
  intro a
  induction a with
  | main => intro m₁ m₂ hm r₂ h2; exact hc _ _ hm h2
  | num n =>
    intro m₁ m₂ hm r₂ h2
    unfold runObs at h2 ⊢
    split at h2
    · cases h2; rename_i hn; exact ⟨_, ite_eq_left hn, rfl, hm⟩
    · cases h2
  | app f x ihf ihx =>
    intro m₁ m₂ hm r₂ h2
    unfold runObs at h2 ⊢
    match e1 : runObs c₂ f m₂, h2 with
    | .ok (n₂, c), h2 =>
      obtain ⟨⟨n₁, _⟩, e1', rfl, hm1⟩ := ihf hm e1
      rw [e1']
      simp only [bind] at h2 ⊢
      match e2 : runObs c₂ x n₂, h2 with
      | .ok (p₂, v), h2 =>
        obtain ⟨⟨p₁, _⟩, e2', rfl, hm2⟩ := ihx hm1 e2
        rw [e2']
        exact hc _ _ hm2 h2

/-- A driver that returns on the limit returns at some bound: it makes finitely many calls. -/
theorem runObs_lim {c : Nat → CallOracle} (hc : RcNumR.MonoC c) : ∀ (a : Obs) {m : MemoryState} {r : MemoryState × RuntimeValue},
    runObs (RcNumR.limC c) a m = .ok r → ∃ N, runObs (c N) a m = .ok r := by
  have h1 : ∀ f a {m} {r : MemoryState × RuntimeValue}, call1 (RcNumR.limC c) f a m = .ok r → ∃ N, call1 (c N) f a m = .ok r := by
    rintro f a m ⟨m', v⟩ h
    obtain ⟨N, e⟩ := RcNumR.limC_ok hc (call1_bind.1 h)
    exact ⟨N, call1_bind.2 e⟩
  intro a
  induction a with
  | main => intro m r h; exact h1 _ _ h
  | num n => intro m r h; exact ⟨0, h⟩
  | app f x ihf ihx =>
    intro m r h
    unfold runObs at h
    match e1 : runObs (RcNumR.limC c) f m, h with
    | .ok (n, u), h =>
      simp only [bind] at h
      match e2 : runObs (RcNumR.limC c) x n, h with
      | .ok (p, v), h =>
        obtain ⟨N1, g1⟩ := ihf e1
        obtain ⟨N2, g2⟩ := ihx e2
        obtain ⟨N3, g3⟩ := h1 _ _ h
        have k1 := fle_ok (runObs_fle (hc (Nat.le_max_left N1 (max N2 N3))) f m) g1
        have k2 := fle_ok (runObs_fle (hc ((Nat.le_max_left N2 N3).trans (Nat.le_max_right N1 _))) x n) g2
        have k3 := fle_ok (fle_bind (hc ((Nat.le_max_right N2 N3).trans (Nat.le_max_right N1 _)) _ _ p) fun _ => .inr rfl) g3
        refine ⟨max N1 (max N2 N3), ?_⟩
        unfold runObs
        rw [k1]
        simp only [bind]
        rw [k2]
        exact k3

/-- **A driver that returns on the ideal model returns on the model of the module at some bounds**, if the kernels return below `B`. This has all passes on
the module (jumps, inlined `pg_dec`, tags) and the run-time functions for large numbers. -/
theorem model_of_ideal {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {L : NumLink} {l B : Nat} {a : Obs}
    (hg : Middle.Inline.Checks.gateT r ds C = true) (hK : EvalKernels (q.M L.rt) B) {x : MemoryState × RuntimeValue}
    (h : runObs (RcNumR.limI E2E.Tm B (tableB r ds C)) a (q.m₀ L.rt l) = .ok x) :
    ∃ N y, ∀ F fi fuel lv, N ≤ F → N ≤ fi → N ≤ fuel → N ≤ lv → runObs (model r ds C q L F fi fuel lv) a (q.m₀ L.rt l) = .ok y := by
  simp only [Middle.Inline.Checks.gateT, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨-, g3⟩, g4⟩, -⟩, -⟩ := hg
  have hT : TOK E2E.Tm := ⟨E2E.tm_ptr, E2E.tm_int⟩
  have hlo : loopOKT r.loops (tableB r ds C) = true := (Bool.and_eq_true_iff.1 g3).1
  obtain ⟨N₀, h1⟩ := runObs_lim (RcNumR.chP_mono (RcNumR.idealB_mono B)) a h
  obtain ⟨y, h2, -, -⟩ := runObs_con (RcNumR.final_con hT hK hlo g4 N₀ N₀ N₀ N₀) a (MR.start (nla_ofModule (q.M L.rt) l)) h1
  obtain ⟨N, h3⟩ := runObs_lim (RcNumR.chP_mono RcNumR.numRt_mono) a h2
  refine ⟨N, y, fun F fi fuel lv h4 h5 h6 h7 => ?_⟩
  exact fle_ok (runObs_fle (fun s a m => fle_trans (knotP_rt (numRt_leA h4) _ _ _ _ s a m)
    (Arena.knotR_mono h5 (h6.trans (Nat.le_add_right _ 4)) h7 s a m)) a _) h3

/-- **The premise on the kernels can be met**: pure-veir's kernels (`goodLink`) return below every address. -/
theorem goodLink_returns {q : VBuilt} (hg : Middle.Inline.Big.linkedB q = true) (B : Nat) : EvalKernels (q.M goodLink.rt) B := by
  have e : ∀ n ∈ Mpn.kernelNames, interpretSym (q.M goodLink.rt) (sym n) = Mpn.kernelOracle (sym n) := fun n hn => funext fun a => funext fun m =>
    interpretSym_eq_external _ (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hg n (by simp [hn]))) (goodLink.linked n hn) a m
  have K := Used.kernelOracle_ret B
  exact {
    runs := Middle.Inline.Big.kernelRuns_congr K.runs e
    add := by rw [e _ (by decide)]; exact K.add
    sub := by rw [e _ (by decide)]; exact K.sub
    mul := by rw [e _ (by decide)]; exact K.mul
    shift := by rw [e _ (by decide)]; exact K.shift
    bit := fun o => by rw [e _ (by cases o <;> decide)]; exact K.bit o }

/-! ## The ideal model returns, for a driver -/

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
attribute [local instance] PureVeir.Proof.RcNumR.plainB
set_option linter.concreteInstances false

/-- The emission of a gated program has no function with the name of the external `pg_free_big`. -/
theorem _root_.PureVeir.Proof.RcRlink.CGate.big {X : Cnt} (G : CGate LcnfProof.PassB.mainName X) :
    "pg_free_big" ∉ Live.Reu.namesR X.dr X.ss (X.Cs LcnfProof.PassB.mainName) (X.Bs LcnfProof.PassB.mainName) := fun h =>
  absurd (show "pg_free_big" ∈ rcNames ++ rtNames ++ RcBlink.auxNamesB by decide) (by
    simp only [List.mem_append, not_or]
    exact ⟨(Live.Reu.rcFragR_sound G.frag).names _ h, G.aux _ h⟩)

/-- The memory has the symbols of the closures that the program builds. -/
def SymOK (R : RtCtx) (Cs : List Name) (m : MemoryState) : Prop := ∀ g ∈ Cs, (m.globals[R.cloSym g]?).isSome

/-- **The call of `main` returns** within the budget `bC`, from a memory with the symbols of the closures. The specification of a callee
(`RcRet.Tok.CallSpecCB`) does not have this last condition. A `main` that builds a closure does not meet it (`RcRet.Tok.pap_no_symbol`): the code reads
the address of the symbol. -/
def MainSpec [Free.LiveB] [RcRet.LimB] (R : RtCtx) (P : IProg) (Cs : List Name) (E : CallOracle) (bC : RcRet.Bud) : Prop :=
  ∀ (U G : List CEnt) (Tx : List Nat) (k : RcRet.Bud) (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → SymOK R Cs m₀ → Free.Reu.CHeap List.nil U m G Tx → CClosed G Tx →
    RcRet.Fits G Tx (bC + k) m → (∃ n w, callDecl P n LcnfProof.PassB.mainName List.nil = .ok w) →
    RcRet.OkOrFail (E E2E.rootSym #[] m) fun r =>
      ∃ w, (∃ n, callDecl P n LcnfProof.PassB.mainName List.nil = .ok w) ∧ RcRet.Tok.RetOK R List.nil G Tx m₀ k w r

/-- **What a driver needs to return**: `Ideal` with calls that return within a budget, `bC` for `main` and `bA` for an application to one argument. -/
structure Total (bC : RcRet.Bud) (bA : IVal → IVal → RcRet.Bud) (R : RtCtx) (P : IProg) (Cs : List Name) (ar : Name → Nat) (B : Nat) (E : CallOracle) :
    Prop where
  main : ∀ b lim base, lim ≤ B → @MainSpec ⟨b⟩ ⟨lim, base⟩ R P Cs E bC
  app : ∀ b lim base, lim ≤ B → @RcRet.Tok.ApplySpecT _ ⟨b⟩ ⟨lim, base⟩ R P E bA (PapPre Cs ar (Live.Reu.PreE P Cs ar)) (Cs.map R.cloSym)
  arity : ∀ g ∈ Cs, P.arity? g = some (ar g)
  mainVal : ∀ n w, callDecl P n LcnfProof.PassB.mainName List.nil = .ok w → Live.Reu.CValP Cs ar w
  appVal : ∀ n v x w, Live.Reu.CValP Cs ar v → Live.Reu.CValP Cs ar x → applyVal P n v (List.cons x List.nil) = .ok w → Live.Reu.CValP Cs ar w
  dec : RcRet.RunsAt E2E.Tm E "pg_dec" Free.decM
  free : RcRet.FreeOK E

/-- The value of an observation in the counted program with its budget. -/
inductive NeedObs (bC : RcRet.Bud) (bA : IVal → IVal → RcRet.Bud) (P : IProg) : Obs → IVal → RcRet.Bud → Prop
  | main {k v} : callDecl P k LcnfProof.PassB.mainName List.nil = .ok v → NeedObs bC bA P .main v bC
  | num {n} : NeedObs bC bA P (.num n) (.num n) ⟨1, 0⟩
  | app {f x vf vx b₁ b₂ k v} : NeedObs bC bA P f vf b₁ → NeedObs bC bA P x vx b₂ → applyVal P k vf (List.cons vx List.nil) = .ok v →
      NeedObs bC bA P (.app f x) v ⟨b₁.r + (b₂.r + (bA vf vx).r), b₁.b + (b₂.b + (bA vf vx).b)⟩

/-- `St` with room for the budget `k`, and with the symbols of the closures. -/
def StT [Free.LiveB] [RcRet.LimB] (R : RtCtx) (Cs : List Name) (ar : Name → Nat) (m : MemoryState) (T : List (IVal × Nat)) (k : RcRet.Bud) : Prop :=
  ∃ U G D m₀, StD R Cs ar U G D m₀ m T ∧ SymOK R Cs m₀ ∧ RcRet.Fits G (T.map Prod.snd) k m

section
variable [L : Free.LiveB] [Lm : RcRet.LimB] {bC : RcRet.Bud} {bA : IVal → IVal → RcRet.Bud} {R : RtCtx} [NoKinds R] [Free.Reu.CntR R] {P : IProg}
  {Cs : List Name} {ar : Name → Nat} {B : Nat} {E : CallOracle}

omit [NoKinds R] [Free.Reu.CntR R] in
theorem StT.less {m : MemoryState} {T : List (IVal × Nat)} {k k' : RcRet.Bud} (h : StT R Cs ar m T k) (h1 : k'.r ≤ k.r) (h2 : k'.b ≤ k.b) :
    StT R Cs ar m T k' := by
  obtain ⟨U, G, D, m₀, h, hy, f⟩ := h
  exact ⟨U, G, D, m₀, h, hy, ⟨by have := f.refs; omega, ⟨by have := f.room.le; omega, f.room.top, f.room.heap⟩, f.arena⟩⟩

/-- **What a call leaves as it was**, for the references `T` that it does not take: each cell that is reached from them is in the heap after the call,
with the same words, and its bytes in the memories where the values are read are the same (`Keep`). -/
def Stay (R : RtCtx) (Cs : List Name) (ar : Name → Nat) (T : List Nat) (m m' : MemoryState) : Prop := ∃ U G D m₀ T₀ U' G' D' m₀' T₁,
  StD R Cs ar U G D m₀ m T₀ ∧ StD R Cs ar U' G' D' m₀' m' T₁ ∧ (∀ p ∈ T, p ∈ T₀.map Prod.snd) ∧ Free.Reu.Keep G T m₀ G' m₀'

/-- The state after a call. -/
theorem StT.ret {U G : List CEnt} {D : List Nat} {m₀ m : MemoryState} {T₀ T : List (IVal × Nat)}
    (h : StD R Cs ar U G D m₀ m T₀) (hy : SymOK R Cs m₀) (hs : ∀ q ∈ T, q ∈ T₀) {k : RcRet.Bud} {w : IVal} {r : MemoryState × Array RuntimeValue} (hw : Live.Reu.CValP Cs ar w)
    (hr : RcRet.Tok.RetOK R List.nil G (T.map Prod.snd) m₀ k w r) :
    ∃ p, r.2 = #[wd p] ∧ StT R Cs ar r.1 ((w, p) :: T) k ∧ Stay R Cs ar (T.map Prod.snd) m r.1 := by
  obtain ⟨p, h1, h2, U', m₀', D', G', h3, h4, h5, h6, h7, h8, h9⟩ := hr
  have H : StD R Cs ar U' G' D' m₀' r.1 ((w, p) :: T) := ⟨h3, h4, Free.Reu.GlobalsOK.keep h.glob h5, h7, h8, fun q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨h6, h2, hw⟩
    · exact h.keep hs h5 q hq⟩
  exact ⟨p, h1, ⟨U', G', D', m₀', H, fun g hg => by rw [h5.globals]; exact hy g hg, h9⟩, U, G, D, m₀, T₀, U', G', D', m₀', _, h, H,
    List.map_subset _ hs, h5⟩

theorem StT.main (I : Total bC bA R P Cs ar B E) (hB : Lm.lim ≤ B) {m : MemoryState} {T : List (IVal × Nat)} {k : RcRet.Bud} {n : Nat} {v : IVal}
    (h : StT R Cs ar m T (bC + k)) (hv : callDecl P n LcnfProof.PassB.mainName List.nil = .ok v) :
    ∃ r p, call1 E E2E.rootSym #[] m = .ok r ∧ r.2 = wd p ∧ StT R Cs ar r.1 ((v, p) :: T) k ∧ Stay R Cs ar (T.map Prod.snd) m r.1 := by
  obtain ⟨U, G, D, m₀, h, hy, f⟩ := h
  obtain ⟨⟨m', rs⟩, e, w, ⟨n', h1⟩, h2⟩ := I.main L.b Lm.lim Lm.base hB U G (T.map Prod.snd) k m m₀ D
    h.view h.inv h.glob hy h.heap h.clos f ⟨n, v, hv⟩
  cases callDecl_det h1 hv
  obtain ⟨p, h3, h4⟩ := StT.ret h hy (fun q hq => hq) (I.mainVal _ _ hv) h2
  cases h3
  exact ⟨(m', wd p), p, call1_bind.2 e, rfl, h4⟩

theorem StT.app (I : Total bC bA R P Cs ar B E) (hB : Lm.lim ≤ B) {m : MemoryState} {T : List (IVal × Nat)} {k : RcRet.Bud} {vc vx w : IVal} {c x n : Nat}
    (h : StT R Cs ar m ((vc, c) :: (vx, x) :: T) (bA vc vx + k)) (hv : applyVal P n vc (List.cons vx List.nil) = .ok w) :
    ∃ r p, apply E (wd c) (wd x) m = .ok r ∧ r.2 = wd p ∧ StT R Cs ar r.1 ((w, p) :: T) k ∧ Stay R Cs ar (T.map Prod.snd) m r.1 := by
  obtain ⟨U, G, D, m₀, h, hy, f⟩ := h
  obtain ⟨c1, c2, c3⟩ := h.vals _ List.mem_cons_self
  obtain ⟨x1, x2, x3⟩ := h.vals (vx, x) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hp : PapPre Cs ar (Live.Reu.PreE P Cs ar) vc vx := by
    cases n with
    | zero => simp [applyVal] at hv
    | succ n =>
      cases c3 with
      | pap g us hg hl hus =>
        refine ⟨g, hg, us, rfl, hl, fun he => ?_⟩
        simp only [applyVal, I.arity g hg] at hv
        rw [ite_eq_right (by simp; omega)] at hv
        obtain ⟨r, h1, -⟩ := bind_ok_inv hv
        rw [List.take_of_length_le (by simp; omega)] at h1
        refine ⟨⟨_, _, h1⟩, fun v hv => ?_⟩
        rcases List.mem_append.1 hv with hv | hv
        · exact hus v hv
        · cases List.mem_singleton.1 hv; exact x3
      | _ => simp [applyVal] at hv
  obtain ⟨⟨m', rs⟩, e, w', ⟨n', h1⟩, -, h2⟩ := (I.app L.b Lm.lim Lm.base hB).spec List.nil U G c x (T.map Prod.snd) vc vx k m m₀ D
    h.view h.inv h.glob (List.forall_mem_map.2 hy) c1 x1 c2 x2 h.heap h.clos f hp
  cases applyVal_det h1 hv
  obtain ⟨p, h3, h4⟩ := StT.ret h hy (fun q hq => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)) (I.appVal _ _ _ _ c3 x3 hv) h2
  cases h3
  exact ⟨(m', wd p), p, call1_bind.2 e, rfl, h4⟩

omit [NoKinds R] [Free.Reu.CntR R] in
/-- **`pg_dec` returns, and no object is left**, if the driver holds one value and nothing else. -/
theorem StT.release (I : Total bC bA R P Cs ar B E) {m : MemoryState} {k : RcRet.Bud} {v : IVal} {a : Nat} (h : StT R Cs ar m ((v, a) :: .nil) k) :
    ∃ r, E (sym "pg_dec") #[wd a] m = .ok r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o → L.b ≤ i → o.frame = none → o.live = false := by
  obtain ⟨U, G, D, m₀, h, -, -⟩ := h
  obtain ⟨sg, h32⟩ := E2E.tm_int 32
  obtain ⟨sg8, h8⟩ := E2E.tm_int 8
  obtain ⟨sg16, h16⟩ := E2E.tm_int 16
  obtain ⟨pa, hp⟩ := E2E.tm_ptr
  obtain ⟨r, e, -, -, G', -, h2, -⟩ := RcRet.Tok.decCall_spec rfl h8 h32 h16 hp I.dec I.free h.heap (h.vals _ List.mem_cons_self).2.1
  exact ⟨r, e, fun i o ho hi hf => Free.CHeapX.none_of_box trivial (fun h => by cases h) (h2.cons_odd (p := 1) rfl).noTok rfl ho hi hf⟩

/-- **The driver returns on a model that is `Total`** (as `runObs_ideal`). -/
theorem runObs_total (I : Total bC bA R P Cs ar B E) (hB : Lm.lim ≤ B) :
    ∀ (a : Obs) {v : IVal} {b : RcRet.Bud}, NeedObs bC bA P a v b → a.Small → ∀ {m : MemoryState} {T : List (IVal × Nat)} {k : RcRet.Bud},
      StT R Cs ar m T ⟨b.r + k.r, b.b + k.b⟩ → ∃ r p, runObs E a m = .ok r ∧ r.2 = wd p ∧ StT R Cs ar r.1 ((v, p) :: T) k := by
  intro a v b hN
  induction hN with
  | main hv => intro _ m T k h; obtain ⟨r, p, h1, h2, h3, -⟩ := StT.main I hB h hv; exact ⟨r, p, h1, h2, h3⟩
  | @num n =>
    intro hs m T k h
    have hn : n < 2 ^ 63 := hs
    obtain ⟨U, G, D, m₀, h, hy, f⟩ := h
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    refine ⟨(m, box n), 2 * n + 1, by unfold runObs; rw [ite_eq_left hn], rfl, U, G, D, m₀, ⟨h.view, h.inv, h.glob, h.heap.cons_odd h1, fun p hp => ?_,
      fun q hq => ?_⟩, hy, ⟨?_, ⟨by have := f.room.le; simpa using this, f.room.top, f.room.heap⟩, f.arena⟩⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact .inl h1
      · exact h.clos p hp
    · rcases List.mem_cons.1 hq with rfl | hq
      · refine ⟨?_, by omega, .num _⟩
        rw [RObj.eq_2]
        exact .inl ⟨hn, rfl⟩
      · exact h.vals q hq
    · have := f.refs
      simp only [Free.total, List.map_cons, List.length_cons] at this ⊢
      omega
  | @app f x vf vx b₁ b₂ n v _ _ hv ihf ihx =>
    intro hs m T k h
    obtain ⟨⟨m1, _⟩, c, e1, rfl, h1⟩ := ihf hs.1 (k := ⟨b₂.r + ((bA vf vx).r + k.r), b₂.b + ((bA vf vx).b + k.b)⟩)
      (h.less (by dsimp only; omega) (by dsimp only; omega))
    obtain ⟨⟨m2, _⟩, y, e2, rfl, h2⟩ := ihx hs.2 (k := bA vf vx + k) h1
    have h3 : StT R Cs ar m2 ((vf, c) :: (vx, y) :: T) (bA vf vx + k) := by
      obtain ⟨U, G, D, m₀, h, hy, f⟩ := h2
      refine ⟨U, G, D, m₀, ⟨h.view, h.inv, h.glob, h.heap.perm (List.Perm.swap _ _ _), fun p hp => h.clos p ?_, fun q hq => h.vals q ?_⟩,
        hy, ⟨f.refs, f.room, f.arena⟩⟩
      · simp only [List.map_cons, List.cons_append, List.mem_cons] at hp ⊢; tauto
      · simp only [List.mem_cons] at hq ⊢; tauto
    obtain ⟨r, p, e3, h4, h5, -⟩ := StT.app I hB h3 hv
    refine ⟨r, p, ?_, h4, h5⟩
    unfold runObs
    rw [e1]
    simp only [bind]
    rw [e2]
    exact e3
end

end Hydropus.IO
