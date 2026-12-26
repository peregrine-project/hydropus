import Middle.RtHandlers.TypedGen
import PureVeir.Proof.RcLink.MainLink
import PureVeir.Proof.RcMain.GateP

/-!
# The registers and the calls of the generator's output

The structural half of `rcTypB` for every checked program: on every run of `genCode`

* the registers that the output declares are distinct names made at the counters of the run (`NamesIn`);
* every direct call satisfies the condition `K.Rt` on the callee, the types of the arguments and the type
  of the result, and there is no call through a pointer (`retOp`).

Neither needs a hypothesis on the environment. The typing of the operands is in `TypT.lean`.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure
open Middle.RtHandlers Middle.RtHandlers.TypedGen
open PureVeir.Proof.RcMain (MEff effL effC mem_effC_cases)

namespace Middle.RouteRR.Rc0.Typ

/-! ## Distinct names -/

/-- The names `l` are pairwise distinct and made at counters in `[n, n')`. -/
def NamesIn (n n' : Nat) (l : List String) : Prop := l.Nodup ∧ ∀ s ∈ l, NewName n n' s

theorem NamesIn.nil (n n' : Nat) : NamesIn n n' List.nil := ⟨List.nodup_nil, fun _ h => by cases h⟩

theorem NamesIn.mono {n₁ n₂ m₁ m₂ : Nat} {l : List String} (h : NamesIn n₁ n₂ l) (h1 : m₁ ≤ n₁)
    (h2 : n₂ ≤ m₂) : NamesIn m₁ m₂ l := ⟨h.1, fun s hs => (h.2 s hs).mono h1 h2⟩

theorem NamesIn.append {n₁ n₂ n₃ : Nat} {l l' : List String} (h : NamesIn n₁ n₂ l)
    (h' : NamesIn n₂ n₃ l') (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) : NamesIn n₁ n₃ (l ++ l') := by
  refine ⟨List.nodup_append.mpr ⟨h.1, h'.1, fun x hx y hy => (h.2 x hx).ne (h'.2 y hy) (Nat.le_refl _)⟩,
    fun s hs => ?_⟩
  rcases List.mem_append.mp hs with hs | hs
  · exact (h.2 s hs).mono (Nat.le_refl _) h23
  · exact (h'.2 s hs).mono h12 (Nat.le_refl _)

/-- A name made at the counter `i`, then names made after it. -/
theorem NamesIn.cons {p : String} (hp : DigitFree p) {n i n' : Nat} {l : List String}
    (h : NamesIn (i + 1) n' l) (h1 : n ≤ i) (h2 : i + 1 ≤ n') : NamesIn n n' (nm p i :: l) := by
  have h0 : NamesIn n (i + 1) (nm p i :: List.nil) :=
    ⟨by simp, fun s hs => by
      simp only [List.mem_singleton] at hs; subst hs
      exact (newName_fresh hp i).mono h1 (Nat.le_refl _)⟩
  exact h0.append h (by omega) h2

theorem NamesIn.sublist {n n' : Nat} {l l' : List String} (h : NamesIn n n' l) (hs : l'.Sublist l) :
    NamesIn n n' l' := ⟨h.1.sublist hs, fun s h' => h.2 s (hs.subset h')⟩

theorem namesIn_range {p : String} (hp : DigitFree p) : ∀ (len n : Nat),
    NamesIn n (n + len) ((List.range' n len).map (nm p))
  | 0, n => NamesIn.nil _ _
  | len + 1, n => by
    rw [List.range'_succ, List.map_cons]
    refine NamesIn.cons hp ?_ (Nat.le_refl _) (by omega)
    rw [show n + (len + 1) = n + 1 + len by omega]
    exact namesIn_range hp len (n + 1)

theorem zip_fst_sublist {α β : Type} : ∀ (l : List α) (l' : List β), ((l.zip l').map (·.1)).Sublist l
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: l' => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact (zip_fst_sublist l l').cons_cons a

/-- The names of the registers that operations declare. -/
def opsN (ops : List MOp) : List String := (opsDefs ops).map (·.1)

theorem opsN_append (a b : List MOp) : opsN (a ++ b) = opsN a ++ opsN b := by
  simp [opsN, opsDefs_append]

/-- The names of the registers that a block declares. -/
def blockN (b : MBlock) : List String := (blockDefs b).map (·.1)

/-! ## The condition on the calls -/

/-- A condition on the direct calls (callee, types of the arguments, type of the result) that holds for the
calls of the generator to the runtime. -/
structure RetK where
  Rt : String → List MTy → MTy → Prop
  alloc : Rt "pg_alloc" ([MTy.i 64]) MTy.ptr
  apply1 : Rt "pg_apply_1" ([MTy.ptr, MTy.ptr]) MTy.ptr
  inc : Rt "pg_inc" ([MTy.ptr]) MTy.ptr
  dec : Rt "pg_dec" ([MTy.ptr]) MTy.ptr

/-- The calls of an operation: a direct call satisfies `Rt`. The operations that only the runtime functions
use (a call through a pointer, a computed address, a stack array) do not occur. -/
def retOp (Rt : String → List MTy → MTy → Prop) : MOp → Prop
  | .call _ t f args => Rt f (args.map (·.2)) t
  | .callInd .. | .gepDyn .. | .alloca .. => False
  | _ => True

/-- **The structural invariant of a straight generator**: a run appends operations whose registers are
distinct new names and whose calls satisfy the condition. -/
def GN (ctx : FnCtx) (K : RetK) {α : Type} (g : GenM α) : Prop :=
  ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → fs.next ≤ fs'.next ∧
    ∃ new : List MOp, fs'.ops = fs.ops ++ new.toArray ∧ NamesIn fs.next fs'.next (opsN new) ∧
      ∀ op ∈ new, retOp K.Rt op

variable {ctx : FnCtx} {K : RetK}

theorem gn_pure {α : Type} (a : α) : GN ctx K (Pure.pure a : GenM α) := by
  intro fs ms a' fs' ms' h
  change Except.ok ((a, fs), ms) = _ at h
  cases h
  exact ⟨Nat.le_refl _, List.nil, by simp, NamesIn.nil _ _, by simp⟩

/-- A bind whose second part may use a fact `Q` about the value of the first. -/
theorem gn_bindQ {α β : Type} (Q : α → Prop) {g : GenM α} {f : α → GenM β} (hg : GN ctx K g)
    (hq : ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → Q a) (hf : ∀ a, Q a → GN ctx K (f a)) :
    GN ctx K (g >>= f) := by
  intro fs ms b fs'' ms'' h
  obtain ⟨a, fs', ms', h1, h2⟩ := GenM.bind_ok h
  obtain ⟨n1, new1, e1, l1, r1⟩ := hg fs ms a fs' ms' h1
  obtain ⟨n2, new2, e2, l2, r2⟩ := hf a (hq _ _ _ _ _ h1) fs' ms' b fs'' ms'' h2
  refine ⟨Nat.le_trans n1 n2, new1 ++ new2, by rw [e2, e1]; simp, ?_, fun op hop =>
    (List.mem_append.mp hop).elim (r1 op) (r2 op)⟩
  rw [opsN_append]
  exact l1.append l2 n1 n2

theorem gn_bind {α β : Type} {g : GenM α} {f : α → GenM β} (hg : GN ctx K g)
    (hf : ∀ a, GN ctx K (f a)) : GN ctx K (g >>= f) :=
  gn_bindQ (fun _ => True) hg (fun _ _ _ _ _ _ => trivial) fun a _ => hf a

theorem gn_fresh (p : String) : GN ctx K (PureVeir.Compiler.fresh p) := by
  intro fs ms a fs' ms' h
  rw [fresh_run] at h
  cases h
  exact ⟨Nat.le_succ _, List.nil, by simp, NamesIn.nil _ _, by simp⟩

/-- A new name and the operation that defines it. -/
theorem gn_def {β : Type} {p : String} (hp : DigitFree p) {o : String → MOp} {t : MTy}
    {k : String → GenM β} (ho : ∀ r, defTyAll (o r) = some (r, t)) (hr : ∀ r, retOp K.Rt (o r))
    (hk : ∀ r, GN ctx K (k r)) :
    GN ctx K (PureVeir.Compiler.fresh p >>= fun r => PureVeir.Compiler.emit (o r) >>= fun _ => k r) := by
  intro fs ms b fs'' ms'' h
  obtain ⟨r, fs1, ms1, h1, h⟩ := GenM.bind_ok h
  rw [fresh_run] at h1; cases h1
  obtain ⟨u, fs2, ms2, h2, h⟩ := GenM.bind_ok h
  change Except.ok (((), _), _) = _ at h2
  cases h2
  obtain ⟨n2, new, e, l, rr⟩ := hk _ _ _ _ _ _ h
  simp only at n2 e l
  refine ⟨by omega, o (p ++ toString fs.next) :: new, by rw [e]; simp, ?_, fun op hop => ?_⟩
  · have e1 : opsN (o (p ++ toString fs.next) :: new) = nm p fs.next :: opsN new := by
      simp [opsN, opsDefs, ho, nm]
    rw [e1]
    exact NamesIn.cons hp l (Nat.le_refl _) n2
  · rcases List.mem_cons.mp hop with rfl | hop
    · exact hr _
    · exact rr op hop

/-- An operation without a result. -/
theorem gn_emit0 {o : MOp} (ho : defTyAll o = none) (hr : retOp K.Rt o) :
    GN ctx K (PureVeir.Compiler.emit o) := by
  intro fs ms a fs' ms' h
  change Except.ok (((), { fs with ops := fs.ops.push o }), ms) = _ at h
  cases h
  refine ⟨Nat.le_refl _, o :: List.nil, by simp, ?_, by simpa using hr⟩
  have : opsN (o :: List.nil) = List.nil := by simp [opsN, opsDefs, ho]
  rw [this]; exact NamesIn.nil _ _

theorem gn_read : GN ctx K (MonadReader.read : GenM FnCtx) := by
  intro fs ms a fs' ms' h
  change Except.ok ((ctx, fs), ms) = _ at h
  cases h
  exact ⟨Nat.le_refl _, List.nil, by simp, NamesIn.nil _ _, by simp⟩

theorem gn_throw {α : Type} (e : CompileError) : GN ctx K (throw e : GenM α) := by
  intro fs ms a fs' ms' h
  cases h

theorem gn_throwBind {α β : Type} (e : CompileError) (f : α → GenM β) :
    GN ctx K ((throw e : GenM α) >>= f) := by
  intro fs ms a fs' ms' h
  obtain ⟨_, _, _, h1, _⟩ := GenM.bind_ok h
  cases h1

theorem gn_modifyMod (f : ModState → ModState) : GN ctx K (modifyThe ModState f : GenM Unit) := by
  intro fs ms a fs' ms' h
  change Except.ok (((), fs), f ms) = _ at h
  cases h
  exact ⟨Nat.le_refl _, List.nil, by simp, NamesIn.nil _ _, by simp⟩

theorem gn_ite {α : Type} {c : Prop} [Decidable c] {g₁ g₂ : GenM α} (h₁ : GN ctx K g₁)
    (h₂ : GN ctx K g₂) : GN ctx K (if c then g₁ else g₂) := by
  split <;> assumption

theorem gn_forIn {α σ : Type} :
    ∀ (l : List α) (s : σ) {f : α → σ → GenM (ForInStep σ)}, (∀ a s, GN ctx K (f a s)) →
      GN ctx K (forIn l s f)
  | [], s, f, _ => by simp only [List.forIn_nil]; exact gn_pure s
  | a :: l, s, f, h => by
    simp only [List.forIn_cons]
    refine gn_bind (h a s) fun r => ?_
    cases r with
    | done b => exact gn_pure b
    | yield b => exact gn_forIn l b h

theorem gn_forIn'_list {α σ : Type} :
    ∀ (l : List α) (s : σ) {f : (a : α) → a ∈ l → σ → GenM (ForInStep σ)},
      (∀ a h s, GN ctx K (f a h s)) → GN ctx K (forIn' l s f)
  | [], s, f, _ => by simp only [List.forIn'_nil]; exact gn_pure s
  | a :: l, s, f, h => by
    simp only [List.forIn'_cons]
    refine gn_bind (h a (by simp) s) fun r => ?_
    cases r with
    | done b => exact gn_pure b
    | yield b => exact gn_forIn'_list l b fun a' h' s' => h a' _ s'

theorem gn_forIn'_range {σ : Type} (n : Nat) (s : σ)
    {f : (k : Nat) → k ∈ [0:n] → σ → GenM (ForInStep σ)} (h : ∀ k hk s, GN ctx K (f k hk s)) :
    GN ctx K (forIn' [0:n] s f) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact gn_forIn'_list _ s fun k hk s => h k _ s

theorem gn_forIn_range {σ : Type} (n : Nat) (s : σ) {f : Nat → σ → GenM (ForInStep σ)}
    (h : ∀ k s, GN ctx K (f k s)) : GN ctx K (forIn [0:n] s f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact gn_forIn _ s h

theorem gn_mapM {α β : Type} {f : α → GenM β} (h : ∀ a, GN ctx K (f a)) :
    ∀ l : List α, GN ctx K (l.mapM f)
  | [] => by simp only [List.mapM_nil]; exact gn_pure _
  | a :: l => by
    simp only [List.mapM_cons]
    exact gn_bind (h a) fun b => gn_bind (gn_mapM h l) fun bs => gn_pure _

theorem gn_var (env : PureVeir.Compiler.Env) (x : FVarId) : GN ctx K (env.var x) := by
  unfold PureVeir.Compiler.Env.var
  split
  · exact gn_pure _
  · exact gn_throw _

/-- The calls of the generator to the runtime satisfy the condition. -/
macro "gn_ret" : tactic => `(tactic| first
  | exact fun _ => trivial
  | exact fun _ => RetK.alloc _
  | exact fun _ => RetK.apply1 _
  | exact fun _ => RetK.inc _
  | exact fun _ => RetK.dec _)

/-- One step of a proof of `GN` with the primitives. -/
syntax "gn_step0" : tactic
macro_rules
  | `(tactic| gn_step0) => `(tactic| first
      | exact gn_pure _
      | refine gn_def (by simp [DigitFree]) (fun _ => rfl) (by gn_ret) fun _ => ?_
      | exact gn_emit0 rfl trivial
      | exact gn_read
      | exact gn_throw _
      | exact gn_throwBind _ _
      | exact gn_modifyMod _
      | exact gn_var _ _
      | refine gn_mapM (fun _ => ?_) _
      | refine gn_forIn'_range _ _ (fun _ _ _ => ?_)
      | refine gn_forIn_range _ _ (fun _ _ => ?_)
      | refine gn_forIn _ _ (fun _ _ => ?_)
      | refine gn_bind ?_ fun _ => ?_
      | refine gn_ite ?_ ?_
      | dsimp only
      | split)

/-! ## The helpers of the generator -/

theorem gn_constI (w : Nat) (v : Int) : GN ctx K (PureVeir.Compiler.constI w v) := by
  unfold PureVeir.Compiler.constI; repeat gn_step0

theorem gn_boxConst (k : Nat) : GN ctx K (PureVeir.Compiler.boxConst k) := by
  unfold PureVeir.Compiler.boxConst; repeat (first | with_reducible exact gn_constI _ _ | gn_step0)

theorem gn_allocObj (bytes tag other : Nat) : GN ctx K (PureVeir.Compiler.allocObj bytes tag other) := by
  unfold PureVeir.Compiler.allocObj; repeat (first | with_reducible exact gn_constI _ _ | gn_step0)

theorem gn_at_ (p : String) (off : Nat) : GN ctx K (PureVeir.Compiler.at_ p off) := by
  unfold PureVeir.Compiler.at_; repeat gn_step0

theorem gn_storeAt (v : String) (ty : MTy) (p : String) (off : Nat) :
    GN ctx K (PureVeir.Compiler.storeAt v ty p off) := by
  unfold PureVeir.Compiler.storeAt; repeat (first | with_reducible exact gn_at_ _ _ | gn_step0)

theorem gn_loadAt (ty : MTy) (p : String) (off : Nat) : GN ctx K (PureVeir.Compiler.loadAt ty p off) := by
  unfold PureVeir.Compiler.loadAt; repeat (first | with_reducible exact gn_at_ _ _ | gn_step0)

theorem gn_coerce (v : String) (src dst : RTy) : GN ctx K (PureVeir.Compiler.coerce v src dst) := by
  unfold PureVeir.Compiler.coerce
  repeat (first | with_reducible exact gn_constI _ _ | with_reducible exact gn_allocObj _ _ _ | with_reducible exact gn_storeAt _ _ _ _ | with_reducible exact gn_loadAt _ _ _ | gn_step0)

theorem gn_argAs (env : PureVeir.Compiler.Env) (a : Arg .impure) (t : RTy) :
    GN ctx K (PureVeir.Compiler.argAs env a t) := by
  unfold PureVeir.Compiler.argAs PureVeir.Compiler.argOf
  refine gn_bind ?_ fun x => by rcases x with ⟨v, s⟩; exact gn_coerce v s t
  repeat (first | with_reducible exact gn_boxConst _ | gn_step0)

theorem gn_sigOf (f : Name) : GN ctx K (PureVeir.Compiler.sigOf f) := by
  unfold PureVeir.Compiler.sigOf PureVeir.Compiler.sigOf.liftExcept
  repeat gn_step0

theorem gn_rty (ty : Lean.Expr) : GN ctx K (PureVeir.Compiler.rty ty) := by
  unfold PureVeir.Compiler.rty; repeat gn_step0

theorem gn_litOf (l : LitValue) (bt : RTy) : GN ctx K (PureVeir.Compiler.litOf l bt) := by
  cases l <;> cases bt <;> simp only [PureVeir.Compiler.litOf] <;> repeat (first | with_reducible exact gn_constI _ _ | with_reducible exact gn_boxConst _ | with_reducible exact gn_coerce _ _ _ | gn_step0)

theorem gn_addRef (f : Name) : GN ctx K (PureVeir.Compiler.addRef f) := gn_modifyMod _
theorem gn_addClo (f : Name) : GN ctx K (PureVeir.Compiler.addClo f) := gn_modifyMod _
theorem gn_addWidth (c : Name) (key w : Nat) : GN ctx K (PureVeir.Compiler.addWidth c key w) :=
  gn_modifyMod _

/-- One step of a proof of `GN`: a primitive or a helper of the generator. -/
syntax "gn_step" : tactic
macro_rules
  | `(tactic| gn_step) => `(tactic| first
      | with_reducible exact gn_constI _ _
      | with_reducible exact gn_boxConst _
      | with_reducible exact gn_allocObj _ _ _
      | with_reducible exact gn_storeAt _ _ _ _
      | with_reducible exact gn_loadAt _ _ _
      | with_reducible exact gn_coerce _ _ _
      | with_reducible exact gn_argAs _ _ _
      | with_reducible exact gn_sigOf _
      | with_reducible exact gn_rty _
      | with_reducible exact gn_litOf _ _
      | with_reducible exact gn_addRef _
      | with_reducible exact gn_addClo _
      | with_reducible exact gn_addWidth _ _ _
      | gn_step0)

/-! ## The let values -/

/-- `CallsK` with no condition on the calls: `TypedGen` then types the operands only. -/
def K0 (hN : ctx.applyN = false) : CallsK ctx := ⟨fun _ _ => True, trivial, trivial, fun _ _ _ _ => trivial, hN⟩

/-- The value of `sigOf`. -/
theorem sigOf_res (hN : ctx.applyN = false) {f : Name} {fs fs' : FnState} {ms ms' : ModState}
    {pr : List RTy × RTy} (h : PureVeir.Compiler.sigOf f ctx fs ms = .ok ((pr, fs'), ms')) :
    SigRes ctx.prog f pr := by
  obtain ⟨-, -, -, -, new, e⟩ := gs_sigOf f fs ms pr fs' ms' h
  obtain ⟨new', e', k⟩ := gt_sigOf (K := K0 hN) (D := opsDefs new) (P := True) f fs ms pr fs' ms' h
  have : new' = new := by
    have := (Array.append_right_inj _).mp (e'.symm.trans e)
    simpa using congrArg Array.toList this
  subst this
  exact (k trivial fun _ h => h).2.2.2.2

/-- The types with which arguments are passed. -/
theorem mapM_snd {env : PureVeir.Compiler.Env} : ∀ {l : List (Arg .impure × RTy)} {fs fs' : FnState}
    {ms ms' : ModState} {vs : List MArg},
    (l.mapM fun (a, t) => do return (← PureVeir.Compiler.argAs env a t, t.mty)) ctx fs ms =
      .ok ((vs, fs'), ms') → vs.map (·.2) = l.map (fun x => x.2.mty)
  | [], fs, fs', ms, ms', vs, h => by
    rw [List.mapM_nil] at h
    change Except.ok ((List.nil, fs), ms) = _ at h
    cases h; rfl
  | (a, t) :: l, fs, fs', ms, ms', vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, fs1, ms1, h1, h⟩ := GenM.bind_ok h
    obtain ⟨xs, fs2, ms2, h2, h⟩ := GenM.bind_ok h
    obtain ⟨r, fs3, ms3, -, h3⟩ := GenM.bind_ok h1
    change Except.ok (((r, t.mty), fs3), ms3) = _ at h3
    change Except.ok ((x :: xs, fs2), ms2) = _ at h
    cases h3; cases h
    simp only [List.map_cons, mapM_snd h2]

theorem gn_genFvar (hN : ctx.applyN = false) (env : PureVeir.Compiler.Env) (f : FVarId)
    (args : Array (Arg .impure)) (bt : RTy) : GN ctx K (genFvar env f args bt) := by
  intro fs ms a fs' ms' h
  unfold genFvar at h
  rw [hN] at h
  refine (?_ : GN ctx K (genFvarChain env f args bt)) fs ms a fs' ms' h
  unfold genFvarChain
  refine gn_bind (gn_var env f) fun ct => gn_bind (gn_coerce _ _ _) fun c => ?_
  rw [← Array.forIn_toList]
  repeat gn_step

/-- **Every let value**: its registers are new and distinct, its calls satisfy the condition. -/
theorem gn_genLet (hN : ctx.applyN = false) (env : PureVeir.Compiler.Env) (v : LetValue .impure) (bt : RTy)
    (hv : ∀ f, MEff.ref f ∈ effL v → ∀ pr, SigRes ctx.prog f pr →
      K.Rt (mangle (nameStr f)) (pr.1.map RTy.mty) pr.2.mty) : GN ctx K (genLet env v bt) := by
  cases v with
  | fvar f args => simp only [genLet]; exact gn_genFvar hN env f args bt
  | fap f args =>
    simp only [genLet]
    refine gn_bindQ (SigRes ctx.prog f) (gn_sigOf f) (fun _ _ _ _ _ h => sigOf_res hN h) fun pr hpr => ?_
    split
    · exact gn_throwBind _ _
    · rename_i hlen
      have hlen' : pr.1.length = args.toList.length := by simpa using hlen
      refine gn_bindQ (fun vs => vs.map (·.2) = (args.toList.zip pr.1).map (fun x => x.2.mty))
        (by repeat gn_step) (fun _ _ _ _ _ h => mapM_snd h) fun vs hvs => ?_
      refine gn_bind (gn_addRef f) fun _ => ?_
      refine gn_def (by simp [DigitFree]) (fun _ => rfl) (fun _ => ?_) fun _ => gn_coerce _ _ _
      show K.Rt _ (vs.map (·.2)) _
      rw [hvs, map_zip_snd_mty hlen']
      exact hv f (by simp [effL]) pr hpr
  | pap f args =>
    simp only [genLet]
    refine gn_bind (gn_sigOf f) fun pr => ?_
    split
    · exact gn_throwBind _ _
    · refine gn_bind (gn_addRef _) fun _ => gn_bind (gn_addClo _) fun _ =>
        gn_bind (gn_allocObj _ _ _) fun p => gn_def digitFree_f (fun _ => rfl) (fun _ => trivial) fun fn =>
        gn_bind (gn_storeAt _ _ _ _) fun _ => gn_bind (gn_constI _ _) fun c1 =>
        gn_bind (gn_storeAt _ _ _ _) fun _ => gn_bind (gn_constI _ _) fun c2 =>
        gn_bind (gn_storeAt _ _ _ _) fun _ =>
        gn_bind (gn_forIn'_range _ _ fun k hk s => ?_) fun _ => gn_coerce _ _ _
      exact gn_bind (gn_argAs _ _ _) fun a => gn_bind (gn_storeAt _ _ _ _) fun _ => gn_pure _
  | _ => simp only [genLet] <;> repeat gn_step

/-! ## Generators of blocks -/

/-- **The structural invariant of a generator of blocks.** -/
def GNC (ctx : FnCtx) (K : RetK) (g : GenM Unit) : Prop :=
  ∀ fs ms fs' ms', g ctx fs ms = .ok (((), fs'), ms') → fs.next ≤ fs'.next ∧
    ∃ (new : List MOp) (term : MTerm) (more : List MBlock),
      fs'.blocks = fs.blocks.push (closeBlock fs new term) ++ more.toArray ∧
      NamesIn fs.next fs'.next (opsN new ++ more.flatMap blockN) ∧
      (∀ op ∈ new, retOp K.Rt op) ∧ ∀ b ∈ more, ∀ op ∈ b.ops.toList, retOp K.Rt op

theorem gnc_bindS {α : Type} {g : GenM α} {k : α → GenM Unit} (hs : GenStraight ctx g)
    (hg : GN ctx K g) (hk : ∀ a, GNC ctx K (k a)) : GNC ctx K (g >>= k) := by
  intro fs ms fs'' ms'' h
  obtain ⟨a, fs', ms', h1, h2⟩ := GenM.bind_ok h
  obtain ⟨hb, hc, hca, -, -⟩ := hs fs ms a fs' ms' h1
  obtain ⟨n1, new1, e1, l1, r1⟩ := hg fs ms a fs' ms' h1
  obtain ⟨n2, new2, term, more, e2, l2, r2, m2⟩ := hk a fs' ms' fs'' ms'' h2
  refine ⟨Nat.le_trans n1 n2, new1 ++ new2, term, more, ?_, ?_, fun op hop =>
    (List.mem_append.mp hop).elim (r1 op) (r2 op), m2⟩
  · rw [e2, hb]; simp [closeBlock, hc, hca, e1]
  · rw [opsN_append, List.append_assoc]
    exact l1.append l2 n1 n2

theorem gnc_terminate (t : MTerm) : GNC ctx K (terminate t) := by
  intro fs ms fs' ms' hr
  rw [terminate_run] at hr
  cases hr
  exact ⟨Nat.le_refl _, List.nil, t, List.nil, by simp [closeBlock], NamesIn.nil _ _, by simp, by simp⟩

theorem gnc_throw (e : CompileError) : GNC ctx K (throw e : GenM Unit) := by
  intro fs ms fs' ms' h; cases h

theorem gnc_bind_read {f : FnCtx → GenM Unit} (h : GNC ctx K (f ctx)) :
    GNC ctx K ((MonadReader.read : GenM FnCtx) >>= f) := fun fs ms fs' ms' hr => h fs ms fs' ms' hr

theorem blockN_close {fs : FnState} {l : String} {new : List MOp} {term : MTerm} {n : Nat}
    {bs : Array MBlock} : blockN (closeBlock { fs with next := n, blocks := bs, cur := l, curArgs := List.nil, ops := #[] } new term) = opsN new := by
  simp [blockN, blockDefs, closeBlock, opsN]

theorem chunksN (gen : Code .impure → GenM Unit) (cs : Cases .impure)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size), GNC ctx K (gen cs.alts[j].getCode)) :
    ∀ (L : List (Nat × String × Nat)), (∀ e ∈ L, e.2.2 < cs.alts.size) →
    ∀ fs ms fs' ms', forIn L PUnit.unit (altStep gen cs) ctx fs ms = .ok ((PUnit.unit, fs'), ms') →
      fs.next ≤ fs'.next ∧ ∃ bl : List MBlock, fs'.blocks = fs.blocks ++ bl.toArray ∧
        NamesIn fs.next fs'.next (bl.flatMap blockN) ∧ ∀ b ∈ bl, ∀ op ∈ b.ops.toList, retOp K.Rt op
  | [], _, fs, ms, fs', ms', h => by
    simp only [List.forIn_nil] at h
    change Except.ok ((PUnit.unit, fs), ms) = _ at h
    cases h
    exact ⟨Nat.le_refl _, List.nil, by simp, NamesIn.nil _ _, fun b hb => by cases hb⟩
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
    obtain ⟨n1, new, term, more, hb, l1, r1, m1⟩ := hgen j hj _ _ _ _ hg
    simp only at h2 n1 l1
    obtain ⟨n2, bl, hb', l2, r2⟩ := chunksN gen cs hgen L (fun e he => hL e (by simp [he])) _ _ _ _ h2
    refine ⟨Nat.le_trans n1 n2, closeBlock { fs with cur := l, curArgs := List.nil, ops := #[] } new term :: more ++ bl,
      by rw [hb', hb]; simp, ?_, fun b hb0 => ?_⟩
    · have := l1.append l2 n1 n2
      simpa [List.flatMap_append, blockN, blockDefs, closeBlock, opsN, List.append_assoc] using this
    · simp only [List.cons_append, List.mem_cons, List.mem_append] at hb0
      rcases hb0 with rfl | hb0 | hb0
      · simpa [closeBlock] using r1
      · exact m1 b hb0
      · exact r2 b hb0

theorem gnc_casesTail (gen : Code .impure → GenM Unit) (cs : Cases .impure) (tag : String) (w : Nat)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size), GNC ctx K (gen cs.alts[j].getCode)) :
    GNC ctx K (casesTail gen cs tag w) := by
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
  obtain ⟨n4, bl, hb4, l4, r4⟩ := chunksN gen cs hgen s.2.1.toList
    (fun e he => by have := (hplan.idx e he).2; revert this; cases cs.alts[e.2.2]? with
      | none => intro h; cases h
      | some a => intro _; exact (hplan.idx e he).1) _ _ _ _ hloop
  obtain ⟨_, fs5, ms5, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  have hdef : ∃ dB moreD, fs'.blocks = fs4.blocks.push dB ++ moreD.toArray ∧ fs4.next ≤ fs'.next ∧
      NamesIn fs4.next fs'.next (blockN dB ++ moreD.flatMap blockN) ∧
      ∀ b ∈ dB :: moreD, ∀ op ∈ b.ops.toList, retOp K.Rt op := by
    rcases hd : s.2.2 with _ | jd
    · rw [hd] at h
      simp only at h
      rw [terminate_run] at h; cases h
      exact ⟨{ label := "dflt" ++ toString fs1.next, args := List.nil, ops := #[], term := .unreachable },
        List.nil, by simp, Nat.le_refl _, NamesIn.nil _ _, fun b hb op hop => by
          simp only [List.mem_singleton] at hb; subst hb; simp at hop⟩
    · rw [hd] at h
      have hjd : jd < cs.alts.size := by
        have := hplan.dflt; rw [hd] at this; have h3 := this.1; omega
      simp only [dite_eq_left hjd] at h
      obtain ⟨n, new, term, more, hb, l, r, m⟩ := hgen jd hjd _ _ _ _ h
      refine ⟨_, more, hb, n, ?_, fun b hb0 => ?_⟩
      · simpa [blockN, blockDefs, closeBlock, opsN] using l
      · rcases List.mem_cons.mp hb0 with rfl | hb0
        · simpa [closeBlock] using r
        · exact m b hb0
  obtain ⟨dB, moreD, hbD, nD, lD, rD⟩ := hdef
  simp only at n4 l4
  refine ⟨by omega, List.nil, .switch tag (.i w) ("dflt" ++ toString fs1.next)
    (s.2.1.toList.map fun (k, l, _) => (k, l)), bl ++ dB :: moreD, ?_, ?_, by simp, fun b hb => ?_⟩
  · rw [hbD, hb4, hfs1]; simp [closeBlock]
  · have := (l4.append lD n4 nD).mono (show fs.next ≤ fs1.next + 1 by omega) (Nat.le_refl _)
    simpa [opsN, opsDefs, List.flatMap_append] using this
  · rcases List.mem_append.mp hb with hb | hb
    · exact r4 b hb
    · exact rD b hb

theorem gnc_objCases (gen : Code .impure → GenM Unit) (cs : Cases .impure) (p : String)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size), GNC ctx K (gen cs.alts[j].getCode)) :
    GNC ctx K (objTag p >>= fun tg => casesTail gen cs tg 64) := by
  intro fs ms fs' ms' h
  obtain ⟨tg, fsT, msT, hT, h⟩ := GenM.bind_ok h
  rw [objTag_run] at hT; cases hT
  obtain ⟨n, new, term, more, hb, l, r, m⟩ := gnc_casesTail gen cs (nm "t" (fs.next + 11)) 64 hgen _ _ _ _ h
  have n' : fs.next + 12 ≤ fs'.next := n
  have l' : NamesIn (fs.next + 12) fs'.next (opsN new ++ more.flatMap blockN) := l
  refine ⟨by omega, tagOps p fs.next,
    .condBr (nm "v" (fs.next + 3)) (nm "sc" (fs.next + 4)) List.nil (nm "ob" (fs.next + 5)) List.nil,
    scBlock fs.next :: obBlock p fs.next :: closeBlock (objTagState p fs) new term :: more, ?_, ?_, ?_, ?_⟩
  · rw [hb]; simp [objTagState, closeBlock, scBlock, obBlock]
  · have key : NamesIn fs.next fs'.next (nm "v" fs.next :: nm "c" (fs.next + 1) :: nm "v" (fs.next + 2) ::
        nm "v" (fs.next + 3) :: nm "v" (fs.next + 7) :: nm "a" (fs.next + 8) :: nm "v" (fs.next + 9) ::
        nm "v" (fs.next + 10) :: nm "t" (fs.next + 11) :: (opsN new ++ more.flatMap blockN)) := by
      refine .cons digitFree_v (.cons digitFree_c (.cons digitFree_v (.cons digitFree_v (.cons digitFree_v
        (.cons digitFree_a (.cons digitFree_v (.cons digitFree_v (.cons digitFree_t l' ?_ ?_) ?_ ?_) ?_ ?_)
          ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;> omega
    simpa [opsN, opsDefs, tagOps, defTyAll, blockN, blockDefs, scBlock, obBlock, closeBlock, objTagState]
      using key
  · simp [tagOps, retOp]
  · intro b hb0
    simp only [List.mem_cons] at hb0
    rcases hb0 with rfl | rfl | rfl | hb0
    · simp [scBlock, retOp]
    · simp [obBlock, retOp]
    · simpa [closeBlock, objTagState] using r
    · exact m b hb0

/-- **The registers of `genCode`'s output are new and distinct, and its calls satisfy the condition.** -/
theorem gnc_genCode (hloop : ctx.loop = none) (hN : ctx.applyN = false) :
    ∀ (env : PureVeir.Compiler.Env) (c : Code .impure),
      (∀ f, MEff.ref f ∈ effC c → ∀ pr, SigRes ctx.prog f pr →
        K.Rt (mangle (nameStr f)) (pr.1.map RTy.mty) pr.2.mty) → GNC ctx K (genCode env c)
  | env, .let d k, hR => by
    rw [effC] at hR
    rw [genCode]
    refine gnc_bind_read ?_
    dsimp only
    split
    · rename_i heq
      exact absurd (congrArg (·.2.2) heq) (by simp [hloop])
    · exact gnc_bindS (gs_rty _) (gn_rty _) fun bt => gnc_bindS (genLet_straight _ _ _)
        (gn_genLet hN _ _ _ fun f hf => hR f (List.mem_append_left _ hf)) fun v =>
          gnc_genCode hloop hN _ k fun f hf => hR f (List.mem_append_right _ hf)
  | env, .jp d k, hR => by
    rw [effC] at hR
    intro fs ms fs' ms' h0
    rw [genCode] at h0
    obtain ⟨l, fs1, ms1, hl, h1⟩ := GenM.bind_ok h0
    rw [fresh_run] at hl; cases hl
    obtain ⟨ps, fs1', ms1', hpsr, h2⟩ := GenM.bind_ok h1
    obtain ⟨e1, e2, -⟩ := mapM_rty_run_inv hpsr
    subst e1; subst e2
    obtain ⟨u, fs2, ms2, hk, h3⟩ := GenM.bind_ok h2
    obtain ⟨names, fs3, ms3, hn, h4⟩ := GenM.bind_ok h3
    rw [mapM_fresh_run] at hn; cases hn
    obtain ⟨u', fs4, ms4, hsb, h⟩ := GenM.bind_ok h4
    rw [startBlock_run] at hsb; cases hsb
    obtain ⟨nK, newK, termK, moreK, hbK, lK, rK, mK⟩ := gnc_genCode hloop hN _ k
      (fun f hf => hR f (List.mem_append_left _ hf)) _ _ _ _ hk
    obtain ⟨nB, newB, termB, moreB, hbB, lB, rB, mB⟩ := gnc_genCode hloop hN _ d.value
      (fun f hf => hR f (List.mem_append_right _ hf)) _ _ _ _ h
    simp only at nK lK nB lB hbK
    let pnames := (List.range' fs2.next d.params.toList.length).map (nm "p")
    let jpB : MBlock := MBlock.mk ("jp" ++ toString fs.next) (pnames.zip (ps.map RTy.mty))
      (#[] ++ newB.toArray) termB
    refine ⟨by omega, newK, termK, moreK ++ jpB :: moreB, ?_, ?_, rK, fun b hb => ?_⟩
    · rw [hbB]; simp only; rw [hbK]; simp [closeBlock, jpB, pnames]
    · have hp : NamesIn fs2.next (fs2.next + d.params.toList.length)
          ((pnames.zip (ps.map RTy.mty)).map (·.1)) :=
        (namesIn_range digitFree_p _ _).sublist (zip_fst_sublist _ _)
      have := (lK.mono (Nat.le_succ _) (Nat.le_refl _)).append (hp.append lB (by omega) nB) (by omega)
        (by omega)
      simpa [List.flatMap_append, blockN, blockDefs, jpB, opsN, List.append_assoc] using this
    · simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact mK b hb
      · simpa [jpB] using rB
      · exact mB b hb
  | env, .jmp j args, _ => by
    rw [genCode]
    split
    · dsimp only
      split
      · intro fs ms fs' ms' h
        obtain ⟨_, _, _, h1, _⟩ := GenM.bind_ok h
        cases h1
      · exact gnc_bindS (gs_mapM (fun _ => by repeat gs_step) _) (by repeat gn_step) fun vs =>
          gnc_terminate _
    · exact gnc_throw _
  | env, .cases cs, hR => by
    have hR' : ∀ (j : Nat) (h : j < cs.alts.size), ∀ f, MEff.ref f ∈ effC cs.alts[j].getCode →
        ∀ pr, SigRes ctx.prog f pr → K.Rt (mangle (nameStr f)) (pr.1.map RTy.mty) pr.2.mty :=
      fun j hj f hf => hR f (mem_effC_cases.mpr ⟨j, hj, hf⟩)
    rw [genCode_cases]
    refine gnc_bindS (gs_var env _) (gn_var env _) fun xt => ?_
    obtain ⟨x, t⟩ := xt
    cases t with
    | u w => exact gnc_casesTail _ cs x w fun j hj => gnc_genCode hloop hN env _ (hR' j hj)
    | obj => exact gnc_objCases _ cs x fun j hj => gnc_genCode hloop hN env _ (hR' j hj)
  | env, .return x, _ => by
    rw [genCode]
    refine gnc_bindS (gs_var env x) (gn_var env x) fun st => ?_
    dsimp only
    exact gnc_bind_read (gnc_bindS (gs_coerce _ _ _) (gn_coerce _ _ _) fun r => gnc_terminate _)
  | env, .unreach _, _ => by rw [genCode]; exact gnc_terminate _
  | env, .uset x i y k _, hR => by
    rw [effC] at hR
    rw [genCode]
    refine gnc_bindS (gs_var env x) (gn_var env x) fun st => ?_
    refine gnc_bindS (gs_var env y) (gn_var env y) fun st' => ?_
    exact gnc_bindS (gs_coerce _ _ _) (gn_coerce _ _ _) fun c =>
      gnc_bindS (gs_storeAt _ _ _ _) (gn_storeAt _ _ _ _) fun _ => gnc_genCode hloop hN env k hR
  | env, .sset x n off y ty k _, hR => by
    rw [effC] at hR
    rw [genCode]
    refine gnc_bindS (gs_var env x) (gn_var env x) fun st => ?_
    refine gnc_bindS (gs_var env y) (gn_var env y) fun st' => ?_
    refine gnc_bindS (gs_rty _) (gn_rty _) fun rt => ?_
    dsimp only
    split
    · split
      · exact gnc_bindS (gs_addWidth _ _ _) (gn_addWidth _ _ _) fun _ =>
          gnc_bindS (gs_coerce _ _ _) (gn_coerce _ _ _) fun _ =>
          gnc_bindS (gs_storeAt _ _ _ _) (gn_storeAt _ _ _ _) fun _ => gnc_genCode hloop hN env k hR
      · exact gnc_bindS (gs_coerce _ _ _) (gn_coerce _ _ _) fun _ =>
          gnc_bindS (gs_storeAt _ _ _ _) (gn_storeAt _ _ _ _) fun _ => gnc_genCode hloop hN env k hR
    · exact gnc_throw _
  | env, .inc x n cc pp k _, hR => by
    rw [effC] at hR
    rw [genCode]
    refine gnc_bindS (gs_var env x) (gn_var env x) fun st => ?_
    dsimp only
    split
    · split
      · exact gnc_bindS (gs_constI _ _) (gn_constI _ _) fun _ =>
          gnc_bindS (gs_emit _) (gn_emit0 rfl trivial) fun _ => gnc_genCode hloop hN env k hR
      · exact gnc_bindS (by repeat gs_step) (by repeat gn_step) fun _ => gnc_genCode hloop hN env k hR
    · exact gnc_genCode hloop hN env k hR
  | env, .dec x n cc pp o k _, hR => by
    rw [effC] at hR
    rw [genCode]
    refine gnc_bindS (gs_var env x) (gn_var env x) fun st => ?_
    dsimp only
    split
    · exact gnc_bindS (by repeat gs_step) (by repeat gn_step) fun _ => gnc_genCode hloop hN env k hR
    · exact gnc_genCode hloop hN env k hR
  | env, .fun _ _ p, _ => nomatch p
  | env, .oset .., _ => by rw [genCode]; exact gnc_throw _
  | env, .setTag .., _ => by rw [genCode]; exact gnc_throw _
  | env, .del .., _ => by rw [genCode]; exact gnc_throw _
termination_by env c => sizeOf c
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
