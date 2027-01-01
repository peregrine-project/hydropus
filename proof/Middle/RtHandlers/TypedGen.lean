import Mathlib.Data.Nat.Digits.Defs
import MetaleanExt.Compat.OldSet.SetSemantics.Soundness
import PureVeir.Proof.GenStruct
import Middle.Known.Rel
import Middle.RtHandlers.RevShapes

/-!
# The typing invariant of the generator: operations and straight generators

`typedB fns fn` asks that the operands that the converse links read at a type be registers that
`fn`'s text declares at that type. This file proves the part of the corresponding invariant of
the generator that concerns operations and straight-line generators:

* `opLoc C D op`: the operands of `op` are in the list `D` of declared registers at the types the
  operation names (for a call, at the types the call annotates its arguments with, and the call
  satisfies the condition `C` on the callee and those types);
* `CallsK ctx`: a condition on the calls with its facts at the calls the generator emits
  (`pg_alloc`, `pg_apply_1`, and callees of `fap` with a signature, `FapSig`, at the parameter
  types `sigOf` reads, `SigRes`), for one application protocol (`applyN = false`);
* `GenTy ctx K D P g Q`: on every successful run of a straight generator, the appended operations
  are typed in `D` and the result satisfies `Q`, provided that `P` holds and the registers the
  appended operations define are in `D` (at the end, `D` is the declared registers of the whole
  function, which contain those of every operation emitted);
* the helpers (`gt_constI` … `gt_coerce`, `gt_argAs`, `gt_sigOf`) and the let values
  (`gt_genLet`): the result is a register declared at the type of its representation;
* `gtc_struct`: a successful run of a block generator closes the current block once and appends
  blocks;
* facts on the environments of parameters (`envOK_params`).
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure

namespace Middle.RtHandlers.TypedGen

/-- Lists of declared registers. -/
abbrev Defs := List (String × MTy)

/-- The operands of an operation, at the types the operation names, are declared in `D`. -/
def opLoc (C : String → List MTy → Prop) (D : Defs) : MOp → Prop
  | .call _ _ f args => (∀ a ∈ args, a ∈ D) ∧ C f (args.map (·.2))
  | .icmp _ _ (.i w) a b => (a, .i w) ∈ D ∧ (b, .i w) ∈ D
  | .binop _ _ (.i w) a b => (a, .i w) ∈ D ∧ (b, .i w) ∈ D
  | .cast _ _ src _ a => (a, src) ∈ D
  | _ => True

/-- The registers that operations define. -/
def opsDefs (ops : List MOp) : Defs := ops.filterMap defTyAll

theorem opsDefs_append (a b : List MOp) : opsDefs (a ++ b) = opsDefs a ++ opsDefs b := by
  simp [opsDefs, List.filterMap_append]

/-- A callee of `fap` with a signature: a declaration, or a builtin of `specPrims`. -/
def FapSig (P : IProg) (f : Name) : Prop := (P.decl? f).isSome ∨ f ∈ specPrims

/-- The signature that `sigOf` reads: of a declaration with code, of a builtin, or of a realised
builtin of pass B's table (`realSig?`). -/
def SigRes (P : IProg) (f : Name) (pr : List RTy × RTy) : Prop :=
  (∃ d b, P.decl? f = some d ∧ d.value = .code b ∧
    d.params.toList.mapM (fun p => rtyOf p.type) = .ok pr.1 ∧ rtyOf d.type = .ok pr.2) ∨
  (P.decl? f = none ∧ builtinSig f = some pr) ∨
  (P.decl? f = none ∧ builtinSig f = none ∧ realSig? f = some pr)

/-- **The condition on the direct calls** of a generator run in the context `ctx`, with the facts
the generator's calls need: the calls of `pg_alloc` and `pg_apply_1`, and the calls of a callee of
`fap` with a signature at the parameter types `sigOf` reads; the closures are applied one argument
at a time (`applyN = false`). -/
structure CallsK (ctx : FnCtx) where
  C : String → List MTy → Prop
  alloc : C "pg_alloc" ([MTy.i 64])
  apply1 : C "pg_apply_1" ([MTy.ptr, MTy.ptr])
  fap : ∀ f pr, FapSig ctx.prog f → SigRes ctx.prog f pr → C (mangle (nameStr f)) (pr.1.map RTy.mty)
  noN : ctx.applyN = false

/-- **The typing invariant of a straight generator**: the operations a run appends (`new`) are
typed in `D` and the result satisfies `Q`, when `P` holds and `D` contains what `new` defines. -/
def GenTy (ctx : FnCtx) (K : CallsK ctx) (D : Defs) {α : Type} (P : Prop) (g : GenM α) (Q : α → Prop) : Prop :=
  ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') →
    ∃ new : List MOp, fs'.ops = fs.ops ++ new.toArray ∧
      (P → opsDefs new ⊆ D → (∀ op ∈ new, opLoc K.C D op) ∧ Q a)

variable {ctx : FnCtx} {K : CallsK ctx} {D : Defs}

theorem gt_pure {α : Type} {P : Prop} {Q : α → Prop} (a : α) (h : P → Q a) :
    GenTy ctx K D P (Pure.pure a : GenM α) Q := by
  intro fs ms a' fs' ms' hr
  change Except.ok ((a, fs), ms) = _ at hr
  cases hr
  exact ⟨[], by simp, fun hp _ => ⟨by simp, h hp⟩⟩

theorem gt_bind {α β : Type} {P : Prop} {Q' : α → Prop} {Q : β → Prop} {g : GenM α}
    {f : α → GenM β} (hg : GenTy ctx K D P g Q') (hf : ∀ a, GenTy ctx K D (Q' a) (f a) Q) :
    GenTy ctx K D P (g >>= f) Q := by
  intro fs ms b fs'' ms'' h
  obtain ⟨a, fs', ms', h1, h2⟩ := GenM.bind_ok h
  obtain ⟨new1, e1, k1⟩ := hg fs ms a fs' ms' h1
  obtain ⟨new2, e2, k2⟩ := hf a fs' ms' b fs'' ms'' h2
  refine ⟨new1 ++ new2, by rw [e2, e1]; simp, fun hp hd => ?_⟩
  rw [opsDefs_append] at hd
  obtain ⟨o1, q1⟩ := k1 hp fun x hx => hd (List.mem_append_left _ hx)
  obtain ⟨o2, q2⟩ := k2 q1 fun x hx => hd (List.mem_append_right _ hx)
  exact ⟨fun op hop => (List.mem_append.mp hop).elim (o1 op) (o2 op), q2⟩

theorem gt_conseq {α : Type} {P P' : Prop} {Q Q' : α → Prop} {g : GenM α}
    (h : GenTy ctx K D P g Q) (hP : P' → P) (hQ : ∀ a, P' → Q a → Q' a) : GenTy ctx K D P' g Q' := by
  intro fs ms a fs' ms' hr
  obtain ⟨new, e, k⟩ := h fs ms a fs' ms' hr
  exact ⟨new, e, fun hp hd => ⟨(k (hP hp) hd).1, hQ a hp (k (hP hp) hd).2⟩⟩

/-- A frame: a fact `R` independent of the state is kept. -/
theorem gt_frame {α : Type} {P : Prop} {Q : α → Prop} {g : GenM α} (R : Prop)
    (h : GenTy ctx K D P g Q) : GenTy ctx K D (P ∧ R) g (fun a => Q a ∧ R) :=
  gt_conseq h (fun h => h.1) fun _ h hq => ⟨hq, h.2⟩

theorem gt_fresh {P : Prop} (p : String) :
    GenTy ctx K D P (PureVeir.Compiler.fresh p) (fun _ => P) := by
  intro fs ms a fs' ms' h
  rw [fresh_run] at h
  cases h
  exact ⟨[], by simp, fun hp _ => ⟨by simp, hp⟩⟩

theorem gt_emit {P : Prop} (o : MOp) :
    GenTy ctx K D (P ∧ opLoc K.C D o) (PureVeir.Compiler.emit o)
      (fun _ => P ∧ ∀ p, defTyAll o = some p → p ∈ D) := by
  intro fs ms a fs' ms' h
  change Except.ok (((), { fs with ops := fs.ops.push o }), ms) = _ at h
  cases h
  refine ⟨[o], by simp, fun hp hd => ⟨fun op hop => ?_, hp.1, fun p hp' => hd ?_⟩⟩
  · simp only [List.mem_singleton] at hop; subst hop; exact hp.2
  · simp [opsDefs, hp']

theorem gt_read {P : Prop} : GenTy ctx K D P (MonadReader.read : GenM FnCtx) (fun c => P ∧ c = ctx) := by
  intro fs ms a fs' ms' h
  change Except.ok ((ctx, fs), ms) = _ at h
  cases h
  exact ⟨[], by simp, fun hp _ => ⟨by simp, hp, rfl⟩⟩

theorem gt_throw {α : Type} {P : Prop} {Q : α → Prop} (e : CompileError) :
    GenTy ctx K D P (throw e : GenM α) Q := by
  intro fs ms a fs' ms' h
  cases h

theorem gt_throwBind {α β : Type} {P : Prop} {Q : β → Prop} (e : CompileError) (f : α → GenM β) :
    GenTy ctx K D P ((throw e : GenM α) >>= f) Q := by
  intro fs ms a fs' ms' h
  obtain ⟨_, _, _, h1, _⟩ := GenM.bind_ok h
  cases h1

theorem gt_modifyMod {P : Prop} (f : ModState → ModState) :
    GenTy ctx K D P (modifyThe ModState f : GenM Unit) (fun _ => P) := by
  intro fs ms a fs' ms' h
  change Except.ok (((), fs), f ms) = _ at h
  cases h
  exact ⟨[], by simp, fun hp _ => ⟨by simp, hp⟩⟩

theorem gt_ite {α : Type} {P : Prop} {Q : α → Prop} {c : Prop} [Decidable c] {g₁ g₂ : GenM α}
    (h₁ : c → GenTy ctx K D P g₁ Q) (h₂ : ¬ c → GenTy ctx K D P g₂ Q) :
    GenTy ctx K D P (if c then g₁ else g₂) Q := by
  split
  · exact h₁ ‹_›
  · exact h₂ ‹_›

/-- Loops over lists with an invariant of the loop state. -/
theorem gt_forIn {α σ : Type} (Inv : σ → Prop) :
    ∀ (l : List α) (s : σ) {f : α → σ → GenM (ForInStep σ)},
      (∀ a s, GenTy ctx K D (Inv s) (f a s) (fun r => Inv r.value)) →
      GenTy ctx K D (Inv s) (forIn l s f) Inv
  | [], s, f, _ => by simp only [List.forIn_nil]; exact gt_pure s id
  | a :: l, s, f, h => by
    simp only [List.forIn_cons]
    refine gt_bind (h a s) fun r => ?_
    cases r with
    | done b => exact gt_pure b id
    | yield b => exact gt_forIn Inv l b h

theorem gt_forIn_array {α σ : Type} (Inv : σ → Prop) (l : Array α) (s : σ)
    {f : α → σ → GenM (ForInStep σ)}
    (h : ∀ a s, GenTy ctx K D (Inv s) (f a s) (fun r => Inv r.value)) :
    GenTy ctx K D (Inv s) (forIn l s f) Inv := by
  rw [← Array.forIn_toList]
  exact gt_forIn Inv _ s h

theorem gt_forIn'_list {α σ : Type} (Inv : σ → Prop) :
    ∀ (l : List α) (s : σ) {f : (a : α) → a ∈ l → σ → GenM (ForInStep σ)},
      (∀ a h s, GenTy ctx K D (Inv s) (f a h s) (fun r => Inv r.value)) →
      GenTy ctx K D (Inv s) (forIn' l s f) Inv
  | [], s, f, _ => by simp only [List.forIn'_nil]; exact gt_pure s id
  | a :: l, s, f, h => by
    simp only [List.forIn'_cons]
    refine gt_bind (h a (by simp) s) fun r => ?_
    cases r with
    | done b => exact gt_pure b id
    | yield b => exact gt_forIn'_list Inv l b fun a' h' s' => h a' _ s'

theorem gt_forIn'_range {σ : Type} (Inv : σ → Prop) (n : Nat) (s : σ)
    {f : (k : Nat) → k ∈ [0:n] → σ → GenM (ForInStep σ)}
    (h : ∀ k hk s, GenTy ctx K D (Inv s) (f k hk s) (fun r => Inv r.value)) :
    GenTy ctx K D (Inv s) (forIn' [0:n] s f) Inv := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact gt_forIn'_list Inv _ s fun k hk s => h k _ s

theorem gt_forIn_range {σ : Type} (Inv : σ → Prop) (n : Nat) (s : σ)
    {f : Nat → σ → GenM (ForInStep σ)}
    (h : ∀ k s, GenTy ctx K D (Inv s) (f k s) (fun r => Inv r.value)) :
    GenTy ctx K D (Inv s) (forIn [0:n] s f) Inv := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact gt_forIn Inv _ s h

theorem gt_emit' {P : Prop} (o : MOp) (hloc : P → opLoc K.C D o) :
    GenTy ctx K D P (PureVeir.Compiler.emit o) (fun _ => P ∧ ∀ p, defTyAll o = some p → p ∈ D) :=
  gt_conseq (gt_emit o) (fun hp => ⟨hp, hloc hp⟩) fun _ _ h => h

/-! ## The helpers of the generator -/

theorem gt_constI {P : Prop} (w : Nat) (v : Int) :
    GenTy ctx K D P (PureVeir.Compiler.constI w v) (fun r => P ∧ (r, .i w) ∈ D) := by
  unfold PureVeir.Compiler.constI
  exact gt_bind (gt_fresh _) fun r => gt_bind (gt_emit' _ fun _ => trivial) fun _ =>
    gt_pure _ fun h => ⟨h.1, h.2 _ rfl⟩

theorem gt_boxConst {P : Prop} (k : Nat) :
    GenTy ctx K D P (PureVeir.Compiler.boxConst k) (fun r => P ∧ (r, .ptr) ∈ D) := by
  unfold PureVeir.Compiler.boxConst
  exact gt_bind (gt_constI _ _) fun c => gt_bind (gt_fresh _) fun r =>
    gt_bind (gt_emit' _ fun h => h.2) fun _ => gt_pure _ fun h => ⟨h.1.1, h.2 _ rfl⟩

theorem gt_allocObj {P : Prop} (bytes tag other : Nat) :
    GenTy ctx K D P (PureVeir.Compiler.allocObj bytes tag other) (fun r => P ∧ (r, .ptr) ∈ D) := by
  unfold PureVeir.Compiler.allocObj
  exact gt_bind (gt_constI _ _) fun n => gt_bind (gt_fresh _) fun p =>
    gt_bind (gt_emit' _ fun h => ⟨fun a ha => by
      simp only [List.mem_singleton] at ha
      subst ha; exact h.2, K.alloc⟩) fun _ => gt_bind (gt_constI _ _) fun hd =>
    gt_bind (gt_emit' _ fun _ => trivial) fun _ => gt_pure _ fun h => ⟨h.1.1.1.1, h.1.1.2 _ rfl⟩

theorem gt_at_ {P : Prop} (p : String) (off : Nat) :
    GenTy ctx K D P (PureVeir.Compiler.at_ p off) (fun _ => P) := by
  unfold PureVeir.Compiler.at_
  refine gt_ite (fun _ => gt_pure _ id) fun _ => ?_
  exact gt_bind (gt_fresh _) fun r => gt_bind (gt_emit' _ fun _ => trivial) fun _ =>
    gt_pure _ fun h => h.1

theorem gt_storeAt {P : Prop} (v : String) (ty : MTy) (p : String) (off : Nat) :
    GenTy ctx K D P (PureVeir.Compiler.storeAt v ty p off) (fun _ => P) := by
  unfold PureVeir.Compiler.storeAt
  exact gt_bind (gt_at_ _ _) fun q => gt_conseq (gt_emit' _ fun _ => trivial) id fun _ _ h => h.1

theorem gt_loadAt {P : Prop} (ty : MTy) (p : String) (off : Nat) :
    GenTy ctx K D P (PureVeir.Compiler.loadAt ty p off) (fun r => P ∧ (r, ty) ∈ D) := by
  unfold PureVeir.Compiler.loadAt
  exact gt_bind (gt_at_ _ _) fun q => gt_bind (gt_fresh _) fun r =>
    gt_bind (gt_emit' _ fun _ => trivial) fun _ => gt_pure _ fun h => ⟨h.1, h.2 _ rfl⟩

/-- The representations the generator uses: objects and scalars of at most 32 or of 64 bits. -/
def rtyOk : RTy → Prop
  | .obj => True
  | .u w => w ≤ 32 ∨ w = 64

theorem gt_coerce {P : Prop} (v : String) (src dst : RTy) (hd : P → rtyOk dst) :
    GenTy ctx K D (P ∧ (v, src.mty) ∈ D) (PureVeir.Compiler.coerce v src dst)
      (fun r => P ∧ (r, dst.mty) ∈ D) := by
  unfold PureVeir.Compiler.coerce
  match src, dst with
  | .obj, .obj => exact gt_pure _ id
  | .u a, .u b =>
    dsimp only
    refine gt_ite (fun hab => gt_pure _ fun h => ⟨h.1, ?_⟩) fun _ => ?_
    · have : a = b := by simpa using hab
      subst this; exact h.2
    · exact gt_bind (gt_fresh _) fun r => gt_bind (gt_emit' _ fun h => h.2) fun _ =>
        gt_pure _ fun h => ⟨h.1.1, h.2 _ rfl⟩
  | .u w, .obj =>
    dsimp only
    refine gt_ite (fun _ => ?_) fun _ => ?_
    · have rest : ∀ z, GenTy ctx K D (P ∧ (z, .i 64) ∈ D) (do
          let one ← PureVeir.Compiler.constI 64 1
          let s ← PureVeir.Compiler.fresh
          PureVeir.Compiler.emit (MOp.binop s "shl" (MTy.i 64) z one)
          let o ← PureVeir.Compiler.fresh
          PureVeir.Compiler.emit (MOp.binop o "or" (MTy.i 64) s one)
          let r ← PureVeir.Compiler.fresh
          PureVeir.Compiler.emit (MOp.cast r "inttoptr" (MTy.i 64) MTy.ptr o)
          pure r) (fun r => P ∧ (r, (RTy.obj).mty) ∈ D) := fun z =>
        gt_bind (gt_constI _ _) fun one => gt_bind (gt_fresh _) fun s' =>
          gt_bind (gt_emit' _ fun h => ⟨h.1.2, h.2⟩) fun _ => gt_bind (gt_fresh _) fun o =>
          gt_bind (gt_emit' _ fun h => ⟨h.2 _ rfl, h.1.2⟩) fun _ =>
          gt_bind (gt_fresh _) fun r =>
          gt_bind (gt_emit' _ fun h => h.2 _ rfl) fun _ => gt_pure _ fun h => ⟨h.1.1.1.1.1, h.2 _ rfl⟩
      refine gt_ite (fun hw => ?_) fun _ => ?_
      · have : w = 64 := by simpa using hw
        subst this
        exact gt_bind (gt_pure v id) fun z => rest z
      · exact gt_bind (gt_fresh _) fun z => gt_bind (gt_emit' _ fun h => h.2) fun _ =>
          gt_bind (gt_pure z fun h => ⟨h.1.1, h.2 _ rfl⟩) fun z' => rest z'
    · exact gt_bind (gt_allocObj _ _ _) fun p => gt_bind (gt_storeAt _ _ _ _) fun _ =>
        gt_pure _ fun h => ⟨h.1.1, h.2⟩
  | .obj, .u w =>
    dsimp only
    refine gt_ite (fun _ => ?_) fun hw => ?_
    · exact gt_bind (gt_fresh _) fun i => gt_bind (gt_emit' _ fun h => h.2) fun _ =>
        gt_bind (gt_constI _ _) fun one => gt_bind (gt_fresh _) fun s' =>
        gt_bind (gt_emit' _ fun h => ⟨h.1.2 _ rfl, h.2⟩) fun _ => gt_bind (gt_fresh _) fun r =>
        gt_bind (gt_emit' _ fun h => h.2 _ rfl) fun _ => gt_pure _ fun h => ⟨h.1.1.1.1.1, h.2 _ rfl⟩
    · intro fs ms a fs' ms' hr
      obtain ⟨new, e, k⟩ := (gt_loadAt (ctx := ctx) (K := K) (D := D) (P := P ∧ (v, RTy.obj.mty) ∈ D)
        (.i 64) v 8) fs ms a fs' ms' hr
      refine ⟨new, e, fun hp hdd => ?_⟩
      obtain ⟨h1, h2⟩ := k hp hdd
      have : w = 64 := by
        have := hd hp.1; simp only [rtyOk] at this; omega
      subst this
      exact ⟨h1, h2.1.1, h2.2⟩

/-! ## Environments, signatures, literals -/

/-- The registers of an environment are declared at the types of their representations. -/
def EnvOK (D : Defs) (env : PureVeir.Compiler.Env) : Prop :=
  ∀ (x : FVarId) (v : String) (t : RTy), env.vars[x]? = some (v, t) → (v, t.mty) ∈ D

theorem gt_var {P : Prop} {env : PureVeir.Compiler.Env} (he : EnvOK D env) (x : FVarId) :
    GenTy ctx K D P (env.var x) (fun vt => P ∧ (vt.1, vt.2.mty) ∈ D) := by
  unfold PureVeir.Compiler.Env.var
  split
  · rename_i v hv
    exact gt_pure _ fun hp => ⟨hp, he x v.1 v.2 hv⟩
  · exact gt_throw _

theorem gt_argOf {P : Prop} {env : PureVeir.Compiler.Env} (he : EnvOK D env) (a : Arg .impure) :
    GenTy ctx K D P (PureVeir.Compiler.argOf env a) (fun vt => P ∧ (vt.1, vt.2.mty) ∈ D) := by
  unfold PureVeir.Compiler.argOf
  split
  · exact gt_var he _
  · exact gt_bind (gt_boxConst _) fun c => gt_pure _ id

theorem gt_argAs {P : Prop} {env : PureVeir.Compiler.Env} (he : EnvOK D env) (a : Arg .impure) (t : RTy)
    (ht : P → rtyOk t) :
    GenTy ctx K D P (PureVeir.Compiler.argAs env a t) (fun r => P ∧ (r, t.mty) ∈ D) := by
  unfold PureVeir.Compiler.argAs
  exact gt_bind (gt_argOf he a) fun vs => by
    rcases vs with ⟨v, s'⟩
    exact gt_coerce v s' t ht

theorem rtyOf_ok {ty : Lean.Expr} {t : RTy} (h : rtyOf ty = .ok t) : rtyOk t := by
  unfold rtyOf at h
  split at h <;> cases h <;> simp [rtyOk]

theorem uintWidth_ok {n : Name} {w : Nat} (h : uintWidth? n = some w) :
    w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by
  unfold uintWidth? at h
  split at h <;> cases h <;> simp

theorem uintOp_ok {f : Name} {w : Nat} {op : String} (h : uintOp? f = some (w, op)) :
    w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by
  unfold uintOp? at h
  split at h
  · split at h
    · obtain ⟨w', hw, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact uintWidth_ok hw
    · cases h
  · obtain ⟨w', hw, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact uintWidth_ok hw
  · cases h

theorem uintSig_ok {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) {op : String}
    {ps : List RTy} {r : RTy} (h : uintSig w op = some (ps, r)) :
    (∀ t ∈ ps, rtyOk t) ∧ rtyOk r := by
  have hu : rtyOk (.u w) := by simp only [rtyOk]; omega
  unfold uintSig at h
  split at h <;> cases h <;> simp [rtyOk] at hu ⊢ <;> omega

theorem builtinSig_ok {f : Name} {ps : List RTy} {r : RTy} (h : builtinSig f = some (ps, r)) :
    (∀ t ∈ ps, rtyOk t) ∧ rtyOk r := by
  unfold builtinSig at h
  split at h
  all_goals first
    | (cases h; simp [rtyOk])
    | skip
  split at h
  · -- a linked primitive: objects, whatever the arity
    cases h
    exact ⟨fun t ht => by rw [List.eq_of_mem_replicate ht]; simp [rtyOk], by simp [rtyOk]⟩
  rename_i f' _ _ _
  obtain ⟨⟨w, op⟩, hu, hs⟩ := Option.bind_eq_some_iff.mp h
  exact uintSig_ok (uintOp_ok hu) hs

/-- The signatures of the realised builtins are objects. -/
theorem realSig_ok {f : Name} {ps : List RTy} {r : RTy} (h : realSig? f = some (ps, r)) :
    (∀ t ∈ ps, rtyOk t) ∧ rtyOk r := by
  unfold realSig? at h
  split at h <;> first | (cases h; simp [rtyOk]) | cases h

theorem gt_liftExcept {α : Type} {P : Prop} {Q : α → Prop} (e : Except CompileError α)
    (h : ∀ a, e = .ok a → P → Q a) :
    GenTy ctx K D P (PureVeir.Compiler.sigOf.liftExcept e) Q := by
  unfold PureVeir.Compiler.sigOf.liftExcept
  split
  · exact gt_pure _ (h _ rfl)
  · exact gt_throw _

/-- `mapM` with a projection of each result fixed by its argument. -/
theorem gt_mapM2 {α β γ : Type} {P : Prop} {R : β → Prop} {f : α → GenM β} (proj : β → γ)
    (g : α → γ) : ∀ l : List α, (∀ a ∈ l, GenTy ctx K D P (f a) (fun b => P ∧ R b ∧ proj b = g a)) →
      GenTy ctx K D P (l.mapM f) (fun bs => P ∧ (∀ b ∈ bs, R b) ∧ bs.map proj = l.map g)
  | [], _ => by simp only [List.mapM_nil]; exact gt_pure _ fun hp => ⟨hp, by simp, rfl⟩
  | a :: l, h => by
    simp only [List.mapM_cons]
    refine gt_bind (h a List.mem_cons_self) fun b => ?_
    have hl : GenTy ctx K D (P ∧ R b ∧ proj b = g a) (l.mapM f)
        (fun bs => (P ∧ (∀ b ∈ bs, R b) ∧ bs.map proj = l.map g) ∧ R b ∧ proj b = g a) :=
      gt_frame (R b ∧ proj b = g a) (gt_mapM2 proj g l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
        |> fun h' => gt_conseq h' (fun h => ⟨h.1, h.2⟩) fun _ _ h => h
    refine gt_bind hl fun bs => gt_pure _ fun h' => ⟨h'.1.1, ?_, ?_⟩
    · intro b' hb'
      simp only [List.mem_cons] at hb'
      rcases hb' with rfl | hb'
      · exact h'.2.1
      · exact h'.1.2.1 b' hb'
    · simp only [List.map_cons, h'.2.2, h'.1.2.2]

theorem mapM_ok_of_map {α β : Type} {h : α → Except CompileError β} :
    ∀ {l : List α} {bs : List β}, bs.map Except.ok = l.map h → l.mapM h = .ok bs
  | [], [], _ => rfl
  | [], _ :: _, e => by simp at e
  | _ :: _, [], e => by simp at e
  | a :: l, b :: bs, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    rw [List.mapM_cons, ← e.1, mapM_ok_of_map e.2]
    rfl

theorem gt_sigOf {P : Prop} (f : Name) :
    GenTy ctx K D P (PureVeir.Compiler.sigOf f)
      (fun pr => P ∧ (∀ t ∈ pr.1, rtyOk t) ∧ rtyOk pr.2 ∧ SigRes ctx.prog f pr) := by
  unfold PureVeir.Compiler.sigOf
  refine gt_bind gt_read fun c => ?_
  dsimp only
  split
  · rename_i d hd
    split
    · rename_i b hb
      have hm : ∀ (l : List (Param .impure)), GenTy ctx K D (P ∧ c = ctx)
          (l.mapM fun p => PureVeir.Compiler.sigOf.liftExcept (rtyOf p.type))
          (fun ps => (P ∧ c = ctx) ∧ (∀ t ∈ ps, rtyOk t) ∧
            ps.map Except.ok = l.map fun p => rtyOf p.type) := fun l =>
        gt_mapM2 (R := rtyOk) Except.ok (fun p => rtyOf p.type) l fun p _ =>
          gt_liftExcept _ fun t ht hp => ⟨hp, rtyOf_ok ht, ht.symm⟩
      refine gt_bind (hm _) fun ps => ?_
      exact gt_bind (gt_liftExcept (Q := fun r => ((P ∧ c = ctx) ∧ (∀ t ∈ ps, rtyOk t) ∧
          ps.map Except.ok = d.params.toList.map fun p => rtyOf p.type) ∧ rtyOk r ∧
          rtyOf d.type = .ok r) _
        fun t ht hp => ⟨hp, rtyOf_ok ht, ht⟩) fun r =>
        gt_pure _ fun h => ⟨h.1.1.1, h.1.2.1, h.2.1, Or.inl ⟨d, b, h.1.1.2 ▸ hd, hb,
          mapM_ok_of_map h.1.2.2, h.2.2⟩⟩
    · exact gt_throw _
  · rename_i hd
    split
    · rename_i s hs
      exact gt_pure _ fun h => ⟨h.1, (builtinSig_ok hs).1, (builtinSig_ok hs).2,
        Or.inr (Or.inl ⟨h.2 ▸ hd, hs⟩)⟩
    · rename_i hbn
      split
      · rename_i s hs
        exact gt_pure _ fun h => ⟨h.1, (realSig_ok hs).1, (realSig_ok hs).2,
          Or.inr (Or.inr ⟨h.2 ▸ hd, hbn, hs⟩)⟩
      · exact gt_ite (fun _ => gt_throw _) (fun _ => gt_throw _)

theorem gt_rty {P : Prop} (ty : Lean.Expr) :
    GenTy ctx K D P (PureVeir.Compiler.rty ty) (fun t => P ∧ rtyOk t) := by
  unfold PureVeir.Compiler.rty
  split
  · rename_i t ht
    exact gt_pure _ fun hp => ⟨hp, rtyOf_ok ht⟩
  · exact gt_throw _

theorem gt_litOf {P : Prop} (l : LitValue) (bt : RTy) (hbt : rtyOk bt) :
    GenTy ctx K D P (PureVeir.Compiler.litOf l bt) (fun r => P ∧ (r, bt.mty) ∈ D) := by
  cases l <;> cases bt <;> simp only [PureVeir.Compiler.litOf] <;>
    first
      | exact gt_throw _
      | exact gt_ite (fun _ => gt_boxConst _) (fun _ => gt_throw _)
      | exact gt_constI _ _
      | exact gt_bind (gt_constI _ _) fun c => gt_coerce c _ _ fun _ => hbt
      | skip

theorem gt_addRef {P : Prop} (f : Name) : GenTy ctx K D P (PureVeir.Compiler.addRef f) (fun _ => P) := by
  unfold PureVeir.Compiler.addRef; exact gt_modifyMod _

theorem gt_addClo {P : Prop} (f : Name) : GenTy ctx K D P (PureVeir.Compiler.addClo f) (fun _ => P) := by
  unfold PureVeir.Compiler.addClo; exact gt_modifyMod _

theorem gt_addWidth {P : Prop} (c : Name) (key w : Nat) :
    GenTy ctx K D P (PureVeir.Compiler.addWidth c key w) (fun _ => P) := by
  unfold PureVeir.Compiler.addWidth; exact gt_modifyMod _

/-! ## Applications of a closure -/

theorem gt_genFvarChain {P : Prop} {env : PureVeir.Compiler.Env} (he : EnvOK D env) (f : FVarId)
    (args : Array (Arg .impure)) (bt : RTy) (hbt : rtyOk bt) :
    GenTy ctx K D P (genFvarChain env f args bt) (fun r => P ∧ (r, bt.mty) ∈ D) := by
  unfold genFvarChain
  refine gt_bind (gt_var he f) fun ct => ?_
  rcases ct with ⟨c, t⟩
  refine gt_bind (gt_conseq (gt_coerce (P := P) c t .obj fun _ => trivial) id fun _ _ h => h)
    fun c => ?_
  refine gt_bind (gt_forIn_array (fun c => P ∧ (c, .ptr) ∈ D) _ _ fun a c => ?_) fun c =>
    gt_coerce c _ _ fun _ => hbt
  dsimp only
  exact gt_bind (gt_argAs he _ _ fun _ => trivial) fun x => gt_bind (gt_fresh _) fun r =>
    gt_bind (gt_emit' _ fun h => ⟨fun m hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact h.1.2
      · exact h.2, K.apply1⟩) fun _ => gt_pure _ fun h => ⟨h.1.1.1, h.2 _ rfl⟩

theorem gt_genFvar {P : Prop} {env : PureVeir.Compiler.Env} (he : EnvOK D env) (f : FVarId)
    (args : Array (Arg .impure)) (bt : RTy) (hbt : rtyOk bt) :
    GenTy ctx K D P (genFvar env f args bt) (fun r => P ∧ (r, bt.mty) ∈ D) := by
  intro fs ms a fs' ms' h
  unfold genFvar at h
  rw [K.noN] at h
  exact gt_genFvarChain he f args bt hbt fs ms a fs' ms' h

/-! ## The let values -/

theorem map_zip_snd_mty {α : Type} {l : List α} {ps : List RTy} (h : ps.length = l.length) :
    (l.zip ps).map (fun x => x.2.mty) = ps.map RTy.mty := by
  rw [show (fun x : α × RTy => x.2.mty) = RTy.mty ∘ Prod.snd from rfl, ← List.map_map,
    List.map_snd_zip (by omega)]

theorem gt_genLet {P : Prop} {env : PureVeir.Compiler.Env} (he : EnvOK D env)
    (v : LetValue .impure) (bt : RTy) (hbt : rtyOk bt)
    (hv : ∀ f args i, v = .fap f args i → FapSig ctx.prog f) :
    GenTy ctx K D P (genLet env v bt) (fun r => P ∧ (r, bt.mty) ∈ D) := by
  cases v with
  | lit l => simp only [genLet]; exact gt_litOf l bt hbt
  | erased => cases bt <;> simp [genLet] <;> first | exact gt_boxConst _ | exact gt_constI _ _
  | ctor i args _ =>
    simp only [genLet]
    have body : GenTy ctx K D P (do
        let p ← PureVeir.Compiler.allocObj (ctorBytes i.size i.usize i.ssize) i.cidx i.size
        forIn' [:args.size] PUnit.unit fun k h __s => do
            let a ← PureVeir.Compiler.argAs env args[k] RTy.obj
            PureVeir.Compiler.storeAt a MTy.ptr p (ctorObjOff k)
            pure (ForInStep.yield PUnit.unit)
        PureVeir.Compiler.coerce p RTy.obj bt) (fun r => P ∧ (r, bt.mty) ∈ D) := by
      refine gt_bind (gt_allocObj _ _ _) fun p => gt_bind
        (gt_forIn'_range (fun _ => P ∧ (p, .ptr) ∈ D) _ _ fun k hk s => ?_) fun _ =>
        gt_coerce p _ _ fun _ => hbt
      exact gt_bind (gt_argAs he _ _ fun _ => trivial) fun a => gt_bind (gt_storeAt _ _ _ _) fun _ =>
        gt_pure _ fun h => h.1
    have small : GenTy ctx K D P (match bt with
        | RTy.obj => PureVeir.Compiler.boxConst i.cidx
        | RTy.u w => PureVeir.Compiler.constI w ↑i.cidx) (fun r => P ∧ (r, bt.mty) ∈ D) := by
      cases bt
      · exact gt_boxConst _
      · exact gt_constI _ _
    refine gt_ite (fun _ => gt_throwBind _ _) fun _ => gt_ite (fun _ => small) fun _ => body
  | oproj i x _ =>
    simp only [genLet]
    exact gt_bind (gt_var he x) fun pv => gt_bind (gt_loadAt _ _ _) fun r =>
      gt_conseq (gt_coerce (P := P) r _ _ fun _ => hbt) (fun h => ⟨h.1.1, h.2⟩) fun _ _ h => h
  | uproj i x _ =>
    simp only [genLet]
    exact gt_bind (gt_var he x) fun pv => gt_bind (gt_loadAt _ _ _) fun r =>
      gt_conseq (gt_coerce (P := P) r _ _ fun _ => hbt) (fun h => ⟨h.1.1, h.2⟩) fun _ _ h => h
  | sproj n off x _ =>
    simp only [genLet]
    refine gt_bind (gt_var he x) fun pv => ?_
    cases bt with
    | obj => exact gt_throw _
    | u w =>
      dsimp only
      split
      · exact gt_bind (gt_addWidth _ _ _) fun _ =>
          gt_conseq (gt_loadAt _ _ _) id fun _ _ h => ⟨h.1.1, h.2⟩
      · exact gt_conseq (gt_loadAt _ _ _) id fun _ _ h => ⟨h.1.1, h.2⟩
  | fap f args _ =>
    simp only [genLet]
    refine gt_bind (gt_sigOf f) fun pr => ?_
    refine gt_ite (fun _ => gt_throwBind _ _) fun hlen => ?_
    have hlen' : pr.1.length = args.toList.length := by simpa using hlen
    have hfs : FapSig ctx.prog f := hv f args _ rfl
    refine gt_bind (gt_mapM2 (R := fun m => m ∈ D) (·.2) (fun x : Arg .impure × RTy => x.2.mty) _
      fun x hx => ?_) fun vs => ?_
    · exact gt_bind (gt_argAs he _ _ fun h => h.2.1 _ (List.of_mem_zip hx).2) fun a =>
        gt_pure _ fun h => ⟨h.1, h.2, rfl⟩
    · exact gt_bind (gt_addRef _) fun _ => gt_bind (gt_fresh _) fun x =>
        gt_bind (gt_emit' _ fun h => ⟨h.2.1, by
          show K.C _ (vs.map (·.2))
          rw [h.2.2, map_zip_snd_mty hlen']; exact K.fap f pr hfs h.1.2.2.2⟩) fun _ =>
        gt_conseq (gt_coerce (P := P) x _ _ fun _ => hbt) (fun h => ⟨h.1.1.1, h.2 _ rfl⟩)
          fun _ _ h => h
  | pap f args _ =>
    simp only [genLet]
    refine gt_bind (gt_sigOf f) fun pr => ?_
    refine gt_ite (fun _ => gt_throwBind _ _) fun _ => ?_
    refine gt_bind (gt_addRef _) fun _ => gt_bind (gt_addClo _) fun _ =>
      gt_bind (gt_allocObj _ _ _) fun p => gt_bind (gt_fresh _) fun fn =>
      gt_bind (gt_emit' _ fun _ => trivial) fun _ => gt_bind (gt_storeAt _ _ _ _) fun _ =>
      gt_bind (gt_constI _ _) fun c1 => gt_bind (gt_storeAt _ _ _ _) fun _ =>
      gt_bind (gt_constI _ _) fun c2 => gt_bind (gt_storeAt _ _ _ _) fun _ => ?_
    refine gt_bind (gt_conseq (gt_forIn'_range (fun _ => P ∧ (p, .ptr) ∈ D) _ _ fun k hk s => ?_)
      (fun h => ⟨h.1.1.1.1.1, h.1.1.1.2⟩) fun _ _ h => h) fun _ => gt_coerce p _ _ fun _ => hbt
    exact gt_bind (gt_argAs he _ _ fun _ => trivial) fun a => gt_bind (gt_storeAt _ _ _ _) fun _ =>
      gt_pure _ fun h => h.1
  | fvar f args =>
    simp only [genLet]
    exact gt_genFvar he f args bt hbt
  | _ => simp only [genLet]; exact gt_throw _

/-! ## Generators of blocks -/

/-- The registers a block declares: its arguments and the results of its operations. -/
def blockDefs (b : MBlock) : Defs := b.args ++ opsDefs b.ops.toList

variable {R : MTy}

theorem close_unique {fs : FnState} {n1 n2 : List MOp} {t1 t2 : MTerm} {m1 m2 : List MBlock}
    (h : fs.blocks.push (closeBlock fs n1 t1) ++ m1.toArray =
      fs.blocks.push (closeBlock fs n2 t2) ++ m2.toArray) : n1 = n2 ∧ t1 = t2 ∧ m1 = m2 := by
  have h1 := congrArg Array.toList h
  simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append,
    List.toList_toArray] at h1
  have h2 := List.append_cancel_left h1
  simp only [List.cons.injEq, closeBlock, MBlock.mk.injEq] at h2
  obtain ⟨⟨-, -, hops, ht⟩, hm⟩ := h2
  refine ⟨?_, ht, hm⟩
  have := Array.append_right_inj _ |>.mp hops
  simpa using congrArg Array.toList this

theorem gtc_struct (T : MTy → TypeAttr) (call : CallOracle) {g : GenM Unit}
    (h : CTriple ctx T call g (fun _ _ _ _ => False) (fun _ _ => True)) :
    ∀ fs ms fs' ms', g ctx fs ms = .ok (((), fs'), ms') →
      ∃ (new : List MOp) (term : MTerm) (more : List MBlock), fs'.blocks = fs.blocks.push (closeBlock fs new term) ++ more.toArray := by
  intro fs ms fs' ms' hr
  obtain ⟨-, new, term, more, e, -⟩ := h fs ms fs' ms' hr
  exact ⟨new, term, more, e⟩

/-- A premise `X` of a straight generator. -/
theorem gt_assume {α : Type} {P X : Prop} {Q : α → Prop} {g : GenM α} (hs : GenStraight ctx g)
    (h : X → GenTy ctx K D P g Q) : GenTy ctx K D (P ∧ X) g Q := by
  intro fs ms a fs' ms' hr
  obtain ⟨-, -, -, -, new, e⟩ := hs fs ms a fs' ms' hr
  refine ⟨new, e, fun hp hd => ?_⟩
  obtain ⟨new', e', k⟩ := h hp.2 fs ms a fs' ms' hr
  have : new = new' := by
    have := (Array.append_right_inj _).mp (e.symm.trans e')
    simpa using congrArg Array.toList this
  subst this
  exact k hp.1 hd

/-! ## Representation types and environments of parameters -/

theorem mapM_rtyOf_ok : ∀ {l : List (Param .impure)} {ps : List RTy},
    l.mapM (fun p => rtyOf p.type) = .ok ps → ∀ t ∈ ps, rtyOk t
  | [], ps, h => by
    simp only [List.mapM_nil] at h
    cases h; simp
  | p :: l, ps, h => by
    rw [List.mapM_cons] at h
    match hp : rtyOf p.type with
    | .error e => rw [hp] at h; cases h
    | .ok t =>
      rw [hp] at h
      match hl : l.mapM (fun p => rtyOf p.type) with
      | .error e => rw [hl] at h; cases h
      | .ok ts =>
        rw [hl] at h
        cases h
        intro t' ht'
        simp only [List.mem_cons] at ht'
        rcases ht' with rfl | ht'
        · exact rtyOf_ok hp
        · exact mapM_rtyOf_ok hl t' ht'

theorem envOK_foldl {D : Defs} :
    ∀ (L : List (Param .impure × (String × RTy))) (m : Std.HashMap FVarId (String × RTy)),
      (∀ (x : FVarId) (v : String) (t : RTy), m[x]? = some (v, t) → (v, t.mty) ∈ D) →
      (∀ q ∈ L, (q.2.1, q.2.2.mty) ∈ D) →
      ∀ (x : FVarId) (v : String) (t : RTy),
        (L.foldl (fun m (p, v) => m.insert p.fvarId v) m)[x]? = some (v, t) → (v, t.mty) ∈ D
  | [], m, hm, _ => hm
  | q :: L, m, hm, hL => by
    rcases q with ⟨p, pv⟩
    simp only [List.foldl_cons]
    refine envOK_foldl L _ (fun x v t hx => ?_) fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')
    rw [Std.HashMap.getElem?_insert] at hx
    split at hx
    · cases hx; exact hL ⟨p, _⟩ List.mem_cons_self
    · exact hm x v t hx

theorem mem_zip_mty {names : List String} {ps : List RTy} {a : String} {t : RTy}
    (h : (a, t) ∈ names.zip ps) : (a, t.mty) ∈ names.zip (ps.map RTy.mty) := by
  rw [List.zip_map_right]
  exact List.mem_map.mpr ⟨(a, t), h, rfl⟩

/-! ## Running a function body -/

theorem runFn_run {ctx : FnCtx} {ms : ModState} {params : List MArg} {g : GenM Unit}
    {blocks : List MBlock} {ms' : ModState} (h : runFn ctx ms params g = .ok (blocks, ms')) :
    ∃ fs, g ctx { curArgs := params } ms = .ok (((), fs), ms') ∧ blocks = fs.blocks.toList := by
  unfold runFn at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i v hv
  obtain ⟨⟨u, fs⟩, ms1⟩ := v
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨fs, hv, rfl⟩

theorem envOK_foldl' {D : Defs} :
    ∀ (L : List (Param .impure × (String × RTy))) (m : Std.HashMap FVarId (String × RTy)),
      (∀ (x : FVarId) (v : String) (t : RTy), m[x]? = some (v, t) → (v, t.mty) ∈ D) →
      (∀ q ∈ L, (q.2.1, q.2.2.mty) ∈ D) →
      ∀ (x : FVarId) (v : String) (t : RTy),
        (L.foldl (fun m x => m.insert x.1.fvarId x.2) m)[x]? = some (v, t) → (v, t.mty) ∈ D
  | [], m, hm, _ => hm
  | q :: L, m, hm, hL => by
    simp only [List.foldl_cons]
    refine envOK_foldl' L _ (fun x v t hx => ?_) fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')
    rw [Std.HashMap.getElem?_insert] at hx
    split at hx
    · have e := Option.some.inj hx
      have h := hL q List.mem_cons_self
      rw [e] at h; exact h
    · exact hm x v t hx

/-- The environment of parameters bound to the registers `names` with the types `ps`. -/
theorem envOK_params {D : Defs} {ps : List RTy} {names : List String} {params : List (Param .impure)}
    (h : names.zip (ps.map RTy.mty) ⊆ D) :
    EnvOK D ({ vars := List.foldl (fun m x => m.insert x.1.fvarId x.2) ∅ (params.zip (names.zip ps)) } : PureVeir.Compiler.Env) := by
  intro x v t hx
  refine envOK_foldl' _ ∅ (fun x v t h => by simp at h) (fun q hq => h ?_) x v t hx
  exact mem_zip_mty (List.of_mem_zip hq).2

end Middle.RtHandlers.TypedGen
