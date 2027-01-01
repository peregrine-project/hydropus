import PureVeir.Proof.Gate.TextOk
import PureVeir.Compiler.Used

/-!
# The names that the generated text calls

`TyF` (`PureVeir/Proof/Gate`) gives a signature to each callee, and says nothing of the functions whose address is taken. `AQ P` is the weaker and simpler
invariant that is wanted here: each operation that the generator emits satisfies `P`. It needs no environment and no types.

* `AQ`: the rules of the generation monad.
* `RefOK N Pg Cs Bs`: `N` holds of the functions of the run-time, the declarations of the program, the builtins of `Bs`, and the companions of the closures of `Cs`.
* `genCode_refs`, `compileDecl_refs`: **a compiled declaration names only such functions**, and it has only a `plainOp` for each operation.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain (TEnv LetOK)
open PureVeir.Proof.RcMain.Live.Bor (initK)
open PureVeir.Proof.RcMain.Live.Reu (Sp OSyn)

namespace Middle.Inline.Accept

variable {P : MOp → Prop} {ctx : FnCtx} {α β : Type}

/-! ## The rules -/

/-- Each operation of the state satisfies `P`. -/
def StP (P : MOp → Prop) (fs : FnState) : Prop :=
  (∀ b ∈ fs.blocks.toList, ∀ o ∈ b.ops.toList, P o) ∧ ∀ o ∈ fs.ops.toList, P o

/-- The generator emits only operations with `P`. -/
def AQ (P : MOp → Prop) (ctx : FnCtx) (g : GenM α) : Prop :=
  ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → StP P fs → StP P fs'

theorem AQ.pure (a : α) : AQ P ctx (Pure.pure a : GenM α) := by
  intro fs ms b fs' ms' hr h
  rw [pure_run] at hr; cases hr; exact h

theorem AQ.bind {g : GenM α} {k : α → GenM β} (hg : AQ P ctx g) (hk : ∀ a, AQ P ctx (k a)) : AQ P ctx (g >>= k) := by
  intro fs ms b fs' ms' hr h
  obtain ⟨a, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  exact hk a _ _ _ _ _ h2 (hg _ _ _ _ _ h1 h)

theorem AQ.throw (e : CompileError) : AQ P ctx (throw e : GenM α) := by
  intro fs ms b fs' ms' hr; cases hr

theorem AQ.read : AQ P ctx (MonadReader.read : GenM FnCtx) := by
  intro fs ms b fs' ms' hr h; cases hr; exact h

theorem AQ.bindRead {f : FnCtx → GenM α} (h : AQ P ctx (f ctx)) : AQ P ctx ((MonadReader.read : GenM FnCtx) >>= f) :=
  fun fs ms b fs' ms' hr hs => h fs ms b fs' ms' hr hs

theorem AQ.of_run_eq {g g' : GenM α} (he : g ctx = g' ctx) (h : AQ P ctx g') : AQ P ctx g := by
  unfold AQ; rw [he]; exact h

theorem AQ.fresh (p : String) : AQ P ctx (PureVeir.Compiler.fresh p) := by
  intro fs ms b fs' ms' hr h; cases hr; exact h

theorem AQ.modifyMod (f : ModState → ModState) : AQ P ctx (modifyThe ModState f : GenM Unit) := by
  intro fs ms b fs' ms' hr h; cases hr; exact h

theorem AQ.emit {o : MOp} (ho : P o) : AQ P ctx (PureVeir.Compiler.emit o) := by
  intro fs ms b fs' ms' hr h
  cases hr
  refine ⟨h.1, fun x hx => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h.2 x hx
  · exact ho

theorem AQ.terminate (t : MTerm) : AQ P ctx (PureVeir.Compiler.terminate t) := by
  intro fs ms b fs' ms' hr h
  cases hr
  refine ⟨fun x hx => ?_, fun o ho => by simp at ho⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h.1 x hx
  · exact h.2

theorem AQ.startBlock (l : String) (args : List MArg) : AQ P ctx (PureVeir.Compiler.startBlock l args) := by
  intro fs ms b fs' ms' hr h
  cases hr
  exact ⟨h.1, fun o ho => by simp at ho⟩

theorem AQ.mapM {f : α → GenM β} : ∀ l : List α, (∀ a ∈ l, AQ P ctx (f a)) → AQ P ctx (l.mapM f)
  | [], _ => by rw [List.mapM_nil]; exact AQ.pure _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun _ => (AQ.mapM l fun c hc => h c (by simp [hc])).bind fun _ => AQ.pure _

theorem AQ.forL {f : α → β → GenM (ForInStep β)} : ∀ (l : List α) (b : β), (∀ a ∈ l, ∀ b, AQ P ctx (f a b)) → AQ P ctx (forIn l b f)
  | [], _, _ => by rw [List.forIn_nil]; exact AQ.pure _
  | a :: l, b, h => by
    rw [List.forIn_cons]
    refine (h a (by simp) b).bind fun r => ?_
    cases r with
    | done b => exact AQ.pure _
    | yield b => exact AQ.forL l b fun c hc => h c (by simp [hc])

theorem AQ.forL' : ∀ (l : List α) (b : β) (f : (a : α) → a ∈ l → β → GenM (ForInStep β)), (∀ a h b, AQ P ctx (f a h b)) →
    AQ P ctx (forIn' l b f)
  | [], _, _, _ => by rw [List.forIn'_nil]; exact AQ.pure _
  | a :: l, b, f, h => by
    rw [List.forIn'_cons]
    refine (h a _ b).bind fun r => ?_
    cases r with
    | done b => exact AQ.pure _
    | yield b => exact AQ.forL' l b _ fun c hc => h c _

theorem AQ.forRange {n : Nat} (b : β) {f : (k : Nat) → k ∈ [0:n] → β → GenM (ForInStep β)} (h : ∀ k hk b, AQ P ctx (f k hk b)) :
    AQ P ctx (forIn' [0:n] b f) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact AQ.forL' _ _ _ fun k hk b => h k _ b

theorem AQ.forRangeN {n : Nat} (b : β) {f : Nat → β → GenM (ForInStep β)} (h : ∀ k b, AQ P ctx (f k b)) :
    AQ P ctx (forIn [0:n] b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact AQ.forL _ _ fun k _ b => h k b

/-- The steps of the monad, and `split` at a choice; it leaves the operations. -/
macro "aq" : tactic => `(tactic| repeat' first
  | with_reducible exact AQ.pure _ | exact AQ.throw _ | exact AQ.read | exact AQ.fresh _ | exact AQ.terminate _ | exact AQ.startBlock _ _
  | exact AQ.modifyMod _ | assumption
  | refine AQ.bind ?_ fun _ => ?_ | refine AQ.emit ?_ | refine AQ.mapM _ fun _ _ => ?_ | refine AQ.forRange _ fun _ _ _ => ?_
  | refine AQ.forRangeN _ fun _ _ => ?_ | dsimp only | split)

/-! ## The generator -/

/-- The operation is not one of the four that only `pg_apply_1` and the number functions have. -/
def plainOp : MOp → Bool
  | .const .. => true
  | .binop .. => true
  | .icmp .. => true
  | .cast .. => true
  | .gep .. => true
  | .gepDyn .. => false
  | .load .. => true
  | .store .. => true
  | .call .. => true
  | .callInd .. => false
  | .addressof .. => true
  | .alloca .. => false
  | .memcpy .. => false

/-- The operation names only functions with `N`; with `pl` it is a `plainOp`. -/
def Rf (pl : Bool) (N : String → Prop) (o : MOp) : Prop := (pl = true → plainOp o = true) ∧ ∀ s ∈ o.refs, N s

variable {N : String → Prop} {pl : Bool}

theorem Rf.none {o : MOp} (h : o.refs = List.nil) (hp : plainOp o = true := by rfl) : Rf pl N o :=
  ⟨fun _ => hp, by rw [h]; exact fun _ h => by cases h⟩

theorem Rf.call {r : String} {t : MTy} {f : String} {as : List MArg} (h : N f) : Rf pl N (.call r t f as) :=
  ⟨fun _ => rfl, fun s hs => by simp only [MOp.refs, List.mem_singleton] at hs; exact hs ▸ h⟩

theorem Rf.addr {r f : String} (h : N f) : Rf pl N (.addressof r f) :=
  ⟨fun _ => rfl, fun s hs => by simp only [MOp.refs, List.mem_singleton] at hs; exact hs ▸ h⟩

/-- The function has only such operations. -/
def plainFn (fn : MFunc) : Bool := fn.blocks.all fun b => b.ops.toList.all plainOp

/-- Each operation of the function satisfies `Rf`. -/
def FnRf (pl : Bool) (N : String → Prop) (fn : MFunc) : Prop := ∀ b ∈ fn.blocks, ∀ o ∈ b.ops.toList, Rf pl N o

theorem aq_constI (w : Nat) (v : Int) : AQ (Rf pl N) ctx (constI w v) := by
  unfold constI; aq; exact Rf.none rfl

theorem aq_boxConst (k : Nat) : AQ (Rf pl N) ctx (boxConst k) := by
  unfold boxConst; aq <;> exact Rf.none rfl

theorem aq_at (p : String) (off : Nat) : AQ (Rf pl N) ctx (at_ p off) := by
  unfold at_; aq; exact Rf.none rfl

theorem aq_storeAt (v : String) (ty : MTy) (p : String) (off : Nat) : AQ (Rf pl N) ctx (storeAt v ty p off) := by
  unfold storeAt; exact (aq_at _ _).bind fun _ => AQ.emit (Rf.none rfl)

theorem aq_loadAt (ty : MTy) (p : String) (off : Nat) : AQ (Rf pl N) ctx (loadAt ty p off) := by
  unfold loadAt; refine (aq_at _ _).bind fun _ => ?_; aq; exact Rf.none rfl

theorem aq_allocObj (hN : N "pg_alloc") (b t o : Nat) : AQ (Rf pl N) ctx (allocObj b t o) := by
  unfold allocObj
  refine (aq_constI _ _).bind fun _ => (AQ.fresh _).bind fun _ => (AQ.emit (Rf.call hN)).bind fun _ => (aq_constI _ _).bind fun _ =>
    (AQ.emit (Rf.none rfl)).bind fun _ => AQ.pure _

theorem aq_coerce (hN : N "pg_alloc") (v : String) (s d : RTy) : AQ (Rf pl N) ctx (coerce v s d) := by
  unfold coerce
  aq
  all_goals first | exact Rf.call hN | exact Rf.none rfl

theorem aq_var (env : PureVeir.Compiler.Env) (x : FVarId) : AQ P ctx (env.var x) := by
  unfold PureVeir.Compiler.Env.var; split
  · exact AQ.pure _
  · exact AQ.throw _

theorem aq_argOf (env : PureVeir.Compiler.Env) (a : Arg .impure) : AQ (Rf pl N) ctx (argOf env a) := by
  unfold argOf
  split
  · exact aq_var _ _
  · exact (aq_boxConst _).bind fun _ => AQ.pure _

theorem aq_argAs (hN : N "pg_alloc") (env : PureVeir.Compiler.Env) (a : Arg .impure) (t : RTy) : AQ (Rf pl N) ctx (argAs env a t) := by
  unfold argAs
  exact (aq_argOf _ _).bind fun _ => aq_coerce hN _ _ _

theorem aq_rty (t : Expr) : AQ P ctx (rty t) := by unfold rty; aq

theorem aq_lift {γ : Type} (x : Except CompileError γ) : AQ P ctx (sigOf.liftExcept x) := by
  cases x
  · exact AQ.throw _
  · exact AQ.pure _

theorem aq_sigOf (f : Name) : AQ P ctx (sigOf f) := by
  unfold sigOf
  aq
  all_goals first | exact aq_lift _ | exact AQ.throw _

theorem aq_litOf (hN : N "pg_alloc") (l : LitValue) (t : RTy) : AQ (Rf pl N) ctx (litOf l t) := by
  unfold litOf
  aq
  all_goals first | exact Rf.none rfl | exact aq_coerce hN _ _ _

/-- What the names of the program must give. -/
structure RefOK (N : String → Prop) (Pg : IProg) (Cs Bs : List Name) : Prop where
  rt : N "pg_alloc" ∧ N "pg_inc" ∧ N "pg_dec" ∧ N "pg_apply_1"
  sig : ∀ f fd ps rt, SigT Pg f fd ps rt → N (mangle (nameStr f))
  prim : ∀ f ∈ Bs, N (mangle (nameStr f))
  clo : ∀ g ∈ Cs, N (mangle (nameStr g) ++ "._clo")

variable {Pg : IProg} {Cs Bs : List Name}

theorem aq_fap (hN : N "pg_alloc") (env : PureVeir.Compiler.Env) {f : Name} (hf : N (mangle (nameStr f))) (args : Array (Arg .impure)) (bt : RTy) :
    AQ (Rf pl N) ctx (genLet env (.fap f args) bt) := by
  simp only [genLet]
  refine (aq_sigOf f).bind fun a => ?_
  aq
  all_goals first | exact Rf.call hf | exact aq_argOf _ _| exact aq_coerce hN _ _ _

theorem aq_genLet (hR : RefOK N Pg Cs Bs) (env : PureVeir.Compiler.Env) {pf : Name → Option (List Bool)} {Γ : TEnv} {v : LetValue .impure}
    {t : RTy} (h : LetOK Pg pf Cs Bs Γ v t) (hA : ctx.applyN = false) : AQ (Rf pl N) ctx (genLet env v t) := by
  have hN := hR.rt.1
  have a1 := @aq_argAs ctx N pl hN; have a2 := @aq_coerce ctx N pl hN; have a3 := @aq_var (Rf pl N) ctx; have a4 := @aq_allocObj ctx N pl hN
  have a5 := @aq_storeAt ctx N pl; have a6 := @aq_loadAt ctx N pl; have a7 := @aq_boxConst ctx N pl; have a8 := @aq_constI ctx N pl
  cases h with
  | oproj i x _ => simp only [genLet]; exact (a3 _ _).bind fun _ => (a6 _ _ _).bind fun _ => a2 _ _ _
  | ctor ci args xs _ _ _ _ _ _ _ _ =>
    simp only [genLet]; aq
    all_goals first | exact a7 _ | exact a8 _ _ | exact aq_argOf _ _ | exact aq_at _ _ | exact a2 _ _ _ | exact Rf.none rfl | exact Rf.call hN
  | ctor0 ci args _ _ _ _ _ =>
    simp only [genLet]; aq
    all_goals first | exact a7 _ | exact a8 _ _ | exact aq_argOf _ _ | exact aq_at _ _ | exact a2 _ _ _ | exact Rf.none rfl | exact Rf.call hN
  | erased => exact a7 0
  | lit n _ => simp only [genLet]; exact aq_litOf hN _ _
  | slit l n w _ => simp only [genLet]; exact aq_litOf hN _ _
  | call f args xs fd ps fl _ _ hs _ _ _ _ => exact aq_fap hN env (hR.sig _ _ _ _ hs) args _
  | prim f args xs ps rt _ _ _ hb _ _ => exact aq_fap hN env (hR.prim _ hb) args _
  | pap g args xs fd ps _ _ hg _ _ =>
    simp only [genLet]
    refine (aq_sigOf g).bind fun a => ?_
    aq
    all_goals first | exact aq_argOf _ _ | exact aq_at _ _ | exact a2 _ _ _ |exact Rf.none rfl | exact Rf.call hN | exact Rf.addr (hR.clo g hg)
  | app h x _ _ =>
    refine AQ.of_run_eq (genLet_fvar hA env h #[.fvar x]) ?_
    refine (a3 _ _).bind fun a => (a2 _ _ _).bind fun c => (AQ.forL _ _ fun a _ b => ?_).bind fun _ => a2 _ _ _
    exact (a1 _ _ _).bind fun _ => (AQ.fresh _).bind fun _ => (AQ.emit (Rf.call hR.rt.2.2.2)).bind fun _ => AQ.pure _

theorem aq_objTag (p : String) : AQ (Rf pl N) ctx (objTag p) := by
  unfold objTag; aq <;> exact Rf.none rfl

theorem aq_plan (cs : Cases .impure) (j : Nat) (h : j ∈ [:cs.alts.size]) (s : PlanSt) : AQ P ctx (planBody cs j h s) := by
  unfold planBody; aq

theorem aq_casesTail {gen : Code .impure → GenM Unit} {cs : Cases .impure} (hg : ∀ a ∈ cs.alts.toList, AQ P ctx (gen a.getCode)) (tag : String)
    (w : Nat) : AQ P ctx (casesTail gen cs tag w) := by
  unfold casesTail
  refine (AQ.forRange _ fun k hk s => aq_plan cs k hk s).bind fun s => (AQ.fresh _).bind fun ld => (AQ.terminate _).bind fun _ => AQ.bind ?_ fun _ =>
    (AQ.startBlock _ _).bind fun _ => ?_
  · rw [← Array.forIn_toList]
    refine AQ.forL _ _ fun a _ b => ?_
    unfold altStep
    refine (AQ.startBlock _ _).bind fun _ => ?_
    split
    · exact (hg _ (by simp)).bind fun _ => AQ.pure _
    · exact AQ.pure _
  · split
    · split
      · exact hg _ (by simp)
      · exact AQ.pure _
    · exact AQ.terminate _

theorem aq_inc (hR : RefOK N Pg Cs Bs) (env : PureVeir.Compiler.Env) {x : FVarId} {n : Nat} {cc pp : Bool} {k : Code .impure}
    {h : Purity.impure = .impure} (hk : AQ (Rf pl N) ctx (genCode env k)) : AQ (Rf pl N) ctx (genCode env (.inc x n cc pp k h)) := by
  rw [genCode]
  refine (aq_var _ _).bind fun a => ?_
  aq
  all_goals first | exact Rf.none rfl | exact Rf.call hR.rt.2.1

theorem aq_dec (hR : RefOK N Pg Cs Bs) (env : PureVeir.Compiler.Env) {x : FVarId} {n : Nat} {cc pp : Bool} {o : Option Nat} {k : Code .impure}
    {h : Purity.impure = .impure} (hk : AQ (Rf pl N) ctx (genCode env k)) : AQ (Rf pl N) ctx (genCode env (.dec x n cc pp o k h)) := by
  rw [genCode]
  refine (aq_var _ _).bind fun a => ?_
  aq
  all_goals exact Rf.call hR.rt.2.2.1

theorem aq_let (hl : ctx.loop = none) {env : PureVeir.Compiler.Env} {d : LetDecl .impure} {k : Code .impure} {t : RTy} (ht : rtyOf d.type = .ok t)
    (hv : AQ P ctx (genLet env d.value t)) (hk : ∀ env', AQ P ctx (genCode env' k)) : AQ P ctx (genCode env (.let d k)) := by
  rw [genCode]
  refine AQ.bindRead ?_
  simp only [hl]
  split
  · rename_i heq; simp at heq
  · simp only [rty, ht, pure_bind]
    refine hv.bind fun r => ?_
    split <;> exact hk _

theorem aq_initK (hR : RefOK N Pg Cs Bs) {v : LetValue .impure} {y : FVarId} {k : Code .impure}
    (hk : ∀ env, AQ (Rf pl N) ctx (genCode env k)) (env : PureVeir.Compiler.Env) : AQ (Rf pl N) ctx (genCode env (initK v y k)) := by
  unfold initK
  split
  · exact aq_inc hR env (hk env)
  · exact hk env

/-- **The generator names only functions of the run-time and of the program**, on code that passes the ownership check. -/
theorem genCode_refs (hR : RefOK N Pg Cs Bs) (hA : ctx.applyN = false) (hl : ctx.loop = none) {F : Name → List Bool} {sp : Name → Option Sp}
    {Y : List FVarId} {K : RcMain.Live.Reu.JCtx} {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat} {c : Code .impure}
    (h : OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ c) : ∀ env : PureVeir.Compiler.Env, AQ (Rf pl N) ctx (genCode env c) := by
  have hN := hR.rt.1
  induction h with
  | ret K Γ V Z σ δ x _ =>
    intro env
    rw [genCode]
    refine (aq_var _ _).bind fun a => AQ.bindRead ?_
    exact (aq_coerce hN _ _ _).bind fun _ => AQ.terminate _
  | inc K Γ O V W Z σ δ x N cc pp k hh _ _ _ _ _ ih => exact fun env => aq_inc hR env (ih env)
  | dec K Γ O O' V W Z σ δ x N cc pp o k hh _ _ _ ih => exact fun env => aq_dec hR env (ih env)
  | decTok K Γ O V W W' Z σ δ x n cc pp o k hh _ _ _ ih => exact fun env => aq_dec hR env (ih env)
  | «let» K Γ O V O' V' W Z σ δ a d k t _ hv ht _ _ _ _ _ _ _ _ ih =>
    exact fun env => aq_let hl ht (aq_genLet hR env hv hA) (aq_initK hR ih)
  | reset K Γ O V O' zs W Z σ δ n M d k f x fd hv _ hs ht _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact fun env => aq_let hl ht (by rw [hv]; exact aq_fap hN env (hR.sig _ _ _ _ hs) _ _) ih
  | reuse K Γ O V O' ys W W' Z σ δ tg n d k f args w fd ps hv _ hs _ _ _ ht _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact fun env => aq_let hl ht (by rw [hv]; exact aq_fap hN env (hR.sig _ _ _ _ hs) _ _) ih
  | casesO K Γ O V W Z σ δ cs _ _ _ _ ih =>
    intro env
    rw [genCode_cases]
    refine (aq_var _ _).bind fun a => ?_
    split
    · exact aq_casesTail (fun a ha => ih a ha env) _ _
    · exact (aq_objTag _).bind fun t => aq_casesTail (fun a ha => ih a ha env) _ _
  | casesS K Γ O V W Z σ δ cs w _ _ _ ih =>
    intro env
    rw [genCode_cases]
    refine (aq_var _ _).bind fun a => ?_
    split
    · exact aq_casesTail (fun a ha => ih a ha env) _ _
    · exact (aq_objTag _).bind fun t => aq_casesTail (fun a ha => ih a ha env) _ _
  | jp K Γ O V own W Wj Z σ δ c d k ps _ _ _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro env
    rw [genCode]
    exact (AQ.fresh _).bind fun l => (AQ.mapM _ fun p _ => aq_rty _).bind fun ps => (ihk _).bind fun _ =>
      (AQ.mapM _ fun p _ => AQ.fresh _).bind fun names => (AQ.startBlock _ _).bind fun _ => ihb _
  | jmp K Γ O V W Z σ δ j args xs _ _ _ _ _ =>
    intro env
    rw [genCode]
    split
    · split
      · exact (AQ.throw _).bind fun _ => (AQ.mapM _ fun p _ => (aq_argAs hN _ _ _).bind fun _ => AQ.pure _).bind fun _ => AQ.terminate _
      · exact (AQ.mapM _ fun p _ => (aq_argAs hN _ _ _).bind fun _ => AQ.pure _).bind fun _ => AQ.terminate _
    · exact AQ.throw _

/-- **A compiled declaration names only functions of the run-time and of the program.** -/
theorem compileDecl_refs (hR : RefOK N Pg Cs Bs) {Q : IProg} {F : Name → List Bool} {sp : Name → Option Sp} {d : Decl .impure} {b : Code .impure}
    (hb : d.value = .code b) (hs : hasSelfTail d.name b = false) {Y : List FVarId} {K : RcMain.Live.Reu.JCtx} {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)}
    {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat} (h : OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ b) {ms ms' : ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl Q ms d = .ok (fn, ms')) : FnRf pl N fn := by
  unfold PureVeir.Compiler.compileDecl at hc
  simp only [hb, hs, Bool.false_eq_true, ite_false, runFn] at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  split at hc
  · cases hc
  split at hc
  · cases hc
  rename_i r heq
  cases hc
  split at heq
  · cases heq
  rename_i r' hrun
  cases heq
  obtain ⟨⟨u, fs'⟩, ms1⟩ := r'
  have h1 := ((AQ.mapM _ fun p _ => AQ.fresh _).bind fun names => genCode_refs (pl := pl) hR rfl rfl h _) _ _ _ _ _ hrun
    ⟨fun b hb => by simp at hb, fun o ho => by simp at ho⟩
  exact h1.1

end Middle.Inline.Accept
