import LcnfProof.PassBN.WAssemble
import LcnfProof.PassBN.Prog
import LcnfProof.PassB5.Input

/-!
# The callee signatures of pass B's output

Every call `fap f` and partial application `pap f` in the body of a declaration of pass B's output
has, in the program `IProg.ofDeclsP (wrapDs ds)`, the signature that `chk` asks for (`sigOK`).
The callees are: the globals of constants (no parameters), the builtins of `goodW` (their builtin
signatures, or their wrappers for a `pap`), `boxName` (one parameter), the constructor wrappers
(the constructor's arity), and the lifted globals of `λ`s and fixpoints (their free variables and
one argument).

The invariant `InvC` of the compilation monad is relative to a fixed final declaration list `D`:
a run whose final declarations are all in `D` keeps "every declaration is `mkDecl f ps b` with
`sigOK (IProg.ofDeclsP (wrapDs D)) (wrapC b)`". The facts about `D` that the compiled code needs
(the names of `wrapDs D` distinct, `wcheck`, the global `boxName`, the constructor wrappers and the
globals of the reachable constants) are the hypotheses `GlobD` and `GlobP`, discharged for pass B's
output at the end.

Counterpart: none in CertiRocq (its Clight is typed by construction of the generator).
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB.Callee

open LcnfProof.PassB.N.WfB.Asm (sigL sigOK)

/-! ## The final program -/

/-- The program of pass B's declarations `D`, with the wrappers. -/
abbrev PgD (D : Array (Decl .impure)) : PureVeir.Impure.IProg := IProg.ofDeclsP (wrapDs D)

/-- `D` has a declaration `mkDecl f ps b` with `n` parameters. -/
def InD (D : Array (Decl .impure)) (f : Name) (n : Nat) : Prop :=
  ∃ ps b, mkDecl f ps b ∈ D.toList ∧ ps.length = n

/-- A context keeps the callee signatures in the final program. -/
def CtxC (D : Array (Decl .impure)) (c : Ctx) : Prop :=
  ∀ k, sigOK (PgD D) (wrapC k) → sigOK (PgD D) (wrapC (c k))

theorem CtxC.id {D : Array (Decl .impure)} : CtxC D _root_.id := fun _ h => h

theorem CtxC.comp {D : Array (Decl .impure)} {c c' : Ctx} (h : CtxC D c) (h' : CtxC D c') :
    CtxC D (c ∘ c') := fun k hk => h _ (h' k hk)

/-- The declarations of a state: `mkDecl f ps b` with the callee signatures. -/
def StC (D : Array (Decl .impure)) (st : St) : Prop :=
  ∀ d ∈ st.decls.toList, ∃ f ps b, d = mkDecl f ps b ∧ sigOK (PgD D) (wrapC b)

/-- The declarations of a state are in `D`. -/
def Sub (D : Array (Decl .impure)) (st : St) : Prop := ∀ d ∈ st.decls.toList, d ∈ D.toList

/-! ## The invariant of an action -/

/-- A run of `x` extends the state; if its final declarations are in `D` and `H` holds, it keeps
`StC D` and its result satisfies `Q`. -/
structure InvC {α : Type} (lenv : GlobalDeclarations) (D : Array (Decl .impure)) (H : Prop)
    (Q : α → Prop) (x : M α) : Prop where
  le : ∀ st a st', runM x lenv st = .ok (a, st') → St.Le st st'
  run : ∀ st a st', runM x lenv st = .ok (a, st') → Sub D st' → H → StC D st → StC D st' ∧ Q a

variable {lenv : GlobalDeclarations} {D : Array (Decl .impure)} {H : Prop}

theorem InvC.bind {α β : Type} {Q : α → Prop} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : InvC lenv D H Q x) (hf : ∀ a, InvC lenv D (H ∧ Q a) R (f a)) :
    InvC lenv D H R (x >>= f) := by
  refine ⟨fun st b st'' h => ?_, fun st b st'' h hs hH hst => ?_⟩
  · obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
    exact (hx.le _ _ _ h1).trans ((hf a).le _ _ _ h2)
  obtain ⟨a, st', h1, h2⟩ := runM_bind_ok.mp h
  have hle := (hf a).le _ _ _ h2
  have hs' : Sub D st' := fun d hd => hs d (hle.mem_decls hd)
  obtain ⟨hst', ha⟩ := hx.run _ _ _ h1 hs' hH hst
  exact (hf a).run _ _ _ h2 hs ⟨hH, ha⟩ hst'

theorem InvC.pure {α : Type} {Q : α → Prop} {a : α} (h : H → Q a) :
    InvC lenv D H Q (Pure.pure a : M α) := by
  refine ⟨(Mono.pure a).le lenv, fun st b st' hr _ hH hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := runM_pure_ok.mp hr
  exact ⟨hs, h hH⟩

theorem InvC.weak {α : Type} {H' : Prop} {Q : α → Prop} {x : M α} (h : H → H')
    (hx : InvC lenv D H' Q x) : InvC lenv D H Q x :=
  ⟨hx.le, fun st a st' hr hs hH hst => hx.run st a st' hr hs (h hH) hst⟩

theorem InvC.mono_Q {α : Type} {Q Q' : α → Prop} {x : M α} (hx : InvC lenv D H Q x)
    (h : ∀ a, H → Q a → Q' a) : InvC lenv D H Q' x :=
  ⟨hx.le, fun st a st' hr hs hH hst =>
    let r := hx.run st a st' hr hs hH hst; ⟨r.1, h a hH r.2⟩⟩

theorem InvC.throw {α : Type} {Q : α → Prop} (e : PassBError) :
    InvC lenv D H Q (MonadExcept.throw e : M α) := ⟨(Mono.throw e).le lenv, fun _ _ _ h => by cases h⟩

theorem InvC.throw' {α : Type} {Q : α → Prop} (e : PassBError) :
    InvC lenv D H Q (MonadExceptOf.throw e : M α) := ⟨(Mono.throw' e).le lenv, fun _ _ _ h => by cases h⟩

theorem InvC.read_bind {β : Type} {R : β → Prop} {f : GlobalDeclarations → M β}
    (h : InvC lenv D H R (f lenv)) : InvC lenv D H R (MonadReader.read >>= f) := by
  refine ⟨fun st b st' hr => ?_, fun st b st' hr => ?_⟩
  · obtain ⟨a, s1, h1, h2⟩ := runM_bind_ok.mp hr
    cases h1
    exact h.le _ _ _ h2
  · obtain ⟨a, s1, h1, h2⟩ := runM_bind_ok.mp hr
    cases h1
    exact h.run _ _ _ h2

theorem InvC.read : InvC lenv D H (fun a => a = lenv) (MonadReader.read : M GlobalDeclarations) :=
  ⟨(Mono.read).le lenv, fun _ _ _ h _ _ hs => by cases h; exact ⟨hs, rfl⟩⟩

theorem InvC.freshVar : InvC lenv D H (fun _ => True) PassB.freshVar :=
  ⟨(Mono.freshVar).le lenv, fun _ _ _ h _ _ hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvC.freshFun (hint : Name) : InvC lenv D H (fun _ => True) (PassB.freshFun hint) :=
  ⟨(Mono.freshFun hint).le lenv, fun _ _ _ h _ _ hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvC.recordOrigin (f : Name) (o : Origin) :
    InvC lenv D H (fun _ => True) (PassB.recordOrigin f o) :=
  ⟨(Mono.recordOrigin f o).le lenv, fun _ _ _ h _ _ hs => by cases h; exact ⟨hs, trivial⟩⟩

theorem InvC.emitDecl {f : Name} {ps : List FVarId} {b : Code .impure}
    (hb : H → sigOK (PgD D) (wrapC b)) :
    InvC lenv D H (fun _ => mkDecl f ps b ∈ D.toList) (PassB.emitDecl (mkDecl f ps b)) := by
  refine ⟨(Mono.emitDecl _).le lenv, fun st _ st' h hsub hH hs => ?_⟩
  cases h
  refine ⟨fun d' hd' => ?_, hsub _ (by simp)⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h' | rfl
  · exact hs d' h'
  · exact ⟨f, ps, b, rfl, hb hH⟩

theorem InvC.any {α : Type} {Q : α → Prop} {x : M α} (hx : InvC lenv D True Q x) :
    InvC lenv D H Q x := InvC.weak (fun _ => trivial) hx

/-- Discharge a hypothesis `P` that every run of `x` ending inside `D` establishes. -/
theorem InvC.discharge {α : Type} {P : Prop} {Q : α → Prop} {x : M α} (hx : InvC lenv D (H ∧ P) Q x)
    (hP : H → ∀ st a st', runM x lenv st = .ok (a, st') → Sub D st' → P) :
    InvC lenv D H (fun a => P ∧ Q a) x :=
  ⟨hx.le, fun st a st' hr hs hH hst =>
    let hp := hP hH st a st' hr hs
    let r := hx.run st a st' hr hs ⟨hH, hp⟩ hst
    ⟨r.1, hp, r.2⟩⟩

theorem InvC.forIn_mem {α β : Type} {I : β → Prop} {f : α → β → M (ForInStep β)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, InvC lenv D (H ∧ I b) (fun r => I r.value) (f a b)) →
      ∀ (b : β), InvC lenv D (H ∧ I b) I (ForIn.forIn l b f)
  | [], _, b => by simpa using (InvC.pure (fun h => h.2) : InvC lenv D (H ∧ I b) I (Pure.pure b))
  | a :: l, hf, b => by
    simp only [List.forIn_cons]
    refine InvC.bind (hf a (by simp) b) fun r => ?_
    cases r with
    | done b' => exact InvC.pure fun h => h.2
    | yield b' =>
      exact InvC.weak (fun h => ⟨h.1.1, h.2⟩) (InvC.forIn_mem l (fun a' ha' => hf a' (by simp [ha'])) b')

theorem InvC.mapM_len {α β : Type} {f : α → M β} (hf : ∀ a, InvC lenv D H (fun _ => True) (f a)) :
    ∀ l : List α, InvC lenv D H (fun bs : List β => bs.length = l.length) (l.mapM f)
  | [] => by
    simpa using (InvC.pure (fun _ => rfl) : InvC lenv D H (fun bs : List β => bs.length = 0) (Pure.pure []))
  | a :: l => by
    simp only [List.mapM_cons]
    exact InvC.bind (hf a) fun _ => InvC.bind (InvC.weak (fun h => h.1) (InvC.mapM_len hf l))
      fun bs => InvC.pure fun h => by simp [h.2]

theorem InvC.forIn {α β : Type} {I : β → Prop} {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, InvC lenv D (H ∧ I b) (fun r => I r.value) (f a b)) :
    ∀ (l : List α) (b : β), InvC lenv D (H ∧ I b) I (ForIn.forIn l b f)
  | [], b => by simpa using (InvC.pure (fun h => h.2) : InvC lenv D (H ∧ I b) I (Pure.pure b))
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine InvC.bind (hf a b) fun r => ?_
    cases r with
    | done b' => exact InvC.pure fun h => h.2
    | yield b' => exact InvC.weak (fun h => ⟨h.1.1, h.2⟩) (InvC.forIn hf l b')

/-! ## The signatures in the final program -/

theorem find_name {hnd : ((wrapDs D).map (·.name)).Nodup} {d : Decl .impure} (hd : d ∈ wrapDs D) :
    (PgD D).decl? d.name = some d := by
  show (wrapDs D).find? (fun d' => d'.name == d.name) = some d
  exact find?_of_nodup (key := fun d : Decl .impure => d.name) hnd hd

theorem rtyOf_tobj : rtyOf tobjTy = .ok .obj := rfl

theorem mapM_mkParam : ∀ ps : List FVarId,
    (ps.map mkParam).mapM (fun p => rtyOf p.type) = .ok (ps.map fun _ => RTy.obj)
  | [] => rfl
  | x :: ps => by
    simp only [List.map_cons, List.mapM_cons, mapM_mkParam ps]
    rfl

theorem sigB_mkDecl (hnd : ((wrapDs D).map (·.name)).Nodup) {d : Decl .impure} {f : Name}
    {ps : List FVarId} {b : Code .impure} (hd : d ∈ wrapDs D) (e : d = mkDecl f ps b) :
    sigB (PgD D) f = some (d, ps.map (fun _ => RTy.obj), .obj) := by
  have h1 := find_name (hnd := hnd) hd
  subst e
  unfold sigB
  rw [show (mkDecl f ps b).name = f from rfl] at h1
  rw [h1]
  simp only [mkDecl, List.toList_toArray, mapM_mkParam, rtyOf_tobj]

theorem wrapDecl_mkDecl (f : Name) (ps : List FVarId) (b : Code .impure) :
    E2E.NatW.wrapDecl (mkDecl f ps b) = mkDecl f ps (wrapC b) := rfl

theorem mem_wrapDs_of {f : Name} {ps : List FVarId} {b : Code .impure} (h : mkDecl f ps b ∈ D.toList) :
    mkDecl f ps (wrapC b) ∈ wrapDs D := by
  unfold wrapDs
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, wrapDecl_mkDecl f ps b⟩)

theorem sigB_InD (hnd : ((wrapDs D).map (·.name)).Nodup) {f : Name} {ps : List FVarId}
    {b : Code .impure} (h : mkDecl f ps b ∈ D.toList) :
    sigB (PgD D) f = some (mkDecl f ps (wrapC b), ps.map (fun _ => RTy.obj), .obj) :=
  sigB_mkDecl hnd (mem_wrapDs_of h) rfl

/-- The name of a declaration of `D` is no builtin of `goodW`, under `wcheck`. -/
theorem not_goodW_of_mem (hw : wcheck D = true) {d : Decl .impure} (hd : d ∈ D.toList) :
    goodW.contains d.name = false := by
  cases e : goodW.contains d.name with
  | false => rfl
  | true =>
    simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at hw
    have h1 := hw.2 d hd
    have h2 := goodW_natOps d.name (by simpa using e)
    rw [h2] at h1
    simp at h1

theorem rn_of_mem (hw : wcheck D = true) {f : Name} {ps : List FVarId} {b : Code .impure}
    (h : mkDecl f ps b ∈ D.toList) : rn f = f := by
  have := not_goodW_of_mem hw h
  simp only [rn]
  rw [show (mkDecl f ps b).name = f from rfl] at this
  rw [this]; rfl

/-- The global facts about `D` that the invariant uses. -/
structure GlobD (D : Array (Decl .impure)) : Prop where
  nd : ((wrapDs D).map (·.name)).Nodup
  wc : wcheck D = true

theorem sigL_fap_D (hG : GlobD D) {x : FVarId} {f : Name} (hf : InD D f 0) :
    sigL (PgD D) { fvarId := x, binderName := `x, type := tobjTy, value := wrapLV (.fap f #[]) } := by
  obtain ⟨ps, b, hm, hl⟩ := hf
  have := sigB_InD hG.nd hm
  rw [List.length_eq_zero_iff] at hl
  subst hl
  unfold sigL
  simp only [wrapLV]
  exact ⟨_, _, by unfold fsigB; rw [this]; rfl, rtyOf_tobj⟩

theorem sigL_pap_D (hG : GlobD D) {x : FVarId} {f : Name} {n : Nat} (hf : InD D f n)
    {xs : Array (Arg .impure)} (hl : xs.size < n) :
    sigL (PgD D) { fvarId := x, binderName := `x, type := tobjTy, value := wrapLV (.pap f xs) } := by
  obtain ⟨ps, b, hm, hn⟩ := hf
  have := sigB_InD hG.nd hm
  unfold sigL
  simp only [wrapLV, rn_of_mem hG.wc hm]
  refine ⟨mkDecl f ps (wrapC b), ?_, ?_⟩
  · unfold objSigB; rw [this]; simp
  · simp [mkDecl]; omega

theorem sigL_pap_W (hG : GlobD D) {x : FVarId} {g : Name} (hg : g ∈ goodW) :
    sigL (PgD D) { fvarId := x, binderName := `x, type := tobjTy, value := wrapLV (.pap g #[]) } := by
  have hm : wrapper g ∈ wrapDs D := by
    unfold wrapDs
    exact List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  have := sigB_mkDecl hG.nd hm rfl
  unfold sigL
  have hrn : rn g = wname g := by simp [rn, hg]
  simp only [wrapLV, hrn]
  refine ⟨wrapper g, ?_, ?_⟩
  · unfold objSigB; rw [this]; simp
  · rw [E2E.NatW.wrapper_params_size]
    have key : ∀ g ∈ E2E.NatW.goodW, E2E.NatW.war g ≠ 0 := by decide +kernel
    simpa [Nat.pos_iff_ne_zero] using key g hg

/-- The builtins of `goodW` among `natOps`: their builtin signature has `op.ar` object parameters
and returns a `UInt8` for a `Bool` or `Decidable` result, an object otherwise. -/
theorem goodW_sig : ∀ op ∈ natOps, goodW.contains op.name = true →
    specPrims.contains op.name = true ∧
    builtinSig op.name = some (List.replicate op.ar RTy.obj,
      if op.k.isBool || op.k.isDec then RTy.u 8 else RTy.obj) := by
  decide +kernel

theorem sigL_fap_W (hG : GlobD D) {x : FVarId} {op : NatOp} (hop : op ∈ natOps) (hg : op.name ∈ goodW)
    {xs : List FVarId} (hl : xs.length = op.ar) {T : Lean.Expr}
    (hT : rtyOf T = .ok (if op.k.isBool || op.k.isDec then RTy.u 8
      else RTy.obj)) :
    sigL (PgD D) { fvarId := x, binderName := `x, type := T, value := wrapLV (.fap op.name (args xs)) } := by
  obtain ⟨hsp, hbs⟩ := goodW_sig op hop (List.contains_iff_mem.mpr hg)
  have hnone := decl_wrapDs_none hG.wc hg
  unfold sigL
  simp only [wrapLV]
  refine ⟨default, _, ?_, hT⟩
  unfold fsigB
  have hs : sigB (PgD D) op.name = none := by unfold sigB; rw [hnone]
  rw [hs]
  simp only [hnone, Option.isNone_none, hsp, Bool.and_self, ↓reduceIte, hbs, Option.map_some]
  congr
  simp only [args, List.toList_toArray, List.map_map, ← hl]
  rw [show ((fun _ => RTy.obj) ∘ Arg.fvar : FVarId → RTy) = fun _ => RTy.obj from rfl, List.map_const']

/-! ## Code -/

theorem wrapAl_eq : ∀ l : List (Alt .impure), wrapAl l = l.map wrapA
  | [] => rfl
  | a :: l => by rw [wrapAl, wrapAl_eq l]; rfl

theorem getCode_wrapA (a : Alt .impure) : (wrapA a).getCode = wrapC a.getCode := by
  cases a <;> rfl

theorem sigOK_cases {tn : Name} {rt : Lean.Expr} {x : FVarId} {l : List (Alt .impure)}
    (h : ∀ a ∈ l, sigOK (PgD D) (wrapC a.getCode)) :
    sigOK (PgD D) (wrapC (.cases ⟨tn, rt, x, l.toArray⟩)) := by
  show sigOK _ (.cases ⟨tn, rt, x, (wrapAl l).toArray⟩)
  rw [sigOK]
  rintro ⟨j, hj0⟩
  have hsz : (Cases.mk tn rt x (wrapAl l).toArray).alts.size = l.length := by
    show (wrapAl l).toArray.size = l.length
    simp [wrapAl_eq]
  have hj : j < l.length := by omega
  have e : (Cases.mk tn rt x (wrapAl l).toArray).alts[j]'hj0 = wrapA (l[j]'hj) := by
    show (wrapAl l).toArray[j]'(by simpa [wrapAl_eq] using hj) = _
    simp [wrapAl_eq]
  show sigOK _ ((Cases.mk tn rt x (wrapAl l).toArray).alts[j]'hj0).getCode
  rw [e, getCode_wrapA]
  exact h _ (List.getElem_mem hj)

theorem sigOK_jp {x : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Lean.Expr}
    {v k : Code .impure} (hv : sigOK (PgD D) (wrapC v)) (hk : sigOK (PgD D) (wrapC k)) :
    sigOK (PgD D) (wrapC (.jp (.mk x n ps t v) k)) := by
  show sigOK _ (.jp (.mk x n ps t (wrapC v)) (wrapC k))
  rw [sigOK]
  exact ⟨hv, hk⟩

theorem sigOK_let {d : LetDecl .impure} {k : Code .impure}
    (hd : sigL (PgD D) { d with value := wrapLV d.value }) (hk : sigOK (PgD D) (wrapC k)) :
    sigOK (PgD D) (wrapC (.let d k)) := by
  show sigOK _ (.let { d with value := wrapLV d.value } (wrapC k))
  rw [sigOK]
  exact ⟨hd, hk⟩

theorem sigOK_jmp {j : FVarId} {xs : Array (Arg .impure)} : sigOK (PgD D) (wrapC (.jmp j xs)) := by
  show sigOK _ (.jmp j xs)
  simp [sigOK]

theorem CtxC.letV {x : FVarId} {v : LetValue .impure}
    (h : sigL (PgD D) { fvarId := x, binderName := `x, type := tobjTy, value := wrapLV v }) :
    CtxC D (PassB.letV x v) := fun _ hk => sigOK_let h hk

theorem CtxC.letU8 {x : FVarId} {v : LetValue .impure}
    (h : sigL (PgD D) { fvarId := x, binderName := `x, type := .const ``UInt8 List.nil, value := wrapLV v }) :
    CtxC D (N.letU8 x v) := fun _ hk => sigOK_let h hk

/-- A `let` of a value that calls nothing. -/
theorem sigL_triv {x : FVarId} {T : Lean.Expr} {v : LetValue .impure}
    (hv : ∀ f a, v ≠ .fap f a ∧ v ≠ .pap f a) :
    sigL (PgD D) { fvarId := x, binderName := `x, type := T, value := wrapLV v } := by
  unfold sigL
  cases v with
  | fap f a => exact absurd rfl (hv f a).1
  | pap f a => exact absurd rfl (hv f a).2
  | _ => simp only [wrapLV]

/-! ## The global facts about `D` -/

/-- The globals that the compiled code of the terms whose constants are in `S` refers to: `boxName`,
the constructor wrappers, the globals of the constants of `S` with a body, and the builtins of
`goodW` for the constants of `S` without body. -/
structure GlobP (lenv : GlobalDeclarations) (S : List Kername) (D : Array (Decl .impure)) : Prop
    extends GlobD D where
  box : InD D boxName 1
  wrap : ∀ ind c mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) → mib.npars + cb.nargs ≠ 0 →
    InD D (ctorWrapName lenv ind c) (mib.npars + cb.nargs)
  cst : ∀ kn ∈ S, ∀ b, lookupConst lenv kn = some ⟨some b⟩ → InD D (constName lenv kn) 0
  ops : ∀ kn ∈ S, ∀ op, lookupConst lenv kn = some ⟨none⟩ → natOpOf kn = some op → op.name ∈ goodW

/-- The atom of a compiled term: a pending constructor of positive arity has fewer arguments than
its arity and a wrapper of that arity in `D`. -/
def AtomC (lenv : GlobalDeclarations) (D : Array (Decl .impure)) : Atom → Prop
  | .var _ => True
  | .pctor ind c ar xs => ar ≠ 0 → xs.length < ar ∧ InD D (ctorWrapName lenv ind c) ar

/-- The result of a compiled term. -/
def QC (lenv : GlobalDeclarations) (D : Array (Decl .impure)) (p : Ctx × Atom) : Prop :=
  CtxC D p.1 ∧ AtomC lenv D p.2

theorem InvC.pure_ctx {β : Type} {c : Ctx} {x : β} (h : H → CtxC D c) :
    InvC lenv D H (fun p : Ctx × β => CtxC D p.1) (Pure.pure (c, x) : M (Ctx × β)) := InvC.pure h

section
variable {S : List Kername} (hG : GlobP lenv S D)
include hG

omit hG in
theorem InvC.bindV {v : LetValue .impure}
    (h : H → ∀ x, sigL (PgD D) { fvarId := x, binderName := `x, type := tobjTy, value := wrapLV v }) :
    InvC lenv D H (fun p => CtxC D p.1) (PassB.bindV v) :=
  InvC.bind InvC.freshVar fun x => InvC.pure fun hh => CtxC.letV (h hh.1 x)

omit hG in
theorem InvC.bindV_triv {v : LetValue .impure} (hv : ∀ f a, v ≠ .fap f a ∧ v ≠ .pap f a) :
    InvC lenv D H (fun p => CtxC D p.1) (PassB.bindV v) :=
  InvC.bindV fun _ _ => sigL_triv hv

theorem InvC.materialize {a : Atom} (h : H → AtomC lenv D a) :
    InvC lenv D H (fun p => CtxC D p.1) (PassB.materialize a) := by
  unfold PassB.materialize
  split
  · exact InvC.pure fun _ => CtxC.id
  · rename_i ind c ar xs
    split
    · exact InvC.bindV_triv (by intro f a; constructor <;> (intro e; cases e))
    · rename_i har
      refine InvC.bind InvC.read fun l => InvC.bindV fun hh x => ?_
      obtain ⟨hH, rfl⟩ := hh
      have hne : ar ≠ 0 := by simpa using har
      obtain ⟨hl, hw⟩ := h hH hne
      exact sigL_pap_D hG.toGlobD hw (by simpa [args] using hl)

theorem InvC.mat {p : Ctx × Atom} (h : H → QC lenv D p) :
    InvC lenv D H (fun q => CtxC D q.1) (PassB.mat p) := by
  obtain ⟨c, a⟩ := p
  unfold PassB.mat
  exact InvC.bind (InvC.materialize hG fun hH => (h hH).2) fun q =>
    InvC.pure_ctx fun hh => CtxC.comp (h hh.1).1 hh.2

theorem InvC.boxV : InvC lenv D H (fun p => CtxC D p.1) PassB.boxV :=
  InvC.bindV fun _ _ => sigL_pap_D hG.toGlobD hG.box (by simp)

theorem InvC.boxes : ∀ n, InvC lenv D H (fun p => CtxC D p.1) (PassB.boxes n)
  | 0 => InvC.pure fun _ => CtxC.id
  | n + 1 => by
    unfold PassB.boxes
    exact InvC.bind (InvC.boxV hG) fun _ => InvC.bind (InvC.weak (fun h => h.1) (InvC.boxes n)) fun _ =>
      InvC.pure_ctx fun hh => CtxC.comp hh.1.2 hh.2

omit hG in
theorem InvC.lookupAll (Γ : List FVarId) (is : List Nat) :
    InvC lenv D H (fun us => us.length = is.length) (PassB.lookupAll Γ is) := by
  unfold PassB.lookupAll
  refine InvC.mapM_len (fun i => ?_) is
  split
  · exact InvC.pure fun _ => trivial
  · exact InvC.throw' _

omit hG in
theorem CtxC.boolConv_code {j r y0 y1 s : FVarId} :
    CtxC D (fun k => .jp (.mk j `jp #[mkParam r] tobjTy k)
      (.cases ⟨``UInt8, tobjTy, s, #[
        .ctorAlt (ctorInfo boolInd 0 0)
          (PassB.letV y0 (.ctor (ctorInfo boolInd 0 0) #[]) (.jmp j #[.fvar y0])),
        .ctorAlt (ctorInfo boolInd 1 0)
          (PassB.letV y1 (.ctor (ctorInfo boolInd 1 0) #[]) (.jmp j #[.fvar y1]))]⟩)) := by
  intro k hk
  refine sigOK_jp hk ?_
  refine sigOK_cases (l := [_, _]) ?_
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;>
    exact sigOK_let (sigL_triv (by intro f a; constructor <;> (intro e; cases e))) sigOK_jmp

omit hG in
theorem InvC.boolConv (s : FVarId) : InvC lenv D H (fun p => CtxC D p.1) (N.boolConv s) := by
  unfold N.boolConv
  dsimp only
  refine InvC.bind InvC.freshVar fun j => InvC.bind InvC.freshVar fun r =>
    InvC.bind InvC.freshVar fun y0 => InvC.bind InvC.freshVar fun y1 => InvC.pure fun _ => ?_
  exact CtxC.boolConv_code

theorem InvC.natCall {op : NatOp} {xs : List FVarId} (hop : op ∈ natOps) (hg : op.name ∈ goodW)
    (hl : H → xs.length = op.ar) : InvC lenv D H (fun p => CtxC D p.1) (N.natCall op xs) := by
  unfold N.natCall
  split
  · rename_i hb
    refine InvC.bind InvC.freshVar fun s => InvC.bind (InvC.boolConv s) fun p =>
      InvC.pure_ctx fun hh =>
        CtxC.comp (CtxC.letU8 (sigL_fap_W hG.toGlobD hop hg (hl hh.1.1) ?_)) hh.2
    rw [hb, Bool.true_or]; rfl
  · split
    · rename_i hb hd
      refine InvC.bind InvC.freshVar fun s => InvC.bind (InvC.boolConv s) fun p =>
        InvC.bind (InvC.boxV hG) fun q =>
          InvC.bind (InvC.bindV_triv (by intro f a; constructor <;> (intro e; cases e))) fun u =>
            InvC.pure_ctx fun hh =>
              CtxC.comp (CtxC.letU8 (sigL_fap_W hG.toGlobD hop hg (hl hh.1.1.1.1) ?_)) (CtxC.comp hh.1.1.2 (CtxC.comp hh.1.2 hh.2))
      rw [hd, Bool.or_true]; rfl
    · rename_i hb hd
      refine InvC.bindV fun hh x => sigL_fap_W hG.toGlobD hop hg (hl hh) ?_
      simp only [Bool.not_eq_true] at hb hd
      rw [hb, hd]; rfl

end

theorem InvC.pure_qc {c : Ctx} {a : Atom} (h : H → CtxC D c ∧ AtomC lenv D a) :
    InvC lenv D H (QC lenv D) (Pure.pure (c, a) : M (Ctx × Atom)) := InvC.pure h

section
variable {S : List Kername} (hG : GlobP lenv S D)
include hG

theorem InvC.appGenK {cf ca : M (Ctx × Atom)} (hf : InvC lenv D True (QC lenv D) cf)
    (ha : InvC lenv D True (QC lenv D) ca) : InvC lenv D H (QC lenv D) (N.appGenK cf ca) := by
  unfold N.appGenK
  refine InvC.bind hf.any fun p => ?_
  obtain ⟨c1, a1⟩ := p
  refine InvC.bind ha.any fun q => InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
  obtain ⟨c2, x⟩ := r
  dsimp only
  split
  · rename_i ind c ar xs
    split
    · exact InvC.bind (InvC.bindV_triv (by intro f a; constructor <;> (intro e; cases e))) fun u =>
        InvC.pure_qc fun hh => ⟨CtxC.comp hh.1.1.1.2.1 (CtxC.comp hh.1.2 hh.2), trivial⟩
    · split
      · rename_i _ hlt
        exact InvC.pure_qc fun hh => ⟨CtxC.comp hh.1.1.2.1 hh.2, fun hne =>
          ⟨by simpa using hlt, (hh.1.1.2.2 hne).2⟩⟩
      · exact InvC.throw' _
  · exact InvC.bind (InvC.bindV_triv (by intro f a; constructor <;> (intro e; cases e))) fun u =>
      InvC.pure_qc fun hh => ⟨CtxC.comp hh.1.1.1.2.1 (CtxC.comp hh.1.2 hh.2), trivial⟩

omit hG in
theorem natDirect_ar' {kn : Kername} {n : Nat} {op : NatOp}
    (h : natDirect? lenv kn n = some op) : op.ar = n := by
  unfold natDirect? at h
  split at h
  · split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        assumption
      · cases h
    · cases h
  · cases h

theorem op_good {kn : Kername} (hk : kn ∈ S) {n : Nat} {op : NatOp}
    (h : natDirect? lenv kn n = some op) : op ∈ natOps ∧ op.name ∈ goodW ∧ op.ar = n :=
  ⟨natOpOf_mem (natDirect_spec h).2, hG.ops kn hk op (natDirect_spec h).1 (natDirect_spec h).2,
    natDirect_ar' h⟩

/-- What the compilation of the arguments of the spine `t` establishes. -/
def QArgs (D : Array (Decl .impure)) (t : LBTerm) (p : Ctx × List FVarId) : Prop :=
  CtxC D p.1 ∧ p.2.length = spineLen t

/-- One more argument of a spine. -/
theorem InvC.argSnoc {f a : LBTerm} {cs : M (Ctx × List FVarId)} {ca : M (Ctx × Atom)}
    (hs : InvC lenv D True (QArgs D f) cs) (ha : InvC lenv D True (QC lenv D) ca) :
    InvC lenv D H (QArgs D (.app f a)) (N.argSnoc cs ca) := by
  unfold N.argSnoc
  refine InvC.bind hs.any fun q0 => InvC.bind ha.any fun q =>
    InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
  obtain ⟨c0, xs⟩ := q0
  obtain ⟨c2, x⟩ := r
  exact InvC.pure fun hh => ⟨show CtxC D (c0 ∘ c2) from CtxC.comp hh.1.1.2.1 hh.2, by
    have := hh.1.1.2.2
    simp only [List.length_append, List.length_cons, List.length_nil, spineLen] at this ⊢
    omega⟩

theorem InvC.appNat {f : LBTerm} (hc : ∀ kn ∈ constsOf f, kn ∈ S)
    {cs : M (Ctx × List FVarId)} {ca cf : M (Ctx × Atom)}
    (hs : InvC lenv D True (QArgs D f) cs) (ha : InvC lenv D True (QC lenv D) ca)
    (hf : InvC lenv D True (QC lenv D) cf) : InvC lenv D H (QC lenv D) (N.appNat f cs ca cf) := by
  unfold N.appNat
  refine InvC.read_bind ?_
  split
  · rename_i op hop
    obtain ⟨kn, hk, hd⟩ := natHead_direct hop
    obtain ⟨h1, h2, h3⟩ := op_good hG (hc kn hk) hd
    refine InvC.bind (InvC.argSnoc hG (a := .box) hs ha) fun r => ?_
    obtain ⟨c2, xs⟩ := r
    exact InvC.bind (InvC.natCall hG h1 h2 fun hh => by rw [hh.2.2, h3]; rfl) fun u =>
      InvC.pure_qc fun hh => ⟨CtxC.comp hh.1.2.1 hh.2, trivial⟩
  · exact InvC.appGenK hG hf ha

omit hG in
theorem InvC.ctorArity (ind : InductiveId) (c : Nat) :
    InvC lenv D H (fun n => ∃ mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) ∧
      n = mib.npars + cb.nargs) (PassB.ctorArity ind c) := by
  unfold PassB.ctorArity
  refine InvC.read_bind ?_
  split
  · rename_i mib oib cb hl
    exact InvC.pure fun _ => ⟨_, _, _, hl, rfl⟩
  · exact InvC.throw' _

omit hG in
theorem getD_mem {fs : List Name} {i : Nat} (h : i < fs.length) : fs.getD i .anonymous ∈ fs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem InvC.fixVals (fs : List Name) (qs : List FVarId) (h : H → ∀ f ∈ fs, InD D f (qs.length + 1)) :
    InvC lenv D H (fun p => CtxC D p.1) (PassB.fixVals fs qs) := by
  unfold PassB.fixVals
  dsimp only
  refine InvC.bind (InvC.weak (fun hH => ⟨hH, CtxC.id⟩)
    (InvC.forIn_mem (I := fun b : Ctx × List FVarId => CtxC D b.1) _ (fun i hi b => ?_) _))
    fun b => InvC.pure fun hh => hh.2
  have hi' : fs.length - 1 - i < fs.length := by
    have := List.mem_range.mp hi
    omega
  refine InvC.bind (InvC.bindV fun hh x => sigL_pap_D hG.toGlobD (h hh.1 _ (getD_mem hi'))
    (by simp [args])) fun p => InvC.pure fun hh => ?_
  exact show CtxC D (b.1 ∘ p.1) from CtxC.comp hh.1.2 hh.2

theorem InvC.fixPrelude (n : Nat) (fvs : List Nat) (fs : List Name)
    (h : H → ∀ f ∈ fs, InD D f (fvs.length + 1)) :
    InvC lenv D H (fun p => p.1.length = fvs.length ∧ CtxC D p.2.2.1) (PassB.fixPrelude n fvs fs) := by
  unfold PassB.fixPrelude
  refine InvC.bind (InvC.mapM_len (fun _ => InvC.freshVar) fvs) fun qs => ?_
  refine InvC.bind InvC.freshVar fun x => ?_
  refine InvC.bind (InvC.fixVals hG fs qs (fun hh => by rw [hh.1.2]; exact h hh.1.1)) fun p => ?_
  obtain ⟨cv, ys⟩ := p
  exact InvC.pure fun hh => ⟨hh.1.1.2, hh.2⟩

end

/-! ## Code pieces -/

theorem sigOK_return {x : FVarId} : sigOK (PgD D) (wrapC (.return x)) := by
  show sigOK _ (.return x)
  simp [sigOK]

theorem CtxC.unreach : CtxC D (fun _ => Code.unreach tobjTy) := fun _ _ => by
  show sigOK _ (.unreach tobjTy)
  simp [sigOK]

theorem CtxC.casesJp {j r x : FVarId} {alts : List (Alt .impure)}
    (h : ∀ a ∈ alts, sigOK (PgD D) (wrapC a.getCode)) :
    CtxC D (fun k => .jp (.mk j `jp #[mkParam r] tobjTy k) (.cases ⟨`passB, tobjTy, x, alts.toArray⟩)) :=
  fun _ hk => sigOK_jp hk (sigOK_cases h)

theorem CtxC.projs (pars : Nat) (x : FVarId) :
    ∀ l : List (Nat × FVarId),
      CtxC D (l.foldr (fun (iy : Nat × FVarId) acc =>
        PassB.letV iy.2 (LetValue.oproj (pars + iy.1) x) ∘ acc) _root_.id)
  | [] => CtxC.id
  | (_, _) :: l => fun k hk =>
    CtxC.letV (sigL_triv (by intro f a; constructor <;> (intro e; cases e))) _ (CtxC.projs pars x l k hk)

/-! ## The emitted globals of a fixpoint block -/

theorem mapM_freshVar_len {α : Type} : ∀ (l : List α) {st st' : St} {qs : List FVarId},
    runM (l.mapM fun _ => PassB.freshVar) lenv st = .ok (qs, st') → qs.length = l.length
  | [], st, st', qs, h => by
    simp only [List.mapM_nil, runM_pure_ok] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | a :: l, st, st', qs, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, s1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨ys, s2, h3, h4⟩ := runM_bind_ok.mp h2
    simp only [runM_pure_ok] at h4
    obtain ⟨rfl, -⟩ := h4
    simp [mapM_freshVar_len l h3]

theorem fixPrelude_len {n : Nat} {fvs : List Nat} {fs : List Name} {st st' : St}
    {qs : List FVarId} {x : FVarId} {cv : Ctx} {Γ' : List FVarId}
    (h : runM (PassB.fixPrelude n fvs fs) lenv st = .ok ((qs, x, cv, Γ'), st')) :
    qs.length = fvs.length := by
  unfold PassB.fixPrelude at h
  obtain ⟨qs0, s1, h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨x0, s2, h3, h4⟩ := runM_bind_ok.mp h2
  obtain ⟨p, s3, h5, h6⟩ := runM_bind_ok.mp h4
  obtain ⟨cv0, ys⟩ := p
  simp only [runM_pure_ok, Prod.mk.injEq] at h6
  obtain ⟨⟨rfl, -⟩, -⟩ := h6
  exact mapM_freshVar_len fvs h1

theorem compileFix_emits (n : Nat) (fvs : List Nat) (fs : List Name) :
    ∀ (defs : List (@FixDef LBTerm)) (i : Nat) {st st' : St} {u : Unit},
    runM (compileFix n fvs fs i defs) lenv st = .ok (u, st') →
    ∀ k < defs.length, ∃ ps b, ps.length = fvs.length + 1 ∧
      mkDecl (fs.getD (i + k) .anonymous) ps b ∈ st'.decls.toList
  | [], _, _, _, _, _, k, hk => by simp at hk
  | ⟨na, body, ra⟩ :: ds, i, st, st', u, h, k, hk => by
    have key : ∀ (qs : List FVarId) (x : FVarId) (b : Code .impure) (s4 : St),
        qs.length = fvs.length →
        mkDecl (fs.getD i .anonymous) (qs ++ [x]) b ∈ s4.decls.toList →
        runM (compileFix n fvs fs (i + 1) ds) lenv s4 = .ok (u, st') →
        ∃ ps b, ps.length = fvs.length + 1 ∧ mkDecl (fs.getD (i + k) .anonymous) ps b ∈ st'.decls.toList := by
      intro qs x b s4 hl hm hr
      cases k with
      | zero => exact ⟨qs ++ [x], b, by simp [hl], ((compileFix_mono _ _ _ _ _).le _ _ _ _ hr).mem_decls hm⟩
      | succ k =>
        obtain ⟨ps, b', h1, h2⟩ := compileFix_emits n fvs fs ds (i + 1) hr k (by simpa using hk)
        exact ⟨ps, b', h1, by rw [show i + (k + 1) = i + 1 + k by omega]; exact h2⟩
    cases body
    case lambda nb bb =>
      simp only [compileFix] at h
      obtain ⟨⟨qs, x, cv, Γ'⟩, s1, h1, h2⟩ := runM_bind_ok.mp h
      obtain ⟨q, s2, h3, h4⟩ := runM_bind_ok.mp h2
      obtain ⟨⟨cb, r⟩, s3, h5, h6⟩ := runM_bind_ok.mp h4
      obtain ⟨_, s4, h7, h8⟩ := runM_bind_ok.mp h6
      exact key qs x _ s4 (fixPrelude_len h1) (runM_emitDecl_inv h7).2 h8
    all_goals
      simp only [compileFix] at h
      obtain ⟨⟨qs, x, cv, Γ'⟩, s1, h1, h2⟩ := runM_bind_ok.mp h
      obtain ⟨q, s2, h3, h4⟩ := runM_bind_ok.mp h2
      obtain ⟨⟨cb, v⟩, s3, h5, h6⟩ := runM_bind_ok.mp h4
      obtain ⟨⟨ca, r⟩, s3', h5', h6'⟩ := runM_bind_ok.mp h6
      obtain ⟨_, s4, h7, h8⟩ := runM_bind_ok.mp h6'
      exact key qs x _ s4 (fixPrelude_len h1) (runM_emitDecl_inv h7).2 h8

/-! ## The compilation of terms -/

section
variable {S : List Kername} (hG : GlobP lenv S D)
include hG

/-- The bindings of a fixpoint block: each global of `fs` is in `D` with the free variables of the
block and one argument as parameters. -/
def SibD (D : Array (Decl .impure)) (fs : List Name) (k : Nat) : Prop := ∀ f ∈ fs, InD D f (k + 1)

set_option maxHeartbeats 4000000 in
mutual
theorem compileTerm_C (Γ : List FVarId) :
    ∀ t, (∀ kn ∈ constsOf t, kn ∈ S) → InvC lenv D True (QC lenv D) (compileTerm Γ t)
  | .box, _ => by
    simp only [compileTerm]
    exact InvC.bind (InvC.boxV hG) fun p => by
      obtain ⟨c, x⟩ := p; exact InvC.pure_qc fun hh => ⟨hh.2, trivial⟩
  | .bvar i, _ => by
    simp only [compileTerm]
    split
    · exact InvC.pure_qc fun _ => ⟨CtxC.id, trivial⟩
    · exact InvC.throw' _
  | .fvar _, _ => by simp only [compileTerm]; exact InvC.throw' _
  | .prim ⟨.primInt, _⟩, _ => by
    simp only [compileTerm]
    exact InvC.bind (InvC.bindV_triv (by intro f a; constructor <;> (intro e; cases e))) fun p => by
      obtain ⟨c, x⟩ := p; exact InvC.pure_qc fun hh => ⟨hh.2, trivial⟩
  | .lambda na b, hc => by
    simp only [compileTerm]
    split
    · exact InvC.bind (InvC.bindV_triv (by intro f a; constructor <;> (intro e; cases e))) fun p => by
        obtain ⟨c, x⟩ := p; exact InvC.pure_qc fun hh => ⟨hh.2, trivial⟩
    · refine InvC.bind (InvC.lookupAll _ _) fun us => ?_
      refine InvC.bind (InvC.freshFun _) fun f => ?_
      refine InvC.bind (InvC.recordOrigin _ _) fun _ => ?_
      refine InvC.bind (InvC.mapM_len (fun _ => InvC.freshVar) _) fun ps => ?_
      refine InvC.bind InvC.freshVar fun x => ?_
      refine InvC.bind (compileTerm_C _ b (fun kn hk => hc kn (by simpa [constsOf] using hk))).any
        fun q => InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
      obtain ⟨cb, rv⟩ := r
      refine InvC.bind (InvC.emitDecl (fun hh => hh.2 _ sigOK_return)) fun _ => ?_
      refine InvC.bind (InvC.bindV fun hh y => sigL_pap_D hG.toGlobD
        ⟨_, _, hh.2, rfl⟩ ?_) fun p => ?_
      · have h1 := hh.1.1.1.1.2
        have h2 := hh.1.1.1.1.1.1.1.2
        simp only [args, List.size_toArray, List.length_map, List.length_append, List.length_singleton]
        omega
      obtain ⟨c, y⟩ := p
      exact InvC.pure_qc fun hh => ⟨hh.2, trivial⟩
  | .letIn _ b0 b1, hc => by
    simp only [compileTerm]
    refine InvC.bind (compileTerm_C Γ b0 (fun kn hk => hc kn (by simp [constsOf, hk]))).any fun q =>
      InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
    obtain ⟨c0, x⟩ := r
    refine InvC.bind (compileTerm_C _ b1 (fun kn hk => hc kn (by simp [constsOf, hk]))).any fun p => ?_
    obtain ⟨c1, a⟩ := p
    exact InvC.pure_qc fun hh => ⟨CtxC.comp hh.1.2 hh.2.1, hh.2.2⟩
  | .app f a, hc => by
    have ihf := compileTerm_C Γ f (fun kn hk => hc kn (by simp [constsOf, hk]))
    have iha := compileTerm_C Γ a (fun kn hk => hc kn (by simp [constsOf, hk]))
    have hcf : ∀ kn ∈ constsOf f, kn ∈ S := fun kn hk => hc kn (by simp [constsOf, hk])
    rw [compileTerm_app]; exact InvC.appNat hG hcf (compileArgs_C Γ f hcf) iha ihf
  | .const kn, hc => by
    have hk : kn ∈ S := hc kn (by simp [constsOf])
    simp only [compileTerm]
    refine InvC.read_bind ?_
    split
    · rename_i b hl
      refine InvC.read_bind ?_
      refine InvC.bind (InvC.bindV fun _ _ => sigL_fap_D hG.toGlobD (hG.cst kn hk b hl)) fun p => ?_
      obtain ⟨c, y⟩ := p
      exact InvC.pure_qc fun hh => ⟨hh.2, trivial⟩
    · rename_i hl
      split
      · rename_i op hop
        refine InvC.bind (InvC.bindV fun _ _ => sigL_pap_W hG.toGlobD (hG.ops kn hk op hl hop)) fun p => ?_
        obtain ⟨c, y⟩ := p
        exact InvC.pure_qc fun hh => ⟨hh.2, trivial⟩
      · exact InvC.throw' _
    · exact InvC.throw' _
  | .construct ind c List.nil, _ => by
    simp only [compileTerm]
    refine InvC.bind (InvC.ctorArity _ _) fun n => InvC.pure_qc fun hh => ⟨CtxC.id, fun hne => ?_⟩
    obtain ⟨mib, oib, cb, hl, rfl⟩ := hh.2
    exact ⟨by simp; omega, hG.wrap ind c mib oib cb hl hne⟩
  | .construct _ _ (_ :: _), _ => by simp only [compileTerm]; exact InvC.throw' _
  | .proj _ d, hc => by
    simp only [compileTerm]
    refine InvC.bind (compileTerm_C Γ d (fun kn hk => hc kn (by simp [constsOf, hk]))).any fun q =>
      InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
    obtain ⟨cd, x⟩ := r
    refine InvC.read_bind ?_
    split
    · exact InvC.bind (InvC.boxV hG) fun p => by
        obtain ⟨c, y⟩ := p; exact InvC.pure_qc fun hh => ⟨CtxC.comp hh.1.2 hh.2, trivial⟩
    · exact InvC.bind (InvC.bindV_triv (by intro f a; constructor <;> (intro e; cases e))) fun p => by
        obtain ⟨c, y⟩ := p; exact InvC.pure_qc fun hh => ⟨CtxC.comp hh.1.2 hh.2, trivial⟩
    · exact InvC.throw' _
  | .case (ind, pars) d List.nil, hc => by
    simp only [compileTerm]
    refine InvC.bind (compileTerm_C Γ d (fun kn hk => hc kn (by simp [constsOf, hk]))).any fun q =>
      InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
    obtain ⟨cd, x⟩ := r
    refine InvC.read_bind ?_
    split
    · split
      · exact InvC.throw' _
      · exact InvC.pure_qc fun hh => ⟨CtxC.comp hh.2 CtxC.unreach, trivial⟩
    · split
      · exact InvC.throw' _
      · exact InvC.bind InvC.freshVar fun j => InvC.bind InvC.freshVar fun r' =>
          InvC.bind (compileAlts_C Γ ind pars x j 0 _
            (fun kn hk => hc kn (by simp [constsOf, hk]))).any fun alts =>
          InvC.pure_qc fun hh => ⟨CtxC.comp hh.1.1.1.2 (CtxC.casesJp hh.2), trivial⟩
    · exact InvC.throw' _
  | .case (ind, pars) d (List.cons (ns0, f) List.nil), hc => by
    simp only [compileTerm]
    refine InvC.bind (compileTerm_C Γ d (fun kn hk => hc kn (by simp [constsOf, hk]))).any fun q =>
      InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
    obtain ⟨cd, x⟩ := r
    refine InvC.read_bind ?_
    split
    · split
      · exact InvC.throw' _
      · refine InvC.bind (InvC.boxes hG _) fun p => ?_
        obtain ⟨cb, ys⟩ := p
        refine InvC.bind (compileTerm_C _ f (fun kn hk => hc kn (by simp [constsOf, constsOfB, hk]))).any
          fun q => ?_
        obtain ⟨cf, a⟩ := q
        exact InvC.pure_qc fun hh => ⟨CtxC.comp hh.1.1.2 (CtxC.comp hh.1.2 hh.2.1), hh.2.2⟩
    · split
      · exact InvC.throw' _
      · exact InvC.bind InvC.freshVar fun j => InvC.bind InvC.freshVar fun r' =>
          InvC.bind (compileAlts_C Γ ind pars x j 0 _
            (fun kn hk => hc kn (by simp [constsOf, hk]))).any fun alts =>
          InvC.pure_qc fun hh => ⟨CtxC.comp hh.1.1.1.2 (CtxC.casesJp hh.2), trivial⟩
    · exact InvC.throw' _
  | .case (ind, pars) d (b1 :: b2 :: brs), hc => by
    simp only [compileTerm]
    refine InvC.bind (compileTerm_C Γ d (fun kn hk => hc kn (by simp [constsOf, hk]))).any fun q =>
      InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
    obtain ⟨cd, x⟩ := r
    refine InvC.read_bind ?_
    split
    · split
      · exact InvC.throw' _
      · exact InvC.pure_qc fun hh => ⟨CtxC.comp hh.2 CtxC.unreach, trivial⟩
    · split
      · exact InvC.throw' _
      · exact InvC.bind InvC.freshVar fun j => InvC.bind InvC.freshVar fun r' =>
          InvC.bind (compileAlts_C Γ ind pars x j 0 _
            (fun kn hk => hc kn (by simp [constsOf, hk]))).any fun alts =>
          InvC.pure_qc fun hh => ⟨CtxC.comp hh.1.1.1.2 (CtxC.casesJp hh.2), trivial⟩
    · exact InvC.throw' _
  | .fix defs idx, hc => by
    simp only [compileTerm]
    refine InvC.bind (InvC.lookupAll _ _) fun us => ?_
    refine InvC.bind (InvC.mapM_len (fun _ => InvC.freshFun _) _) fun fs => ?_
    refine InvC.bind (InvC.weak (fun hh => ⟨hh, trivial⟩) (InvC.forIn (I := fun _ => True)
      (fun _ _ => InvC.bind (InvC.recordOrigin _ _) fun _ => InvC.pure fun _ => trivial) _ _))
      fun _ => ?_
    refine InvC.bind (InvC.discharge (P := SibD D fs (freeAboveD Γ.length defs.length defs).length)
      (InvC.weak (fun hh => hh.2) (compileFix_C _ _ fs 0 defs
        (fun kn hk => hc kn (by simpa [constsOf] using hk)))) ?_) fun _ => ?_
    · intro hh st u st' hr hs f hf
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
      have hlen : fs.length = defs.length := hh.1.2
      obtain ⟨ps, b, hps, hm⟩ := compileFix_emits _ _ fs defs 0 hr k (by omega)
      refine ⟨ps, b, ?_, hps⟩
      have := hs _ hm
      rwa [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        at this
    · split
      · rename_i f hf
        refine InvC.bind (InvC.bindV fun hh y => sigL_pap_D hG.toGlobD (hh.2.1 f (List.mem_of_getElem? hf)) ?_)
          fun p => ?_
        · have h1 := hh.1.1.1.2
          simp only [args, List.size_toArray, List.length_map]
          omega
        obtain ⟨c, y⟩ := p
        exact InvC.pure_qc fun hh => ⟨hh.2, trivial⟩
      · exact InvC.throw' _
termination_by t => sizeOf t

theorem compileArgs_C (Γ : List FVarId) :
    ∀ t, (∀ kn ∈ constsOf t, kn ∈ S) → InvC lenv D True (QArgs D t) (compileArgs Γ t)
  | .app f a, hc => by
    rw [compileArgs_app]
    exact InvC.argSnoc hG (compileArgs_C Γ f (fun kn hk => hc kn (by simp [constsOf, hk])))
      (compileTerm_C Γ a (fun kn hk => hc kn (by simp [constsOf, hk])))
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ | .lambda _ _, _ | .letIn _ _ _, _
  | .const _, _ | .construct _ _ _, _ | .case _ _ _, _ | .proj _ _, _ | .fix _ _, _ => by
    rw [compileArgs_nil Γ (by simp)]; exact InvC.pure fun _ => ⟨CtxC.id, rfl⟩
termination_by t => sizeOf t

theorem compileAlts_C (Γ : List FVarId) (ind : InductiveId) (pars : Nat) (x j : FVarId) (c : Nat) :
    ∀ brs, (∀ kn ∈ constsOfB brs, kn ∈ S) →
      InvC lenv D True (fun as => ∀ a ∈ as, sigOK (PgD D) (wrapC a.getCode))
        (compileAlts Γ ind pars x j c brs)
  | [], _ => by simp only [compileAlts]; exact InvC.pure fun _ a ha => by cases ha
  | (ns, t) :: brs, hc => by
    simp only [compileAlts]
    refine InvC.bind (InvC.mapM_len (fun _ => InvC.freshVar) _) fun ys => ?_
    refine InvC.bind (compileTerm_C _ t (fun kn hk => hc kn (by simp [constsOfB, hk]))).any fun q =>
      InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
    obtain ⟨ct, rv⟩ := r
    refine InvC.bind (compileAlts_C Γ ind pars x j (c + 1) brs
      (fun kn hk => hc kn (by simp [constsOfB, hk]))).any fun rest => InvC.pure fun hh => ?_
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact CtxC.projs pars x _ _ (hh.1.2 _ sigOK_jmp)
    · exact hh.2 a ha
termination_by brs => sizeOf brs

theorem compileFix_C (n : Nat) (fvs : List Nat) (fs : List Name) (i : Nat) :
    ∀ defs, (∀ kn ∈ constsOfD defs, kn ∈ S) →
      InvC lenv D (SibD D fs fvs.length) (fun _ => True) (compileFix n fvs fs i defs)
  | [], _ => by simp only [compileFix]; exact InvC.pure fun _ => trivial
  | ⟨na, b, ra⟩ :: ds, hc => by
    have ihr := compileFix_C n fvs fs (i + 1) ds (fun kn hk => hc kn (by simp [constsOfD, hk]))
    cases b
    case lambda nb bb =>
      simp only [compileFix]
      refine InvC.bind (InvC.fixPrelude hG n fvs fs (fun hh => hh)) fun p => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvC.bind (compileTerm_C _ bb (fun kn hk => hc kn (by simp [constsOfD, constsOf, hk]))).any
        fun q => InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
      obtain ⟨cb, rv⟩ := r
      exact InvC.bind (InvC.emitDecl (fun hh => hh.1.1.2.2 _ (hh.2 _ sigOK_return))) fun _ =>
        InvC.weak (fun hh => hh.1.1.1.1) ihr
    all_goals
      simp only [compileFix]
      refine InvC.bind (InvC.fixPrelude hG n fvs fs (fun hh => hh)) fun p => ?_
      obtain ⟨qs, x, cv, Γ'⟩ := p
      refine InvC.bind (compileTerm_C _ _ (fun kn hk => hc kn (by simp [constsOfD, hk]))).any
        fun q => InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
      obtain ⟨cb, v⟩ := r
      refine InvC.bind (InvC.bindV_triv (by intro f a; constructor <;> (intro e; cases e))) fun u => ?_
      obtain ⟨ca, rv⟩ := u
      exact InvC.bind (InvC.emitDecl (fun hh => hh.1.1.1.2.2 _ (hh.1.2 _ (hh.2 _ sigOK_return))))
        fun _ => InvC.weak (fun hh => hh.1.1.1.1.1) ihr
termination_by defs => sizeOf defs
end

end

/-! ## The program -/

theorem InvC.emitDecl' {d : Decl .impure}
    (hd : H → ∃ f ps b, d = mkDecl f ps b ∧ sigOK (PgD D) (wrapC b)) :
    InvC lenv D H (fun _ => True) (PassB.emitDecl d) := by
  refine ⟨(Mono.emitDecl _).le lenv, fun st _ st' h _ hH hs => ?_⟩
  cases h
  refine ⟨fun d' hd' => ?_, trivial⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with h' | rfl
  · exact hs d' h'
  · exact hd hH

section
variable {t : LBTerm} (hG : GlobP lenv (reachable lenv t) D)
include hG

theorem InvC.program : InvC lenv D True (fun _ => True) (compileProgramM t) := by
  unfold compileProgramM
  refine InvC.read_bind ?_
  refine InvC.bind (InvC.weak (fun _ => ⟨trivial, trivial⟩) (InvC.forIn_mem (I := fun _ => True) _
    (fun kn hk _ => ?_) _)) fun _ => ?_
  · split
    · rename_i b hb
      have hc : ∀ x ∈ constsOf b, x ∈ reachable lenv t := fun x hx =>
        LcnfProof.PassB5.reachable_closed lenv t kn hk x (by simp [LcnfProof.PassB5.refsOf, hb, hx])
      refine InvC.bind (compileTerm_C hG List.nil b hc).any fun q =>
        InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
      obtain ⟨c, x⟩ := r
      exact InvC.bind (InvC.emitDecl (fun hh => hh.2 _ sigOK_return)) fun _ => InvC.pure fun _ => trivial
    · split
      · exact InvC.bind (InvC.throw' (Q := fun _ : Unit => True) _) fun _ => InvC.pure fun _ => trivial
      · exact InvC.pure fun _ => trivial
    · exact InvC.throw' _
  · refine InvC.bind (compileTerm_C hG List.nil t (LcnfProof.PassB5.consts_reachable lenv t)).any fun q =>
      InvC.bind (InvC.mat hG (fun hh => hh.2)) fun r => ?_
    obtain ⟨c, x⟩ := r
    refine InvC.bind (InvC.emitDecl (fun hh => hh.2 _ sigOK_return)) fun _ => ?_
    have hbox : InvC lenv D True (fun d => ∃ f ps b, d = mkDecl f ps b ∧ sigOK (PgD D) (wrapC b))
        PassB.boxDecl := by
      unfold PassB.boxDecl
      exact InvC.bind InvC.freshVar fun _ => InvC.bind (InvC.boxV hG) fun p => by
        obtain ⟨c, y⟩ := p
        exact InvC.pure fun hh => ⟨_, _, _, rfl, hh.2 _ sigOK_return⟩
    refine InvC.bind hbox.any fun d => InvC.bind (InvC.emitDecl' fun hh => hh.2) fun _ => ?_
    have hw : ∀ ind c, InvC lenv D True (fun d => ∃ f ps b, d = mkDecl f ps b ∧ sigOK (PgD D) (wrapC b))
        (PassB.wrapDecl ind c) := by
      intro ind c
      unfold PassB.wrapDecl
      refine InvC.bind (InvC.ctorArity _ _) fun _ => ?_
      refine InvC.bind (InvC.mapM_len (fun _ => InvC.freshVar) _) fun _ => ?_
      refine InvC.bind (InvC.bindV_triv (by intro f a; constructor <;> (intro e; cases e))) fun p => ?_
      obtain ⟨cc, y⟩ := p
      exact InvC.read_bind (InvC.pure fun hh => ⟨_, _, _, rfl, hh.2 _ sigOK_return⟩)
    refine InvC.bind (InvC.weak (fun _ => ⟨trivial, trivial⟩) (InvC.forIn (I := fun _ => True)
      (fun p _ => ?_) _ _)) fun _ => InvC.pure fun _ => trivial
    obtain ⟨kn, d⟩ := p
    dsimp only
    split
    · refine InvC.bind (InvC.weak (fun _ => ⟨trivial, trivial⟩) (InvC.forIn (I := fun _ => True)
        (fun q _ => ?_) _ _)) fun _ => InvC.pure fun _ => trivial
      obtain ⟨oib, j⟩ := q
      dsimp only
      refine InvC.bind (InvC.weak (fun _ => ⟨trivial, trivial⟩) (InvC.forIn (I := fun _ => True)
        (fun c _ => ?_) _ _)) fun _ => InvC.pure fun _ => trivial
      refine InvC.bind (InvC.ctorArity _ _) fun _ => ?_
      split
      · exact InvC.bind (hw _ _).any fun d => InvC.bind (InvC.emitDecl' fun hh => hh.2) fun _ =>
          InvC.pure fun _ => trivial
      · exact InvC.pure fun _ => trivial
    · exact InvC.pure fun _ => trivial

/-- **The callee signatures of pass B's output, from the global facts `GlobP`.** -/
theorem passBOut_sigOK {out : PassBOut} (hD : D = out.decls) (ho : passBOut lenv t = .ok out) :
    ∀ d ∈ out.decls.toList, ∃ f ps b, d = mkDecl f ps b ∧ sigOK (PgD D) (wrapC b) := by
  obtain ⟨s, hr, rfl⟩ := passBOut_inv ho
  subst hD
  exact ((InvC.program hG).run _ _ _ hr (fun _ h => h) trivial (fun _ h => by simp at h)).1

end

/-! ## The constructor wrappers of the program -/

/-- A loop whose every body yields: the loop invariant `I`, the growth `R` of the carried value,
and the facts `G a` that the body of `a` establishes and that survive growth. -/
theorem forIn_collect {α β : Type} {f : α → β → M (ForInStep β)} {I : β → St → Prop}
    {R : β → β → Prop} {G : α → β → Prop}
    (hR : ∀ b, R b b) (hRt : ∀ a b c, R a b → R b c → R a c)
    (hG : ∀ a b b', G a b → R b b' → G a b') :
    ∀ (l : List α), (∀ a ∈ l, ∀ b st r st', runM (f a b) lenv st = .ok (r, st') → I b st →
      ∃ b', r = .yield b' ∧ I b' st' ∧ R b b' ∧ G a b') →
    ∀ b st b' st', runM (ForIn.forIn l b f) lenv st = .ok (b', st') → I b st →
      I b' st' ∧ R b b' ∧ ∀ a ∈ l, G a b'
  | [], _, b, st, b', st', h, hI => by
    simp only [List.forIn_nil, runM_pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hI, hR b, by simp⟩
  | a :: l, hf, b, st, b', st', h, hI => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, s1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨b1, rfl, hI1, hR1, hG1⟩ := hf a (by simp) b st r s1 h1 hI
    simp only at h2
    obtain ⟨hI2, hR2, hG2⟩ := forIn_collect hR hRt hG l
      (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) b1 s1 b' st' h2 hI1
    refine ⟨hI2, hRt _ _ _ hR1 hR2, ?_⟩
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact hG _ _ _ hG1 hR2
    · exact hG2 a' ha'

/-- The wrapper `n` with its declaration in the state. -/
def WrapIn (lenv : GlobalDeclarations) (n : Name) (st : St) : Prop :=
  ∃ ind c mib oib cb, n = ctorWrapName lenv ind c ∧ InLenv lenv ind.mutualBlockName ∧
    lookupCtor lenv ind c = some (mib, oib, cb) ∧
    ∃ ps b, ps.length = mib.npars + cb.nargs ∧ mkDecl n ps b ∈ st.decls.toList

theorem WrapIn.mono {n : Name} {st st' : St} (h : WrapIn lenv n st) (hle : St.Le st st') :
    WrapIn lenv n st' := by
  obtain ⟨ind, c, mib, oib, cb, e, hin, hl, ps, b, hps, hm⟩ := h
  exact ⟨ind, c, mib, oib, cb, e, hin, hl, ps, b, hps, hle.mem_decls hm⟩

theorem ctorArity_run {ind : InductiveId} {c : Nat} {st st' : St} {n : Nat}
    (h : runM (PassB.ctorArity ind c) lenv st = .ok (n, st')) :
    ∃ mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) ∧ n = mib.npars + cb.nargs ∧ st' = st := by
  unfold PassB.ctorArity at h
  obtain ⟨l, s1, h1, h2⟩ := runM_bind_ok.mp h
  cases h1
  split at h2
  · rename_i mib oib cb hl
    simp only [runM_pure_ok] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨mib, oib, cb, hl, rfl, rfl⟩
  · cases h2

theorem wrapDecl_run {ind : InductiveId} {c : Nat} {st st' : St} {d : Decl .impure}
    (h : runM (PassB.wrapDecl ind c) lenv st = .ok (d, st')) :
    ∃ mib oib cb ps b, lookupCtor lenv ind c = some (mib, oib, cb) ∧
      ps.length = mib.npars + cb.nargs ∧ d = mkDecl (ctorWrapName lenv ind c) ps b := by
  unfold PassB.wrapDecl at h
  obtain ⟨n, s1, h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨mib, oib, cb, hl, rfl, -⟩ := ctorArity_run h1
  obtain ⟨ps, s2, h3, h4⟩ := runM_bind_ok.mp h2
  have hps := mapM_freshVar_len _ h3
  obtain ⟨p, s3, h5, h6⟩ := runM_bind_ok.mp h4
  obtain ⟨cc, y⟩ := p
  obtain ⟨l, s4, h7, h8⟩ := runM_bind_ok.mp h6
  cases h7
  simp only [runM_pure_ok] at h8
  obtain ⟨rfl, -⟩ := h8
  exact ⟨mib, oib, cb, ps, _, hl, by simpa using hps, rfl⟩

/-- **Every constructor of positive arity has its wrapper in pass B's output.** -/
theorem compileProgramM_wraps {t : LBTerm} {st s : St} {u : Unit}
    (h : runM (compileProgramM t) lenv st = .ok (u, s)) :
    ∀ ind c mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) → mib.npars + cb.nargs ≠ 0 →
      InD s.decls (ctorWrapName lenv ind c) (mib.npars + cb.nargs) := by
  simp only [compileProgramM] at h
  obtain ⟨l, st0, h0, h1⟩ := runM_bind_ok.mp h
  cases h0
  obtain ⟨u1, st1, h2, h3⟩ := runM_bind_ok.mp h1
  obtain ⟨⟨c0, a0⟩, st2, h4, h5⟩ := runM_bind_ok.mp h3
  obtain ⟨⟨c, x⟩, st3, h6, h7⟩ := runM_bind_ok.mp h5
  obtain ⟨u2, st4, h8, h9⟩ := runM_bind_ok.mp h7
  obtain ⟨bd, st5, h10, h11⟩ := runM_bind_ok.mp h9
  obtain ⟨u3, st6, h12, h13⟩ := runM_bind_ok.mp h11
  obtain ⟨u4, st7, h14, h15⟩ := runM_bind_ok.mp h13
  simp only [runM_pure_ok] at h15
  obtain ⟨-, rfl⟩ := h15
  refine (fun key => ?_) (forIn_collect (lenv := lenv) (I := fun d st => ∀ n ∈ d, WrapIn lenv n st)
    (R := fun d d' : List Name => ∀ x ∈ d, x ∈ d')
    (G := fun (p : Kername × GlobalDecl) d => ∀ mib, p.2 = .inductiveDecl mib → ∀ j oib,
      mib.bodies[j]? = some oib → ∀ c < oib.ctors.length, ∀ mib' oib' cb',
        lookupCtor lenv ⟨p.1, j⟩ c = some (mib', oib', cb') → mib'.npars + cb'.nargs ≠ 0 →
          ctorWrapName lenv ⟨p.1, j⟩ c ∈ d)
    (fun _ _ h => h) (fun _ _ _ h1 h2 x hx => h2 x (h1 x hx))
    (fun _ _ _ hg hr mib e j oib hj c hc mib' oib' cb' hl hne => hr _ (hg mib e j oib hj c hc mib' oib' cb' hl hne))
    lenv ?_ List.nil st6 u4 st7 h14 (by simp))
  · obtain ⟨hI, -, hG⟩ := key
    intro ind c mib oib cb hl hne
    obtain ⟨hmem, hj, hc⟩ := lookupCtor_spec hl
    have hcl : c < oib.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
    have hin := hG _ hmem mib rfl ind.idx oib hj c hcl mib oib cb (by cases ind; exact hl) hne
    obtain ⟨ind', c', mib', oib', cb', e, hin', hl', ps, b, hps, hm⟩ := hI _ hin
    have hind : ind = ⟨ind.mutualBlockName, ind.idx⟩ := by cases ind; rfl
    rw [← hind] at e
    obtain ⟨rfl, rfl⟩ := ctorWrapName_inj ⟨_, hmem⟩ hin' e
    rw [hl] at hl'
    simp only [Option.some.injEq, Prod.mk.injEq] at hl'
    obtain ⟨rfl, rfl, rfl⟩ := hl'
    rw [← hind] at hm
    exact ⟨ps, b, hm, hps⟩
  · rintro ⟨kn, gd⟩ hmem done st r st' hr hI
    dsimp only at hr
    cases gd with
    | inductiveDecl mib =>
      obtain ⟨b1, s1, h1, h2⟩ := runM_bind_ok.mp hr
      simp only [runM_pure_ok] at h2
      obtain ⟨rfl, rfl⟩ := h2
      refine (fun key => ?_) (forIn_collect (lenv := lenv) (I := fun d st => ∀ n ∈ d, WrapIn lenv n st)
        (R := fun d d' : List Name => ∀ x ∈ d, x ∈ d')
        (G := fun (q : OneInductiveBody × Nat) d => ∀ c < q.1.ctors.length, ∀ mib' oib' cb',
          lookupCtor lenv ⟨kn, q.2⟩ c = some (mib', oib', cb') → mib'.npars + cb'.nargs ≠ 0 →
            ctorWrapName lenv ⟨kn, q.2⟩ c ∈ d)
        (fun _ _ h => h) (fun _ _ _ h1 h2 x hx => h2 x (h1 x hx))
        (fun _ _ _ hg hr c hc mib' oib' cb' hl hne => hr _ (hg c hc mib' oib' cb' hl hne))
        _ ?_ done st b1 s1 h1 hI)
      · obtain ⟨hI1, hR1, hG1⟩ := key
        refine ⟨b1, rfl, hI1, hR1, ?_⟩
        intro mib0 e j oib hj c hc mib' oib' cb' hl hne
        cases e
        have hjl : j < mib.bodies.length := (List.getElem?_eq_some_iff.mp hj).1
        have hz : (oib, j) ∈ mib.bodies.zip (List.range mib.bodies.length) := by
          refine List.mem_iff_getElem?.mpr ⟨j, ?_⟩
          simp [List.getElem?_zip_eq_some, hj, List.getElem?_range hjl]
        exact hG1 _ hz c hc mib' oib' cb' hl hne
      · rintro ⟨oib, j⟩ hq done2 st2 r2 st2' hr2 hI2
        dsimp only at hr2
        obtain ⟨b2, s2, h3, h4⟩ := runM_bind_ok.mp hr2
        simp only [runM_pure_ok] at h4
        obtain ⟨rfl, rfl⟩ := h4
        refine (fun key => ?_) (forIn_collect (lenv := lenv) (I := fun d st => ∀ n ∈ d, WrapIn lenv n st)
          (R := fun d d' : List Name => ∀ x ∈ d, x ∈ d')
          (G := fun (c : Nat) d => ∀ mib' oib' cb',
            lookupCtor lenv ⟨kn, j⟩ c = some (mib', oib', cb') → mib'.npars + cb'.nargs ≠ 0 →
              ctorWrapName lenv ⟨kn, j⟩ c ∈ d)
          (fun _ _ h => h) (fun _ _ _ h1 h2 x hx => h2 x (h1 x hx))
          (fun _ _ _ hg hr mib' oib' cb' hl hne => hr _ (hg mib' oib' cb' hl hne))
          _ ?_ done2 st2 b2 s2 h3 hI2)
        · obtain ⟨hI3, hR3, hG3⟩ := key
          exact ⟨b2, rfl, hI3, hR3, fun c hc => hG3 c (List.mem_range.mpr hc)⟩
        · intro c _ done3 st3 r3 st3' hr3 hI3'
          obtain ⟨n, s3, h5, h6⟩ := runM_bind_ok.mp hr3
          obtain ⟨mib1, oib1, cb1, hl1, rfl, rfl⟩ := ctorArity_run h5
          split at h6
          · rename_i hcond
            obtain ⟨d, s4, h7, h8⟩ := runM_bind_ok.mp h6
            obtain ⟨_, s5, h9, h10⟩ := runM_bind_ok.mp h8
            simp only [runM_pure_ok] at h10
            obtain ⟨rfl, rfl⟩ := h10
            obtain ⟨mib2, oib2, cb2, ps, b, hl2, hps, rfl⟩ := wrapDecl_run h7
            obtain ⟨hle9, hm9⟩ := runM_emitDecl_inv h9
            have hle := (Mono.wrapDecl _ _).le _ _ _ _ h7 |>.trans hle9
            refine ⟨_, rfl, ?_, fun x hx => List.mem_cons_of_mem _ hx, fun _ _ _ _ _ => List.mem_cons_self⟩
            intro n hn
            rcases List.mem_cons.mp hn with rfl | hn
            · exact ⟨⟨kn, j⟩, c, mib2, oib2, cb2, rfl, ⟨_, hmem⟩, hl2, ps, b, hps, hm9⟩
            · exact (hI3' n hn).mono hle
          · rename_i hcond
            simp only [runM_pure_ok] at h6
            obtain ⟨rfl, rfl⟩ := h6
            refine ⟨_, rfl, hI3', fun _ h => h, ?_⟩
            intro mib' oib' cb' hl hne
            rw [hl1] at hl
            simp only [Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨rfl, rfl, rfl⟩ := hl
            simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, bne_iff_ne, ne_eq,
              not_and] at hcond
            by_contra hn
            exact hcond (by simpa using hn) hne
    | _ =>
      simp only [runM_pure_ok] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨done, rfl, hI, fun _ h => h, fun mib e => by cases e⟩

/-! ## The callee signatures of pass B's output -/

theorem nodup_of_namesP2 {ds : List (Decl .impure)} (h : namesP2 ds = true) :
    (ds.map (·.name)).Nodup := by
  unfold namesP2 namesB2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have h1 := (List.nodup_append.mp h0).1
  rw [show (ds.map fun d => mangle (nameStr d.name)) = (ds.map (·.name)).map (fun n => mangle (nameStr n))
    by simp [List.map_map, Function.comp_def]] at h1
  exact List.Nodup.of_map _ h1

/-- The global facts hold for pass B's output on a program of `WfLBE3`. -/
theorem globP_passBOut {p : Pipeline.Spec.LProg} {out : PassBOut} (hp : WfLBE3 p)
    (ho : passBOut p.1 p.2 = .ok out) : GlobP p.1 (reachable p.1 p.2) out.decls := by
  have hnd := nodup_of_namesP2 (namesP2_passBOut hp.toWfLBE2.toWfLBE.ops hp.toWfLBE2.toWfLBE.wf.input ho)
  have hwc := wcheck_of_wfLBE hp.toWfLBE2.toWfLBE ho
  obtain ⟨s, hr, rfl⟩ := passBOut_inv ho
  obtain ⟨hcst, -, x, y, hbox⟩ := LcnfProof.PassB.N.compileProgramM_inv hr
  refine ⟨⟨hnd, hwc⟩, ⟨[x], _, hbox, rfl⟩, compileProgramM_wraps hr, ?_, ?_⟩
  · intro kn hk b hl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hm⟩ := hcst kn hk _ b hl rfl
    exact ⟨[], _, hm, rfl⟩
  · intro kn hk op hl hop
    have h := List.all_eq_true.mp hp.toWfLBE2.toWfLBE.ops kn hk
    simp only [hl, hop] at h
    exact List.contains_iff_mem.mp h

/-- **The callee signatures of pass B's output** (`B_sig_statement`). -/
theorem B_sig : Asm.B_sig_statement := by
  intro p out hp ho f ps b hm
  have hG := globP_passBOut hp ho
  obtain ⟨d, hd, e⟩ := List.mem_map.mp hm
  obtain ⟨f', ps', b', rfl, hsig⟩ := passBOut_sigOK hG rfl ho d hd
  rw [wrapDecl_mkDecl] at e
  obtain ⟨-, -, rfl⟩ := mkDecl_inj e
  exact hsig

/-- **`B_chk_decls_statement`**: every declaration of pass B's output passes the emitter's
fragment check `chk`. -/
theorem B_chk_decls : B_chk_decls_statement := Asm.B_chk_decls_of_sig B_sig

/-- **Pass B establishes `WfPure`** at every program that satisfies `WfLBE3`. -/
theorem B_wf_corrected3 : B_wf_corrected3_statement := Asm.B_wf_corrected3_of_sig B_sig

end LcnfProof.PassB.N.WfB.Callee
