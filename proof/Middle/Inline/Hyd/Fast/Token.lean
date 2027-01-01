import Middle.Inline.Hyd.Fast.Live

/-!
# The reuse of cells with one tree of live variables

`rrCode` of pure-veir computes the free variables of the body of each join point, and `rrD`, which looks for the place where a cell dies, computes those of
the rest at each `let`. `rrCodeT` and `rrDT` read them from the notes `annL` (`Live.lean`). The code of an alternative gets its notes again only if its
constructor has a cell.

`rrDT_eq`, `rrCodeT_eq`: they are `rrD` and `rrCode`. `rrProg_csimp`: the pass of a program, with the reached functions in a set.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RCB
open PureVeir.Compiler.RC (fv letVars funWith altWith memoP memoP_eq)

namespace Middle.Inline.Hyd.Fast

/-! ## The notes after a step -/

theorem next_let (J : PM FVarId LS) (d : LetDecl .impure) (k : Code .impure) : (annL J (.let d k)).next = annL J k := by rw [annL]; rfl
theorem next_uset (J : PM FVarId LS) (x : FVarId) (i : Nat) (y : FVarId) (k : Code .impure) (h) :
    (annL J (.uset x i y k h)).next = annL J k := by rw [annL]; rfl
theorem next_sset (J : PM FVarId LS) (x : FVarId) (i o : Nat) (y : FVarId) (t : Lean.Expr) (k : Code .impure) (h) :
    (annL J (.sset x i o y t k h)).next = annL J k := by rw [annL]; rfl

/-- What the body of `d` reads, without the parameters. -/
def jpLS (J : PM FVarId LS) (d : FunDecl .impure) : LS := (annL J d.value).s.dels (d.params.toList.map (·.fvarId))

theorem next_jp (J : PM FVarId LS) (d : FunDecl .impure) (k : Code .impure) : (annL J (.jp d k)).next = annL (J.insert d.fvarId (jpLS J d)) k := by
  rw [annL]; rfl
theorem body_jp (J : PM FVarId LS) (d : FunDecl .impure) (k : Code .impure) : (annL J (.jp d k)).body = annL J d.value := by rw [annL]; rfl
theorem read_jp (J : PM FVarId LS) (d : FunDecl .impure) (k : Code .impure) : (annL J (.jp d k)).read = jpLS J d := by rw [annL]; rfl
theorem alts_cases (J : PM FVarId LS) (cs : Cases .impure) : (annL J (.cases cs)).alts = cs.alts.attach.map fun a => annL J a.1.getCode := by
  rw [annL]; rfl

/-- The map `J` and the function `J'` give the same variables. -/
def SameJ (J : PM FVarId LS) (J' : FVarId → List FVarId) : Prop := ∀ j x, x ∈ Jl J j ↔ x ∈ J' j

theorem SameJ.has {J : PM FVarId LS} {J' : FVarId → List FVarId} (h : SameJ J J') (c : Code .impure) (z : FVarId) :
    (annL J c).s.has z = (fv J' c).contains z := by
  rw [Bool.eq_iff_iff, has_annL, List.contains_iff_mem]
  exact fv_at c fun j => h j z

theorem SameJ.jpLS {J : PM FVarId LS} {J' : FVarId → List FVarId} (h : SameJ J J') (d : FunDecl .impure) (z : FVarId) :
    (jpLS J d).has z = ((fv J' d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))).contains z := by
  rw [Bool.eq_iff_iff, Fast.jpLS, LS.has_dels, h.has, List.contains_iff_mem, List.contains_iff_mem, List.mem_filter, par_iff, and_comm]

theorem SameJ.jp {J : PM FVarId LS} {J' : FVarId → List FVarId} (h : SameJ J J') (d : FunDecl .impure) :
    SameJ (J.insert d.fvarId (Fast.jpLS J d))
      (fun j => if j == d.fvarId then (fv J' d.value).filter fun x => !(d.params.toList.any (·.fvarId == x)) else J' j) := by
  intro j x
  unfold Jl
  rw [PM.get_insert]
  beta_reduce
  by_cases e : d.fvarId = j
  · rw [ite_eq_left e, ite_eq_left (by simp [e])]
    dsimp only
    rw [LS.mem_l, h.jpLS, List.contains_iff_mem]
  · rw [ite_eq_right e, ite_eq_right (by simpa using Ne.symm e)]
    exact h j x

/-! ## The search for the place where a cell dies -/

/-- `rrD` with the notes `a` of the code. -/
def rrDT (chk : Bool) (z : FVarId) (n : Nat) (rrd : RMode) (a : Lv) : Code .impure → Code .impure
  | .let d k =>
    if takes z d.value then .let d k
    else if (letVars d.value).contains z || a.next.s.has z then .let d (rrDT chk z n rrd a.next k)
    else tryReset chk z n (.let d k) rrd
  | .jp d k =>
    if a.read.has z then
      if rrd.jp then .jp (funWith d (rrDT chk z n rrd a.body d.value)) (rrDT chk z n rrd a.next k) else .jp d k
    else if !rrd.jp || a.next.s.has z then .jp d (rrDT chk z n rrd a.next k)
    else tryReset chk z n (.jp d k) rrd
  | .cases cs =>
    if !rrd.jp || a.s.has z then
      .cases (cs.updateAlts (Array.zipWith (fun ⟨c, _⟩ b => altWith c (rrDT chk z n rrd b c.getCode)) cs.alts.attach a.alts))
    else tryReset chk z n (.cases cs) rrd
  | c => if a.s.has z then c else tryReset chk z n c rrd
termination_by c => sizeOf c
decreasing_by all_goals first
  | decreasing_tactic
  | (have := sizeOf_value ‹FunDecl .impure›; simp_wf; omega)
  | (have := sizeOf_alt ‹_ ∈ Cases.alts _›; simp_wf; omega)

/-- **The search with the notes is `rrD`.** -/
theorem rrDT_eq (chk : Bool) (z : FVarId) (n : Nat) (rrd : RMode) (c : Code .impure) : ∀ {J : PM FVarId LS} {J' : FVarId → List FVarId}, SameJ J J' →
    rrDT chk z n rrd (annL J c) c = rrD chk z n J' rrd c := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing c with
  | ind n ih =>
  subst hn
  intro J J' h
  cases c with
  | «let» d k => rw [rrDT, rrD, next_let, h.has, ih _ (by simp <;> omega) k rfl h]
  | jp d k =>
    rw [rrDT, rrD, next_jp, body_jp, read_jp, h.jpLS, h.jp d |>.has, ih _ (by simp <;> omega) k rfl (h.jp d),
      ih _ (by have := sizeOf_value d; simp; omega) d.value rfl h]
  | cases cs =>
    rw [rrDT, rrD, alts_cases, h.has, Array.zipWith_map_right, Array.zipWith_self]
    have : (cs.alts.attach.map fun a => altWith a.1 (rrDT chk z n rrd (annL J a.1.getCode) a.1.getCode)) =
        cs.alts.attach.map fun a => altWith a.1 (rrD chk z n J' rrd a.1.getCode) :=
      Array.map_congr_left fun a _ => by rw [ih _ (by have := sizeOf_alt a.2; simp; omega) a.1.getCode rfl h]
    rw [this]
  | _ => rw [rrDT, rrD, h.has] <;> simp

/-! ## The pass -/

/-- `rrCode` with the notes `a` of the code, for the variables `J` of the join points. -/
def rrCodeT (chk : Bool) (isObj : FVarId → Bool) (rrd : RMode) (J : PM FVarId LS) (a : Lv) : Code .impure → Code .impure
  | .let d k => .let d (rrCodeT chk isObj rrd J a.next k)
  | .jp d k => .jp (funWith d (rrCodeT chk isObj rrd J a.body d.value)) (rrCodeT chk isObj rrd (J.insert d.fvarId a.read) a.next k)
  | .cases cs => .cases (cs.updateAlts (Array.zipWith (fun ⟨b, _⟩ a =>
      let c := rrCodeT chk isObj rrd J a b.getCode
      altWith b (match altObjSize b with
        | some n => if isObj cs.discr then rrDT chk cs.discr n rrd (annL J c) c else c
        | none => c)) cs.alts.attach a.alts))
  | .uset x i y k h => .uset x i y (rrCodeT chk isObj rrd J a.next k) h
  | .sset x i o y t k h => .sset x i o y t (rrCodeT chk isObj rrd J a.next k) h
  | c => c
termination_by c => sizeOf c
decreasing_by all_goals first
  | decreasing_tactic
  | (have := sizeOf_value ‹FunDecl .impure›; simp_wf; omega)
  | (have := sizeOf_alt ‹_ ∈ Cases.alts _›; simp_wf; omega)

/-- **The pass with the notes is `rrCode`.** -/
theorem rrCodeT_eq (chk : Bool) (isObj : FVarId → Bool) (rrd : RMode) (c : Code .impure) : ∀ {J : PM FVarId LS} {J' : FVarId → List FVarId}, SameJ J J' →
    rrCodeT chk isObj rrd J (annL J c) c = rrCode chk isObj J' rrd c := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing c with
  | ind n ih =>
  subst hn
  intro J J' h
  cases c with
  | «let» d k => rw [rrCodeT, rrCode, next_let, ih _ (by simp <;> omega) k rfl h]
  | uset x i y k _ => rw [rrCodeT, rrCode, next_uset, ih _ (by simp <;> omega) k rfl h]
  | sset x i o y t k _ => rw [rrCodeT, rrCode, next_sset, ih _ (by simp <;> omega) k rfl h]
  | jp d k =>
    rw [rrCodeT, rrCode, next_jp, body_jp, read_jp, ih _ (by simp <;> omega) k rfl (h.jp d),
      ih _ (by have := sizeOf_value d; simp; omega) d.value rfl h]
  | cases cs =>
    rw [rrCodeT, rrCode, alts_cases, Array.zipWith_map_right, Array.zipWith_self]
    congr 2
    refine Array.map_congr_left fun a _ => ?_
    dsimp only
    rw [ih _ (by have := sizeOf_alt a.2; simp; omega) a.1.getCode rfl h]
    cases altObjSize a.1 with
    | none => rfl
    | some n => dsimp only; rw [rrDT_eq _ _ _ _ _ h]
  | _ => rw [rrCodeT, rrCode] <;> simp

theorem same_empty : SameJ .empty fun _ => [] := fun j x => by rw [Jl_empty]

/-- `rrProg` with the notes. -/
def rrProgT (P : IProg) (roots : List Name) (chk : Bool := false) (rrd : RMode := { d := false }) : IProg × List (Nat × Option Nat) :=
  let fs := reach P roots
  let H := Std.HashSet.ofList fs
  let tr := fun d : Decl .impure => match d.value with
    | .code b => { d with value := .code (rrCodeT chk (RC.declCtx P d).isObj rrd .empty (annL .empty b) b) }
    | .extern _ => d
  let dec1 := fun f => (P.decl? f).map fun d => if H.contains f then tr d else d
  let P1 := memoP { P with decl? := dec1 } fs
  let shapes := (fs.flatMap fun f => match bodyOf P1 f with
    | some (_, b) => rrShapes b
    | none => []).eraseDups
  let extra := shapes.map fun
    | (n, none) => if chk then ctorDeclRR (resetTName n) (tokenCI n) n else rrDecl (resetName n) 1
    | (n, some t) => if chk || rrd.d then ctorDeclRR (reuseName t n) (reuseCI t n) n else rrDecl (reuseName t n) (n + 1)
  ({ P with decl? := fun f => match P1.decl? f with
    | some d => some d
    | none => extra.find? (·.name == f) }, shapes)

/-- **The pass of a program.** -/
@[csimp] theorem rrProg_csimp : @rrProg = @rrProgT := by
  funext P roots chk rrd
  unfold rrProg rrProgT
  simp only [rrCodeT_eq _ _ _ _ same_empty, Std.HashSet.contains_ofList, memoP_eq]
  rfl

end Middle.Inline.Hyd.Fast
