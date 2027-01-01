import PureVeir.Proof.RcRlink.FrontS

/-!
# Reference counts with sets of live variables

`RC.fv` of pure-veir gives the free variables of a code as a list with repetitions, and each jump to a join point repeats the list of the
join point: with join points inside join points the list grows exponentially (`ShaFast`: more than a minute for one function). `rcCode` and
`rcCodeB` only ask whether a variable is in the list, and compute the list again at each `let`. `rcS` and `rbS` ask a set; `goS` and `goB`
also give the set and the code in one pass. The code is the same (`rcCode_eq`, `rcCodeB_eq`, `@[csimp]`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Compiler

namespace Middle.RouteRR.Fast

abbrev Vars := Std.HashSet FVarId

/-- `s` with the variables `l`. -/
def ins (s : Vars) (l : List FVarId) : Vars := l.foldl (·.insert ·) s

theorem mem_ins {x : FVarId} : ∀ {l : List FVarId} {s : Vars}, x ∈ ins s l ↔ x ∈ l ∨ x ∈ s
  | [], s => by simp [ins]
  | y :: l, s => by
    have := mem_ins (x := x) (l := l) (s := s.insert y)
    simp only [ins, List.foldl_cons] at this ⊢
    rw [this, Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq]
    grind

mutual
/-- `RC.fv` as a set. -/
def fvS (J : FVarId → List FVarId) : Code .impure → Vars
  | .let d k => ins ((fvS J k).erase d.fvarId) (RC.letVars d.value)
  | .jp (.mk y _ ps _ v) k =>
    let b := (fvS J v).toList.filter fun x => !ps.toList.any (·.fvarId == x)
    fvS (fun j => if j == y then b else J j) k
  | .jmp j args => ins (ins ∅ (J j)) (RC.argsVars args)
  | .cases (.mk _ _ x alts) => (fvAs J alts).insert x
  | .return x => ins ∅ [x]
  | .unreach _ => ∅
  | .uset x _ y k _ => ins (fvS J k) [x, y]
  | .sset x _ _ y _ k _ => ins (fvS J k) [x, y]
  | .inc x _ _ _ k _ => ins (fvS J k) [x]
  | .dec x _ _ _ _ k _ => ins (fvS J k) [x]
  | .oset x _ y k _ => ins (fvS J k) (x :: RC.argVars y)
  | .setTag x _ k _ => ins (fvS J k) [x]
  | .del x k _ => ins (fvS J k) [x]

def fvAs (J : FVarId → List FVarId) : Array (Alt .impure) → Vars
  | ⟨l⟩ => fvAl J l

def fvAl (J : FVarId → List FVarId) : List (Alt .impure) → Vars
  | [] => ∅
  | a :: l => fvA J a ∪ fvAl J l

def fvA (J : FVarId → List FVarId) : Alt .impure → Vars
  | .alt _ _ c _ => fvS J c
  | .ctorAlt _ c _ => fvS J c
  | .default c => fvS J c
end

/-- Two tables of the join points with the same members. -/
def SameJ (J J' : FVarId → List FVarId) : Prop := ∀ j x, x ∈ J j ↔ x ∈ J' j

mutual
theorem mem_fvS {x : FVarId} : ∀ {J J' : FVarId → List FVarId}, SameJ J J' → ∀ c, x ∈ fvS J c ↔ x ∈ RC.fv J' c
  | J, J', h, .let d k => by
    rw [fvS, RC.fv, mem_ins, Std.HashSet.mem_erase, mem_fvS h k, List.mem_append, List.mem_filter]
    grind
  | J, J', h, .jp (.mk y n ps t v) k => by
    rw [fvS, RC.fv]
    refine mem_fvS (fun j z => ?_) k
    by_cases hj : (j == y) = true
    · have := mem_fvS (x := z) h v
      simp [hj, FunDecl.fvarId, FunDecl.params, FunDecl.value, this]
    · simp [hj, FunDecl.fvarId, h j z]
  | J, J', h, .jmp j args => by rw [fvS, RC.fv, mem_ins, mem_ins]; simp [h j x]
  | J, J', h, .cases (.mk tn rt y ⟨l⟩) => by
    rw [fvS, RC.fv, fvAs, Std.HashSet.mem_insert, mem_fvAl h l, List.mem_cons, beq_iff_eq]
    refine or_congr eq_comm ?_
    simp [Cases.alts]
  | J, J', h, .return y => by rw [fvS, RC.fv, mem_ins]; simp
  | J, J', h, .unreach _ => by rw [fvS, RC.fv]; simp
  | J, J', h, .uset a i y k _ => by rw [fvS, RC.fv, mem_ins, mem_fvS h k]; simp [or_assoc]
  | J, J', h, .sset a i o y t k _ => by rw [fvS, RC.fv, mem_ins, mem_fvS h k]; simp [or_assoc]
  | J, J', h, .inc a n c p k _ => by rw [fvS, RC.fv, mem_ins, mem_fvS h k]; simp
  | J, J', h, .dec a n c p o k _ => by rw [fvS, RC.fv, mem_ins, mem_fvS h k]; simp
  | J, J', h, .oset a i y k _ => by rw [fvS, RC.fv, mem_ins, mem_fvS h k]; simp [or_assoc]
  | J, J', h, .setTag a i k _ => by rw [fvS, RC.fv, mem_ins, mem_fvS h k]; simp
  | J, J', h, .del a k _ => by rw [fvS, RC.fv, mem_ins, mem_fvS h k]; simp

theorem mem_fvAl {x : FVarId} : ∀ {J J' : FVarId → List FVarId}, SameJ J J' → ∀ l,
    x ∈ fvAl J l ↔ ∃ a ∈ l, x ∈ RC.fv J' a.getCode
  | J, J', h, [] => by rw [fvAl]; simp
  | J, J', h, a :: l => by
    have h1 := mem_fvA (x := x) h a
    have h2 := mem_fvAl (x := x) h l
    rw [Std.HashSet.mem_iff_contains] at h1 h2 ⊢
    rw [fvAl, Std.HashSet.contains_union, Bool.or_eq_true, h1, h2]
    simp

theorem mem_fvA {x : FVarId} : ∀ {J J' : FVarId → List FVarId}, SameJ J J' → ∀ a, x ∈ fvA J a ↔ x ∈ RC.fv J' a.getCode
  | _, _, _, .alt _ _ _ h => nomatch h
  | J, J', h, .ctorAlt _ c _ => by rw [fvA]; exact mem_fvS h c
  | J, J', h, .default c => by rw [fvA]; exact mem_fvS h c
end

/-- `RC.live` as a set. -/
def liveS (C : RC.Ctx) (c : Code .impure) : Vars := fvS C.jpFV c

theorem liveS_eq (C : RC.Ctx) (c : Code .impure) (x : FVarId) : (liveS C c).contains x = (RC.live C c).contains x := by
  rw [Bool.eq_iff_iff, ← Std.HashSet.mem_iff_contains, List.contains_iff_mem]
  exact mem_fvS (fun _ _ => Iff.rfl) c

/-- The variables that a join point owns. -/
theorem own_eq (C : RC.Ctx) (Δ : List FVarId) (ps : Array (Param .impure)) (v : Code .impure) :
    (Δ.filter fun x => (RC.live C v).contains x && !ps.toList.any (·.fvarId == x)) =
      Δ.filter fun x => ((RC.live C v).filter fun x => !ps.toList.any (·.fvarId == x)).contains x := by
  congr 1
  funext x
  rw [Bool.eq_iff_iff]
  simp

mutual
/-- `RC.rcCode` with sets. -/
def rcS (C : RC.Ctx) (Δ : List FVarId) : Code .impure → Code .impure
  | .let d k =>
    let Lk := liveS C k
    let cons := RC.consumed C d.value
    let consD := cons.eraseDups
    let pre := consD.filterMap fun x =>
      if Δ.contains x then some (x, (RC.count cons x + if Lk.contains x then 1 else 0) - 1) else none
    let dead := Δ.filter fun x => !Lk.contains x && !consD.contains x
    let y := d.fvarId
    let isProj := match d.value with | .oproj .. => true | _ => false
    let yOwned := C.isObj y && Lk.contains y
    let Δ' := (Δ.filter fun x => Lk.contains x) ++ if yOwned then [y] else []
    let post := fun k => RC.initAfter C y d.value
      (let k := RC.decs dead k
       if C.isObj y && !Lk.contains y && !isProj then RC.mkDec y k else if isProj && yOwned then RC.mkInc y 1 k else k)
    RC.incs pre (.let d (post (rcS C Δ' k)))
  | .jp (.mk j n ps t v) k =>
    let d : FunDecl .impure := .mk j n ps t v
    let lb := liveS C v
    let own := Δ.filter fun x => lb.contains x && !ps.toList.any (·.fvarId == x)
    let os := RC.objParams C ps
    let C' := { C with jps := (j, ps.toList.map fun p => C.isObj p.fvarId, own) :: C.jps }
    .jp (RC.funWith d (RC.decs (os.filter fun x => !lb.contains x) (rcS C (own ++ os.filter fun x => lb.contains x) v))) (rcS C' Δ k)
  | .jmp j args => RC.settle Δ (RC.ownedArgs C (C.jpObj j) args ++ C.jpFV j) (.jmp j args)
  | .cases (.mk tn rt x alts) => .cases (.mk tn rt x (rcSs C Δ alts))
  | .return x => RC.settle Δ (if C.isObj x then [x] else []) (.return x)
  | .uset x i y k h =>
    let Lk := liveS C k
    .uset x i y (RC.decs (Δ.filter fun z => !Lk.contains z) (rcS C (Δ.filter fun z => Lk.contains z) k)) h
  | .sset x i o y t k h =>
    let Lk := liveS C k
    .sset x i o y t (RC.decs (Δ.filter fun z => !Lk.contains z) (rcS C (Δ.filter fun z => Lk.contains z) k)) h
  | c => c

def rcSs (C : RC.Ctx) (Δ : List FVarId) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨rcSl C Δ l⟩

def rcSl (C : RC.Ctx) (Δ : List FVarId) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => rcSa C Δ a :: rcSl C Δ l

def rcSa (C : RC.Ctx) (Δ : List FVarId) : Alt .impure → Alt .impure
  | .ctorAlt i c h =>
    let la := liveS C c
    RC.altWith (.ctorAlt i c h) (RC.decs (Δ.filter fun x => !la.contains x) (rcS C (Δ.filter fun x => la.contains x) c))
  | .default c =>
    let la := liveS C c
    RC.altWith (.default c) (RC.decs (Δ.filter fun x => !la.contains x) (rcS C (Δ.filter fun x => la.contains x) c))
end

/-- What `rcCode` makes of an alternative. -/
def altR (C : RC.Ctx) (Δ : List FVarId) (a : Alt .impure) : Alt .impure :=
  RC.altWith a (RC.decs (Δ.filter fun x => !(RC.live C a.getCode).contains x)
    (RC.rcCode C (Δ.filter fun x => (RC.live C a.getCode).contains x) a.getCode))

theorem cases_attach (tn : Name) (rt : Lean.Expr) (x : FVarId) (l : List (Alt .impure)) (f : Alt .impure → Alt .impure) :
    (Cases.mk tn rt x ⟨l⟩).updateAlts ((Cases.mk tn rt x ⟨l⟩).alts.attach.map fun a => f a.1) = .mk tn rt x ⟨l.map f⟩ := by
  have : (Cases.mk tn rt x (⟨l⟩ : Array (Alt .impure))).alts.attach.map (fun a => f a.1) = (⟨l⟩ : Array (Alt .impure)).map f :=
    Array.attach_map_val _ f
  rw [this]
  simp [Cases.updateAlts]

mutual
theorem rcS_eq : ∀ (C : RC.Ctx) (Δ : List FVarId) (c : Code .impure), rcS C Δ c = RC.rcCode C Δ c
  | C, Δ, .let d k => by
    rw [rcS, RC.rcCode]
    simp only [liveS_eq, rcS_eq]
    rfl
  | C, Δ, .jp (.mk j n ps t v) k => by
    rw [rcS, RC.rcCode]
    simp only [rcS_eq, liveS_eq, own_eq]
    rfl
  | C, Δ, .jmp j args => by rw [rcS, RC.rcCode]
  | C, Δ, .cases (.mk tn rt x ⟨l⟩) => by
    rw [rcS, RC.rcCode, rcSs, rcSl_eq]
    exact congrArg Code.cases (cases_attach tn rt x l (altR C Δ)).symm
  | C, Δ, .return x => by rw [rcS, RC.rcCode]
  | C, Δ, .unreach _ => by simp [rcS, RC.rcCode]
  | C, Δ, .uset x i y k h => by
    rw [rcS, RC.rcCode]
    simp only [liveS_eq, rcS_eq]
  | C, Δ, .sset x i o y t k h => by
    rw [rcS, RC.rcCode]
    simp only [liveS_eq, rcS_eq]
  | C, Δ, .inc .. => by simp [rcS, RC.rcCode]
  | C, Δ, .dec .. => by simp [rcS, RC.rcCode]
  | C, Δ, .oset .. => by simp [rcS, RC.rcCode]
  | C, Δ, .setTag .. => by simp [rcS, RC.rcCode]
  | C, Δ, .del .. => by simp [rcS, RC.rcCode]

theorem rcSl_eq : ∀ (C : RC.Ctx) (Δ : List FVarId) (l : List (Alt .impure)), rcSl C Δ l = l.map (altR C Δ)
  | C, Δ, [] => by rw [rcSl]; rfl
  | C, Δ, a :: l => by rw [rcSl, rcSa_eq, rcSl_eq]; rfl

theorem rcSa_eq : ∀ (C : RC.Ctx) (Δ : List FVarId) (a : Alt .impure), rcSa C Δ a = altR C Δ a
  | _, _, .alt _ _ _ h => nomatch h
  | C, Δ, .ctorAlt i c h => by rw [rcSa]; simp only [liveS_eq, rcS_eq]; rfl
  | C, Δ, .default c => by rw [rcSa]; simp only [liveS_eq, rcS_eq]; rfl
end

mutual
/-- `liveS` and `rcS` in one pass: the live variables of the rest of the code are not computed again at each `let`. -/
def goS (C : RC.Ctx) : Code .impure → Vars × (List FVarId → Code .impure)
  | .let d k =>
    let r := goS C k
    (ins (r.1.erase d.fvarId) (RC.letVars d.value), fun Δ =>
      let Lk := r.1
      let cons := RC.consumed C d.value
      let consD := cons.eraseDups
      let pre := consD.filterMap fun x =>
        if Δ.contains x then some (x, (RC.count cons x + if Lk.contains x then 1 else 0) - 1) else none
      let dead := Δ.filter fun x => !Lk.contains x && !consD.contains x
      let y := d.fvarId
      let isProj := match d.value with | .oproj .. => true | _ => false
      let yOwned := C.isObj y && Lk.contains y
      let Δ' := (Δ.filter fun x => Lk.contains x) ++ if yOwned then [y] else []
      let post := fun k => RC.initAfter C y d.value
        (let k := RC.decs dead k
         if C.isObj y && !Lk.contains y && !isProj then RC.mkDec y k else if isProj && yOwned then RC.mkInc y 1 k else k)
      RC.incs pre (.let d (post (r.2 Δ'))))
  | .jp (.mk j n ps t v) k => (liveS C (.jp (.mk j n ps t v) k), fun Δ =>
    let d : FunDecl .impure := .mk j n ps t v
    let r := goS C v
    let own := Δ.filter fun x => r.1.contains x && !ps.toList.any (·.fvarId == x)
    let os := RC.objParams C ps
    let C' := { C with jps := (j, ps.toList.map fun p => C.isObj p.fvarId, own) :: C.jps }
    .jp (RC.funWith d (RC.decs (os.filter fun x => !r.1.contains x) (r.2 (own ++ os.filter fun x => r.1.contains x)))) ((goS C' k).2 Δ))
  | .cases (.mk tn rt x alts) =>
    let r := goAs C alts
    (r.1.insert x, fun Δ => .cases (.mk tn rt x (r.2 Δ)))
  | .uset x i y k h =>
    let r := goS C k
    (ins r.1 [x, y], fun Δ => .uset x i y (RC.decs (Δ.filter fun z => !r.1.contains z) (r.2 (Δ.filter fun z => r.1.contains z))) h)
  | .sset x i o y t k h =>
    let r := goS C k
    (ins r.1 [x, y], fun Δ => .sset x i o y t (RC.decs (Δ.filter fun z => !r.1.contains z) (r.2 (Δ.filter fun z => r.1.contains z))) h)
  | c => (liveS C c, fun Δ => rcS C Δ c)

def goAs (C : RC.Ctx) : Array (Alt .impure) → Vars × (List FVarId → Array (Alt .impure))
  | ⟨l⟩ =>
    let r := goAl C l
    (r.1, fun Δ => ⟨r.2 Δ⟩)

def goAl (C : RC.Ctx) : List (Alt .impure) → Vars × (List FVarId → List (Alt .impure))
  | [] => (∅, fun _ => [])
  | a :: l =>
    let r := goA C a
    let s := goAl C l
    (r.1 ∪ s.1, fun Δ => r.2 Δ :: s.2 Δ)

def goA (C : RC.Ctx) : Alt .impure → Vars × (List FVarId → Alt .impure)
  | .ctorAlt i c h =>
    let r := goS C c
    (r.1, fun Δ => RC.altWith (.ctorAlt i c h) (RC.decs (Δ.filter fun x => !r.1.contains x) (r.2 (Δ.filter fun x => r.1.contains x))))
  | .default c =>
    let r := goS C c
    (r.1, fun Δ => RC.altWith (.default c) (RC.decs (Δ.filter fun x => !r.1.contains x) (r.2 (Δ.filter fun x => r.1.contains x))))
end

mutual
theorem goS_eq : ∀ (C : RC.Ctx) (c : Code .impure), goS C c = (liveS C c, fun Δ => rcS C Δ c)
  | C, .let d k => by rw [goS, goS_eq C k]; simp only [liveS, fvS, rcS]
  | C, .jp (.mk j n ps t v) k => by rw [goS]; simp only [goS_eq, rcS]
  | C, .cases (.mk tn rt x ⟨l⟩) => by rw [goS, goAs, goAl_eq C l]; simp only [liveS, fvS, fvAs, rcS, rcSs]
  | C, .uset x i y k h => by rw [goS, goS_eq C k]; simp only [liveS, fvS, rcS]
  | C, .sset x i o y t k h => by rw [goS, goS_eq C k]; simp only [liveS, fvS, rcS]
  | C, .jmp .. | C, .return _ | C, .unreach _ | C, .inc .. | C, .dec .. | C, .oset .. | C, .setTag .. | C, .del .. => by simp [goS]

theorem goAl_eq : ∀ (C : RC.Ctx) (l : List (Alt .impure)), goAl C l = (fvAl C.jpFV l, fun Δ => rcSl C Δ l)
  | C, [] => by rw [goAl]; simp only [fvAl, rcSl]
  | C, a :: l => by rw [goAl, goA_eq C a, goAl_eq C l]; simp only [fvAl, rcSl]

theorem goA_eq : ∀ (C : RC.Ctx) (a : Alt .impure), goA C a = (fvA C.jpFV a, fun Δ => rcSa C Δ a)
  | _, .alt _ _ _ h => nomatch h
  | C, .ctorAlt i c h => by rw [goA, goS_eq C c]; simp only [liveS, fvA, rcSa]
  | C, .default c => by rw [goA, goS_eq C c]; simp only [liveS, fvA, rcSa]
end

/-- `RC.rcCode` in one pass. -/
def rcF (C : RC.Ctx) (Δ : List FVarId) (c : Code .impure) : Code .impure := (goS C c).2 Δ

@[csimp] theorem rcCode_eq : @RC.rcCode = @rcF := by
  funext C Δ c
  rw [rcF, goS_eq]
  exact (rcS_eq C Δ c).symm

/-- The code of a function or of an alternative: the owned variables that it does not use are freed first. -/
def tailF (C : RC.Ctx) (Δ : List FVarId) (c : Code .impure) : Code .impure :=
  let r := goS C c
  RC.decs (Δ.filter fun x => !r.1.contains x) (r.2 (Δ.filter fun x => r.1.contains x))

theorem tailF_eq (C : RC.Ctx) (Δ : List FVarId) (c : Code .impure) : tailF C Δ c =
    RC.decs (Δ.filter fun x => !(RC.live C c).contains x) (RC.rcCode C (Δ.filter fun x => (RC.live C c).contains x) c) := by
  simp only [tailF, goS_eq, liveS_eq, rcS_eq]

/-! ## With borrowed parameters -/

mutual
/-- `RCB.rcCodeB` with sets. -/
def rbS (C : RCB.CtxB) (Δ : List FVarId) : Code .impure → Code .impure
  | .let d k =>
    let Lk := liveS C.toCtx k
    let cons := RC.consumed C.toCtx d.value
    let consD := cons.eraseDups
    let bu := RCB.borUses C d.value
    let pre := consD.filterMap fun x =>
      if Δ.contains x then some (x, (RC.count cons x + if Lk.contains x || bu.contains x then 1 else 0) - 1)
      else if C.bor.contains x then some (x, RC.count cons x) else none
    let dead := Δ.filter fun x => !Lk.contains x && (!consD.contains x || bu.contains x)
    let y := d.fvarId
    let isProj := match d.value with | .oproj .. => true | _ => false
    let yBor := C.projB && C.isObj y && match d.value with | .oproj _ x _ => C.bor.contains x | _ => false
    let yOwned := C.isObj y && Lk.contains y && !yBor
    let Δ' := (Δ.filter fun x => Lk.contains x) ++ if yOwned then [y] else []
    let C' := if yBor then { C with bor := y :: C.bor } else C
    let post := fun k => RC.initAfter C.toCtx y d.value
      (let k := RC.decs dead k
       if C.isObj y && !Lk.contains y && !isProj then RC.mkDec y k else if isProj && yOwned then RC.mkInc y 1 k else k)
    RC.incs pre (.let d (post (rbS C' Δ' k)))
  | .jp (.mk j n ps t v) k =>
    let d : FunDecl .impure := .mk j n ps t v
    let lb := liveS C.toCtx v
    let own := Δ.filter fun x => lb.contains x && !ps.toList.any (·.fvarId == x)
    let os := RC.objParams C.toCtx ps
    let C' := { C with jps := (j, ps.toList.map fun p => C.isObj p.fvarId, own) :: C.jps }
    .jp (RC.funWith d (RC.decs (os.filter fun x => !lb.contains x) (rbS C (own ++ os.filter fun x => lb.contains x) v))) (rbS C' Δ k)
  | .jmp j args => RCB.settleB C Δ (RC.ownedArgs C.toCtx (C.jpObj j) args ++ C.jpFV j) (.jmp j args)
  | .cases (.mk tn rt x alts) => .cases (.mk tn rt x (rbSs C Δ alts))
  | .return x => RCB.settleB C Δ (if C.isObj x then [x] else []) (.return x)
  | .uset x i y k h =>
    let Lk := liveS C.toCtx k
    .uset x i y (RC.decs (Δ.filter fun z => !Lk.contains z) (rbS C (Δ.filter fun z => Lk.contains z) k)) h
  | .sset x i o y t k h =>
    let Lk := liveS C.toCtx k
    .sset x i o y t (RC.decs (Δ.filter fun z => !Lk.contains z) (rbS C (Δ.filter fun z => Lk.contains z) k)) h
  | c => c

def rbSs (C : RCB.CtxB) (Δ : List FVarId) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨rbSl C Δ l⟩

def rbSl (C : RCB.CtxB) (Δ : List FVarId) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => rbSa C Δ a :: rbSl C Δ l

def rbSa (C : RCB.CtxB) (Δ : List FVarId) : Alt .impure → Alt .impure
  | .ctorAlt i c h =>
    let la := liveS C.toCtx c
    RC.altWith (.ctorAlt i c h) (RC.decs (Δ.filter fun x => !la.contains x) (rbS C (Δ.filter fun x => la.contains x) c))
  | .default c =>
    let la := liveS C.toCtx c
    RC.altWith (.default c) (RC.decs (Δ.filter fun x => !la.contains x) (rbS C (Δ.filter fun x => la.contains x) c))
end

/-- What `rcCodeB` makes of an alternative. -/
def altB (C : RCB.CtxB) (Δ : List FVarId) (a : Alt .impure) : Alt .impure :=
  RC.altWith a (RC.decs (Δ.filter fun x => !(RC.live C.toCtx a.getCode).contains x)
    (RCB.rcCodeB C (Δ.filter fun x => (RC.live C.toCtx a.getCode).contains x) a.getCode))

mutual
theorem rbS_eq : ∀ (C : RCB.CtxB) (Δ : List FVarId) (c : Code .impure), rbS C Δ c = RCB.rcCodeB C Δ c
  | C, Δ, .let d k => by
    rw [rbS, RCB.rcCodeB]
    simp only [liveS_eq, rbS_eq]
    rfl
  | C, Δ, .jp (.mk j n ps t v) k => by
    rw [rbS, RCB.rcCodeB]
    simp only [rbS_eq, liveS_eq, own_eq]
    rfl
  | C, Δ, .jmp j args => by rw [rbS, RCB.rcCodeB]
  | C, Δ, .cases (.mk tn rt x ⟨l⟩) => by
    rw [rbS, RCB.rcCodeB, rbSs, rbSl_eq]
    exact congrArg Code.cases (cases_attach tn rt x l (altB C Δ)).symm
  | C, Δ, .return x => by rw [rbS, RCB.rcCodeB]
  | C, Δ, .unreach _ => by simp [rbS, RCB.rcCodeB]
  | C, Δ, .uset x i y k h => by
    rw [rbS, RCB.rcCodeB]
    simp only [liveS_eq, rbS_eq]
  | C, Δ, .sset x i o y t k h => by
    rw [rbS, RCB.rcCodeB]
    simp only [liveS_eq, rbS_eq]
  | C, Δ, .inc .. => by simp [rbS, RCB.rcCodeB]
  | C, Δ, .dec .. => by simp [rbS, RCB.rcCodeB]
  | C, Δ, .oset .. => by simp [rbS, RCB.rcCodeB]
  | C, Δ, .setTag .. => by simp [rbS, RCB.rcCodeB]
  | C, Δ, .del .. => by simp [rbS, RCB.rcCodeB]

theorem rbSl_eq : ∀ (C : RCB.CtxB) (Δ : List FVarId) (l : List (Alt .impure)), rbSl C Δ l = l.map (altB C Δ)
  | C, Δ, [] => by rw [rbSl]; rfl
  | C, Δ, a :: l => by rw [rbSl, rbSa_eq, rbSl_eq]; rfl

theorem rbSa_eq : ∀ (C : RCB.CtxB) (Δ : List FVarId) (a : Alt .impure), rbSa C Δ a = altB C Δ a
  | _, _, .alt _ _ _ h => nomatch h
  | C, Δ, .ctorAlt i c h => by rw [rbSa]; simp only [liveS_eq, rbS_eq]; rfl
  | C, Δ, .default c => by rw [rbSa]; simp only [liveS_eq, rbS_eq]; rfl
end

mutual
/-- `liveS` and `rbS` in one pass. -/
def goB (C : RCB.CtxB) : Code .impure → Vars × (List FVarId → Code .impure)
  | .let d k =>
    let y := d.fvarId
    let yBor := C.projB && C.isObj y && match d.value with | .oproj _ x _ => C.bor.contains x | _ => false
    let r := goB (if yBor then { C with bor := y :: C.bor } else C) k
    (ins (r.1.erase d.fvarId) (RC.letVars d.value), fun Δ =>
      let Lk := r.1
      let cons := RC.consumed C.toCtx d.value
      let consD := cons.eraseDups
      let bu := RCB.borUses C d.value
      let pre := consD.filterMap fun x =>
        if Δ.contains x then some (x, (RC.count cons x + if Lk.contains x || bu.contains x then 1 else 0) - 1)
        else if C.bor.contains x then some (x, RC.count cons x) else none
      let dead := Δ.filter fun x => !Lk.contains x && (!consD.contains x || bu.contains x)
      let isProj := match d.value with | .oproj .. => true | _ => false
      let yOwned := C.isObj y && Lk.contains y && !yBor
      let Δ' := (Δ.filter fun x => Lk.contains x) ++ if yOwned then [y] else []
      let post := fun k => RC.initAfter C.toCtx y d.value
        (let k := RC.decs dead k
         if C.isObj y && !Lk.contains y && !isProj then RC.mkDec y k else if isProj && yOwned then RC.mkInc y 1 k else k)
      RC.incs pre (.let d (post (r.2 Δ'))))
  | .jp (.mk j n ps t v) k => (liveS C.toCtx (.jp (.mk j n ps t v) k), fun Δ =>
    let d : FunDecl .impure := .mk j n ps t v
    let r := goB C v
    let own := Δ.filter fun x => r.1.contains x && !ps.toList.any (·.fvarId == x)
    let os := RC.objParams C.toCtx ps
    let C' := { C with jps := (j, ps.toList.map fun p => C.isObj p.fvarId, own) :: C.jps }
    .jp (RC.funWith d (RC.decs (os.filter fun x => !r.1.contains x) (r.2 (own ++ os.filter fun x => r.1.contains x)))) ((goB C' k).2 Δ))
  | .cases (.mk tn rt x alts) =>
    let r := gbAs C alts
    (r.1.insert x, fun Δ => .cases (.mk tn rt x (r.2 Δ)))
  | .uset x i y k h =>
    let r := goB C k
    (ins r.1 [x, y], fun Δ => .uset x i y (RC.decs (Δ.filter fun z => !r.1.contains z) (r.2 (Δ.filter fun z => r.1.contains z))) h)
  | .sset x i o y t k h =>
    let r := goB C k
    (ins r.1 [x, y], fun Δ => .sset x i o y t (RC.decs (Δ.filter fun z => !r.1.contains z) (r.2 (Δ.filter fun z => r.1.contains z))) h)
  | c => (liveS C.toCtx c, fun Δ => rbS C Δ c)

def gbAs (C : RCB.CtxB) : Array (Alt .impure) → Vars × (List FVarId → Array (Alt .impure))
  | ⟨l⟩ =>
    let r := gbAl C l
    (r.1, fun Δ => ⟨r.2 Δ⟩)

def gbAl (C : RCB.CtxB) : List (Alt .impure) → Vars × (List FVarId → List (Alt .impure))
  | [] => (∅, fun _ => [])
  | a :: l =>
    let r := gbA C a
    let s := gbAl C l
    (r.1 ∪ s.1, fun Δ => r.2 Δ :: s.2 Δ)

def gbA (C : RCB.CtxB) : Alt .impure → Vars × (List FVarId → Alt .impure)
  | .ctorAlt i c h =>
    let r := goB C c
    (r.1, fun Δ => RC.altWith (.ctorAlt i c h) (RC.decs (Δ.filter fun x => !r.1.contains x) (r.2 (Δ.filter fun x => r.1.contains x))))
  | .default c =>
    let r := goB C c
    (r.1, fun Δ => RC.altWith (.default c) (RC.decs (Δ.filter fun x => !r.1.contains x) (r.2 (Δ.filter fun x => r.1.contains x))))
end

/-- More borrowed variables do not change what is live. -/
theorem jpFV_bor (C : RCB.CtxB) (b : Bool) (B : List FVarId) : (if b then { C with bor := B } else C).toCtx = C.toCtx := by
  cases b <;> rfl

mutual
theorem goB_eq : ∀ (C : RCB.CtxB) (c : Code .impure), goB C c = (liveS C.toCtx c, fun Δ => rbS C Δ c)
  | C, .let d k => by rw [goB]; simp only [goB_eq, liveS, jpFV_bor, fvS, rbS]; rfl
  | C, .jp (.mk j n ps t v) k => by rw [goB]; simp only [goB_eq, rbS]
  | C, .cases (.mk tn rt x ⟨l⟩) => by rw [goB, gbAs, gbAl_eq C l]; simp only [liveS, fvS, fvAs, rbS, rbSs]
  | C, .uset x i y k h => by rw [goB, goB_eq C k]; simp only [liveS, fvS, rbS]
  | C, .sset x i o y t k h => by rw [goB, goB_eq C k]; simp only [liveS, fvS, rbS]
  | C, .jmp .. | C, .return _ | C, .unreach _ | C, .inc .. | C, .dec .. | C, .oset .. | C, .setTag .. | C, .del .. => by simp [goB]

theorem gbAl_eq : ∀ (C : RCB.CtxB) (l : List (Alt .impure)), gbAl C l = (fvAl C.jpFV l, fun Δ => rbSl C Δ l)
  | C, [] => by rw [gbAl]; simp only [fvAl, rbSl]
  | C, a :: l => by rw [gbAl, gbA_eq C a, gbAl_eq C l]; simp only [fvAl, rbSl]

theorem gbA_eq : ∀ (C : RCB.CtxB) (a : Alt .impure), gbA C a = (fvA C.jpFV a, fun Δ => rbSa C Δ a)
  | _, .alt _ _ _ h => nomatch h
  | C, .ctorAlt i c h => by rw [gbA, goB_eq C c]; simp only [liveS, fvA, rbSa]
  | C, .default c => by rw [gbA, goB_eq C c]; simp only [liveS, fvA, rbSa]
end

/-- `RCB.rcCodeB` in one pass. -/
def rbF (C : RCB.CtxB) (Δ : List FVarId) (c : Code .impure) : Code .impure := (goB C c).2 Δ

@[csimp] theorem rcCodeB_eq : @RCB.rcCodeB = @rbF := by
  funext C Δ c
  rw [rbF, goB_eq]
  exact (rbS_eq C Δ c).symm

/-! ## The callers -/

/-- `RC.rcDecl` with a set. -/
def rcDecl' (P : PureVeir.Impure.IProg) (d : Decl .impure) (init : Bool) : Decl .impure :=
  match d.value with
  | .code b =>
    let C := RC.declCtx P d init
    { d with value := .code (tailF C (RC.objParams C d.params) b) }
  | .extern _ => d

@[csimp] theorem rcDecl_eq : @RC.rcDecl = @rcDecl' := by
  funext P d init
  simp only [rcDecl', tailF_eq]
  rfl

def rcProg' := value_of% RC.rcProg
@[csimp] theorem rcProg_eq : @RC.rcProg = @rcProg' := rfl

/-- `RCB.rcDeclB` with a set. -/
def rcDeclB' (P : PureVeir.Impure.IProg) (S : RCB.Sig) (d : Decl .impure) (init projB : Bool) : Decl .impure :=
  match d.value with
  | .code b =>
    let C := RCB.declCtxB P S d init projB
    let ps := (RC.objParams C.toCtx d.params).filter fun x => !C.bor.contains x
    let r := goB C b
    { d with value := .code (RC.decs (ps.filter fun x => !r.1.contains x) (r.2 (ps.filter fun x => r.1.contains x))) }
  | .extern _ => d

@[csimp] theorem rcDeclB_eq : @RCB.rcDeclB = @rcDeclB' := by
  funext P S d init projB
  simp only [rcDeclB', goB_eq, liveS_eq, rbS_eq]
  rfl

@[csimp] theorem altTail_eq : @PureVeir.Proof.altTail = @tailF := by
  funext C Δ c
  rw [tailF_eq]
  rfl

end Middle.RouteRR.Fast
