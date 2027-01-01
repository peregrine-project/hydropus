import Middle.Inline.Pass.Keep
import LcnfProof.Impure.Semantics
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Arguments that nobody reads: the rewriting

A function that has to stay as it is (`Pass/Keep.lean`) keeps its parameters, also one that it does not read. So each call has to pass a value for it. For an erased proof this value is an
object, the closure `passB.box`: `Array.getInternal a i h` made one for each element that is read. Here such an argument becomes `◾`, which is no object, and then the elimination of
dead `let`s removes the value. Functions outside of the set need no such step: they lose the parameter (`Inline/Dpe`).

* A **table** `T` gives for a function a list of flags, `true` for a parameter that is not read. `okC T L c`: the code `c` uses the variables of `L` only as arguments that
  are not read. `okP`: this holds for each function and its parameters with a flag. The theorem (`Sim.lean`) holds for every table that passes `okP`.
* `unC on T c`: the arguments become `◾`; with `on = false` nothing changes (`unC_off`).
* `tableOf K ds`: the table for the functions of `K`. Nothing is proved about it.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Unread

abbrev Cd := Code .impure
abbrev Ar := Arg .impure
abbrev LV := LetValue .impure
/-- `true`: the parameter is not read. Those after the end of the list are read. -/
abbrev Tab := Name → List Bool

/-! ## What may be used -/

def live (L : List FVarId) (x : FVarId) : Bool := !L.contains x

def liveA (L : List FVarId) : Ar → Bool
  | .fvar x => live L x
  | _ => true

/-- A variable of `L` is an argument only where the flag says that it is not read. -/
def okAs (L : List FVarId) : List Bool → List Ar → Bool
  | _, [] => true
  | m, a :: l => (m.headD false || liveA L a) && okAs L m.tail l

def okV (T : Tab) (L : List FVarId) : LV → Bool
  | .ctor _ as _ => okAs L [] as.toList
  | .oproj _ x _ => live L x
  | .uproj _ x _ => live L x
  | .sproj _ _ x _ => live L x
  | .fap f as _ => okAs L (T f) as.toList
  | .pap f as _ => okAs L (T f) as.toList
  | .fvar x as => live L x && okAs L [] as.toList
  | _ => true

mutual
def okC (T : Tab) (L : List FVarId) : Cd → Bool
  | .let d k => okV T L d.value && okC T L k
  | .jp (.mk _ _ _ _ v) k => okC T L v && okC T L k
  | .jmp j as => live L j && okAs L [] as.toList
  | .cases (.mk _ _ x alts) => live L x && okArr T L alts
  | .return x => live L x
  | .uset x _ y k _ => live L x && live L y && okC T L k
  | .sset x _ _ y _ k _ => live L x && live L y && okC T L k
  | _ => true
def okArr (T : Tab) (L : List FVarId) : Array (Alt .impure) → Bool
  | ⟨l⟩ => okAl T L l
def okAl (T : Tab) (L : List FVarId) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => okA T L a && okAl T L l
def okA (T : Tab) (L : List FVarId) : Alt .impure → Bool
  | .alt _ _ c _ => okC T L c
  | .ctorAlt _ c _ => okC T L c
  | .default c => okC T L c
end

/-! ## The rewriting -/

def unAs : List Bool → List Ar → List Ar
  | _, [] => []
  | m, a :: l => (if m.headD false then .erased else a) :: unAs m.tail l

def unV (on : Bool) (T : Tab) : LV → LV
  | .fap f as h => .fap f (if on then ⟨unAs (T f) as.toList⟩ else as) h
  | .pap f as h => .pap f (if on then ⟨unAs (T f) as.toList⟩ else as) h
  | v => v

mutual
/-- The arguments that are not read become `◾`. With `on = false` nothing changes (`unC_off`). -/
def unC (on : Bool) (T : Tab) : Cd → Cd
  | .let d k => .let { d with value := unV on T d.value } (unC on T k)
  | .jp (.mk x n ps t v) k => .jp (.mk x n ps t (unC on T v)) (unC on T k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (unArr on T alts))
  | .uset x i y k h => .uset x i y (unC on T k) h
  | .sset x i off y ty k h => .sset x i off y ty (unC on T k) h
  | c => c
def unArr (on : Bool) (T : Tab) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨unAl on T l⟩
def unAl (on : Bool) (T : Tab) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => unA on T a :: unAl on T l
def unA (on : Bool) (T : Tab) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (unC on T c) h
  | .ctorAlt i c h => .ctorAlt i (unC on T c) h
  | .default c => .default (unC on T c)
end

theorem unV_off (T : Tab) (v : LV) : unV false T v = v := by cases v <;> rfl

mutual
theorem unC_off (T : Tab) : ∀ c : Cd, unC false T c = c
  | .let d k => by simp only [unC, unV_off, unC_off T k]
  | .jp (.mk x n ps t v) k => by simp only [unC, unC_off T v, unC_off T k]
  | .cases (.mk tn rt d ⟨l⟩) => by simp only [unC, unArr, unAl_off T l]
  | .uset x i y k h => by simp only [unC, unC_off T k]
  | .sset x i off y ty k h => by simp only [unC, unC_off T k]
  | .jmp .. => rfl
  | .return _ => rfl
  | .unreach _ => rfl
  | .oset .. => rfl
  | .setTag .. => rfl
  | .inc .. => rfl
  | .dec .. => rfl
  | .del .. => rfl
theorem unAl_off (T : Tab) : ∀ l : List (Alt .impure), unAl false T l = l
  | [] => rfl
  | a :: l => by simp only [unAl, unA_off T a, unAl_off T l]
theorem unA_off (T : Tab) : ∀ a : Alt .impure, unA false T a = a
  | .alt n ps c h => by simp only [unA, unC_off T c]
  | .ctorAlt i c h => by simp only [unA, unC_off T c]
  | .default c => by simp only [unA, unC_off T c]
end

/-! ## The program -/

/-- The functions of `K` stay (`unDecl_keep`). -/
def unDecl (K : Std.HashSet Name) (T : Tab) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (unC (!K.contains d.name) T b)
    | e => e }

theorem unDecl_keep {K : Std.HashSet Name} {T : Tab} {d : Decl .impure} (h : K.contains d.name = true) : unDecl K T d = d := by
  obtain ⟨_, v, _⟩ := d
  cases v with
  | code b => simp only [unDecl, h, Bool.not_true, unC_off]
  | extern _ => rfl

/-- The elements with a flag. -/
def marked : List Bool → List FVarId → List FVarId
  | _, [] => []
  | m, p :: l => if m.headD false then p :: marked m.tail l else marked m.tail l

def pIds (d : Decl .impure) : List FVarId := d.params.toList.map (·.fvarId)

/-- The function does not read its parameters with a flag. -/
def okDecl (T : Tab) (d : Decl .impure) : Bool :=
  decide ((T d.name).length ≤ d.params.size) && match d.value with
    | .code b => okC T (marked (T d.name) (pIds d)) b
    | .extern _ => true

/-- The flags of a table, for functions of the program only. -/
def tab (M : Std.HashMap Name (List Bool)) (ds : Array (Decl .impure)) : Tab := fun f => match M[f]? with
  | some m => if ds.any (·.name == f) then m else []
  | none => []

/-- **The arguments that nobody reads become `◾`**, if the table passes the check. -/
def unWith (K : Std.HashSet Name) (M : Std.HashMap Name (List Bool)) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  if ds.all (okDecl (tab M ds)) then ds.map (unDecl K (tab M ds)) else ds

/-! ## The program, with the table made once -/

/-- The table for functions of the program only, as one map. -/
def only (M : Std.HashMap Name (List Bool)) (ds : Array (Decl .impure)) : Std.HashMap Name (List Bool) :=
  let S : Std.HashSet Name := Std.HashSet.ofList (ds.toList.map (·.name))
  M.filter fun f _ => S.contains f

theorem tab_only (M : Std.HashMap Name (List Bool)) (ds : Array (Decl .impure)) : tab M ds = fun f => ((only M ds)[f]?).getD [] := by
  funext f
  have h : (Std.HashSet.ofList (ds.toList.map (·.name))).contains f = ds.any (·.name == f) := by
    rw [Std.HashSet.contains_ofList, Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_map, Array.mem_toList_iff, Array.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨d, hd, e⟩
      obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hd
      exact ⟨i, hi, e⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨_, Array.getElem_mem hi, e⟩
  unfold tab only
  simp only [Std.HashMap.getElem?_filter', h]
  cases M[f]? with
  | none => rfl
  | some m => cases ds.any (·.name == f) <;> simp [Option.filter]

/-- `unWith` with the table made once: `tab` goes through all functions at each call. -/
def unWithF (K : Std.HashSet Name) (M : Std.HashMap Name (List Bool)) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let M' := only M ds
  let T : Tab := fun f => (M'[f]?).getD []
  if ds.all (okDecl T) then ds.map (unDecl K T) else ds

@[csimp] theorem unWith_csimp : @unWith = @unWithF := by
  funext K M ds
  unfold unWith unWithF
  rw [tab_only]

/-! ## The table

A parameter of a function of `K` is read if the body reads it, or passes it to a parameter of a function of `K` that is read. Each body is walked over once, for all its parameters,
and then the reads go backwards along the calls. -/

/-- A parameter of a function of `K`: the function and the place. -/
abbrev Place := Name × Nat

/-- What a body does with variables: those that it reads, and those that it passes to a function of `K`, with the place. -/
structure Use where
  reads : Std.HashSet FVarId := {}
  gives : List (FVarId × Place) := []

def Use.read (x : FVarId) (u : Use) : Use := { u with reads := u.reads.insert x }

/-- The arguments of a call of `f`. `size f`: the number of parameters of `f`, for a function of `K` with code, and 0 for each other function. -/
def Use.args (size : Name → Nat) (f : Name) (as : Array Ar) (u : Use) : Use :=
  let n := size f
  (as.foldl (fun (q : Use × Nat) a => (match a with
    | .fvar x => if q.2 < n then { q.1 with gives := (x, (f, q.2)) :: q.1.gives } else q.1.read x
    | _ => q.1, q.2 + 1)) (u, 0)).1

def Use.val (size : Name → Nat) (u : Use) : LV → Use
  | .ctor _ as _ => u.args (fun _ => 0) .anonymous as
  | .oproj _ x _ | .uproj _ x _ | .sproj _ _ x _ => u.read x
  | .fap f as _ | .pap f as _ => u.args size f as
  | .fvar x as => (u.read x).args (fun _ => 0) .anonymous as
  | _ => u

partial def Use.code (size : Name → Nat) (u : Use) : Cd → Use
  | .let d k => (u.val size d.value).code size k
  | .jp d k => (u.code size d.value).code size k
  | .jmp j as => (u.read j).args (fun _ => 0) .anonymous as
  | .cases cs => cs.alts.foldl (fun u a => u.code size (match a with | .alt _ _ c _ => c | .ctorAlt _ c _ => c | .default c => c)) (u.read cs.discr)
  | .return x => u.read x
  | .uset x _ y k _ | .sset x _ _ y _ k _ => ((u.read x).read y).code size k
  | _ => u

/-- What the places of the list reach by the edges `next`. -/
partial def closure (next : Place → List Place) : List Place → Std.HashSet Place → Std.HashSet Place
  | [], s => s
  | p :: l, s => if s.contains p then closure next l s else closure next (next p ++ l) (s.insert p)

def tableOf (K : Std.HashSet Name) (ds : Array (Decl .impure)) : Std.HashMap Name (List Bool) :=
  let ks := ds.filter fun d => K.contains d.name && d.value matches .code _
  let sizes : Std.HashMap Name Nat := ks.foldl (fun m d => m.insert d.name d.params.size) {}
  -- The parameters that a body reads, and for each place the parameters that a body passes to it.
  let (R, B) := ks.foldl (fun (q : List Place × Std.HashMap Place (List Place)) d =>
    let u : Use := match d.value with
      | .code b => Use.code (fun f => sizes.getD f 0) {} b
      | _ => {}
    let ps := (pIds d).zipIdx
    let at' : Std.HashMap FVarId (List Nat) := ps.foldl (fun m (p, i) => m.insert p (i :: m.getD p [])) {}
    (ps.foldl (fun R (p, i) => if u.reads.contains p then (d.name, i) :: R else R) q.1,
      u.gives.foldl (fun B (x, p) => (at'.getD x []).foldl (fun B i => B.insert p ((d.name, i) :: B.getD p [])) B) q.2)) ([], {})
  let bad := closure (B.getD · []) R {}
  ks.foldl (fun M d => M.insert d.name ((List.range d.params.size).map fun i => !bad.contains (d.name, i))) {}

/-- **The pass.** -/
def unreadDs (K : Std.HashSet Name) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  if K.isEmpty then ds else unWith K (tableOf K ds) ds

end Middle.Inline.Unread
