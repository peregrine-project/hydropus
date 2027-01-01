import Middle.Inline.Hyd.Defs

/-!
# Applications of join point parameters move to the jumps: the proposals

`jp j f ys := (let r := f as; k)`, where some jump passes a known partial application for `f`, becomes `jp j ys r := k`, and each jump to `j`
computes `f as` itself. There the function is known, so the call is direct and can be inlined. A matcher on several arguments has this form after
erasure. The values that the body builds before the application move with it.

**Nothing here is trusted.** `pushProps` only proposes: `acceptDs` takes a proposal if the checker accepts it (`JE.push` in `Chk.lean`), and
`acceptDs_eval`, `acceptDs_div` hold for every proposal.

**Why the program does not do more work.** A path that enters the body of `j` comes from exactly one jump to `j`. Before, it built the values and did
the application at the start of the body; now it does the same before the jump, once. What grows is the code: one application for each jump.

**When the rule does not fire** (`pushJp`):
* no jump passes a known partial application, so nothing is gained, or some jump passes no variable for `f`;
* `f` is used once more, in its own arguments or in the rest: then the closure is needed after the call too, and the function may be called
  again there;
* something other than a value comes before the application: a call, an application of another variable, a `cases` or a jump. The application would
  come before it, or in a path that did not have it, and if that call does not end, the program would end at another place. The checker rejects this as
  well (`splitApp`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Push

open Opt (C A D V altCode altWith)

abbrev M := StateM Nat

/-- The variables that the code mentions. -/
partial def vars (s : Std.HashSet FVarId) : C → Std.HashSet FVarId
  | .let d k => vars ((lvVars d.value).foldl (·.insert ·) s) k
  | .jp d k => vars (vars s d.value) k
  | .cases cs => cs.alts.foldl (fun s a => vars s (altCode a)) (s.insert cs.discr)
  | .jmp _ as => (argVars as).foldl (·.insert ·) s
  | .return x => s.insert x
  | .uset x _ y k _ | .sset x _ _ y _ k _ => vars ((s.insert x).insert y) k
  | _ => s

/-- The variables that are bound to a partial application. -/
partial def paps (s : Std.HashSet FVarId) : C → Std.HashSet FVarId
  | .let d k => paps (match d.value with | .pap .. => s.insert d.fvarId | _ => s) k
  | .jp d k => paps (paps s d.value) k
  | .cases cs => cs.alts.foldl (fun s a => paps s (altCode a)) s
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => paps s k
  | _ => s

/-- The arguments at the position `i` of the jumps to `j`. -/
partial def argsAt (j : FVarId) (i : Nat) : C → List A
  | .let _ k => argsAt j i k
  | .jp d k => argsAt j i d.value ++ argsAt j i k
  | .cases cs => cs.alts.toList.flatMap fun a => argsAt j i (altCode a)
  | .jmp j' as => if j' == j then [as.getD i .erased] else []
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => argsAt j i k
  | _ => []

/-- The body of a join point up to its first application, if that is one of a parameter: the values before it, and the rest. -/
partial def headApp (ps : Array FVarId) : C → Array (LetDecl .impure) →
    Option (Array (LetDecl .impure) × LetDecl .impure × FVarId × Array A × C)
  | .let d k, pre =>
    match d.value with
    | .fvar f as => if !as.isEmpty && ps.contains f then some (pre, d, f, as, k) else none
    | .pap .. | .ctor .. | .lit _ | .erased | .oproj .. => headApp ps k (pre.push d)
    | _ => none
  | _, _ => none

abbrev Sb := Std.HashMap FVarId A

def sbA (σ : Sb) : A → A
  | .fvar x => σ.getD x (.fvar x)
  | a => a

def sbX (σ : Sb) (x : FVarId) : FVarId := match σ[x]? with
  | some (.fvar y) => y
  | _ => x

def sbV (σ : Sb) : V → V
  | .pap f as => .pap f (as.map (sbA σ))
  | .ctor i as => .ctor i (as.map (sbA σ))
  | .oproj i x => .oproj i (sbX σ x)
  | v => v

/-- What moves from the body of `j` to the jumps: the values `pre` and the application `r := f as`. The join point keeps the parameters `keep` and
gets the variables `out` as new ones. -/
structure Mv where
  j : FVarId
  ps : Array FVarId
  pre : Array (LetDecl .impure)
  r : LetDecl .impure
  f : FVarId
  as : Array A
  keep : Array Bool
  out : Array FVarId
  /-- the number of the round, for new names -/
  rnd : Nat

def fresh (m : Mv) : M FVarId := modifyGet fun n => (⟨.num (.num `_hpush m.rnd) n⟩, n + 1)

/-- Each jump to `m.j` computes the values and the application. The name of the source variable is the hint for the checker. -/
partial def moveTo (m : Mv) : C → M C
  | .let e k => return .let e (← moveTo m k)
  | .jp e k => return .jp (.mk e.fvarId e.binderName e.params e.type (← moveTo m e.value)) (← moveTo m k)
  | .cases cs => return .cases (cs.updateAlts (← cs.alts.mapM fun a => return altWith a (← moveTo m (altCode a))))
  | .uset x n y k h => return .uset x n y (← moveTo m k) h
  | .sset x n o y t k h => return .sset x n o y t (← moveTo m k) h
  | .jmp j' bs => do
    if j' != m.j then return .jmp j' bs
    let mut σ : Sb := {}
    for (p, b) in m.ps.zip bs do σ := σ.insert p b
    let mut ls := #[]
    for e in m.pre do
      match e.value with
      | .erased => σ := σ.insert e.fvarId .erased
      | _ =>
        let y ← fresh m
        ls := ls.push { e with fvarId := y, binderName := e.fvarId.name, value := sbV σ e.value }
        σ := σ.insert e.fvarId (.fvar y)
    let r ← fresh m
    let app : LetDecl .impure := { m.r with fvarId := r, binderName := m.r.fvarId.name, value := .fvar (sbX σ m.f) (m.as.map (sbA σ)) }
    let old := (bs.zip m.keep).filterMap fun (b, k) => if k then some b else none
    let args := old ++ m.out.map (fun x => sbA σ (.fvar x)) ++ #[.fvar r]
    return (ls.push app).foldr (fun e k => Code.let e k) (.jmp m.j args)
  | c => return c

/-- One join point, if the application of its parameter can move. The flag: it has moved. -/
def pushJp (rnd : Nat) (K : Std.HashSet FVarId) (d : FunDecl .impure) (k : C) : StateT Bool M C := do
  let old := Code.jp d k
  let ps := d.params.map (·.fvarId)
  let some (pre, r, f, as, rest) := headApp ps d.value #[] | return old
  let some i := ps.findIdx? (· == f) | return old
  let args := argsAt d.fvarId i k
  let known := args.any fun | .fvar x => K.contains x | _ => false
  if !known || !(args.all fun | .fvar _ => true | _ => false) then return old
  let used := vars {} rest
  if used.contains f || (argVars as).contains f || pre.any (fun e => (lvVars e.value).contains f) then return old
  let keep := ps.map used.contains
  let outs := pre.filter fun e => used.contains e.fvarId
  let param (e : LetDecl .impure) : Param .impure := { fvarId := e.fvarId, binderName := e.binderName, type := e.type, borrow := false }
  let ps' := d.params.filter (fun p => used.contains p.fvarId) ++ outs.map param ++ #[param r]
  let m : Mv := { j := d.fvarId, ps, pre, r, f, as, keep, out := outs.map (·.fvarId), rnd }
  set true
  return .jp (.mk d.fvarId d.binderName ps' d.type rest) (← liftM (moveTo m k))

partial def pushC (rnd : Nat) (K : Std.HashSet FVarId) : C → StateT Bool M C
  | .let d k => return .let d (← pushC rnd K k)
  | .jp d k => do pushJp rnd K (.mk d.fvarId d.binderName d.params d.type (← pushC rnd K d.value)) (← pushC rnd K k)
  | .cases cs => return .cases (cs.updateAlts (← cs.alts.mapM fun a => return altWith a (← pushC rnd K (altCode a))))
  | .uset x n y k h => return .uset x n y (← pushC rnd K k) h
  | .sset x n o y t k h => return .sset x n o y t (← pushC rnd K k) h
  | c => return c

/-- The proposal for one declaration, if something moves. -/
def pushDecl (rnd : Nat) (d : D) : Option D := match d.value with
  | .code b =>
    let ((b', moved), _) := ((pushC rnd (paps {} b) b).run false).run 0
    if moved then some { d with value := .code b' } else none
  | _ => none

/-- The proposals of the round `rnd`. -/
def pushTab (rnd : Nat) (ds : Array D) : Std.HashMap Name D :=
  ds.foldl (fun m d => match pushDecl rnd d with
    | some d' => m.insertIfNew d.name d'
    | none => m) {}

end Middle.Inline.Hyd.Push
