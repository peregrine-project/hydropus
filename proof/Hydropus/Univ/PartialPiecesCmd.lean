import Hydropus.Univ.PartialPieces
import Hydropus.Univ.PartialWriter

/-!
# Commands for certificates in pieces

Compiled code cuts a certificate and adds the pieces as numbers; the kernel checks them, one theorem for each.

* `addPieces x …`: the data of a certificate: the judgements `x.ji` that are used outside of their piece, and the statements `x.Pn` of the tests of the pieces.
  `addEnvPieces x …` adds those of the entries of an environment, in `x.ep` for the entry at the position `p`.
* `#pieces_check x a b`: the theorems `x.cn : x.Pn` for `a ≤ n < b`. The kernel evaluates here and at the end of the certificate, and nowhere else.
* `joinPieces x`: the theorems `x.hi` on the judgements, from the theorems `x.cn`, and `x.all` for the judgements `x.need` that the end of the certificate reads.
  `joinEnv x …`: the theorem `x.env0 : EnvP …`.
-/

set_option autoImplicit false

open Lean Meta Elab Command Metalean
open Pm.Metalean.StructSemantics Pm.Metalean.StructSemantics.Cert Pm.Metalean.StructSemantics.Cert.Gen

namespace Pm.NaturalModel.E4.Gen.Raw

/-- A judgement as numbers. -/
def encJd {ζ : Sigs} {ℓ : ℕ} (j : Jd ζ ℓ) : Option JdN :=
  let x : En (List ℕ × ℕ × ℕ × ℕ) := do return (← encC j.Γ, ← encE j.a, ← encE j.b, ← encE j.t)
  let (r, s) := (x.run.run ({}, #[]) : Option _ × _)
  r.map fun r => (s.2.toList, r)

/-- A piece: the places of the judgements that it imports, its rule instances, and the places of those that it exports. -/
structure Piece where
  im : List ℕ
  s : Steps
  ex : List ℕ
  start : ℕ
  size : ℕ

/-- Cuts a certificate into pieces of `size` rule instances. `need` are the places that the end reads. The places in a piece are counted from the last judgement. -/
def cut {ζ : Sigs} {E : Env ζ} {ℓ : ℕ} (size : ℕ) (c : Array (Step E ℓ × List ℕ)) (need : List ℕ) : Except String (Array Piece) := do
  let n := (c.size + size - 1) / size
  -- the places that are used outside of their piece
  let mut out : Std.HashSet ℕ := .ofList need
  for h : i in [0:c.size] do for j in c[i].2 do if j / size < i / size then out := out.insert j
  (Array.range n).mapM fun p => do
    let a := p * size
    let b := min (a + size) c.size
    let q := c.extract a b
    let im := ((q.toList.flatMap (·.2)).filter (· < a)).eraseDups
    let at' := im.toArray
    let q := q.toList.zipIdx.map fun ((s, is), i) => (s, is.map fun j => if j < a then i + at'.idxOf j else a + i - 1 - j)
    let some s := encSteps q | throw s!"piece {p}: a rule or term that the format does not have"
    return ⟨im, s, ((List.range' a (b - a)).filter (out.contains ·)), a, b - a⟩

/-- Adds the definition `n : t := v`. -/
def addDef (n : Name) (t v : Lean.Expr) : MetaM Lean.Expr := do
  addDecl <| .defnDecl <| mkDefinitionValEx n .nil t v .abbrev .safe (.cons n .nil)
  return mkConst n

/-- Adds the theorem `n : t`. -/
def addThm (n : Name) (t v : Lean.Expr) : MetaM Lean.Expr := do
  addDecl <| .thmDecl { name := n, levelParams := .nil, type := t, value := v }
  return mkConst n

/-- The name `x.si`. -/
def nm (x : Name) (s : String) (i : ℕ) : Name := x ++ .mkSimple s!"{s}{i}"

/-- The data of a certificate `c` over the environment `EE`, at the levels `us` and the instances `LE`. Gives `x` with the sizes of the pieces. -/
def addPieces (x : Name) (EE LE : Lean.Expr) (k : ℕ) (us : List ℕ) {ζ : Sigs} {E : Env ζ} {ℓ : ℕ} (size : ℕ) (c : List (Step E ℓ × List ℕ)) (need : List ℕ) :
    MetaM (Array (Name × Array ℕ)) := do
  let c := c.toArray
  let ps ← match cut size c need with
    | .ok ps => pure ps
    | .error e => throwError "{x}: {e}"
  let T := toTypeExpr JdN
  for p in ps do for i in p.ex do
    let some j := (c[i]?).bind fun s => encJd s.1.concl | throwError "{x}: the judgement {i}"
    discard <| addDef (nm x "j" i) T (toExpr j)
  let list (is : List ℕ) : MetaM Lean.Expr := mkListLit T (is.map fun i => mkConst (nm x "j" i))
  let ν := mkApp2 (mkConst ``at0) (mkRawNatLit ℓ) (toExpr us)
  discard <| addDef (x ++ `at) (← inferType ν) ν
  for (p, n) in ps.zipIdx do
    let ex ← mkListLit (← mkAppM ``Prod #[mkConst ``Nat, T]) (← p.ex.mapM fun i => mkAppM ``Prod.mk #[mkRawNatLit (p.start + p.size - 1 - i), mkConst (nm x "j" i)])
    let s ← addDef (nm x "s" n) (toTypeExpr Steps) (toExpr p.s)
    let b ← mkAppM ``pieceB #[EE, mkRawNatLit k, LE, ν, ← list p.im, s, ex]
    discard <| addDef (nm x "P" n) (.sort .zero) (← mkEq b (mkConst ``true))
  discard <| addDef (x ++ `need) (← mkAppM ``List #[T]) (← list need)
  return #[(x, ps.map (·.size))]

/-- The entries of the environment `E0`, of which the last `i` are left out. -/
def addEnvPieces (x : Name) (E0 LE : Lean.Expr) (k size : ℕ) (L : Adm) :
    {ζ : Sigs} → {E : Env ζ} → EnvCert E → ℕ → MetaM (Array (Name × Array ℕ))
  | _, _, .nil, _ => return #[]
  | _, _, .defn (ζ := ζ) (t := t) (e := e) c p, i => do
    let a ← addEnvPieces x E0 LE k size L c (i + 1)
    let some us := L.lookup ζ.length | return a
    let some j := p.findIdx? fun s => s.1.concl.same (.ty .nil e t) | throwError "{x}: no judgement for the entry {ζ.length}"
    return a ++ (← addPieces (nm x "e" ζ.length) (← mkAppM ``prefE #[mkRawNatLit (i + 1), E0]) LE k us size p (.cons j .nil))
  | _, _, .ind (ζ := ζ) c p, i => do
    let a ← addEnvPieces x E0 LE k size L c (i + 1)
    let some us := L.lookup ζ.length | return a
    return a ++ (← addPieces (nm x "e" ζ.length) (← mkAppM ``prefE #[mkRawNatLit (i + 1), E0]) LE k us size p (List.range p.length))
  | _, _, .opaq c _ _, i | _, _, .ax c, i | _, _, .quot c, i => addEnvPieces x E0 LE k size L c (i + 1)

/-- `#pieces_check x a b` proves `x.cn : x.Pn` for `a ≤ n < b`, at most up to the number of pieces, by evaluation in the kernel. -/
elab "#pieces_check " x:ident a:num b:num : command => liftTermElabM do
  for n in List.range' a.getNat (b.getNat - a.getNat) do
    let P := nm x.getId "P" n
    unless (← getEnv).contains P do break
    let t0 ← IO.monoMsNow
    try discard <| addThm (nm x.getId "c" n) (mkConst P) (← mkEqRefl (mkConst ``true))
    catch e => throwError "{P}: {e.toMessageData}"
    trace[profiler] "{P}: {(← IO.monoMsNow) - t0} ms"

/-- The proof for a list of judgements `x.ji`, from the theorems `x.hi`; `V` are the variables `ζ E ℓ k L ν`. -/
partial def holdsAll (V : Array Lean.Expr) (js : Lean.Expr) : Lean.Expr :=
  match js.getAppArgs with
  | #[_, c, cs] => mkAppN (mkConst ``holdsN_cons) (V ++ #[c, cs, mkConst (hName c.constName!), holdsAll V cs])
  | _ => mkAppN (mkConst ``holdsN_nil) V
where hName : Name → Name
  | .str x s => .str x ("h" ++ s.drop 1)
  | n => n

/-- The theorems on the judgements of the certificate `x`; `V` are the variables if there is no piece. -/
def joinPieces (x : Name) (V : Array Lean.Expr := #[]) : MetaM Unit := do
  let mut V := V
  for n in List.range 100000 do
    let some b := ((← getEnv).find? (nm x "P" n)).bind (·.value?) | break
    let #[ζ, ℓ, E, k, L, ν, im, s, ex] := b.getAppArgs[1]!.getAppArgs | throwError "{x}: the piece {n}"
    V := #[ζ, E, ℓ, k, L, ν]
    let a ← addThm (nm x "a" n) (← inferType (mkAppN (mkConst ``piece_sound) (V ++ #[im, s, ex, holdsAll V im, mkConst (nm x "c" n)])))
      (mkAppN (mkConst ``piece_sound) (V ++ #[im, s, ex, holdsAll V im, mkConst (nm x "c" n)]))
    let some l ← getListLit? ex | throwError "{x}: the exports of the piece {n}"
    let T := toTypeExpr JdN
    let cs ← mkAppM ``List.map #[mkApp2 (mkConst ``Prod.snd (.cons .zero (.cons .zero .nil))) (mkConst ``Nat) T, ex]
    for (e, i) in l.toList.zipIdx do
      let c := e.appArg!
      discard <| addThm (holdsAll.hName c.constName!) (mkAppN (mkConst ``HoldsN) #[ζ, ℓ, E, k, L, ν, c])
        (mkAppN (mkConst ``holdsN_at) (V ++ #[cs, a, mkRawNatLit i, c, ← mkEqRefl (← mkAppM ``some #[c])]))
  let some need := ((← getEnv).find? (x ++ `need)).bind (·.value?) | throwError "{x}: no certificate"
  let v := holdsAll V need
  discard <| addThm (x ++ `all) (← inferType v) v

/-- The theorems `x.envi : EnvP …` for the environment `E0` without its last `i` entries, of `n`. -/
def joinEnv (x : Name) (E0 LE : Lean.Expr) (k n : ℕ) : MetaM Unit := do
  let ζ := (← inferType E0).appArg!
  let (kE, tt) := (mkRawNatLit k, mkConst ``true)
  let G ← withLocalDeclD `n (mkConst ``Nat) fun a => do mkLambdaFVars #[a] (← mkAppM ``LE.le #[a, kE])
  let Z i := mkApp2 (mkConst ``prefS) (mkRawNatLit i) ζ
  let E i := mkApp3 (mkConst ``prefE) (mkRawNatLit i) ζ E0
  let W i := mkApp2 (mkConst ``insts) LE (Z i)
  discard <| addThm (nm x "env" n) (mkAppN (mkConst ``EnvP) #[G, Z n, E n, W n]) (mkApp2 (mkConst ``EnvP.nil) G (W n))
  for i in (List.range n).reverse do
    let y := nm x "e" (n - 1 - i)
    let refl ← mkEqRefl tt
    let entry ← match ((← getEnv).find? (y ++ `need)).bind (·.value?) with
      | none => pure <| mkAppN (mkConst ``entry_none) #[kE, LE, Z i, E i, refl]
      | some need => do
        let some ν := ((← getEnv).find? (y ++ `at)).bind (·.value?) | throwError "{y}: no levels"
        let ℓ := ν.appFn!.appArg!
        joinPieces y #[Z (i + 1), E (i + 1), ℓ, kE, LE, ν]
        pure <| mkAppN (mkConst ``entry_of) #[ℓ, kE, LE, ν.appArg!, need, Z i, E i, mkConst (y ++ `all), refl]
    let entry ← addThm (nm x "ok" i) (mkAppN (mkConst ``EntryOK) #[kE, LE, Z i, E i]) entry
    discard <| addThm (nm x "env" i) (mkAppN (mkConst ``EnvP) #[G, Z i, E i, W i])
      (mkAppN (mkConst ``envP_step) #[kE, LE, Z i, E i, mkConst (nm x "env" (i + 1)), entry])

end Pm.NaturalModel.E4.Gen.Raw
