import EraseProof.MachineEnv.SlowC
import Middle.ComposeK.PrimP1.LitEnv
import Middle.Feat.TypOnce.Units
import Middle.FrontProg.InstData
import NaturalModel.Er.Gen.WalkFull

/-!
# The environment of a program in parts, for the kernel

One evaluation of `buildEnvQ` by the kernel keeps all that it has computed, and a program with some 200 declarations needs more than 14 GB. Here each head of the
program, a declaration or a block, has a theorem of its own, from the environment `L` of the older ones.

* `headQ`: the head of a program, with its step; the cases are those of `buildEnvQ`.
* `litAt_run`: a block. The step is evaluated and compared with a literal of the whole environment, which costs more than the step.
* `litAt_thm`, `litAt_def`: a theorem or a definition. Its environment is `L` with one entry more, so nothing is compared.
* `addLits`: the environments `x.atm` of `P` without its first `m` heads. They are proposals; the three theorems check them. The theorems on the environment
  need `LitAt` and not the function that computed it, so nothing is said about `buildEnvQ`.
-/

set_option autoImplicit false

namespace Middle.E2E.EnvSteps

open Lean Erasure EraseProof EraseProof.ProgModel EraseProof.ProgModel.Gen NaturalModel.E4.Gen Middle.FrontProg.EnvLit
open Metalean (Sigs Sig)
open Middle.Prim (LitAt)

/-- The head of a program: the older declarations, the signature of the head, and its step. -/
structure Head (P : List ConstantInfo) where
  rest : List ConstantInfo
  sig : Sig
  step : GEnv rest → Except String (GEnv P)

/-- A step for an equal program. -/
def castStep {R P Q : List ConstantInfo} (h : P = Q) (s : GEnv R → Except String (GEnv P)) (g : GEnv R) : Except String (GEnv Q) :=
  match s g with
  | .ok g' => .ok ⟨g'.ζ, g'.E, g'.B, h ▸ g'.henv, g'.hwf⟩
  | .error e => .error e

/-- `stepDecl` at a theorem, with the checker `recSelC` for the proof. The proofs are unfolding equations, `f (k + 1) x = b (f k) x`. The checker of `stepDecl`
brings both sides to their head normal form and compares the two copies of the body of `b`; this one compares the arguments of `b` first. -/
def stepThmC (k : Nat) {P : List ConstantInfo} (g : GEnv P) (v : TheoremVal) : Except String (GEnv (.thmInfo v :: P)) :=
  if hf : (findDecl P v.name).isNone = true then
  if hn : v.levelParams.Nodup then
  if ha : v.all = [v.name] then
  if hc : constsInB (fun c => c != v.name) v.value = true then do
    let ⟨t, ht⟩ ← orErr s!"theorem {v.name}: statement not translated" (trAny g.E g.B g.hwf k k v.levelParams v.type)
    let ⟨hp⟩ ← chk s!"theorem {v.name}: statement not a proposition"
      ((SlowC.recSelC (SlowC.cOff + k)).checkAgainst g.hwf SlowF.ctxWF_nil t .prop ⟨_, .sortDF⟩)
    let ⟨e, _⟩ ← orErr s!"theorem {v.name}: proof not translated" (trAny g.E g.B g.hwf k k v.levelParams v.value)
    let ⟨hpf⟩ ← chk s!"theorem {v.name}: proof not typed" (SlowF.checkTypedP (SlowC.recSelC (SlowC.cOff + k)) g.hwf SlowF.ctxWF_nil e t)
    pure ⟨_, _, _, .thm g.henv (Option.isNone_iff_eq_none.mp hf) hn ha (constsIn_of_B (fun c h => by simpa using h) hc) ht hp,
      .snoc g.hwf (.«opaque» hpf ⟨_, hp⟩)⟩
  else .error s!"theorem {v.name}: proof names the theorem"
  else .error s!"theorem {v.name}: all"
  else .error s!"theorem {v.name}: level parameters"
  else .error s!"theorem {v.name}: name not fresh"

/-- **The first declaration or block of a program**, with the step of `buildEnvQ` for it, but `stepThmC` for a theorem. -/
def headQ (k : Nat) : (P : List ConstantInfo) → Option (Head P)
  | .nil => none
  | .recInfo rv :: rest => match splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: P'), hr⟩ =>
      if hN : iv.name = ``Nat ∧ cvs.length = 2 then
        some ⟨P', .inductive natSig, castStep (by rw [natDecls_eq ⟨iv, cvs, rv⟩ hN.2, hr]; simp) fun g => stepNat k g ⟨iv, cvs, rv⟩ hN.2⟩
      else match classicalBlock? iv.name with
        | some ⟨ι, I⟩ => if h : ι.nsorts = 1 ∧ ∀ s, ι.nctors s = cvs.length then
            some ⟨P', .inductive ι, castStep (by rw [blockDecls_eq _ h.1 h.2, hr]; simp) fun g => stepAt ⟨iv, cvs, rv⟩ k g (I g.ζ) h.1 h.2⟩
          else none
        | none => some ⟨P', .inductive (sigOf ⟨iv, cvs, rv⟩), castStep (by rw [decls_eq, hr]; simp) fun g => stepBlock k g ⟨iv, cvs, rv⟩⟩
    | _ => match splitBlock (.recInfo rv :: rest) with
      | some ⟨(d :: S, P'), hr⟩ =>
        some ⟨P', .inductive (sigM d.iv.levelParams.length d.iv.numParams (d :: S)), castStep (hr _ _) fun g => stepMut k g d (d :: S)⟩
      | _ => none
  | .quotInfo qi :: .quotInfo ql :: .quotInfo qm :: .quotInfo qt :: P' => some ⟨P', .quot, fun g => stepQuotE k g qi ql qm qt⟩
  | .thmInfo v :: P' => some ⟨P', sigOfDecl (.thmInfo v), fun g => stepThmC k g v⟩
  | ci :: P' => some ⟨P', sigOfDecl ci, fun g => stepDecl k k g ci⟩

/-- The program without its head. -/
def restQ (k : Nat) (P : List ConstantInfo) : List ConstantInfo := (headQ k P).elim P fun h => h.rest

/-- **The step of the head.** -/
def stepQ (k : Nat) (P : List ConstantInfo) (g : GEnv (restQ k P)) : Except String (GEnv P) :=
  match headQ k P, (show GEnv ((headQ k P).elim P fun h => h.rest) from g) with
  | none, g => .ok g
  | some h, g => h.step g

/-- The signature of a program. -/
def sigsQ (k : Nat) : (fuel : Nat) → List ConstantInfo → Sigs
  | 0, _ => .nil
  | n + 1, P => match headQ k P with
    | none => .nil
    | some h => (sigsQ k n h.rest).snoc h.sig

/-- **One block more**, compared with the literal `L`. The premise `h₀` has to be a theorem and not a variable: the kernel's fast arithmetic does not work on
terms with variables. -/
theorem litAt_run {k : Nat} {P : List ConstantInfo} {L₀ L : CLit} (h₀ : LitAt (restQ k P) L₀)
    (hr : (stepQ k P (L₀.genv h₀)).map (cMatch · L) = .ok true) : LitAt P L := by
  obtain ⟨g, -, hm⟩ := except_map_ok hr
  exact cLit_props hm

/-- The literal of no declarations. -/
def emptyLit : CLit := ⟨.nil, .nil, .nil⟩

theorem litAt_empty : LitAt .nil emptyLit := ⟨.nil, .nil⟩

/-- For each `m` the program `P` without its first `m` heads, and the literal of its environment. -/
def litsQ (k : Nat) : (fuel : Nat) → (P : List ConstantInfo) → Except String (List (List ConstantInfo × CLit) × GEnv P)
  | _, .nil => .ok (.cons (.nil, emptyLit) .nil, ⟨_, _, _, .nil, .nil⟩)
  | 0, _ => .error "fuel"
  | f + 1, c :: P => match headQ k (c :: P) with
    | none => .error s!"{c.name}: no head"
    | some h => do
      let (ls, g) ← litsQ k f h.rest
      let g ← h.step g
      .ok ((c :: P, clitOf g) :: ls, g)

/-! ## One declaration more, without a comparison -/

/-- Whether the term `e`, translated in the environment of `L`, is `t`. -/
def trIs (k : Nat) (L : CLit) (h : Metalean.EnvWF L.E) (lps : List Name) (e : Lean.Expr) (t : Metalean.Expr L.ζ lps.length 0) : Bool :=
  (trAny L.E L.B h k k lps e).any fun u => eqE u.1 t

theorem trIs_eq {L : CLit} {k : Nat} {h lps e m t t' ht} (hs : trIs k L h lps e t' = true) (hx : orErr m (trAny L.E L.B h k k lps e) = .ok ⟨t, ht⟩) : t = t' := by
  unfold trIs at hs
  cases hu : trAny L.E L.B h k k lps e <;> rw [hu] at hs hx <;> cases hx
  exact eqE_sound hs

/-- **The literal `L` with one constant more.** The older entries are those of `L`, so they are not compared again. -/
def snocLit (L : CLit) (n : Name) {c : Metalean.ConstKind} {l : Nat} (en : Metalean.Entry L.ζ (.const c l)) : CLit :=
  ⟨L.ζ.snoc (.const c l), L.E.snoc en, (n, .const .here) :: L.tab.map fun p => (p.1, p.2.wk)⟩

theorem snocLit_B (L : CLit) (n : Name) {c : Metalean.ConstKind} {l : Nat} (en : Metalean.Entry L.ζ (.const c l)) :
    (snocLit L n en).B = L.B.wk.set n (.const .here) := by
  funext m
  have h : ∀ t : List (Name × MBinding L.ζ), (t.map fun p => (p.1, p.2.wk (sig := .const c l))).lookup m = (t.lookup m).map MBinding.wk := by
    intro t
    induction t with
    | nil => rfl
    | cons p t ih =>
      simp only [List.map_cons, List.lookup]
      cases m == p.1 <;> [exact ih; rfl]
  show List.lookup m ((n, _) :: _) = if m = n then _ else (L.tab.lookup m).map MBinding.wk
  rw [← h, List.lookup]
  by_cases e : m = n
  · rw [ite_eq_left e, beq_iff_eq.2 e]
  · rw [ite_eq_right e, beq_eq_false_iff_ne.2 e]

def thmLit (L : CLit) (v : TheoremVal) (t : Metalean.Expr L.ζ v.levelParams.length 0) : CLit := snocLit L v.name (.«opaque» t)
def defLit (L : CLit) (v : DefinitionVal) (t e : Metalean.Expr L.ζ v.levelParams.length 0) : CLit := snocLit L v.name (.def t e)

/-- **One theorem more**: only the step is evaluated. -/
theorem litAt_thm {k : Nat} {P : List ConstantInfo} {L : CLit} {v : TheoremVal} {t} (h₀ : LitAt P L)
    (hr : (stepThmC k (L.genv h₀) v).isOk = true) (ht : trIs k L h₀.2 v.levelParams v.type t = true) : LitAt (.thmInfo v :: P) (thmLit L v t) := by
  unfold LitAt thmLit
  rw [snocLit_B]
  unfold stepThmC at hr
  iterate 4 split at hr <;> [skip; cases hr]
  rename_i hf hn ha hc
  simp only [bind, Except.bind, CLit.genv] at hr
  split at hr <;> [cases hr; skip]
  rename_i x hx
  split at hr <;> [cases hr; skip]
  rename_i hp _
  split at hr <;> [cases hr; skip]
  split at hr <;> [cases hr; skip]
  rename_i hpf _
  obtain ⟨_, htr⟩ := x
  obtain rfl := trIs_eq ht hx
  exact ⟨.thm h₀.1 (Option.isNone_iff_eq_none.mp hf) hn ha (constsIn_of_B (fun c h => by simpa using h) hc) htr hp.down,
    .snoc h₀.2 (.«opaque» hpf.down ⟨_, hp.down⟩)⟩

/-- **One definition more**: only the step is evaluated. -/
theorem litAt_def {k : Nat} {P : List ConstantInfo} {L : CLit} {v : DefinitionVal} {t e} (h₀ : LitAt P L)
    (hr : (stepDecl k k (L.genv h₀) (.defnInfo v)).isOk = true)
    (ht : (trIs k L h₀.2 v.levelParams v.type t && trIs k L h₀.2 v.levelParams v.value e) = true) : LitAt (.defnInfo v :: P) (defLit L v t e) := by
  unfold LitAt defLit
  rw [snocLit_B]
  unfold stepDecl at hr
  simp only at hr
  iterate 4 split at hr <;> [skip; cases hr]
  rename_i hf hn hs ha
  simp only [bind, Except.bind, CLit.genv] at hr
  split at hr <;> [cases hr; skip]
  rename_i x hx
  split at hr <;> [cases hr; skip]
  rename_i y hy
  split at hr <;> [cases hr; skip]
  rename_i hd _
  obtain ⟨_, htr⟩ := x
  obtain ⟨_, her⟩ := y
  rw [Bool.and_eq_true] at ht
  obtain rfl := trIs_eq ht.1 hx
  obtain rfl := trIs_eq ht.2 hy
  exact ⟨.defn1 h₀.1 (Option.isNone_iff_eq_none.mp hf) hn (safe_of_B hs) ha htr her, .snoc h₀.2 (.def hd.down.1 hd.down.2)⟩

/-! ## The commands -/

open Lean Elab Command Meta

/-- Adds the definition `n : t := v`. -/
def addAbbrev (n : Name) (t v : Lean.Expr) : MetaM Unit := addDecl <| .defnDecl <| mkDefinitionValEx n List.nil t v .abbrev .safe (List.cons n List.nil)

/-- Adds for each `m`, without the first `m` heads: the program `x.tlm` and its environment `x.atm`. If the head `m` is a theorem or a definition, it is `x.cim`,
and `x.atm` is `thmLit` or `defLit` from the next older one, with the translations `x.tym`, `x.valm`. Else `x.atm` is a literal with the signature `x.sigm`.
The fuel 300 is that of the class test. -/
def addLits (x : Name) (P : List ConstantInfo) : MetaM Unit := do
  let ls ← match litsQ 300 1000 P with
    | .ok (ls, _) => pure ls
    | .error e => throwError "the environment is refused: {e}"
  let declT := mkConst ``ConstantInfo
  let nil := Lean.mkApp (mkConst ``List.nil (List.cons .zero List.nil)) declT
  let cons := mkApp3 (mkConst ``List.cons (List.cons .zero List.nil)) declT
  let mut old : List ConstantInfo := .nil
  for ((Q, l), m) in ls.zipIdx.reverse do
    let nm := fun (s : String) (m : Nat) => x ++ .mkSimple s!"{s}{m}"
    let tl := mkConst (nm "tl" (m + 1))
    let at' := mkConst (nm "at" (m + 1))
    let term := fun {ζ : Sigs} {ℓ : Nat} (s : String) (t : Metalean.Expr ζ ℓ 0) => do
      let (Z, L) := (Lean.Expr.app (mkConst ``CLit.ζ) at', Gen.sigsLength ζ)
      let T := mkApp3 (mkConst ``Metalean.Expr) Z (mkRawNatLit ℓ) (mkRawNatLit 0)
      addAbbrev (nm s m) T (← (do Gen.initSigs ζ Z; Gen.exprE L t T : Gen.M Lean.Expr).run' {})
      return mkConst (nm s m)
    let new := fun (T v : Lean.Expr) (C lit : Name) (ts : Array Lean.Expr) => do
      addAbbrev (nm "ci" m) T v
      addAbbrev (nm "tl" m) (← inferType tl) (cons (.app (mkConst C) (mkConst (nm "ci" m))) tl)
      addAbbrev (nm "at" m) (mkConst ``CLit) (mkAppN (mkConst lit) (#[at', mkConst (nm "ci" m)] ++ ts))
    let lit := do
      let tl := if old.isEmpty then nil else tl
      addAbbrev (nm "tl" m) (← inferType nil) ((Q.take (Q.length - old.length)).foldr (fun c x => cons (toExpr c) x) tl)
      addAbbrev (nm "sig" m) (mkConst ``Metalean.Sigs) (mkApp3 (mkConst ``sigsQ) (mkRawNatLit 300) (mkRawNatLit 1000) (mkConst (nm "tl" m)))
      addAbbrev (nm "at" m) (mkConst ``CLit) (← (Gen.clitE l (mkConst (nm "sig" m))).run' {})
    match Q.head?, l with
    | some (.thmInfo v), ⟨_, .snoc _ (.«opaque» t), _⟩ => new (mkConst ``TheoremVal) (toExpr v) ``ConstantInfo.thmInfo ``thmLit #[← term "ty" t]
    | some (.defnInfo v), ⟨_, .snoc _ (.def t e), _⟩ =>
      new (mkConst ``DefinitionVal) (toExpr v) ``ConstantInfo.defnInfo ``defLit #[← term "ty" t, ← term "val" e]
    | _, _ => lit
    old := Q

theorem litAt_eq {P Q : List ConstantInfo} {L : CLit} (e : Q = P) (h : LitAt P L) : LitAt Q L := e ▸ h

/-- `#env_run x a b` proves `x.hm : LitAt x.tlm x.atm` for `b ≤ m < a`, from `x.ha`. -/
elab "#env_run " x:ident a:num b:num : command => do
  for m in (List.range' b.getNat (a.getNat - b.getNat)).reverse do
    let id := fun (s : String) (m : Nat) => Lean.mkIdent (x.getId ++ .mkSimple s!"{s}{m}")
    let (P₀, L₀, h₀, P, L, h, v) := (id "tl" (m + 1), id "at" (m + 1), id "h" (m + 1), id "tl" m, id "at" m, id "h" m, id "ci" m)
    let (hr, ht, t, e) := (id "step" m, id "type" m, id "ty" m, id "val" m)
    match ((← getEnv).find? v.getId).bind (·.type.constName?) with
    | some ``TheoremVal =>
      elabCommand (← `(theorem $hr : (stepThmC 300 (CLit.genv $L₀ $h₀) $v).isOk = true := by kernel_rfl))
      elabCommand (← `(theorem $ht : trIs 300 $L₀ (And.right $h₀) (ConstantVal.levelParams (TheoremVal.toConstantVal $v)) (ConstantVal.type (TheoremVal.toConstantVal $v)) $t = true := by
        kernel_rfl))
      elabCommand (← `(theorem $h : LitAt $P $L := litAt_thm $h₀ $hr $ht))
    | some _ =>
      elabCommand (← `(theorem $hr : (stepDecl 300 300 (CLit.genv $L₀ $h₀) (.defnInfo $v)).isOk = true := by kernel_rfl))
      elabCommand (← `(theorem $ht : (trIs 300 $L₀ (And.right $h₀) (ConstantVal.levelParams (DefinitionVal.toConstantVal $v)) (ConstantVal.type (DefinitionVal.toConstantVal $v)) $t &&
        trIs 300 $L₀ (And.right $h₀) (ConstantVal.levelParams (DefinitionVal.toConstantVal $v)) (DefinitionVal.value $v) $e) = true := by kernel_rfl))
      elabCommand (← `(theorem $h : LitAt $P $L := litAt_def $h₀ $hr $ht))
    | none =>
      elabCommand (← `(theorem $ht : LitAt (restQ 300 $P) $L₀ := litAt_eq (P := $P₀) (by kernel_rfl) $h₀))
      elabCommand (← `(theorem $h : LitAt $P $L := litAt_run $ht (by decide +kernel)))

end Middle.E2E.EnvSteps
