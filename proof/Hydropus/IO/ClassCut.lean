import Hydropus.IO.ClassLits

/-!
# The typing of one proof, cut along the term

The kernel needs more than 8 GB to run the checker `SlowF.recF` on the unfolding equation of `iter`. `InfAt k hE hG e T` says that the checker with fuel `k` gives the
type `T` for `e`. It holds for a term if it holds for the parts and the checker accepts the step at the node (`inf_lam`, `inf_app`, `inf_let`). `cutInf` adds a theorem
for each node with at least `N` subterms, and for the parts below these; the kernel releases its memory after each one.
-/

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Middle.E2E.EnvSteps

open Lean Elab Command Erasure EraseProof EraseProof.ProgModel EraseProof.ProgModel.Gen NaturalModel.E4.Gen Middle.FrontProg.EnvLit

section
open Metalean
variable {ζ : Sigs} {E : Env ζ} {l n k : Nat} {Γ : Ctx ζ l 0 n} {hE : EnvWF E}

abbrev CtxOk (E : Env ζ) (Γ : Ctx ζ l 0 n) : Prop := E[Γ] ⊢ ok

variable {hG : CtxOk E Γ} {t v f a F A L e T : Metalean.Expr ζ l n} {b B : Metalean.Expr ζ l (n + 1)}

/-- The checker with fuel `k` gives the type `T` for `e`. -/
def InfAt (k : Nat) (hE : EnvWF E) (hG : CtxOk E Γ) (e T : Metalean.Expr ζ l n) : Prop := ∃ h, (SlowF.recF k).infer hE hG e = .ok ⟨T, h⟩

/-- The test of `InfAt`. -/
def infB (k : Nat) (hE : EnvWF E) (hG : CtxOk E Γ) (e T : Metalean.Expr ζ l n) : Bool := match (SlowF.recF k).infer hE hG e with
  | .ok r => eqE r.1 T
  | .error _ => false

theorem inf_leaf (h : infB k hE hG e T = true) : InfAt k hE hG e T := by
  unfold infB at h
  split at h <;> [skip; cases h]
  rename_i r hr
  obtain rfl := eqE_sound h
  exact ⟨r.2, hr⟩

theorem ctx_snoc (hG : CtxOk E Γ) (h : ((SlowF.recF k).checkIsType hE hG t).toBool = true) : CtxOk E (Γ.snoc t) := by
  obtain ⟨⟨u, hu⟩, _⟩ := ok_of_toBool h
  exact hG.snoc ⟨u, hu⟩

theorem inf_lam (h : ((SlowF.recF k).checkIsType hE hG t).toBool = true) (hb : InfAt k hE (ctx_snoc hG h) b B) :
    InfAt (k + 1) hE hG (.lam t b) (.forallE t B) := by
  obtain ⟨r, hr⟩ := ok_of_toBool h
  obtain ⟨_, hb⟩ := hb
  have e : (SlowF.recF (k + 1)).infer hE hG (.lam t b) = SlowF.infer (SlowF.recF k) hE hG (.lam t b) := rfl
  simp only [SlowF.infer, hr, Bind.bind, Except.bind, hb] at e
  exact ⟨_, e⟩

/-- The step of the checker at an application, from the types of its parts. -/
def appChk (k : Nat) (hE : EnvWF E) (hG : CtxOk E Γ) (hf : E[Γ] ⊢ f : F) (ha : E[Γ] ⊢ a : A) (T : Metalean.Expr ζ l n) : Bool :=
  match (SlowF.recF k).ensureForall hE hG hf with
  | .ok ⟨t, t', h⟩ => ((SlowF.recF k).checkTypeEq hE hG A t ha.regular (have ⟨_, h⟩ := h.regular; h.forallE_inv.1)).toBool && eqE (t'.inst a) T
  | .error _ => false

theorem inf_app (hf : InfAt k hE hG f F) (ha : InfAt k hE hG a A) (h : appChk k hE hG hf.1 ha.1 T = true) : InfAt (k + 1) hE hG (.app f a) T := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, ha⟩ := ha
  unfold appChk at h
  split at h <;> [skip; cases h]
  rename_i hp
  rw [Bool.and_eq_true] at h
  obtain ⟨_, hc⟩ := ok_of_toBool h.1
  obtain rfl := eqE_sound h.2
  have e : (SlowF.recF (k + 1)).infer hE hG (.app f a) = SlowF.infer (SlowF.recF k) hE hG (.app f a) := rfl
  simp only [SlowF.infer, hf, Bind.bind, Except.bind, hp, ha, hc] at e
  exact ⟨_, e⟩

theorem inf_let (hv : (SlowF.checkTypedP (SlowF.recF k) hE hG v t).toBool = true) (hi : eqE (b.inst v) L = true) (hb : InfAt k hE hG L T) :
    InfAt (k + 1) hE hG (.letE t v b) T := by
  obtain rfl := eqE_sound hi
  obtain ⟨_, hb⟩ := hb
  obtain ⟨_, hv⟩ := ok_of_toBool hv
  unfold SlowF.checkTypedP at hv
  rcases ht : (SlowF.recF k).checkIsType hE hG t with _ | r <;> simp only [ht, Bind.bind, Except.bind] at hv
  · cases hv
  have e : (SlowF.recF (k + 1)).infer hE hG (.letE t v b) = SlowF.infer (SlowF.recF k) hE hG (.letE t v b) := rfl
  simp only [SlowF.infer, ht, hv, Bind.bind, Except.bind, hb] at e
  exact ⟨_, e⟩

theorem typed_of_inf (h : InfAt k hE hG e T) (ht : ((SlowF.recF (k + 1)).checkIsType hE hG t).toBool = true)
    (hc : ∀ h', ((SlowF.recF k).checkTypeEq hE hG T t h.1.regular h').toBool = true) : (SlowF.checkTypedP (SlowF.recF (k + 1)) hE hG e t).toBool = true := by
  obtain ⟨⟨u, hu⟩, ht⟩ := ok_of_toBool ht
  obtain ⟨_, h⟩ := h
  obtain ⟨_, hc⟩ := ok_of_toBool (hc ⟨u, hu⟩)
  have : (SlowF.recF (k + 1)).checkAgainst hE hG e t ⟨u, hu⟩ = SlowF.checkAgainst (SlowF.recF k) hE hG e t ⟨u, hu⟩ := rfl
  simp only [SlowF.checkAgainst, h, Bind.bind, Except.bind, hc] at this
  simp only [SlowF.checkTypedP, ht, Bind.bind, Except.bind, this]
  rfl

end

/-- The theorem `x_inf : InfAt k _ _ x_e x_T` for the term `e`, cut at the nodes with at least `N` subterms. The parts of the node have the names `x_f`, `x_a`, …
Only the nodes below the node `r` get a theorem, and none gets a second one, so that the work can be in several modules. -/
partial def cutInf {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {l : Nat} (hE : Metalean.EnvWF E) (Z hE' : Term) (N : Nat) (r : String) {n : Nat}
    {Γ : Metalean.Ctx ζ l 0 n} (x : Name) (hG : CtxOk E Γ) (G : Term) (k : Nat) (e : Metalean.Expr ζ l n) : CommandElabM Unit := do
  let nm := fun (s : String) => x.appendAfter ("_" ++ s)
  let new := fun (s : String) => return !(← getEnv).contains ((← getCurrNamespace) ++ nm s)
  let inside := r.isPrefixOf x.toString
  unless (← new "inf") && (inside || x.toString.isPrefixOf r) do return
  let id := fun (s : String) => mkIdent (nm s)
  let (iE, iT, iH, iC, k', q, ql, qn) := (id "e", id "T", id "inf", id "chk", quote (k - 1), quote k, quote l, quote n)
  let lit := fun {m : Nat} (s : String) (e : Metalean.Expr ζ l m) => do if ← new s then liftTermElabM do
    let qm := quote m
    let T ← instantiateMVars (← Term.elabType (← `(Metalean.Expr $Z $ql $qm)))
    addAbbrev ((← getCurrNamespace) ++ nm s) T (← (do Gen.initSigs ζ T.getAppArgs[0]!; Gen.exprE (Gen.sigsLength ζ) e T : Gen.M Lean.Expr).run' {})
  let .ok ⟨T, _⟩ := (SlowF.recF k).infer hE hG e | throwError "not typed"
  let ty ← `(Metalean.Expr $Z $ql $qn)
  let part := fun s => cutInf hE Z hE' N r (nm s) hG G (k - 1)
  let defn := fun (i : TSyntax `ident) (e : Term) => do if inside then elabCommand (← `(noncomputable abbrev $i : $ty := $e))
  let inf := fun (h : Term) => do if inside then elabCommand (← `(theorem $iH : InfAt $q $hE' $G $iE $iT := $h))
  let leaf := do lit "e" e; lit "T" T; inf (← `(inf_leaf (by kernel_rfl)))
  if Hydropus.Steps.nodes e < N then leaf else match e with
    | .app f a =>
      part "f" f; part "a" a; lit "T" T
      let (f, a, hf, ha) := (id "f_e", id "a_e", id "f_inf", id "a_inf")
      defn iE (← `(.app $f $a))
      inf (← `(inf_app $hf $ha (by kernel_rfl)))
    | .lam t b =>
      let .ok ⟨u, h⟩ := (SlowF.recF (k - 1)).checkIsType hE hG t | throwError "no type"
      lit "t" t
      let (t', b', T', hb) := (id "t", id "b_e", id "b_T", id "b_inf")
      if ← new "chk" then elabCommand (← `(theorem $iC : ((SlowF.recF $k').checkIsType $hE' $G $t').toBool = true := by kernel_rfl))
      cutInf hE Z hE' N r (nm "b") (hG.snoc ⟨u, h⟩) (← `(ctx_snoc $G $iC)) (k - 1) b
      defn iE (← `(.lam $t' $b'))
      defn iT (← `(.forallE $t' $T'))
      inf (← `(inf_lam $iC $hb))
    | .letE t v b =>
      lit "t" t; lit "v" v; lit "b" b; part "L" (b.inst v)
      let (t, v, b, T', hL) := (id "t", id "v", id "b", id "L_T", id "L_inf")
      defn iE (← `(.letE $t $v $b))
      defn iT T'
      inf (← `(inf_let (by kernel_rfl) (by kernel_rfl) $hL))
    | _ => leaf

/-- The theorem `x.prfm_inf` for the proof `x.prfm_e` of the theorem at the head `m` of `P`, cut at `N` subterms; only the part below the node `x.prfmp`. -/
def cutThm (x : Name) (P : List ConstantInfo) (m N : Nat) (p : String) : CommandElabM Unit := do
  let .thmInfo v :: P := P.drop m | throwError "no theorem"
  let .ok g := buildEnvQ 300 1000 P | throwError "the environment is refused"
  let some ⟨e, _⟩ := trAny g.E g.B g.hwf 300 300 v.levelParams v.value | throwError "{v.name}: proof not translated"
  let id := fun (s : String) (m : Nat) => Lean.mkIdent (x ++ .mkSimple s!"{s}{m}")
  let (L, h, q) := (id "at" (m + 1), id "b" (m + 1), quote v.levelParams.length)
  let y := x ++ .mkSimple s!"prf{m}"
  cutInf g.hwf (← `(CLit.ζ $L)) (← `(And.right (BuiltAt.lit $h))) N (y.toString ++ p) y SlowF.ctxWF_nil (← `(SlowF.ctxWF_nil (ℓ := $q))) 299 e

/-- `#class_cut x := c, m, N at p`, after `#class_lits x := c`: `cutThm` for the constant `c`. -/
elab "#class_cut " x:ident " := " c:ident ", " m:num ", " N:num " at " p:str : command => do
  cutThm x.getId (← Hydropus.IO.Instance.modelOf c) m.getNat N.getNat p.getString

end Middle.E2E.EnvSteps
