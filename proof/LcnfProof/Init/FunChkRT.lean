import LcnfProof.Init.FunChkX
import LcnfProof.Init.FunPap
import LcnfProof.Init.FunGT
import LcnfProof.Init.FunCasesT

/-!
# A check concluding `FSemT`, and the `fun` case of `fchkR` it serves

`fchkRT σ P rec ctx n Ft N R e c` synthesises the run-time type `t` at which the code `c` returns
(`FSemT`, `Init/CloRet.lean`): the cases of `fchkR` (`Init/FunChkR.lean`) with the result at `t`.

* `return x` against the kernel variable `x`, with `x` of `Ft` at `t` (`fsemT_ret`);
* `let r := f y₁ … yₖ` with `f` of `Ft` at `data ⇒ … ⇒ data` and `k` its arity (full application,
  `fsemT_let` with `vsem_appVar`);
* `let r := f y₁ … yⱼ` with `f` of `Ft` at `data ⇒ … ⇒ data ⇒ t'`, `t'` an arrow type (partial
  application and over-application in one case, `overRest`; `fsemT_letF` with `vsemF_over`);
* `let r := g y₁ … yₖ` a call of a constant (`fsemT_let` with `vsem_of_callSrc`);
* a local function whose body returns data (the oracle `rec`, `fsemT_fun`) or returns at a type
  `t'` synthesised by `fchkRT` itself (`fsemT_funG`);
* a conversion step of the kernel term.

* code whose join points `Init.inl` inlines (`fsemT_inl`), a kernel `let` against a full
  application or a call (`split_letE`).

* `cases` against a `casesOn` spine: the alternatives agree on the synthesised `t`
  (`joinTy`), an alternative `⊥` against a minor premise without a value at every type
  (`altTyRT`; `fsem_casesRT`, `fsemT_noVal`, `Init/FunCasesT.lean`).

`⊥` alone has no type to synthesise: `fchkRTc` checks code against a type `t` from the context
(`⊥` at every `t`, otherwise `fchkRT`'s type, `ftyBEq`), sound (`fchkRTc_sound`) and embedding
`fchkRT` (`fchkRTc_of_fchkRT`).

`funG` is the further `fun` case of `fchkR`: a local function whose body is checked by `fchkRT`
at the synthesised `t`, the closure entering `Ft` at `data ⇒ … ⇒ data ⇒ t` (`fsem_funG`).

Counterpart: CertiRocq has no checker; the typed relation of a function returning a function is
`cc_approx_val` at `Vfun` (`LambdaANF/logical_relations_cc.v:53`); MetaRocq's type inference
(`infer` of the safe checker) synthesises the type as `fchkRT` does.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest

namespace LcnfProof.Init.FunChkRT

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunRec LcnfProof.Init.FunCall LcnfProof.Init.FunSplit Front.Lcnf.Check
  LcnfProof.Init.FunChk LcnfProof.Init.CloData LcnfProof.Init.CloCap LcnfProof.Init.CloRet
  LcnfProof.Init.FunChkX LcnfProof.Init.FunPap LcnfProof.Init.FunGT

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- The full application of `f` to the data variables `ys` is a case of `fchk` (`f` of `Ft` at
`data ⇒ … ⇒ data` with `ys.length` arrows, no `y` of `Ft`). -/
def fullAppB (Ft : List (FVarId × FTy)) (f : FVarId) (ys : List FVarId) : Bool :=
  Ft.any (fun p => p.1 == f && ftyEq p.2 (FTy.arrs (ys.map fun _ => .data none) (.data none))) &&
    ys.all (fun y => !inFt Ft y)

/-- The type of `let r := f y₁ … yⱼ` when `f` of `Ft` is at `data ⇒ … ⇒ data ⇒ t'` with `j` data
arrows and `t'` an arrow type (`overRest`), `j > 0`, no `y` and not `r` in `Ft`. -/
def overTy (Ft : List (FVarId × FTy)) (r f : FVarId) (ys : List FVarId) : Option FTy :=
  match Ft.find? (fun p => p.1 == f) with
  | some p =>
    match overRest ys.length p.2 with
    | some t => if !ys.isEmpty && ys.all (fun y => !inFt Ft y) && !inFt Ft r then some t else none
    | none => none
  | none => none

/-- The further cases of `fchkRT`, with `go` the check at the next fuel: code whose join points
`Init.inl` inlines, and a kernel `let` against a full application or a call (as `fchkRX`). -/
def fchkRTX (σ : EvalEnv) (rec : Q → Bool) (ctx : FCtx)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr) (c : Code .pure) :
    Option FTy :=
  (match c with
    | .fun .. => none
    | _ =>
      match Init.inl [] c with
      | some c' => go Ft N R e c'
      | none => none) <|>
  (match e, c with
    | .letE _ _ v b _, .let d k =>
      if fvOcc d.fvarId b then none
      else
        match d.value with
        | .fvar f args =>
          match Init.argVars? args with
          | some ys =>
            if fullAppB Ft f ys && appTgtN f ys v then
              go Ft N R (b.instantiate1' (.fvar d.fvarId)) k
            else none
          | none => none
        | .const g _ args _ =>
          match Init.argVars? args with
          | some ys =>
            if callTgt g ys v then
              match headOf v with
              | some (_, us) =>
                if spineOK σ g us ys.length && callSrc rec ctx Ft R g us ys then
                  go Ft N R (b.instantiate1' (.fvar d.fvarId)) k
                else none
              | none => none
            else none
          | none => none
        | _ => none
    | _, _ => none)

/-- The type of an alternative of a `cases` in `fchkRT`, with `go` the check at the
next fuel: `some none` for `⊥` against a minor premise without a value (every type), `some (some t)`
for the type `go` synthesises, `none` when the alternative is not checked. -/
def altTyRT (σ : EvalEnv)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (x : FVarId) (e : Expr)
    (cs : Cases .pure) (iv : InductiveVal) (k : Name) : Option (Option FTy) :=
  match findDecl σ.decls k with
  | some (.ctorInfo cv) =>
    match (argsOf e)[casesMajor iv + 1 + cv.cidx]?, altFor cs.alts.toList k with
    | some minor, some (ps, code) =>
      match code with
      | .unreach _ => if noValHead σ 4 (betaN minor (ps.map .fvar)) then some none else none
      | _ => (go Ft N (R.ext (.fvar x) ps) (betaN minor (ps.map .fvar)) code).map some
    | _, _ => none
  | _ => none

/-- The type the alternatives of a `cases` agree on (`ftyEq`), `⊥` alternatives at every type. -/
def joinTy : List (Option (Option FTy)) → Option (Option FTy)
  | [] => some none
  | r :: rs =>
    match r, joinTy rs with
    | some none, j => j
    | some (some t), some none => some (some t)
    | some (some t), some (some t') => if ftyEq t t' then some (some t) else none
    | _, _ => none

theorem joinTy_cons_none {r : Option (Option FTy)} {rs : List (Option (Option FTy))}
    (h : joinTy (r :: rs) = some none) : r = some none ∧ joinTy rs = some none := by
  rcases r with _ | _ | t0
  · simp [joinTy] at h
  · simp only [joinTy] at h
    exact ⟨rfl, h⟩
  · simp only [joinTy] at h
    rcases hj : joinTy rs with _ | _ | t1 <;> simp only [hj] at h
    · cases h
    · cases h
    · split at h <;> cases h

theorem joinTy_none : ∀ {rs : List (Option (Option FTy))}, joinTy rs = some none →
    ∀ r ∈ rs, r = some none
  | [], _, _, hr => by cases hr
  | _ :: _, h, r', hr' => by
    obtain ⟨h1, h2⟩ := joinTy_cons_none h
    rcases List.mem_cons.mp hr' with rfl | hm
    · exact h1
    · exact joinTy_none h2 r' hm

theorem joinTy_cons_some {r : Option (Option FTy)} {rs : List (Option (Option FTy))} {t : FTy}
    (h : joinTy (r :: rs) = some (some t)) :
    (r = some none ∧ joinTy rs = some (some t)) ∨
      (r = some (some t) ∧ (joinTy rs = some none ∨ joinTy rs = some (some t))) := by
  rcases r with _ | _ | t0
  · simp [joinTy] at h
  · simp only [joinTy] at h
    exact .inl ⟨rfl, h⟩
  · simp only [joinTy] at h
    rcases hj : joinTy rs with _ | _ | t1 <;> simp only [hj] at h
    · cases h
    · cases h
      exact .inr ⟨rfl, .inl rfl⟩
    · split at h
      · rename_i he
        cases h
        rw [← ftyEq_eq _ _ he]
        exact .inr ⟨rfl, .inr rfl⟩
      · cases h

theorem joinTy_spec : ∀ {rs : List (Option (Option FTy))} {t : FTy},
    joinTy rs = some (some t) → ∀ r ∈ rs, r = some none ∨ r = some (some t)
  | [], _, h => by simp [joinTy] at h
  | _ :: _, t, h => by
    intro r' hr'
    rcases joinTy_cons_some h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases List.mem_cons.mp hr' with rfl | hm
      · exact .inl h1
      · exact joinTy_spec h2 r' hm
    · rcases List.mem_cons.mp hr' with rfl | hm
      · exact .inr h1
      · rcases h2 with h2 | h2
        · exact .inl (joinTy_none h2 r' hm)
        · exact joinTy_spec h2 r' hm

/-- **The `cases` case of `fchkRT`**, with `go` the check at the next fuel: the
guards of `fchkR`'s `cases`, the alternatives agreeing on the synthesised type (`joinTy`). -/
def casesRT (σ : EvalEnv) (P : Prog)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr) (cs : Cases .pure) :
    Option FTy :=
  match headOf e with
  | some (c0, us) =>
    match findDecl σ.decls c0, σ.casesOn? c0 with
    | some (.defnInfo _), some iv =>
      if (argsOf e).length == casesArity iv &&
          (casesSortLevel iv us).all (fun l => !EvidentZero l) &&
          iv.name != ``Nat && !σ.propInd iv.name &&
          Front.Lcnf.Ex3.ctorsInB σ.decls iv.name iv.ctors &&
          iv.ctors.all (Front.Lcnf.Ex9.casesSideB σ P iv (argsOf e) cs [] false) then
        match (argsOf e)[casesMajor iv]? with
        | some (.fvar x) =>
          if x == cs.discr && !inFt Ft x then
            match joinTy (iv.ctors.map (altTyRT σ go Ft N R x e cs iv)) with
            | some (some t) => some t
            | _ => none
          else none
        | _ => none
      else none
    | _, _ => none
  | none => none

/-- **The check concluding `FSemT`**, synthesising the run-time type of the result. -/
def fchkRT (σ : EvalEnv) (P : Prog) (rec : Q → Bool) (ctx : FCtx) :
    Nat → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy
  | 0, _, _, _, _, _ => none
  | n + 1, Ft, N, R, e, c =>
    (match c with
      | .return x =>
        match e with
        | .fvar x' => if x' == x then ftLook Ft x else none
        | _ => none
      | .let d k =>
        match d.value with
        | .fvar f args =>
          match Init.argVars? args with
          | some ys =>
            match splitFind σ d.fvarId (appTgtN f ys) e with
            | some (_, e') =>
              if fullAppB Ft f ys then fchkRT σ P rec ctx n Ft N R e' k
              else
                match overTy Ft d.fvarId f ys with
                | some t' => fchkRT σ P rec ctx n ((d.fvarId, t') :: Ft) N R e' k
                | none => none
            | none => none
          | none => none
        | .const g _ args _ =>
          match Init.argVars? args with
          | some ys =>
            match splitFind σ d.fvarId (callTgt g ys) e with
            | some (a, e') =>
              match headOf a with
              | some (_, us) =>
                if spineOK σ g us ys.length && callSrc rec ctx Ft R g us ys then
                  fchkRT σ P rec ctx n Ft N R e' k
                else none
              | none => none
            | none => none
          | none => none
        | _ => none
      | .cases cs => casesRT σ P (fchkRT σ P rec ctx n) Ft N R e cs
      | .fun d k _ =>
        if !inFt Ft d.fvarId && !(funParams d).isEmpty && decide (funParams d).Nodup &&
            (funParams d).all (fun y => !inFt Ft y) then
          match headOf e with
          | some (g, us) =>
            match firstIdx isLamB (argsOf e) with
            | some i =>
              match (argsOf e)[i]? with
              | some lam =>
                if (funParams d).all (fun y => !fvOcc y lam) &&
                    (argsOf e).all (fun b => !fvOcc d.fvarId b) then
                  let e1 := mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray
                  if R.self.isNone && noFt Ft lam &&
                      decide ((funParams d).length ≤ lamArity lam) &&
                      rec (.code N R [] (betaN lam ((funParams d).map .fvar)) d.value) then
                    fchkRT σ P rec ctx n
                      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none)) :: Ft)
                      N R e1 k
                  else
                    match fchkRT σ P rec ctx n Ft N R (betaN lam ((funParams d).map .fvar)) d.value with
                    | some tb =>
                      if decide ((funParams d).length + arrArity tb ≤ lamArity lam) then
                        fchkRT σ P rec ctx n
                          ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) tb) :: Ft)
                          N R e1 k
                      else none
                    | none => none
                else none
              | none => none
            | none => none
          | none => none
        else none
      | _ => none) <|>
    (match convStep σ e with
      | some e' => fchkRT σ P rec ctx n Ft N R e' c
      | none => none) <|>
    fchkRTX σ rec ctx (fchkRT σ P rec ctx n) Ft N R e c

mutual
/-- Equality of run-time types, decided on every type (`ftyEq` decides only `data none` and
arrows). -/
def ftyBEq : FTy → FTy → Bool
  | .data a, .data b => decide (a = b)
  | .arr a b, .arr c d => ftyBEq a c && ftyBEq b d
  | .ctor c fs, .ctor c' fs' => decide (c = c') && ftysBEq fs fs'
  | _, _ => false
/-- `ftyBEq` field by field. -/
def ftysBEq : List FTy → List FTy → Bool
  | [], [] => true
  | a :: as, b :: bs => ftyBEq a b && ftysBEq as bs
  | _, _ => false
end

mutual
theorem ftyBEq_eq : ∀ (a b : FTy), ftyBEq a b = true → a = b
  | .data a, .data b, h => by simp only [ftyBEq, decide_eq_true_eq] at h; rw [h]
  | .arr a b, .arr c d, h => by
    simp only [ftyBEq, Bool.and_eq_true] at h
    rw [ftyBEq_eq a c h.1, ftyBEq_eq b d h.2]
  | .ctor c fs, .ctor c' fs', h => by
    simp only [ftyBEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, ftysBEq_eq fs fs' h.2]
  | .data _, .arr _ _, h | .data _, .ctor _ _, h | .arr _ _, .data _, h | .arr _ _, .ctor _ _, h
  | .ctor _ _, .data _, h | .ctor _ _, .arr _ _, h => by simp [ftyBEq] at h
theorem ftysBEq_eq : ∀ (as bs : List FTy), ftysBEq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [ftysBEq, Bool.and_eq_true] at h
    rw [ftyBEq_eq a b h.1, ftysBEq_eq as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [ftysBEq] at h
end

mutual
theorem ftyBEq_refl : ∀ (a : FTy), ftyBEq a a = true
  | .data a => by simp [ftyBEq]
  | .arr a b => by simp [ftyBEq, ftyBEq_refl a, ftyBEq_refl b]
  | .ctor c fs => by simp [ftyBEq, ftysBEq_refl fs]
theorem ftysBEq_refl : ∀ (as : List FTy), ftysBEq as as = true
  | [] => rfl
  | a :: as => by simp [ftysBEq, ftyBEq_refl a, ftysBEq_refl as]
end

/-- **The checking variant of `fchkRT`**: the type `t` taken from the context; `⊥`
against a kernel term without a value at every `t` (`noValHead`), otherwise the type `fchkRT`
synthesises, equal to `t` (`ftyBEq`: `ftyEq` decides only `data none` and arrows).
Counterpart: MetaRocq's `check` of the safe checker, which checks a
term against a given type by inferring one and comparing (`infer` then conversion). -/
def fchkRTc (σ : EvalEnv) (P : Prog) (rec : Q → Bool) (ctx : FCtx) (n : Nat)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (t : FTy) (e : Expr)
    (c : Code .pure) : Bool :=
  (match c with
    | .unreach _ => noValHead σ 4 e
    | _ => false) ||
  (match fchkRT σ P rec ctx n Ft N R e c with
    | some t' => ftyBEq t' t
    | none => false)

/-- **The `fun` case of `fchkR` with the body checked by `fchkRT`**, with `go` the checker at the
next fuel and `goT` `fchkRT` at the next fuel: the closure enters `Ft` at
`data ⇒ … ⇒ data ⇒ t`, `t` the type `fchkRT` synthesises for the body. -/
def funG (goT : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Bool)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr) (c : Code .pure) : Bool :=
  match c with
  | .fun d k _ =>
    !inFt Ft d.fvarId && !(funParams d).isEmpty && decide (funParams d).Nodup &&
      (funParams d).all (fun y => !inFt Ft y) &&
      match headOf e with
      | some (g, us) =>
        match firstIdx isLamB (argsOf e) with
        | some i =>
          match (argsOf e)[i]? with
          | some lam =>
            (funParams d).all (fun y => !fvOcc y lam) &&
              (argsOf e).all (fun b => !fvOcc d.fvarId b) &&
              match goT Ft N R (betaN lam ((funParams d).map .fvar)) d.value with
              | some t =>
                decide ((funParams d).length + arrArity t ≤ lamArity lam) &&
                  go ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) t) :: Ft) N R
                    (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) k
              | none => false
          | none => false
        | none => false
      | none => false
  | _ => false


/-! ## Soundness -/

theorem orElse_some {a b : Option FTy} {t : FTy} (h : (a <|> b) = some t) :
    a = some t ∨ b = some t := by
  cases a with
  | none => exact .inr h
  | some a => exact .inl h

theorem fullAppB_spec {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)}
    (hsh : shapeOf Φ = Ft) {f : FVarId} {ys : List FVarId} (h : fullAppB Ft f ys = true) :
    (∃ lam, (f, FTy.arrs (ys.map fun _ => .data none) (.data none), lam) ∈ Φ) ∧
      ∀ y ∈ ys, y ∉ dom Φ := by
  unfold fullAppB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hf, hy⟩ := h
  refine ⟨?_, fun y hm => not_dom_of hsh (by simpa using List.all_eq_true.mp hy y hm)⟩
  obtain ⟨p, hp, hpf⟩ := List.any_eq_true.mp hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpf
  obtain ⟨hpf1, hpt⟩ := hpf
  have hpt' := ftyEq_eq _ _ hpt
  rw [← hsh] at hp
  simp only [shapeOf, List.mem_map] at hp
  obtain ⟨⟨f', t', lam⟩, hm, he⟩ := hp
  rw [← he] at hpf1 hpt'
  simp only at hpf1 hpt'
  subst hpf1 hpt'
  exact ⟨lam, hm⟩

theorem overTy_spec {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)}
    (hsh : shapeOf Φ = Ft) {r f : FVarId} {ys : List FVarId} {t : FTy}
    (h : overTy Ft r f ys = some t) :
    (∃ a b lam, t = .arr a b ∧ (f, FTy.arrs (ys.map fun _ => .data none) (.arr a b), lam) ∈ Φ) ∧
      ys ≠ [] ∧ (∀ y ∈ ys, inFt Ft y = false) ∧ inFt Ft r = false := by
  unfold overTy at h
  split at h
  swap; · cases h
  rename_i p hp
  split at h
  swap; · cases h
  rename_i t0 hot
  split at h
  swap; · cases h
  rename_i hc
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
  obtain ⟨⟨hne, hy⟩, hdF⟩ := hc
  have hpm := List.mem_of_find?_eq_some hp
  have hpf : p.1 = f := by simpa using List.find?_some hp
  rw [← hsh] at hpm
  simp only [shapeOf, List.mem_map] at hpm
  obtain ⟨⟨f', t', lam⟩, hmΦ, hpe⟩ := hpm
  rw [← hpe] at hpf hot
  simp only at hpf hot
  subst hpf
  obtain ⟨a0, b0, rfl, ht⟩ := overRest_spec hot
  subst ht
  refine ⟨⟨a0, b0, lam, rfl, by rw [List.map_const'] at *; exact hmΦ⟩, by simpa using hne,
    fun y hm => by simpa using List.all_eq_true.mp hy y hm, hdF⟩

theorem nodup_cons_of {Ft : List (FVarId × FTy)} (hnd : (Ft.map (·.1)).Nodup) {x : FVarId}
    (hx : inFt Ft x = false) (t : FTy) : (((x, t) :: Ft).map (·.1)).Nodup := by
  simp only [List.map_cons, List.nodup_cons]
  refine ⟨fun hm => ?_, hnd⟩
  have : inFt Ft x = true := by
    simp only [List.mem_map] at hm
    obtain ⟨p, hp, hpe⟩ := hm
    exact List.any_eq_true.mpr ⟨p, hp, by simp [hpe]⟩
  rw [hx] at this; cases this

theorem val_of_argVars {d : LetDecl .pure} {f : FVarId} {args : Array (Arg .pure)}
    {ys : List FVarId} (hv : d.value = .fvar f args) (hys : Init.argVars? args = some ys) :
    d.value = .fvar f (ys.map Arg.fvar).toArray := by
  rw [hv]
  have hargs := argVars?_spec hys
  cases args with
  | mk l => simp only at hargs; subst hargs; rfl

/-! ## Join points and kernel `let`s -/

/-- A kernel `let` splits at its value (`FunChkR.split_letE`). -/
theorem split_letE {x : FVarId} {nm : Name} {T v b : Expr} {nd : Bool} (hocc : fvOcc x b = false) :
    Split σ C x v (.letE nm T v b nd) (b.instantiate1' (.fvar x)) := by
  intro θ0 w h
  simp only [substF] at h
  obtain ⟨v', hv, hb⟩ := srcEval_letE_inv h
  refine ⟨v', hv, ?_⟩
  have hx : sfind ((x, v') :: θ0) x = some v' := by simp [sfind]
  have hext : substF θ0 1 b = substF ((x, v') :: θ0) 1 b :=
    substF_ext b 1 fun q hq => by
      rw [sfind_cons']
      have : x ≠ q := by rintro rfl; rw [hocc] at hq; cases hq
      simp [this]
  rw [substF_inst_fvar hx b 0, Nat.zero_add, ← hext]
  exact hb

/-- Code whose join points and local functions `inl` inlines, returning at `t`
(`FunChkR.fsem_inl`). -/
theorem fsemT_inl {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {t : FTy} {e : Expr} {c c' : Code .pure} (hc : ∀ d k h, c ≠ .fun d k h)
    (hi : Init.inl [] c = some c') (h : FSemT σ C P H Φ N R t e c') :
    FSemT σ C P H Φ N R t e c := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  have hlf : LetFresh ρ c := hfr.letFresh hc
  obtain ⟨n, w, hrun, hkv, hvr⟩ := h θ ρ B v hne hty hsr hsz hH hΦ
    (Or.inl (Init.inl_fresh hi (fun _ h => by cases h) hlf)) hev
  obtain ⟨n', hrun'⟩ := Init.inl_sound n hi ⟨fun _ _ _ => rfl, fun _ h => (by cases h)⟩ hrun
  exact ⟨n', w, hrun', hkv, hvr⟩

/-- **Soundness of the further cases `fchkRTX`**, given the soundness of `go`. -/
theorem fchkRTX_sound {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {rec : Q → Bool}
    (hrec : ∀ q, rec q = true → q.holds σ C P) {ctx : FCtx}
    (htbl : ∀ t ∈ ctx.tbl, CallSem σ C P t.1 t.2.1 t.2.2 (fun _ => True))
    {go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {c : Code .pure}
    {Φ : List (FVarId × FTy × Expr)} {t : FTy} (hsh : shapeOf Φ = Ft)
    (hnd : (Ft.map (·.1)).Nodup) (h : fchkRTX σ rec ctx go Ft N R e c = some t)
    (ih : ∀ (e' : Expr) (k : Code .pure) (t : FTy), go Ft N R e' k = some t →
      FSemT σ C P (ctx.H σ C P) Φ N R t e' k) :
    FSemT σ C P (ctx.H σ C P) Φ N R t e c := by
  have hdnd : (dom Φ).Nodup := by rw [dom_shape, hsh]; exact hnd
  unfold fchkRTX at h
  rcases orElse_some h with h | h
  · split at h
    · cases h
    · rename_i hf
      split at h
      · rename_i c' hi
        exact fsemT_inl (fun d k hp he => hf d k hp he) hi (ih _ _ t h)
      · cases h
  · split at h
    · rename_i nm T v b nd d k _
      split at h
      · cases h
      rename_i hocc
      have hsplit : Split σ C d.fvarId v (.letE nm T v b nd) (b.instantiate1' (.fvar d.fvarId)) :=
        split_letE (by simpa using hocc)
      split at h
      · rename_i f args hv
        split at h
        swap; · cases h
        rename_i ys hys
        split at h
        swap; · cases h
        rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hfa, ha⟩ := hc
        have hgo := h
        have ha' := appTgtN_eq ha
        subst ha'
        obtain ⟨⟨lam, hm⟩, hy⟩ := fullAppB_spec hsh hfa
        exact fsemT_let (FunAppN.vsem_appVar (val_of_argVars hv hys) hdnd hm hy) hsplit
          (ih _ _ t hgo)
      · rename_i g us0 args hp0 hv
        split at h
        swap; · cases h
        rename_i ys hys
        split at h
        swap; · cases h
        rename_i ha
        split at h
        swap; · cases h
        rename_i g' us hh
        split at h
        swap; · cases h
        rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hsp1, hsrc⟩ := hc
        have hgo := h
        obtain ⟨us', hh', rfl⟩ := callTgt_eq ha
        rw [hh'] at hh
        cases hh
        have hval : d.value = .const g us0 args rfl := hv
        exact fsemT_let (vsem_of_callSrc hwf hN hrec htbl hsh hdnd hval hys hsp1 hsrc) hsplit
          (ih _ _ t hgo)
      · cases h
    · cases h

/-- **Soundness of `fchkRT`**: `FSemT` at the synthesised type. -/
theorem fchkRT_sound {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {rec : Q → Bool}
    (hrec : ∀ q, rec q = true → q.holds σ C P) {ctx : FCtx}
    (htbl : ∀ t ∈ ctx.tbl, CallSem σ C P t.1 t.2.1 t.2.2 (fun _ => True)) :
    ∀ (n : Nat) (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr)
      (c : Code .pure) (Φ : List (FVarId × FTy × Expr)) (t : FTy), shapeOf Φ = Ft →
      (Ft.map (·.1)).Nodup → fchkRT σ P rec ctx n Ft N R e c = some t →
      FSemT σ C P (ctx.H σ C P) Φ N R t e c
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [fchkRT] at h
  | n + 1, Ft, N, R, e, c, Φ, t, hsh, hnd, h => by
    have hdnd : (dom Φ).Nodup := by rw [dom_shape, hsh]; exact hnd
    unfold fchkRT at h
    rcases orElse_some h with h | h
    · cases c with
      | «return» x =>
        dsimp only at h
        split at h
        · split at h
          · rename_i x0 _ hx
            have hx' : x0 = x := by simpa using hx
            subst hx'
            obtain ⟨ex, hm⟩ := ftLook_mem hsh h
            exact fsemT_ret hdnd hm
          · cases h
        · cases h
      | «let» d k =>
        dsimp only at h
        split at h
        · rename_i f args hv
          split at h
          swap; · cases h
          rename_i ys hys
          split at h
          swap; · cases h
          rename_i a e' hsp
          obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
          have ha' := appTgtN_eq ha
          subst ha'
          have hval := val_of_argVars hv hys
          split at h
          · rename_i hfa
            obtain ⟨⟨lam, hm⟩, hy⟩ := fullAppB_spec hsh hfa
            exact fsemT_let (FunAppN.vsem_appVar hval hdnd hm hy) hsplit
              (fchkRT_sound hwf hN hrec htbl n Ft N R e' k Φ t hsh hnd h)
          · split at h
            swap; · cases h
            rename_i t' hot
            obtain ⟨⟨a0, b0, lam, rfl, hm⟩, hne, hy, hdF⟩ := overTy_spec hsh hot
            obtain ⟨y, ys', rfl⟩ := List.exists_cons_of_ne_nil hne
            exact fsemT_letF (vsemF_over hval hdnd hm (fun z hz => not_dom_of hsh (hy z hz)))
              hsplit (fun va => fchkRT_sound hwf hN hrec htbl n _ N R e' k _ t
                (by rw [shapeOf_cons, hsh]) (nodup_cons_of hnd hdF _) h)
        · rename_i g us0 args hp0 hv
          split at h
          swap; · cases h
          rename_i ys hys
          split at h
          swap; · cases h
          rename_i a e' hsp
          split at h
          swap; · cases h
          rename_i g' us hh
          split at h
          swap; · cases h
          rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hsp1, hsrc⟩ := hc
          obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
          obtain ⟨us', hh', rfl⟩ := callTgt_eq ha
          rw [hh'] at hh
          cases hh
          have hval : d.value = .const g us0 args rfl := hv
          exact fsemT_let (vsem_of_callSrc hwf hN hrec htbl hsh hdnd hval hys hsp1 hsrc)
            hsplit (fchkRT_sound hwf hN hrec htbl n Ft N R e' k Φ t hsh hnd h)
        · cases h
      | «fun» d k hp =>
        dsimp only at h
        split at h
        swap; · cases h
        rename_i hc0
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_true_eq] at hc0
        obtain ⟨⟨⟨hfF, hne⟩, hnd'⟩, hpF⟩ := hc0
        have hyΦ : ∀ y ∈ funParams d, y ∉ dom Φ := fun y hm =>
          not_dom_of hsh (by simpa using List.all_eq_true.mp hpF y hm)
        have hps : funParams d ≠ [] := by simpa using hne
        split at h
        swap; · cases h
        rename_i g us hh
        split at h
        swap; · cases h
        rename_i i hi
        split at h
        swap; · cases h
        rename_i lam hlam
        split at h
        swap; · cases h
        rename_i hc1
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc1
        obtain ⟨hocc, hfe⟩ := hc1
        obtain ⟨b, hb', hl⟩ := firstIdx_spec hi
        rw [hlam] at hb'; cases hb'
        have he := headOf_spec hh
        have hsub : ∀ θ0 : List (FVarId × Expr), substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0
            (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) = substF θ0 0 e := by
          intro θ0; rw [substF_set_lam hlam hfe g us θ0, ← he]
        split at h
        · rename_i hc2
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hc2
          obtain ⟨⟨⟨hself, hnF⟩, har⟩, hb⟩ := hc2
          exact fsemT_fun hwf hN hself hps hnd' har (isLam_of hl) hocc (noFt_spec hsh hnF)
            (hrec _ hb) hsub (fun lamθ => fchkRT_sound hwf hN hrec htbl n _ N R _ k _ t
              (by rw [shapeOf_cons, hsh]) (nodup_cons_of hnd hfF _) h)
        · split at h
          swap; · cases h
          rename_i tb htb
          split at h
          swap; · cases h
          rename_i har
          exact fsemT_funG hps hnd' (of_decide_eq_true har) (isLam_of hl) hocc hyΦ
            (fchkRT_sound hwf hN hrec htbl n Ft N R _ _ Φ tb hsh hnd htb) hsub
            (fun lamθ => fchkRT_sound hwf hN hrec htbl n _ N R _ k _ t
              (by rw [shapeOf_cons, hsh]) (nodup_cons_of hnd hfF _) h)
      | cases cs =>
        dsimp only at h
        unfold casesRT at h
        split at h
        swap; · cases h
        rename_i c0 us hh
        split at h
        swap; · cases h
        rename_i dv iv hdef hcs
        split at h
        swap; · cases h
        rename_i hg
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hg
        obtain ⟨⟨⟨⟨⟨hlen, hsort⟩, hnat⟩, hprop⟩, hn⟩, hside⟩ := hg
        split at h
        swap; · cases h
        rename_i x hm
        split at h
        swap; · cases h
        rename_i hx
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hx
        obtain ⟨hdx, hxF⟩ := hx
        split at h
        · rename_i t0 hj
          cases h
          have he := headOf_spec hh
          rw [he]
          refine FunCasesT.fsem_casesRT hwf hN hdef hcs hlen hnat hprop (Front.Lcnf.Check.sort_of hsort)
            hm hdx.symm (not_dom_of hsh hxF) ?_ ?_
          · intro k cv hk hi
            obtain ⟨h1, h2, h3, minor, ps, code, a1, a2, a3, a4, a5, -, a7, -⟩ :=
              Front.Lcnf.Ex9.casesSide_of iv.ctors hn hside k cv hk hi
            exact ⟨h1, h2, h3, minor, ps, code, a1, a2, a3, a4, a5, a7⟩
          · intro k cv minor ps code hk hi hminor halt'
            have hkm := Front.Lcnf.Ex3.ctor_mem hn hk hi
            have hr := joinTy_spec hj _ (List.mem_map_of_mem hkm)
            unfold altTyRT at hr
            rw [hk] at hr
            simp only [hminor, halt'] at hr
            split at hr
            · rename_i ty
              split at hr
              · rename_i hnv
                exact FunCasesT.fsemT_noVal hnv
              · simp at hr
            · rcases hr with hr | hr
              · simp at hr
              · simp only [Option.map_eq_some_iff, Option.some.injEq] at hr
                obtain ⟨t1, ht1, rfl⟩ := hr
                exact fchkRT_sound hwf hN hrec htbl n Ft N _ _ code Φ t1 hsh hnd ht1
        · cases h
      | _ => simp at h
    rcases orElse_some h with h | h
    · split at h
      · rename_i e' hc
        intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
        exact fchkRT_sound hwf hN hrec htbl n Ft N R e' c Φ t hsh hnd h θ ρ B v hne hty hsr hsz hH
          hΦ hfr (convStep_sound hc _ (resSubst_phi hsr hΦ) v hev)
      · cases h
    · exact fchkRTX_sound hwf hN hrec htbl hsh hnd h
        (fun e' k t hk => fchkRT_sound hwf hN hrec htbl n Ft N R e' k Φ t hsh hnd hk)

/-- **Soundness of the checking variant `fchkRTc`**: `FSemT` at the type from the context (`⊥` by
`fsemT_noVal`, otherwise `fchkRT_sound`). -/
theorem fchkRTc_sound {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {rec : Q → Bool}
    (hrec : ∀ q, rec q = true → q.holds σ C P) {ctx : FCtx}
    (htbl : ∀ t ∈ ctx.tbl, CallSem σ C P t.1 t.2.1 t.2.2 (fun _ => True))
    (n : Nat) (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (t : FTy) (e : Expr)
    (c : Code .pure) (Φ : List (FVarId × FTy × Expr)) (hsh : shapeOf Φ = Ft)
    (hnd : (Ft.map (·.1)).Nodup) (h : fchkRTc σ P rec ctx n Ft N R t e c = true) :
    FSemT σ C P (ctx.H σ C P) Φ N R t e c := by
  unfold fchkRTc at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    · exact FunCasesT.fsemT_noVal h
    · cases h
  · split at h
    · rename_i t' ht
      have := ftyBEq_eq _ _ h
      subst this
      exact fchkRT_sound hwf hN hrec htbl n Ft N R e c Φ t' hsh hnd ht
    · cases h

/-- **`fchkRTc` embeds `fchkRT`**: the synthesised type checks. -/
theorem fchkRTc_of_fchkRT {P : Prog} {rec : Q → Bool} {ctx : FCtx} {n : Nat}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {t : FTy} {e : Expr} {c : Code .pure}
    (h : fchkRT σ P rec ctx n Ft N R e c = some t) : fchkRTc σ P rec ctx n Ft N R t e c = true := by
  unfold fchkRTc
  rw [h]
  simp [ftyBEq_refl]

/-- **Soundness of the case `funG`**, given the soundness of `goT` (the body at the synthesised
type) and of `go` (the continuation). -/
theorem funG_sound {P : Prog} {H : Nat → Prop}
    {goT : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Option FTy}
    {go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Bool}
    {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx} {e : Expr} {c : Code .pure}
    {Φ : List (FVarId × FTy × Expr)} (hsh : shapeOf Φ = Ft) (hnd : (Ft.map (·.1)).Nodup)
    (ihT : ∀ (e' : Expr) (k : Code .pure) (t : FTy), goT Ft N R e' k = some t →
      FSemT σ C P H Φ N R t e' k)
    (ih : ∀ (Ft' : List (FVarId × FTy)) (e' : Expr) (k : Code .pure)
      (Φ' : List (FVarId × FTy × Expr)), shapeOf Φ' = Ft' → (Ft'.map (·.1)).Nodup →
      go Ft' N R e' k = true → FSem σ C P H Φ' N R e' k)
    (h : funG goT go Ft N R e c = true) : FSem σ C P H Φ N R e c := by
  have hdnd : (dom Φ).Nodup := by rw [dom_shape, hsh]; exact hnd
  unfold funG at h
  split at h
  swap; · cases h
  rename_i d k hp
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hfF, hne⟩, hnd'⟩, hpF⟩, h⟩ := h
  have hyΦ : ∀ y ∈ funParams d, y ∉ dom Φ := fun y hm =>
    not_dom_of hsh (by simpa using List.all_eq_true.mp hpF y hm)
  have hps : funParams d ≠ [] := by simpa using hne
  split at h
  swap; · cases h
  rename_i g us hh
  split at h
  swap; · cases h
  rename_i i hi
  split at h
  swap; · cases h
  rename_i lam hlam
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨hocc, hfe⟩, h⟩ := h
  split at h
  swap; · cases h
  rename_i t htb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨har, hk⟩ := h
  obtain ⟨b, hb', hl⟩ := firstIdx_spec hi
  rw [hlam] at hb'; cases hb'
  have he := headOf_spec hh
  exact fsem_funG hps hnd' har (isLam_of hl) hocc hyΦ (ihT _ _ t htb)
    (fun θ0 => by rw [substF_set_lam hlam hfe g us θ0, ← he])
    (fun lamθ => ih _ _ k _ (by rw [shapeOf_cons, hsh]) (nodup_cons_of hnd hfF _) hk)

end LcnfProof.Init.FunChkRT
