import LcnfProof.Init.FunChk
import LcnfProof.Init.FunPap
import LcnfProof.Init.FunChkRT
import LcnfProof.Init.FunChkH

/-!
# `fchk` with join points, `⊥`, kernel `let`s and constants

`fchkR` is the checker `fchk` (`Init/FunChk.lean`, `FSem` for code with function-typed
variables) with three further cases, each proved against `FSem`:

* code other than `fun` whose local functions and join points inlining removes at their tail calls
  and jumps (the inlining rule's case for `FSem`: `fsem_inl`, from `inl_sound` and `inl_fresh`); this
  covers `jp`, `jmp` and a `cases` under a join point (the jumps of its alternatives are inlined);
* `⊥` (`unreach`) against a kernel term with no value under any substitution (`noValHead`,
  the case of the no-value rule: `fsem_noVal`);
* a kernel `let` against LCNF's `let` whose value is a call or the application of a function-typed
  variable (the ζ case: the kernel `let` splits at its value, `split_letE`).

Its `let` case also binds a constant without arguments (a constructor such as `Nat.zero`, whose
spine has no argument to evaluate: `spineOKR`, `vsem_of_callSrcR`), which `fchk`'s `spineOK`
(a δ- or pre-definition spine) rejects.

`fchkR_sound` has the statement of `fchk_sound`. The first disjuncts of `fchkR` are `fchk`'s cases,
with `fchkR` for the recursive calls; the further cases are `fchkRX`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest

namespace LcnfProof.Init.FunChkR

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunRec LcnfProof.Init.FunCall LcnfProof.Init.FunSplit Front.Lcnf.Check
  LcnfProof.Init.FunChk

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-! ## The further cases, semantically -/

/-- A kernel `let` splits at its value. -/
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

/-- `⊥` against a kernel term without a value. -/
theorem fsem_noVal {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {e : Expr} {c : Code .pure} (h : noValHead σ 4 e = true) :
    FSem σ C P H Φ N R e c := by
  intro θ ρ B v _ _ _ _ _ _ _ hev
  exact absurd hev (noValHead_sound h _ v)

/-- Code whose local functions and join points `inl` inlines (not a `fun`). -/
theorem fsem_inl {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)} {N : List FVarId}
    {R : RCtx} {e : Expr} {c c' : Code .pure} (hc : ∀ d k h, c ≠ .fun d k h)
    (hi : Init.inl [] c = some c') (h : FSem σ C P H Φ N R e c') : FSem σ C P H Φ N R e c := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  have hlf : LetFresh ρ c := hfr.letFresh hc
  obtain ⟨n, w, hrun, hvr⟩ := h θ ρ B v hne hty hsr hsz hH hΦ
    (Or.inl (Init.inl_fresh hi (fun _ h => by cases h) hlf)) hev
  obtain ⟨n', hrun'⟩ := Init.inl_sound n hi ⟨fun _ _ _ => rfl, fun _ h => (by cases h)⟩ hrun
  exact ⟨n', w, hrun', hvr⟩

/-! ## Constants without arguments -/

/-- `spineOK`, or a constant without arguments (a constructor such as `Nat.zero`, whose
spine has no argument to evaluate). -/
def spineOKR (σ : EvalEnv) (g : Name) (us : List Level) (k : Nat) : Bool :=
  spineOK σ g us k || k == 0

theorem argsEval_of_spineOKR {g : Name} {us : List Level} {k : Nat} (h : spineOKR σ g us k = true) :
    ∀ (as : List Expr) va, as.length = k → SrcEval σ C (mkAppN (.const g us) as.toArray) va →
      ∀ a ∈ as, ∃ v, SrcEval σ C a v := by
  unfold spineOKR at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact argsEval_of_spineOK h
  · intro as va hl _ a ha
    subst h
    rw [List.length_eq_zero_iff] at hl
    subst hl
    cases ha

/-- `vsem_of_callSrc` with `spineOKR`. -/
theorem vsem_of_callSrcR {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {rec : Q → Bool}
    (hrec : ∀ q, rec q = true → q.holds σ C P) {ctx : FCtx}
    (htbl : ∀ t ∈ ctx.tbl, CallSem σ C P t.1 t.2.1 t.2.2 (fun _ => True))
    {Φ : List (FVarId × FTy × Expr)} {Ft : List (FVarId × FTy)} {N : List FVarId} {R : RCtx}
    (hsh : shapeOf Φ = Ft) (hdnd : (dom Φ).Nodup) {val : LetValue .pure} {g : Name}
    {us0 us : List Level} {args : Array (Arg .pure)} {ys : List FVarId}
    (hval : val = .const g us0 args rfl) (hys : Init.argVars? args = some ys)
    (hsp : spineOKR σ g us ys.length = true) (hsrc : callSrc rec ctx Ft R g us ys = true) :
    VSem σ C P (ctx.H σ C P) Φ N R val (mkAppN (.const g us) (ys.map Expr.fvar).toArray) := by
  have hargs := argVars?_spec hys
  have hstrict := argsEval_of_spineOKR (C := C) hsp
  unfold callSrc at hsrc
  simp only [Bool.or_eq_true] at hsrc
  rcases hsrc with (hs | ht) | hd
  · -- the declaration itself
    split at hs
    · rename_i g0 us0' Ts0 i0 hself
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨⟨rfl, hl⟩, hk⟩, hy⟩ := hs
      have hl' := levelsEqB_eq hl; subst hl'
      obtain ⟨hlen, hkind⟩ := kindsB_spec hsh hk
      split at hy
      · rename_i y hyi
        simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hy
        obtain ⟨hylt, hyF⟩ := hy
        refine vsem_call (Q := fun B as => ∃ a, as[i0]? = some a ∧ Total.vsz a < B) hval hargs
          hdnd hlen hkind (fun as va hl h => hstrict as va hl h) ?_ ?_
        · intro B hB
          unfold FCtx.H at hB
          rw [hself] at hB
          exact hB
        · intro θ B hsz
          obtain ⟨a, ha, hlt⟩ := hsz.2 y (by simpa using hylt)
          refine ⟨a, ?_, hlt⟩
          rw [List.getElem?_map, hyi]
          simp only [Option.map_some]
          rw [substF_fvar_some (by rw [sfind_phi_data (not_dom_of hsh hyF)]; exact ha)]
      · cases hy
    · cases hs
  · -- the table
    obtain ⟨t, htm, hc⟩ := List.any_eq_true.mp ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hg, hl⟩, hk⟩ := hc
    have hl' := levelsEqB_eq hl
    obtain ⟨hlen, hkind⟩ := kindsB_spec hsh hk
    refine vsem_call (Q := fun _ _ => True) hval hargs hdnd hlen hkind
      (fun as va hl h => hstrict as va hl h) (fun B _ => ?_) (fun _ _ _ => trivial)
    have := htbl t htm
    rw [hg, hl'] at this
    exact this
  · -- a callee related by `VConv`
    simp only [Bool.and_eq_true] at hd
    obtain ⟨hk, hr⟩ := hd
    obtain ⟨hlen, hkind⟩ := kindsB_spec hsh hk
    have hv : VConv σ C P [] RCtx.none (.const g ((canon ys.length).map Den.var))
        (mkAppN (.const g us) ((canon ys.length).map Expr.fvar).toArray) := hrec _ hr
    have hcs := callSem_of_vconv hwf hN (canon_nodup _) hv
    have hTs : (canon ys.length).map (fun _ => (none : Option FTy)) = ys.map fun _ => none := by
      simp [List.map_const', canon_length]
    rw [hTs] at hcs
    exact vsem_call (Q := fun _ _ => True) hval hargs hdnd hlen hkind
      (fun as va hl h => hstrict as va hl h) (fun _ _ => hcs) (fun _ _ _ => trivial)

/-! ## The checker -/

/-- The further cases of `fchkR`, with `go` the checker at the next fuel: code that `inl`
inlines, `⊥`, a kernel `let`. -/
def fchkRX (σ : EvalEnv) (rec : Q → Bool) (ctx : FCtx)
    (go : List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Bool)
    (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr) (c : Code .pure) : Bool :=
    (match c with
      | .unreach _ => noValHead σ 4 e
      | .fun .. => false
      | _ =>
        match Init.inl [] c with
        | some c' => go Ft N R e c'
        | none => false) ||
    (match e, c with
      | .letE _ _ v b _, .let d k =>
        !fvOcc d.fvarId b &&
        match d.value with
        | .fvar f args =>
          match Init.argVars? args with
          | some ys =>
            Ft.any (fun p => p.1 == f &&
                ftyEq p.2 (FTy.arrs (ys.map fun _ => .data none) (.data none))) &&
              ys.all (fun y => !inFt Ft y) && appTgtN f ys v &&
              go Ft N R (b.instantiate1' (.fvar d.fvarId)) k
          | none => false
        | .const g _ args _ =>
          match Init.argVars? args with
          | some ys =>
            callTgt g ys v &&
              match headOf v with
              | some (_, us) =>
                spineOKR σ g us ys.length && callSrc rec ctx Ft R g us ys &&
                  go Ft N R (b.instantiate1' (.fvar d.fvarId)) k
              | none => false
          | none => false
        | _ => false
      | _, _ => false)

/-- **The checker with join points, `⊥` and kernel `let`s**: `fchk` with the cases of `fchkRX`,
the partial application and over-application of a function-typed variable (`FunPap.papA`,
`FunPap.overA`), and a local function whose body returns at a run-time type synthesised by
`fchkRT` (`FunChkRT.funG`), and a local function with parameters at function types, its body
checked by `fchkH` under `FRelH` (`FunChkH.funH`). -/
def fchkR (σ : EvalEnv) (P : Prog) (rec : Q → Bool) (ctx : FCtx) :
    Nat → List (FVarId × FTy) → List FVarId → RCtx → Expr → Code .pure → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, Ft, N, R, e, c =>
    (match c with
      | .return x => R.self.isNone && noFt Ft e && rec (.code N R [] e (.return x))
      | .let d k =>
        match d.value with
        | .fvar f args =>
          match Init.argVars? args with
          | some ys =>
            Ft.any (fun p => p.1 == f &&
                ftyEq p.2 (FTy.arrs (ys.map fun _ => .data none) (.data none))) &&
              ys.all (fun y => !inFt Ft y) &&
              match splitFind σ d.fvarId (appTgtN f ys) e with
              | some (_, e') => fchkR σ P rec ctx n Ft N R e' k
              | none => false
          | none => false
        | .const g _ args _ =>
          match Init.argVars? args with
          | some ys =>
            match splitFind σ d.fvarId (callTgt g ys) e with
            | some (a, e') =>
              match headOf a with
              | some (_, us) =>
                spineOKR σ g us ys.length && callSrc rec ctx Ft R g us ys &&
                  fchkR σ P rec ctx n Ft N R e' k
              | none => false
            | none => false
          | none => false
        | _ => false
      | .cases cs =>
        match headOf e with
        | some (c0, us) =>
          match findDecl σ.decls c0, σ.casesOn? c0 with
          | some (.defnInfo _), some iv =>
            (argsOf e).length == casesArity iv &&
            (casesSortLevel iv us).all (fun l => !EvidentZero l) &&
            iv.name != ``Nat && !σ.propInd iv.name && Front.Lcnf.Ex3.ctorsInB σ.decls iv.name iv.ctors &&
            iv.ctors.all (Front.Lcnf.Ex9.casesSideB σ P iv (argsOf e) cs [] false) &&
            (match (argsOf e)[casesMajor iv]? with
              | some (.fvar x) =>
                x == cs.discr && !inFt Ft x &&
                iv.ctors.all fun k =>
                  match findDecl σ.decls k with
                  | some (.ctorInfo cv) =>
                    match (argsOf e)[casesMajor iv + 1 + cv.cidx]?, altFor cs.alts.toList k with
                    | some minor, some (ps, code) =>
                      fchkR σ P rec ctx n Ft N (R.ext (.fvar x) ps) (betaN minor (ps.map .fvar)) code ||
                      (retB code x && ps.isEmpty && !valParams σ iv.name &&
                        nullaryB σ k cv.numParams minor)
                    | _, _ => false
                  | _ => false
              | _ => false)
          | _, _ => false
        | none => false
      | .fun d k _ =>
        R.self.isNone && !inFt Ft d.fvarId && !(funParams d).isEmpty &&
          decide (funParams d).Nodup &&
          match headOf e with
          | some (g, us) =>
            match firstIdx isLamB (argsOf e) with
            | some i =>
              match (argsOf e)[i]? with
              | some lam =>
                decide ((funParams d).length ≤ lamArity lam) &&
                  (funParams d).all (fun y => !fvOcc y lam) && noFt Ft lam &&
                  (argsOf e).all (fun b => !fvOcc d.fvarId b) &&
                  rec (.code N R [] (betaN lam ((funParams d).map .fvar)) d.value) &&
                  fchkR σ P rec ctx n
                    ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none)) :: Ft)
                    N R (mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray) k
              | none => false
            | none => false
          | none => false
      | _ => false) ||
    (match convStep σ e with
      | some e' => fchkR σ P rec ctx n Ft N R e' c
      | none => false)

    || fchkRX σ rec ctx (fchkR σ P rec ctx n) Ft N R e c
    || FunPap.papA σ (fchkR σ P rec ctx n) Ft N R e c
    || FunPap.overA σ (fchkR σ P rec ctx n) Ft N R e c
    || FunChkRT.funG (FunChkRT.fchkRT σ P rec ctx n) (fchkR σ P rec ctx n) Ft N R e c
    || FunChkH.funH (FunChkH.fchkH σ P rec ctx n) (fchkR σ P rec ctx n) Ft N R e c

/-! ## Soundness -/

theorem fchkR_sound {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {rec : Q → Bool}
    (hrec : ∀ q, rec q = true → q.holds σ C P) {ctx : FCtx}
    (htbl : ∀ t ∈ ctx.tbl, CallSem σ C P t.1 t.2.1 t.2.2 (fun _ => True)) :
    ∀ (n : Nat) (Ft : List (FVarId × FTy)) (N : List FVarId) (R : RCtx) (e : Expr)
      (c : Code .pure) (Φ : List (FVarId × FTy × Expr)), shapeOf Φ = Ft → (Ft.map (·.1)).Nodup →
      fchkR σ P rec ctx n Ft N R e c = true → FSem σ C P (ctx.H σ C P) Φ N R e c
  | 0, _, _, _, _, _, _, _, _, h => by simp [fchkR] at h
  | n + 1, Ft, N, R, e, c, Φ, hsh, hnd, h => by
    have hdnd : (dom Φ).Nodup := by rw [dom_shape, hsh]; exact hnd
    unfold fchkR at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h)
    · cases c
      case «return» x =>
        dsimp only at h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
        obtain ⟨⟨hs, hn⟩, hr⟩ := h
        exact fsem_of_vcode hwf hN hs (hrec _ hr) (noFt_spec hsh hn) (by intro _ _ _ h; cases h)
      case «let» d k =>
        dsimp only at h
        split at h
        · -- the application of a function-typed variable
          rename_i f args hv
          split at h
          · rename_i ys hys
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨hf, hy⟩, h⟩ := h
            have hy' : ∀ y ∈ ys, inFt Ft y = false := fun y hm => by
              simpa using List.all_eq_true.mp hy y hm
            split at h
            · rename_i a e' hsp
              obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
              have ha' := appTgtN_eq ha
              subst ha'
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
              have hval : d.value = .fvar f' (ys.map Arg.fvar).toArray := by
                rw [hv]
                have hargs := argVars?_spec hys
                cases args with
                | mk l => simp only at hargs; subst hargs; rfl
              exact fsem_let (FunAppN.vsem_appVar hval hdnd hm
                (fun y hm' => not_dom_of hsh (hy' y hm'))) hsplit
                (fchkR_sound hwf hN hrec htbl n Ft N R e' k Φ hsh hnd h)
            · cases h
          · cases h
        · -- a call
          rename_i g us0 args hp0 hv
          split at h
          · rename_i ys hys
            split at h
            · rename_i a e' hsp
              split at h
              · rename_i g' us hh
                simp only [Bool.and_eq_true] at h
                obtain ⟨⟨hsp1, hsrc⟩, hk⟩ := h
                obtain ⟨ha, hsplit⟩ := splitFind_sound (C := C) hsp
                obtain ⟨us', hh', rfl⟩ := callTgt_eq ha
                rw [hh'] at hh
                cases hh
                have hval : d.value = .const g us0 args rfl := hv
                exact fsem_let (vsem_of_callSrcR hwf hN hrec htbl hsh hdnd hval hys hsp1 hsrc)
                  hsplit (fchkR_sound hwf hN hrec htbl n Ft N R e' k Φ hsh hnd hk)
              · cases h
            · cases h
          · cases h
        · cases h
      case cases cs =>
        dsimp only at h
        split at h
        · rename_i c0 us hh
          split at h
          · rename_i dv iv hdef hcs
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
              Bool.not_true] at h
            obtain ⟨⟨⟨⟨⟨⟨hlen, hsort⟩, hnat⟩, hprop⟩, hn⟩, hside⟩, h⟩ := h
            split at h
            · rename_i x hm
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
              obtain ⟨⟨hdx, hxF⟩, halt⟩ := h
              have he := headOf_spec hh
              rw [he]
              refine fsem_casesR hwf hN hdef hcs hlen hnat hprop (sort_of hsort) hm hdx.symm
                (not_dom_of hsh hxF) ?_ ?_
              · intro k cv hk hi
                obtain ⟨h1, h2, h3, minor, ps, code, a1, a2, a3, a4, a5, -, a7, -⟩ :=
                  Front.Lcnf.Ex9.casesSide_of iv.ctors hn hside k cv hk hi
                exact ⟨h1, h2, h3, minor, ps, code, a1, a2, a3, a4, a5, a7⟩
              · intro k cv minor ps code hk hi hminor halt'
                have hkm := Front.Lcnf.Ex3.ctor_mem hn hk hi
                have := List.all_eq_true.mp halt k hkm
                simp only [hk, hminor, halt', Bool.or_eq_true, Bool.and_eq_true,
                  Bool.not_eq_eq_eq_not, Bool.not_true] at this
                rcases this with h1 | ⟨⟨⟨hret, hemp⟩, hvp⟩, hnull⟩
                · exact .inl (fchkR_sound hwf hN hrec htbl n Ft N _ _ code Φ hsh hnd h1)
                · have hps : ps = [] := List.isEmpty_iff.mp hemp
                  subst hps
                  obtain ⟨-, -, -, minor', ps', code', a1, a2, a3, -⟩ :=
                    Front.Lcnf.Ex9.casesSide_of iv.ctors hn hside k cv hk hi
                  rw [hminor] at a1; cases a1
                  rw [halt'] at a2; cases a2
                  exact .inr ⟨retB_eq hret, rfl, hvp, nullaryVal_of hk (by simpa using a3.symm) hnull⟩
            · cases h
          · cases h
        · cases h
      case «fun» d k hp =>
        dsimp only at h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
          Bool.not_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hself, hfF⟩, hne⟩, hnd'⟩, h⟩ := h
        split at h
        · rename_i g us hh
          split at h
          · rename_i i hi
            split at h
            · rename_i lam hlam
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.not_eq_eq_eq_not, Bool.not_true] at h
              obtain ⟨⟨⟨⟨⟨har, hocc⟩, hnF⟩, hfe⟩, hb⟩, hk⟩ := h
              obtain ⟨b, hb', hl⟩ := firstIdx_spec hi
              rw [hlam] at hb'; cases hb'
              have he := headOf_spec hh
              have hnd2 : (((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none)
                  (.data none)) :: Ft).map (·.1)).Nodup := by
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, hnd⟩
                have : inFt Ft d.fvarId = true := by
                  simp only [List.mem_map] at hm
                  obtain ⟨p, hp, hpe⟩ := hm
                  exact List.any_eq_true.mpr ⟨p, hp, by simp [hpe]⟩
                rw [hfF] at this; cases this
              refine fsem_fun (e' := mkAppN (.const g us) ((argsOf e).set i (.fvar d.fvarId)).toArray)
                hwf hN hself (by simpa using hne) hnd' har (isLam_of hl) hocc
                (noFt_spec hsh hnF) (hrec _ hb) (fun θ0 => ?_) (fun lamθ => ?_)
              · rw [substF_set_lam hlam hfe g us θ0, ← he]
              · exact fchkR_sound hwf hN hrec htbl n _ N R _ k _ (by rw [shapeOf_cons, hsh]) hnd2 hk
            · cases h
          · cases h
        · cases h
      all_goals simp at h
    · split at h
      · rename_i e' hc
        exact fsem_conv (convStep_sound hc) (fchkR_sound hwf hN hrec htbl n Ft N R e' c Φ hsh hnd h)
      · cases h
    · unfold fchkRX at h
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · split at h
        · exact fsem_noVal h
        · cases h
        · rename_i hu hf
          split at h
          · rename_i c' hi
            exact fsem_inl (fun d k hp he => hf d k hp he) hi
              (fchkR_sound hwf hN hrec htbl n Ft N R e c' Φ hsh hnd h)
          · cases h
      · split at h
        · rename_i nm T v b nd d k
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
          obtain ⟨hocc, h⟩ := h
          have hsplit : Split σ C d.fvarId v (.letE nm T v b nd) (b.instantiate1' (.fvar d.fvarId)) :=
            split_letE hocc
          split at h
          · rename_i f args hv
            split at h
            · rename_i ys hys
              simp only [Bool.and_eq_true] at h
              obtain ⟨⟨⟨hf, hy⟩, ha⟩, h⟩ := h
              have hy' : ∀ y ∈ ys, inFt Ft y = false := fun y hm => by
                simpa using List.all_eq_true.mp hy y hm
              have ha' := appTgtN_eq ha
              subst ha'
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
              have hval : d.value = .fvar f' (ys.map Arg.fvar).toArray := by
                rw [hv]
                have hargs := argVars?_spec hys
                cases args with
                | mk l => simp only at hargs; subst hargs; rfl
              exact fsem_let (FunAppN.vsem_appVar hval hdnd hm
                (fun y hm' => not_dom_of hsh (hy' y hm'))) hsplit
                (fchkR_sound hwf hN hrec htbl n Ft N R _ k Φ hsh hnd h)
            · cases h
          · rename_i g us0 args hp0 hv
            split at h
            · rename_i ys hys
              simp only [Bool.and_eq_true] at h
              obtain ⟨ha, h⟩ := h
              split at h
              · rename_i g' us hh
                simp only [Bool.and_eq_true] at h
                obtain ⟨⟨hsp1, hsrc⟩, hk⟩ := h
                obtain ⟨us', hh', rfl⟩ := callTgt_eq ha
                rw [hh'] at hh
                cases hh
                have hval : d.value = .const g us0 args rfl := hv
                exact fsem_let (vsem_of_callSrcR hwf hN hrec htbl hsh hdnd hval hys hsp1 hsrc)
                  hsplit (fchkR_sound hwf hN hrec htbl n Ft N R _ k Φ hsh hnd hk)
              · cases h
            · cases h
          · cases h
        · cases h
    · exact FunPap.papA_sound hsh hnd hdnd h
        (fun Ft' e' k Φ' hsh' hnd' hk => fchkR_sound hwf hN hrec htbl n Ft' N R e' k Φ' hsh' hnd' hk)
    · exact FunPap.overA_sound hsh hnd hdnd h
        (fun Ft' e' k Φ' hsh' hnd' hk => fchkR_sound hwf hN hrec htbl n Ft' N R e' k Φ' hsh' hnd' hk)
    · exact FunChkRT.funG_sound hsh hnd
        (fun e' k t hk => FunChkRT.fchkRT_sound hwf hN hrec htbl n Ft N R e' k Φ t hsh hnd hk)
        (fun Ft' e' k Φ' hsh' hnd' hk => fchkR_sound hwf hN hrec htbl n Ft' N R e' k Φ' hsh' hnd' hk) h
    · exact FunChkH.funH_sound hsh hnd
        (fun Ft' e' k Φ' t hsh' hnd' hk => FunChkH.fchkH_sound hwf hN hrec htbl n Ft' N R e' k Φ' t hsh' hnd' hk)
        (fun Ft' e' k Φ' hsh' hnd' hk => fchkR_sound hwf hN hrec htbl n Ft' N R e' k Φ' hsh' hnd' hk) h

end LcnfProof.Init.FunChkR
