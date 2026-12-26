import LcnfProof.KlSim.FunRec
import LcnfProof.KlSim.Check

/-!
# The decision of `ECodeF`

`chkF` walks LCNF code with local functions and calls with function-typed arguments together with
the kernel front's λ□ term, and builds the derivation of `ECodeF` that `chkF_sound` returns:

* `lift`: a term without a variable of `Φ`, decided by `chk` (`ECode`);
* `letFun`: `fun f p := body; k` against the first λ of the term (`firstLam`), the body decided by
  `chk` with `p` bound (a number or not);
* `letApp`: `let r := f y` (`f` of `Φ`) against the application `f y` at a strict position;
* `letCF`: a call of an entry of `CF` (function-typed arguments are variables of `Φ` at the
  signature's type) at a strict position;
* `unfoldF`, `betaF`, `casesF`: the head steps and `cases` of `ECode` with `Φ` passed on.

As for `chk`, the search (the choice of the λ, the abstraction) is not trusted: every equation it
relies on is confirmed by `teq` and enters the derivation.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof
open LcnfProof.Init.CloRel (FTy)

variable {T : Tab} {C : List (LBTerm × Name × Bool × List Bool)} {CF : FCalls}

/-! ## Small decisions -/

def freshCFB (CF : FCalls) (x : FVarId) : Bool := CF.all fun e => !hasFVar x e.1

theorem freshCFB_sound {x : FVarId} (h : freshCFB CF x = true) : FreshCF CF x := by
  intro e he
  have := List.all_eq_true.mp h e he
  simpa using this

def freshΦB (Φ : List (FVarId × FTy)) (x : FVarId) : Bool := Φ.all fun e => !(e.1 == x)

theorem freshΦB_sound {Φ : List (FVarId × FTy)} {x : FVarId} (h : freshΦB Φ x = true) :
    FreshΦ Φ x := by
  intro a ha
  have := List.all_eq_true.mp h _ ha
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [(fv_beq_iff x x).mpr rfl] at this
  cases this

/-- The function types of `ECodeF`'s local functions: `data ⇒ data` (`false`) and `Nat ⇒ data`
(`true`). -/
def fnTyB : FTy → Option Bool
  | .arr (.data none) (.data none) => some false
  | .arr (.data (some .nat)) (.data none) => some true
  | _ => none

theorem fnTyB_sound : ∀ {a : FTy} {nb : Bool}, fnTyB a = some nb → a = .arr (parTy nb) (.data none)
  | .arr (.data none) (.data none), nb, h => by
    simp only [fnTyB, Option.some.injEq] at h; subst h; rfl
  | .arr (.data (some .nat)) (.data none), nb, h => by
    simp only [fnTyB, Option.some.injEq] at h; subst h; rfl
  | .data _, _, h => by simp [fnTyB] at h
  | .ctor _ _, _, h => by simp [fnTyB] at h
  | .arr (.arr _ _) _, _, h => by simp [fnTyB] at h
  | .arr (.ctor _ _) _, _, h => by simp [fnTyB] at h
  | .arr (.data (some (.list _))) _, _, h => by simp [fnTyB] at h
  | .arr (.data (some (.prod _ _))) _, _, h => by simp [fnTyB] at h
  | .arr (.data (some .erased)) _, _, h => by simp [fnTyB] at h
  | .arr (.data none) (.arr _ _), _, h => by simp [fnTyB] at h
  | .arr (.data none) (.ctor _ _), _, h => by simp [fnTyB] at h
  | .arr (.data none) (.data (some _)), _, h => by simp [fnTyB] at h
  | .arr (.data (some .nat)) (.arr _ _), _, h => by simp [fnTyB] at h
  | .arr (.data (some .nat)) (.ctor _ _), _, h => by simp [fnTyB] at h
  | .arr (.data (some .nat)) (.data (some _)), _, h => by simp [fnTyB] at h

/-- The type of `f` in `Φ` (the first entry). -/
def phiTy (Φ : List (FVarId × FTy)) (f : FVarId) : Option FTy :=
  (Φ.find? fun e => e.1 == f).map (·.2)

theorem phiTy_mem {Φ : List (FVarId × FTy)} {f : FVarId} {a : FTy} (h : phiTy Φ f = some a) :
    (f, a) ∈ Φ := by
  unfold phiTy at h
  cases hf : Φ.find? (fun e => e.1 == f) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have he := (fv_beq_iff _ _).mp (by simpa using List.find?_some hf)
    obtain ⟨e1, e2⟩ := e
    simp only at he h
    subst he; subst h; exact hm

/-- No variable of `Φ` is free in `t`. -/
def phiFreeB (Φ : List (FVarId × FTy)) (t : LBTerm) : Bool := Φ.all fun e => !hasFVar e.1 t

mutual
/-- Every free variable is in `D`. -/
def fvIn (D : List FVarId) : LBTerm → Bool
  | .fvar y => memB y D
  | .lambda _ b => fvIn D b
  | .letIn _ b b' => fvIn D b && fvIn D b'
  | .app u v => fvIn D u && fvIn D v
  | .construct _ _ as => fvInL D as
  | .case _ c brs => fvIn D c && fvInB D brs
  | .proj _ c => fvIn D c
  | .fix ds _ => fvInD D ds
  | _ => true
def fvInL (D : List FVarId) : List LBTerm → Bool
  | [] => true
  | a :: as => fvIn D a && fvInL D as
def fvInB (D : List FVarId) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => fvIn D b && fvInB D bs
def fvInD (D : List FVarId) : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => fvIn D b && fvInD D ds
end

mutual
theorem fvIn_sound {D : List FVarId} : ∀ {t : LBTerm}, fvIn D t = true →
    ∀ x, hasFVar x t = true → x ∈ D
  | .box, _, _, h | .bvar _, _, _, h | .const _, _, _, h | .prim _, _, _, h => by
    simp [hasFVar] at h
  | .fvar y, h, x, hx => by
    simp only [fvIn] at h
    simp only [hasFVar] at hx
    have e := (fv_beq_iff _ _).mp hx
    subst e; exact memB_sound h
  | .lambda _ b, h, x, hx => fvIn_sound (t := b) h x hx
  | .letIn _ b b', h, x, hx => by
    simp only [fvIn, Bool.and_eq_true] at h
    simp only [hasFVar, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact fvIn_sound h.1 x hx
    · exact fvIn_sound h.2 x hx
  | .app u v, h, x, hx => by
    simp only [fvIn, Bool.and_eq_true] at h
    simp only [hasFVar, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact fvIn_sound h.1 x hx
    · exact fvIn_sound h.2 x hx
  | .construct _ _ as, h, x, hx => fvInL_sound (as := as) h x hx
  | .case _ c brs, h, x, hx => by
    simp only [fvIn, Bool.and_eq_true] at h
    simp only [hasFVar, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact fvIn_sound h.1 x hx
    · exact fvInB_sound h.2 x hx
  | .proj _ c, h, x, hx => fvIn_sound (t := c) h x hx
  | .fix ds _, h, x, hx => fvInD_sound (ds := ds) h x hx
theorem fvInL_sound {D : List FVarId} : ∀ {as : List LBTerm}, fvInL D as = true →
    ∀ x, hasFVarL x as = true → x ∈ D
  | [], _, _, hx => by simp [hasFVarL] at hx
  | a :: as, h, x, hx => by
    simp only [fvInL, Bool.and_eq_true] at h
    simp only [hasFVarL, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact fvIn_sound h.1 x hx
    · exact fvInL_sound h.2 x hx
theorem fvInB_sound {D : List FVarId} : ∀ {bs : List (List BinderName × LBTerm)}, fvInB D bs = true →
    ∀ x, hasFVarB x bs = true → x ∈ D
  | [], _, _, hx => by simp [hasFVarB] at hx
  | (_, b) :: bs, h, x, hx => by
    simp only [fvInB, Bool.and_eq_true] at h
    simp only [hasFVarB, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact fvIn_sound h.1 x hx
    · exact fvInB_sound h.2 x hx
theorem fvInD_sound {D : List FVarId} : ∀ {ds : List (@FixDef LBTerm)}, fvInD D ds = true →
    ∀ x, hasFVarD x ds = true → x ∈ D
  | [], _, _, hx => by simp [hasFVarD] at hx
  | ⟨_, b, _⟩ :: ds, h, x, hx => by
    simp only [fvInD, Bool.and_eq_true] at h
    simp only [hasFVarD, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact fvIn_sound h.1 x hx
    · exact fvInD_sound h.2 x hx
end

/-- The first λ of `t` in evaluation order (not under a λ, not in the branches of a `case`). -/
def firstLam : LBTerm → Option LBTerm
  | .lambda na b => some (.lambda na b)
  | .app f a => match firstLam f with
    | some l => some l
    | none => firstLam a
  | .letIn _ b c => match firstLam b with
    | some l => some l
    | none => firstLam c
  | .case _ d _ => firstLam d
  | .proj _ d => firstLam d
  | _ => none

/-! ## The rules -/

/-- The recursive checker of `ECodeF`. -/
abbrev KcF := List (FVarId × FTy) → Bool → List FVarId → List FVarId → List (FVarId × LBTerm) →
  LBTerm → Code .pure → Bool

/-- **`letFun`**: the local function against the first λ of the term; its parameter a number or
not. -/
def chkFunF (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (CF : FCalls)
    (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat) (k : KcF) (Φ : List (FVarId × FTy))
    (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) :
    Bool :=
  match c with
  | .fun fd kc _ =>
    match funParams fd, firstLam t with
    | [p], some (.lambda na b) =>
      let t' := abst false (.lambda na b) fd.fvarId t
      teq (fsub (List.cons (fd.fvarId, .lambda na b) List.nil) t') t && !hasFVar p b &&
        freshCB C p && T.ty p == none && closedn 0 (.lambda na b) && fvIn D b &&
        !memB fd.fvarId D && !memB fd.fvarId N && freshCB C fd.fvarId && freshCFB CF fd.fvarId &&
        freshΦB Φ fd.fvarId &&
        [false, true].any fun nb =>
          chk T C cinv fuel false (p :: D) (bindN N p nb) (dropK K p)
            (substl (List.cons (.fvar p) List.nil) b) fd.value &&
          k ((fd.fvarId, .arr (parTy nb) (.data none)) :: Φ) R D N (dropK K fd.fvarId) t' kc
    | _, _ => false
  | _ => false

/-- **`letApp`**: `let r := f y` with `f` of `Φ`. -/
def chkAppF (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (CF : FCalls) (k : KcF)
    (Φ : List (FVarId × FTy)) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  match c with
  | .let d kc =>
    match d.value with
    | .fvar f args =>
      match args.toList with
      | [.fvar y] =>
        match phiTy Φ f with
        | some a =>
          match fnTyB a with
          | some nb =>
            match abstS (LBTerm.app (.fvar f) (.fvar y)) d.fvarId t with
            | some t' =>
              teq (fsub (List.cons (d.fvarId, LBTerm.app (.fvar f) (.fvar y)) List.nil) t') t && strictB d.fvarId t' &&
                memB y D && (!nb || memB y N) && freshCB C d.fvarId && freshCFB CF d.fvarId &&
                freshΦB Φ d.fvarId && T.ty d.fvarId == none &&
                k Φ R (d.fvarId :: D) (bindN N d.fvarId false) (dropK K d.fvarId) t' kc
            | none => false
          | none => false
        | none => false
      | _ => false
    | _ => false
  | _ => false

/-- The λ□ argument of an LCNF argument and its `EArgF` check at the signature entry. -/
def eargFB (D : List FVarId) (Φ : List (FVarId × FTy)) : Option FTy → Arg .pure → Bool
  | none, .fvar y => memB y D
  | none, .erased => true
  | none, .type _ _ => true
  | some a, .fvar f => match phiTy Φ f, fnTyB a with
    | some a', some nb => fnTyB a' == some nb
    | _, _ => false
  | some _, _ => false

theorem eargFB_sound {D : List FVarId} {Φ : List (FVarId × FTy)} :
    ∀ {fo : Option FTy} {arg : Arg .pure}, eargFB D Φ fo arg = true →
      EArgF D Φ fo (argTerm arg) arg
  | none, .fvar y, h => .data (.fvar (memB_sound h))
  | none, .erased, _ => .data (.box (by intro y; simp))
  | none, .type _ _, _ => .data (.box (by intro y; simp))
  | some a, .fvar f, h => by
    simp only [eargFB] at h
    split at h
    · rename_i a' nb h1 h2
      have e1 := fnTyB_sound h2
      have e2 := fnTyB_sound (a := a') (nb := nb) (by simpa using h)
      have hm := phiTy_mem h1
      rw [e2, ← e1] at hm
      exact .fn hm
    · cases h
  | some _, .erased, h => by simp [eargFB] at h
  | some _, .type _ _, h => by simp [eargFB] at h

def eargsFB (D : List FVarId) (Φ : List (FVarId × FTy)) :
    List (Option FTy) → List (Arg .pure) → Bool
  | [], [] => true
  | fo :: fs, a :: as => eargFB D Φ fo a && eargsFB D Φ fs as
  | _, _ => false

theorem eargsFB_sound {D : List FVarId} {Φ : List (FVarId × FTy)} :
    ∀ {fs : List (Option FTy)} {args : List (Arg .pure)}, eargsFB D Φ fs args = true →
      EArgsF D Φ fs (args.map argTerm) args
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
    simp only [eargsFB, Bool.and_eq_true] at h
    exact .cons (eargFB_sound h.1) (eargsFB_sound h.2)
  | [], _ :: _, h => by simp [eargsFB] at h
  | _ :: _, [], h => by simp [eargsFB] at h

/-- **`letCF`**: a call of an entry of `CF` at a strict position. -/
def chkCF (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (CF : FCalls) (k : KcF)
    (Φ : List (FVarId × FTy)) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  match c with
  | .let d kc =>
    match d.value with
    | .const g _ args _ =>
      match CF.find? (fun e => e.2.1 == g) with
      | some (h, _, b, nb, fs) =>
        match abstS (mkApps h (args.toList.map argTerm)) d.fvarId t with
        | some t' =>
          teq (fsub (List.cons (d.fvarId, mkApps h (args.toList.map argTerm)) List.nil) t') t && strictB d.fvarId t' &&
            eargsFB D Φ fs args.toList && args.toList.length == nb.length &&
            natArgsOK N args.toList nb && freshCB C d.fvarId && freshCFB CF d.fvarId &&
            freshΦB Φ d.fvarId && T.ty d.fvarId == none &&
            k Φ R (d.fvarId :: D) (bindN N d.fvarId b) (addK K d.fvarId (mkApps h (args.toList.map argTerm))) t' kc
        | none => false
      | none => false
    | _ => false
  | _ => false

/-- δ at the head. -/
def chkUnfoldF (T : Tab) (k : KcF) (Φ : List (FVarId × FTy)) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match (spine t).1 with
  | .const kn =>
    match lookupConst T.lenv kn with
    | some cb =>
      match cb.cst_body with
      | some B => noFV B && k Φ R D N K (mkApps B (spine t).2) c
      | none => false
    | none => false
  | _ => false

/-- β at the head with an argument that is a value. -/
def chkBetaF (T : Tab) (k : KcF) (Φ : List (FVarId × FTy)) (R : Bool) (D N : List FVarId)
    (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure) : Bool :=
  match (spine t).1, (spine t).2 with
  | .lambda _ b, a :: as =>
    match argVB T D a with
    | some w => k Φ R D N K (mkApps (csubst w 0 b) as) c
    | none => false
  | _, _ => false

/-- `cases` on a constructor of an inductive other than `Nat`, with `Φ`. -/
def chkCasesF (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (CF : FCalls) (k : KcF)
    (Φ : List (FVarId × FTy)) (R : Bool) (D N : List FVarId) (K : List (FVarId × LBTerm))
    (t : LBTerm) (c : Code .pure) : Bool :=
  match c, t with
  | .cases cs, .case (ind, pars) (.fvar y) brs =>
    (y == cs.discr) && !iidEq ind T.iid && memB cs.discr D &&
    decide (indIsPropAndPars T.lenv ind = some (false, pars)) &&
    (List.range brs.length).all fun c =>
      match brs[c]? with
      | some br =>
        match T.cn ind c with
        | some name =>
          match altFor cs.alts.toList name with
          | some (ps, code) =>
            ps.length == br.1.length && nodupB ps &&
              ps.all (fun p => !hasFVar p br.2 && !memB p N && freshCB C p && freshCFB CF p &&
                freshΦB Φ p && T.ty p == none) &&
              k Φ R (ps ++ D) N (altK K cs.discr ind pars c ps) (substl (ps.map .fvar).reverse br.2)
                code
          | none => false
        | none => false
      | none => false
  | _, _ => false

/-! ## Soundness of the rules -/

theorem chkFunF_sound {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat} {k : KcF}
    (hk : ∀ Φ R D N K t c, k Φ R D N K t c = true → ECodeF T C CF Φ R D N K t c)
    {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
    {t : LBTerm} {c : Code .pure} (h : chkFunF T C CF cinv fuel k Φ R D N K t c = true) :
    ECodeF T C CF Φ R D N K t c := by
  unfold chkFunF at h
  split at h
  · rename_i fd kc sh
    split at h
    · rename_i p na b hp hl
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
        List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
      have hfD : fd.fvarId ∉ D := memB_false h7
      have hfN : fd.fvarId ∉ N := memB_false h8
      rcases h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact .letFun (nb := false) hp (chk_sound _ _ _ _ _ _ _ e1) h2 (freshCB_sound h3) h4 h5
          (fvIn_sound h6) hfD hfN (freshCB_sound h9) (freshCFB_sound h10) (freshΦB_sound h11)
          (hk _ _ _ _ _ _ _ e2) (teq_sound h1).symm
      · exact .letFun (nb := true) hp (chk_sound _ _ _ _ _ _ _ e1) h2 (freshCB_sound h3) h4 h5
          (fvIn_sound h6) hfD hfN (freshCB_sound h9) (freshCFB_sound h10) (freshΦB_sound h11)
          (hk _ _ _ _ _ _ _ e2) (teq_sound h1).symm
    · cases h
  · cases h

theorem chkAppF_sound {k : KcF}
    (hk : ∀ Φ R D N K t c, k Φ R D N K t c = true → ECodeF T C CF Φ R D N K t c)
    {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
    {t : LBTerm} {c : Code .pure} (h : chkAppF T C CF k Φ R D N K t c = true) :
    ECodeF T C CF Φ R D N K t c := by
  unfold chkAppF at h
  split at h
  · rename_i d kc
    split at h
    · rename_i f args hv
      split at h
      · rename_i y hargs
        split at h
        · rename_i a ha
          split at h
          · rename_i nb hnb
            split at h
            · rename_i t' hab
              simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
                Bool.or_eq_true] at h
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩ := h
              have hm := phiTy_mem ha
              rw [fnTyB_sound hnb] at hm
              have hv' : d.value = .fvar f #[.fvar y] := by
                rw [hv]; congr 1
                apply Array.ext'; rw [hargs]
              refine .letApp hv' hm (memB_sound h3) (fun hn => ?_) (freshCB_sound h5)
                (freshCFB_sound h6) (freshΦB_sound h7) h8 (strictB_sound h2)
                (hk _ _ _ _ _ _ _ h10) (teq_sound h1).symm
              rcases h4 with h4 | h4
              · rw [hn] at h4; cases h4
              · exact memB_sound h4
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem chkCF_sound {k : KcF}
    (hk : ∀ Φ R D N K t c, k Φ R D N K t c = true → ECodeF T C CF Φ R D N K t c)
    {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
    {t : LBTerm} {c : Code .pure} (h : chkCF T C CF k Φ R D N K t c = true) :
    ECodeF T C CF Φ R D N K t c := by
  unfold chkCF at h
  split at h
  · rename_i d kc
    split at h
    · rename_i g us args hp hv
      split at h
      · rename_i hd g' b nb fs hf
        split at h
        · rename_i t' hab
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h11⟩ := h
          have hm := List.mem_of_find?_eq_some hf
          have hg : g' = g := by simpa using List.find?_some hf
          subst hg
          refine .letCF hv hm (eargsFB_sound h3) (by simpa using h4) (fun i hi => ?_)
            (freshCB_sound h6) (freshCFB_sound h7) (freshΦB_sound h8) h9 (strictB_sound h2)
            (hk _ _ _ _ _ _ _ h11) (teq_sound h1).symm
          have := List.all_eq_true.mp h5 i (List.mem_range.mpr (by
            rcases Nat.lt_or_ge i nb.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hi; cases hi))
          rw [hi] at this
          cases ha : args.toList[i]? with
          | none => rw [ha] at this; cases this
          | some a =>
            rw [ha] at this
            cases a with
            | fvar y => exact ⟨y, by simp [ha, argTerm], memB_sound this⟩
            | erased => cases this
            | type _ _ => cases this
        · cases h
      · cases h
    · cases h
  · cases h

theorem chkUnfoldF_sound {k : KcF}
    (hk : ∀ Φ R D N K t c, k Φ R D N K t c = true → ECodeF T C CF Φ R D N K t c)
    {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
    {t : LBTerm} {c : Code .pure} (h : chkUnfoldF T k Φ R D N K t c = true) :
    ECodeF T C CF Φ R D N K t c := by
  unfold chkUnfoldF at h
  split at h
  · rename_i kn hsp
    split at h
    · rename_i cb hl
      split at h
      · rename_i B hb
        simp only [Bool.and_eq_true] at h
        rw [← mkApps_spine t, hsp]
        exact .unfoldF hl hb (noFV_sound h.1) (hk _ _ _ _ _ _ _ h.2)
      · cases h
    · cases h
  · cases h

theorem chkBetaF_sound {k : KcF}
    (hk : ∀ Φ R D N K t c, k Φ R D N K t c = true → ECodeF T C CF Φ R D N K t c)
    {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
    {t : LBTerm} {c : Code .pure} (h : chkBetaF T k Φ R D N K t c = true) :
    ECodeF T C CF Φ R D N K t c := by
  unfold chkBetaF at h
  split at h
  · rename_i na b a as h1 h2
    split at h
    · rename_i w hw
      rw [← mkApps_spine t, h1, h2]
      exact .betaF (argVB_sound hw) (hk _ _ _ _ _ _ _ h)
    · cases h
  · cases h

theorem chkCasesF_sound {k : KcF}
    (hk : ∀ Φ R D N K t c, k Φ R D N K t c = true → ECodeF T C CF Φ R D N K t c)
    {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
    {t : LBTerm} {c : Code .pure} (h : chkCasesF T C CF k Φ R D N K t c = true) :
    ECodeF T C CF Φ R D N K t c := by
  unfold chkCasesF at h
  split at h
  · rename_i cs ind pars y brs
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
      beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hy, h1⟩, h2⟩, h3⟩, h4⟩ := h
    have hy' : y = cs.discr := (fv_beq_iff _ _).mp (by simpa using hy)
    subst hy'
    have hall : ∀ c br, brs[c]? = some br → _ := fun c br hb =>
      List.all_eq_true.mp h4 c (List.mem_range.mpr (by
        rcases Nat.lt_or_ge c brs.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hb; cases hb))
    refine .casesF (memB_sound h2) (ne_of_iidEq h1) h3 (fun c br hb => ?_)
      (fun c br name ps code hb hn ha => ?_)
    · have := hall c br hb
      rw [hb] at this
      simp only at this
      split at this
      · rename_i name hn
        split at this
        · rename_i ps code ha
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_eq_eq_not,
            Bool.not_true] at this
          obtain ⟨⟨⟨e1, e2⟩, e3⟩, -⟩ := this
          refine ⟨name, ps, code, hn, ha, e1, nodupB_sound e2, fun p hp => (e3 p hp).1.1.1.1.1,
            fun p hp hpN => ?_, fun p hp => freshCB_sound (e3 p hp).1.1.1.2,
            fun p hp => freshCFB_sound (e3 p hp).1.1.2, fun p hp => freshΦB_sound (e3 p hp).1.2,
            fun p hp => (e3 p hp).2⟩
          have := (e3 p hp).1.1.1.1.2
          rw [show memB p N = true from List.any_eq_true.mpr ⟨p, hpN, (fv_beq_iff p p).mpr rfl⟩]
            at this
          cases this
        · cases this
      · cases this
    · have := hall c br hb
      simp only [hb, hn, ha, Bool.and_eq_true] at this
      exact hk _ _ _ _ _ _ _ this.2
  · cases h

/-! ## The checker -/

/-- **The check of `ECodeF`.** -/
def chkF (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (CF : FCalls)
    (cinv : Name → Option (InductiveId × Nat)) : Nat → KcF
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, Φ, R, D, N, K, t, c =>
    (phiFreeB Φ t && chk T C cinv f R D N K t c) ||
      chkFunF T C CF cinv f (chkF T C CF cinv f) Φ R D N K t c ||
      chkAppF T C CF (chkF T C CF cinv f) Φ R D N K t c ||
      chkCF T C CF (chkF T C CF cinv f) Φ R D N K t c ||
      chkCasesF T C CF (chkF T C CF cinv f) Φ R D N K t c ||
      chkUnfoldF T (chkF T C CF cinv f) Φ R D N K t c ||
      chkBetaF T (chkF T C CF cinv f) Φ R D N K t c

theorem chkF_sound {cinv : Name → Option (InductiveId × Nat)} :
    ∀ (f : Nat) (Φ : List (FVarId × FTy)) (R : Bool) (D N : List FVarId)
      (K : List (FVarId × LBTerm)) (t : LBTerm) (c : Code .pure),
      chkF T C CF cinv f Φ R D N K t c = true → ECodeF T C CF Φ R D N K t c
  | 0, _, _, _, _, _, _, _, h => by simp [chkF] at h
  | f + 1, Φ, R, D, N, K, t, c, h => by
    have hk := chkF_sound (cinv := cinv) f
    unfold chkF at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (((((⟨-, h⟩ | h) | h) | h) | h) | h) | h
    · exact .lift (chk_sound _ _ _ _ _ _ _ h)
    · exact chkFunF_sound hk h
    · exact chkAppF_sound hk h
    · exact chkCF_sound hk h
    · exact chkCasesF_sound hk h
    · exact chkUnfoldF_sound hk h
    · exact chkBetaF_sound hk h

end LcnfProof.KlSim
