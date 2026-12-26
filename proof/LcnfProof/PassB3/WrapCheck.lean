import LcnfProof.PassB3.Prog

/-!
# A check of the constructor wrappers of a compiled program

`wrapOK d info`: the declaration `d` has the shape that `wrapDecl` emits for the constructor
`info` (distinct parameters, one `let` of `ctor info` over the parameters, `return`); then it is a
wrapper (`wrapSem_of_wrapOK`). `wrapsOK lenv P` checks this for every constructor of positive
arity of every inductive of `lenv`; it gives the field `wrap` of `CodeHyp` (`wraps_of_wrapsOK`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB

open LcnfProof.LBEnv LcnfProof.Impure

/-! ## Kernames -/

theorem modPath_eq_of_beq' : ∀ {a b : ModPath}, (a == b) = true → a = b
  | .MPfile d₁, .MPfile d₂, h => by
    have h' : (d₁ == d₂) = true := h
    rw [beq_iff_eq.1 h']
  | .MPdot m₁ i₁, .MPdot m₂ i₂, h => by
    have h' : (m₁ == m₂ && i₁ == i₂) = true := h
    rw [Bool.and_eq_true] at h'
    rw [modPath_eq_of_beq' h'.1, beq_iff_eq.1 h'.2]
  | .MPfile _, .MPdot .., h | .MPdot .., .MPfile _, h => nomatch h

theorem kername_eq_of_beq' {a b : Kername} (h : (a == b) = true) : a = b := by
  obtain ⟨m₁, i₁⟩ := a
  obtain ⟨m₂, i₂⟩ := b
  have h' : (m₁ == m₂ && i₁ == i₂) = true := h
  rw [Bool.and_eq_true] at h'
  rw [modPath_eq_of_beq' h'.1, beq_iff_eq.1 h'.2]

/-! ## The shape of a wrapper -/

def argsIsParams : List (Arg .impure) → List FVarId → Bool
  | [], [] => true
  | .fvar x :: as, p :: ps => x == p && argsIsParams as ps
  | _, _ => false

theorem argsIsParams_sound : ∀ {as : List (Arg .impure)} {ps : List FVarId},
    argsIsParams as ps = true → as = ps.map Arg.fvar
  | [], [], _ => rfl
  | .fvar x :: as, p :: ps, h => by
    simp only [argsIsParams, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, argsIsParams_sound h.2]; rfl
  | [], _ :: _, h | .erased :: _, _, h | .type _ _ :: _, _, h | .fvar _ :: _, [], h => by
    simp [argsIsParams] at h

def nodupB : List FVarId → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

theorem nodupB_sound : ∀ {l : List FVarId}, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hx => ?_, nodupB_sound h.2⟩
    have := List.contains_iff_mem.mpr hx
    rw [h.1] at this; cases this

def ctorInfoEqB (i j : CtorInfo) : Bool :=
  i.name == j.name && i.cidx == j.cidx && i.size == j.size && i.usize == j.usize &&
    i.ssize == j.ssize

theorem ctorInfoEqB_sound {i j : CtorInfo} (h : ctorInfoEqB i j = true) : i = j := by
  obtain ⟨a, b, c, d, e⟩ := i
  obtain ⟨a', b', c', d', e'⟩ := j
  simp only [ctorInfoEqB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- The declaration has the shape of a wrapper of `info`. -/
def wrapOK (d? : Option (Decl .impure)) (info : CtorInfo) : Bool :=
  match d? with
  | some d => (d.params.size == info.size) && nodupB (Impure.declParams d) &&
    (match d.value with
      | .code (.let ld (.return y)) => (y == ld.fvarId) && (match ld.value with
        | .ctor i as _ => ctorInfoEqB i info && argsIsParams as.toList (Impure.declParams d)
        | _ => false)
      | _ => false)
  | none => false

theorem wrapSem_of_wrapOK {P : IProg} {n : Name} {d : Decl .impure} {info : CtorInfo}
    (hd : P.decl? n = some d) (h : wrapOK (some d) info = true) : WrapSem P n info := by
  simp only [wrapOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hsz, hnd⟩, hv⟩ := h
  have hpl : (Impure.declParams d).length = info.size := by simp [Impure.declParams, hsz]
  refine ⟨by simp [IProg.arity?, hd, hsz], fun ws hws => ?_⟩
  split at hv
  · rename_i ld y heq
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨rfl, hv⟩ := hv
    split at hv
    · rename_i i as hp hlv
      simp only [Bool.and_eq_true] at hv
      obtain ⟨hi, has⟩ := hv
      have hi' := ctorInfoEqB_sound hi
      subst hi'
      have has' : as = args (Impure.declParams d) := by
        have := argsIsParams_sound has
        simp only [args]
        rw [← this]
      have hargs := argVals_args (σ := Impure.bindParams [] (Impure.declParams d) ws)
        (mapM_find?_bindParams (nodupB_sound hnd) (hpl.trans hws.symm))
      have hlet : Impure.evalLet P 1 (Impure.bindParams [] (Impure.declParams d) ws) ld.value =
          .ok (.ctor i ws []) := by
        rw [hlv]
        simp only [Impure.evalLet, has', hargs]
        simp [bind, Res.bind, hws]
      simp only [Impure.callDecl, hd, heq, hsz, hws, beq_self_eq_true, if_true]
      show (Impure.evalLet P 1 _ ld.value >>= fun v => Impure.evalCode P 1 ((ld.fvarId, v) :: _)
        (.return ld.fvarId)) = _
      rw [hlet]
      simp [bind, Res.bind, Impure.evalCode, IEnv.find?_cons_self, Res.ofOption]
    · cases hv
  · cases hv

/-- Every constructor of positive arity of every inductive of `lenv` has a wrapper in `P`. -/
def wrapsOK (lenv : GlobalDeclarations) (P : IProg) : Bool :=
  lenv.all fun p => match p.2 with
    | .inductiveDecl mib => (List.range mib.bodies.length).all fun j =>
      match mib.bodies[j]? with
      | some oib => (List.range oib.ctors.length).all fun c =>
        match lookupCtor lenv ⟨p.1, j⟩ c with
        | some (mib', _, cb) => (mib'.npars + cb.nargs == 0) ||
          wrapOK (P.decl? (ctorWrapName lenv ⟨p.1, j⟩ c))
            (ctorInfo ⟨p.1, j⟩ c (mib'.npars + cb.nargs))
        | none => true
      | none => true
    | _ => true

theorem wraps_of_wrapsOK {lenv : GlobalDeclarations} {P : IProg} (h : wrapsOK lenv P = true) :
    ∀ (ind : InductiveId) (c : Nat) mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) →
      0 < mib.npars + cb.nargs →
      WrapSem P (ctorWrapName lenv ind c) (ctorInfo ind c (mib.npars + cb.nargs)) := by
  intro ind c mib oib cb hl hpos
  have hl' := hl
  simp only [lookupCtor, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl'
  obtain ⟨⟨mib1, oib1⟩, hi, hl'⟩ := hl'
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hl'
  obtain ⟨cb1, hc, rfl, rfl, rfl⟩ := hl'
  simp only [lookupInd] at hi
  split at hi
  · rename_i k mib2 hf
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hi
    obtain ⟨oib2, hb, rfl, rfl⟩ := hi
    have hmem := List.mem_of_find?_eq_some hf
    have hk := kername_eq_of_beq' (by simpa using List.find?_some hf)
    subst hk
    simp only [wrapsOK, List.all_eq_true] at h
    have h1 := h _ hmem
    simp only [List.all_eq_true, List.mem_range] at h1
    have h2 := h1 ind.idx (List.getElem?_eq_some_iff.mp hb).1
    rw [hb] at h2
    simp only [List.all_eq_true, List.mem_range] at h2
    have h3 := h2 c (List.getElem?_eq_some_iff.mp hc).1
    have hind : ({ mutualBlockName := ind.mutualBlockName, idx := ind.idx } : InductiveId) = ind :=
      rfl
    rw [hind, hl] at h3
    simp only [Bool.or_eq_true, beq_iff_eq] at h3
    rcases h3 with h3 | h3
    · omega
    · cases hd : P.decl? (ctorWrapName lenv ind c) with
      | none => rw [hd] at h3; simp [wrapOK] at h3
      | some d => rw [hd] at h3; exact wrapSem_of_wrapOK hd h3
  · cases hi

end LcnfProof.PassB
