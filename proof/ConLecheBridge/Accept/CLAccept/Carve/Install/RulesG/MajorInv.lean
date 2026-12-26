import ConLeche.Verify.InferLemmas
import CLAccept.Carve.MathlibBase

/-!
# The stuck-major rescue's inversion with the η guard

`majorToCtor_invG` is con-leche's `majorToCtor_inv` with the guard of the structure-η branch
kept: where the rescue fabricates the η constructor application, the run of
`familyNeverZeroAt r.whnf cvT caps ust` answered `true` (`Kernel/Core.lean:688`). con-leche's
inversion drops this conjunct, so its run-to-relation bridge cannot record the guard; the guarded
bridge (`RedBridge.lean` of this directory) reads it from here.
-/

namespace ConLeche

variable {mode : CheckMode}

open Expr

/-- **The stuck-major rescue's inversion, guard kept** (con-leche's `majorToCtor_inv` with the
conjunct `familyNeverZeroAt r.whnf cvT caps ust = .ok true` in the η branch). -/
theorem majorToCtor_invG {r : CoreFns} {env : Env} {d : Nat} {recName : Name} {isK : Bool}
    {rules : List RecRule} {major major' : Expr}
    (h : majorToCtor mode r env d recName isK rules major = .ok major') :
    major' = major ∨
    (major'.wscopedB d = true ∧ major'.looseBVarsBounded 0 = true ∧
     major'.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true ∧
     ∃ rl cvj cnP cnF tmaj₀ tmaj T ust cvT caps,
       rules = [rl] ∧
       env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T) ∧
       env.find? T = some (.indInfo cvT caps) ∧
       r.inferIO d major = .ok tmaj₀ ∧
       r.whnf d tmaj₀ = .ok tmaj ∧
       tmaj.getAppFn = .const T ust ∧
       ((isK = true ∧
         cvj.levelParams.length = ust.length ∧
         cnP ≤ tmaj.getAppArgs.length ∧
         major' = Expr.mkAppN (.const rl.ctor ust)
           (tmaj.getAppArgs.take cnP) ∧
         (∃ tfab, r.inferIO d major' = .ok tfab ∧
           r.defeq d tmaj tfab = .ok true) ∧
         (mode.verifiedChecks = true →
           proofIrrel r d major' major = .ok true)) ∨
        (∃ tbl, etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps = some tbl ∧
         tmaj.getAppArgs.length = tbl.numParams ∧
         ust.length = cvT.levelParams.length ∧
         familyNeverZeroAt r.whnf cvT caps ust = .ok true ∧
         major' = Expr.mkAppN (.const tbl.ctor ust)
           (etaFabArgsE T tmaj.getAppArgs major tbl.numFields)) ∨
        (T = andName ∧
         tmaj.getAppArgs.length = cnP ∧
         cvj.levelParams.length = ust.length ∧
         andRescueSlots env rl.ctor cnP = true ∧
         major' = Expr.mkAppN (.const rl.ctor ust)
           (tmaj.getAppArgs ++ [.proj T 0 major, .proj T 1 major]) ∧
         (∃ tfab, r.inferIO d major' = .ok tfab ∧
           r.defeq d tmaj tfab = .ok true) ∧
         (mode.verifiedChecks = true →
           proofIrrel r d major' major = .ok true)))) := by
  simp only [majorToCtor, Bind.bind, Except.bind] at h
  revert h
  cases hca : isCtorApp env major with
  | true =>
    intro h
    simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  match hrs : rules with
  | [] =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | _ :: _ :: _ =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | [rl] =>
  intro h
  dsimp only at h
  revert h
  match hfj : env.find? rl.ctor with
  | none =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | some (.axiomInfo _) | some (.defnInfo _ _ _) | some (.thmInfo _)
  | some (.indInfo _ _) | some (.recInfo _ _ _ _ _) =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | some (.ctorInfo cvj cnP cnF T) =>
  intro h
  dsimp only at h
  revert h
  match hfT : env.find? T with
  | none =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | some (.axiomInfo _) | some (.defnInfo _ _ _) | some (.thmInfo _)
  | some (.ctorInfo _ _ _ _) | some (.recInfo _ _ _ _ _) =>
    intro h; dsimp only at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl h.symm
  | some (.indInfo cvT caps) =>
  intro h
  dsimp only at h
  by_cases hK : isK = true
  · rw [ite_eq_left hK] at h
    try simp only [Bind.bind, Except.bind] at h
    cases hti : r.inferIO d major with
    | error err => rw [hti] at h; exact nomatch h
    | ok tmaj₀ =>
    rw [hti] at h
    dsimp only at h
    cases htw : r.whnf d tmaj₀ with
    | error err => rw [htw] at h; exact nomatch h
    | ok tmaj =>
    rw [htw] at h
    dsimp only at h
    revert h
    cases hth : tmaj.getAppFn with
    | bvar i =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | fvar i ty =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | sort u =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | app f a =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | lam ty body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | forallE ty body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | letE ty v body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | lit l =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | proj sn i pe =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | const T' ust =>
    intro h
    dsimp only at h
    by_cases hTl : T' = T ∧ cvj.levelParams.length = ust.length
    case neg =>
      rw [ite_eq_right hTl] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    obtain ⟨rfl, hlvl⟩ := hTl
    rw [ite_eq_left ⟨rfl, hlvl⟩] at h
    by_cases harK1 : cnP ≤ tmaj.getAppArgs.length
    case neg =>
      rw [ite_eq_right harK1] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    rw [ite_eq_left harK1] at h
    cases hguard : (Expr.mkAppN (.const rl.ctor ust)
          (tmaj.getAppArgs.take cnP)).wscopedB d &&
        (Expr.mkAppN (.const rl.ctor ust)
          (tmaj.getAppArgs.take cnP)).looseBVarsBounded 0 &&
        (Expr.mkAppN (.const rl.ctor ust)
          (tmaj.getAppArgs.take cnP)).fvarLeaves.all
          (fun l => major.fvarLeaves.contains l) with
    | false =>
      rw [hguard] at h
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at h
      exact Or.inl h.symm
    | true =>
    rw [hguard] at h
    simp only [↓reduceIte] at h
    try simp only [Bind.bind, Except.bind] at h
    cases htf : r.inferIO d
        (Expr.mkAppN (.const rl.ctor ust)
          (tmaj.getAppArgs.take cnP)) with
    | error err => rw [htf] at h; exact nomatch h
    | ok tfab =>
    rw [htf] at h
    dsimp only at h
    cases hdeq : r.defeq d tmaj tfab with
    | error err => rw [hdeq] at h; exact nomatch h
    | ok bde =>
    rw [hdeq] at h
    dsimp only at h
    cases bde with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at h
      exact Or.inl h.symm
    | true =>
    simp only [↓reduceIte] at h
    try simp only [Bind.bind, Except.bind] at h
    -- proof irrelevance here is a certificate family,
    -- gated off at the trusted mode (`certAtI mode (proofIrrelI ...)`
    -- in the cached twin).
    by_cases hμ : mode.verifiedChecks = true
    case neg =>
      rw [ite_eq_right hμ] at h
      simp only [pure, Except.pure, ↓reduceIte, Except.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hguard
      exact Or.inr ⟨hguard.1.1, hguard.1.2, hguard.2,
        rl, cvj, cnP, cnF, tmaj₀, tmaj, T', ust, cvT, caps,
        rfl, hfj, hfT, rfl, htw, hth,
        Or.inl ⟨hK, hlvl, harK1, rfl,
          ⟨tfab, htf, hdeq⟩, fun hμ' => absurd hμ' hμ⟩⟩
    rw [ite_eq_left hμ] at h
    cases hpi : proofIrrel r d
        (Expr.mkAppN (.const rl.ctor ust)
          (tmaj.getAppArgs.take cnP)) major with
    | error err => rw [hpi] at h; exact nomatch h
    | ok bpi =>
    rw [hpi] at h
    dsimp only at h
    cases bpi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at h
      exact Or.inl h.symm
    | true =>
    simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hguard
    exact Or.inr ⟨hguard.1.1, hguard.1.2, hguard.2,
      rl, cvj, cnP, cnF, tmaj₀, tmaj, T', ust, cvT, caps,
      rfl, hfj, hfT, rfl, htw, hth,
      Or.inl ⟨hK, hlvl, harK1, rfl,
        ⟨tfab, htf, hdeq⟩, fun _ => hpi⟩⟩
  · rw [ite_eq_right hK] at h
    cases hE : etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps with
    | none =>
      rw [hE] at h
      dsimp only at h
      by_cases hA : T = andName
      case neg =>
        rw [ite_eq_right hA] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      rw [ite_eq_left hA] at h
      try simp only [Bind.bind, Except.bind] at h
      cases hti : r.inferIO d major with
      | error err => rw [hti] at h; exact nomatch h
      | ok tmaj₀ =>
      rw [hti] at h
      dsimp only at h
      cases htw : r.whnf d tmaj₀ with
      | error err => rw [htw] at h; exact nomatch h
      | ok tmaj =>
      rw [htw] at h
      dsimp only at h
      revert h
      cases hth : tmaj.getAppFn with
      | bvar i =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | fvar i ty =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | sort u =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | app f a =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | lam ty body =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | forallE ty body =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | letE ty v body =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | lit l =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | proj sn i pe =>
        intro h; dsimp only at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      | const T' ust =>
      intro h
      dsimp only at h
      by_cases hTl : T' = T ∧ tmaj.getAppArgs.length = cnP ∧
          cvj.levelParams.length = ust.length ∧
          andRescueSlots env rl.ctor cnP = true
      case neg =>
        rw [ite_eq_right hTl] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
      obtain ⟨rfl, hplen, hlvl, hslots⟩ := hTl
      rw [ite_eq_left ⟨rfl, hplen, hlvl, hslots⟩] at h
      cases hguard : (Expr.mkAppN (.const rl.ctor ust)
            (tmaj.getAppArgs ++ [.proj T' 0 major, .proj T' 1 major])).wscopedB d &&
          (Expr.mkAppN (.const rl.ctor ust)
            (tmaj.getAppArgs ++ [.proj T' 0 major, .proj T' 1 major])).looseBVarsBounded 0 &&
          (Expr.mkAppN (.const rl.ctor ust)
            (tmaj.getAppArgs ++ [.proj T' 0 major, .proj T' 1 major])).fvarLeaves.all
            (fun l => major.fvarLeaves.contains l) with
      | false =>
        rw [hguard] at h
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at h
        exact Or.inl h.symm
      | true =>
      rw [hguard] at h
      simp only [↓reduceIte] at h
      try simp only [Bind.bind, Except.bind] at h
      cases htf : r.inferIO d (Expr.mkAppN (.const rl.ctor ust)
            (tmaj.getAppArgs ++ [.proj T' 0 major, .proj T' 1 major])) with
      | error err => rw [htf] at h; exact nomatch h
      | ok tfab =>
      rw [htf] at h
      dsimp only at h
      cases hdeq : r.defeq d tmaj tfab with
      | error err => rw [hdeq] at h; exact nomatch h
      | ok bde =>
      rw [hdeq] at h
      dsimp only at h
      cases bde with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at h
        exact Or.inl h.symm
      | true =>
      simp only [↓reduceIte] at h
      try simp only [Bind.bind, Except.bind] at h
      -- proof irrelevance here, as in the K branch, is
      -- a certificate family — gated off at the trusted mode.
      by_cases hμ : mode.verifiedChecks = true
      case neg =>
        rw [ite_eq_right hμ] at h
        simp only [pure, Except.pure, ↓reduceIte, Except.ok.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hguard
        exact Or.inr ⟨hguard.1.1, hguard.1.2, hguard.2,
          rl, cvj, cnP, cnF, tmaj₀, tmaj, T', ust, cvT, caps,
          rfl, hfj, hfT, rfl, htw, hth,
          Or.inr (Or.inr ⟨hA, hplen, hlvl, hslots, rfl,
            ⟨tfab, htf, hdeq⟩, fun hμ' => absurd hμ' hμ⟩)⟩
      rw [ite_eq_left hμ] at h
      cases hpi : proofIrrel r d (Expr.mkAppN (.const rl.ctor ust)
            (tmaj.getAppArgs ++ [.proj T' 0 major, .proj T' 1 major])) major with
      | error err => rw [hpi] at h; exact nomatch h
      | ok bpi =>
      rw [hpi] at h
      dsimp only at h
      cases bpi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at h
        exact Or.inl h.symm
      | true =>
      simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hguard
      exact Or.inr ⟨hguard.1.1, hguard.1.2, hguard.2,
        rl, cvj, cnP, cnF, tmaj₀, tmaj, T', ust, cvT, caps,
        rfl, hfj, hfT, rfl, htw, hth,
        Or.inr (Or.inr ⟨hA, hplen, hlvl, hslots, rfl,
          ⟨tfab, htf, hdeq⟩, fun _ => hpi⟩)⟩
    | some tbl =>
    rw [hE] at h
    dsimp only at h
    try simp only [Bind.bind, Except.bind] at h
    cases hti : r.inferIO d major with
    | error err => rw [hti] at h; exact nomatch h
    | ok tmaj₀ =>
    rw [hti] at h
    dsimp only at h
    cases htw : r.whnf d tmaj₀ with
    | error err => rw [htw] at h; exact nomatch h
    | ok tmaj =>
    rw [htw] at h
    dsimp only at h
    revert h
    cases hth : tmaj.getAppFn with
    | bvar i =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | fvar i ty =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | sort u =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | app f a =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | lam ty body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | forallE ty body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | letE ty v body =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | lit l =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | proj sn i pe =>
      intro h; dsimp only at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | const T' ust =>
    intro h
    dsimp only at h
    by_cases hTl : T' = T ∧ tmaj.getAppArgs.length = tbl.numParams ∧
        ust.length = cvT.levelParams.length
    case neg =>
      rw [ite_eq_right hTl] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    rw [ite_eq_left hTl] at h
    obtain ⟨rfl, hplen, hlvl⟩ := hTl
    cases hnzr : familyNeverZeroAt r.whnf cvT caps ust with
    | error err => rw [hnzr] at h; exact nomatch h
    | ok nz =>
    rw [hnzr] at h
    dsimp only at h
    cases nz with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    | true =>
    simp only [↓reduceIte] at h
    cases hguard : (Expr.mkAppN (.const tbl.ctor ust)
          (etaFabArgsE T' tmaj.getAppArgs major
            tbl.numFields)).wscopedB d &&
        (Expr.mkAppN (.const tbl.ctor ust)
          (etaFabArgsE T' tmaj.getAppArgs major
            tbl.numFields)).looseBVarsBounded 0 &&
        (Expr.mkAppN (.const tbl.ctor ust)
          (etaFabArgsE T' tmaj.getAppArgs major
            tbl.numFields)).fvarLeaves.all
          (fun l => major.fvarLeaves.contains l) with
    | false =>
      rw [hguard] at h
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at h
      exact Or.inl h.symm
    | true =>
    rw [hguard] at h
    simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hguard
    exact Or.inr ⟨hguard.1.1, hguard.1.2, hguard.2,
      rl, cvj, cnP, cnF, tmaj₀, tmaj, T', ust, cvT, caps,
      rfl, hfj, hfT, rfl, htw, hth,
      Or.inr (Or.inl ⟨tbl, hE, hplen, hlvl, hnzr, rfl⟩)⟩

end ConLeche
