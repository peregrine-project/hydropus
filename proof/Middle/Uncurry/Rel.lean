import Middle.Uncurry.Defs
import Middle.Known.Rel
import Middle.LPure.Rel

/-!
# Uncurrying: invariant and value relation

* `Inv P S K ρ`: every entry of `K` holds in `ρ`: `y` holds `pap f vs` with `vs` the values of
  `zs` (index `i` replaced by `pap h []` for a specialization `(i, h)`, which is then the first
  entry of `f` in the table `S`, with `0 < arity h`).
* `VR P S v v'`: values equal except that the body of a join point is translated by `trC` with
  some `K` that holds in its environment (`JU P S`); it is the λpure passes' relation `LPure.V`.
  Environments are related by lookup (`EnvR`, `LPure.EnvV` without ghost variable), since the
  specialized globals bind the closure parameter by a `let` in front of the parameters.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Uncurry

open LcnfProof.Impure
open Middle.Known (argsMention find?_cons_eq find?_cons_ne argVals_cons_ne argVals_append_notin
  find?_append_notin argVals_length argVals_append)

/-- The values of an entry. -/
def spv : Option (Nat × Name) → List IVal → List IVal
  | none, us => us
  | some (i, h), us => us.set i (.pap h [])

/-- The side conditions of a specialization. -/
def SpOK (P : IProg) (S : STab) (f : Name) : Option (Nat × Name) → List IVal → Prop
  | none, _ => True
  | some (i, h), us => i < us.length ∧ S.find? (·.1 == f) = some (f, i, h) ∧
      ∃ a, P.arity? h = some a ∧ 0 < a

def Inv (P : IProg) (S : STab) (K : KEnv) (ρ : IEnv) : Prop :=
  ∀ e ∈ K, ∃ us, ρ.find? e.y = some (.pap e.f (spv e.sp us)) ∧ argVals ρ e.zs = .ok us ∧
    SpOK P S e.f e.sp us

/-- The invariant of a join point of uncurrying: no ghost variable, and the body is translated
by `trC P S` with some `K` that holds in its environment. -/
def JU (P : IProg) (S : STab) : LPure.JInv := fun G env _ ps body body' =>
  (∀ x, ¬ G x) ∧ ∃ K, Inv P S K env ∧ body' = trC P S (killAll ps K) body

/-- Source and target values of uncurrying: `LPure.V` with the same arguments of partial
applications and the invariant `JU P S`. -/
abbrev VR (P : IProg) (S : STab) : IVal → IVal → Prop := LPure.V LPure.eqP (JU P S)
abbrev VRL (P : IProg) (S : STab) : List IVal → List IVal → Prop := LPure.VL LPure.eqP (JU P S)
abbrev OptR (P : IProg) (S : STab) : Option IVal → Option IVal → Prop :=
  LPure.OptV LPure.eqP (JU P S)

variable {P : IProg} {S : STab}

/-- Environments related by lookup on every variable. -/
abbrev EnvR (P : IProg) (S : STab) (ρ ρ' : IEnv) : Prop :=
  LPure.EnvV LPure.eqP (JU P S) LPure.noG ρ ρ'

theorem VR.jp {env env' : IEnv} {ps : List FVarId} {body : Code .impure} {K : KEnv}
    (hE : EnvR P S env env') (hK : Inv P S K env) :
    VR P S (.jp env ps body) (.jp env' ps (trC P S (killAll ps K) body)) :=
  LPure.V.jp hE ⟨fun _ h => h, K, hK, rfl⟩

/-! ## Lookups (instances of `LPure`'s lemmas) -/

theorem EnvR.nil : EnvR P S [] [] := LPure.EnvV.nil

theorem EnvR.cons {ρ ρ' : IEnv} (h : EnvR P S ρ ρ') {x : FVarId} {v v' : IVal} (hv : VR P S v v') :
    EnvR P S ((x, v) :: ρ) ((x, v') :: ρ') := LPure.EnvV.cons h hv

theorem EnvR.find_some {ρ ρ' : IEnv} (h : EnvR P S ρ ρ') {x : FVarId} {v : IVal}
    (e : ρ.find? x = some v) : ∃ v', ρ'.find? x = some v' ∧ VR P S v v' :=
  LPure.EnvV.find_some h id e

theorem EnvR.find_none {ρ ρ' : IEnv} (h : EnvR P S ρ ρ') {x : FVarId}
    (e : ρ.find? x = none) : ρ'.find? x = none := LPure.EnvV.find_none h id e

theorem find?_append (δ ρ : IEnv) (x : FVarId) :
    IEnv.find? (δ ++ ρ) x = (IEnv.find? δ x).or (IEnv.find? ρ x) := LPure.find?_append δ ρ x

theorem EnvR.zip_rev {ps : List FVarId} {vs vs' : List IVal} (h : VRL P S vs vs') :
    EnvR P S (ps.zip vs).reverse (ps.zip vs').reverse := fun x _ => LPure.zip_rev_rel h x

theorem EnvR.bindParams {ρ ρ' : IEnv} (hρ : EnvR P S ρ ρ') {ps : List FVarId} {vs vs' : List IVal}
    (h : VRL P S vs vs') :
    EnvR P S (LcnfProof.Impure.bindParams ρ ps vs) (LcnfProof.Impure.bindParams ρ' ps vs') :=
  LPure.EnvV.bindParams hρ h

theorem argVals_rel {ρ ρ' : IEnv} (hρ : EnvR P S ρ ρ') {args : Array (Arg .impure)} {vs : List IVal}
    (h : argVals ρ args = .ok vs) : ∃ vs', argVals ρ' args = .ok vs' ∧ VRL P S vs vs' :=
  LPure.argVals_rel₀ hρ h

/-! ## The invariant -/

theorem mem_kill {x : FVarId} {K : KEnv} {e : KE} :
    e ∈ kill x K ↔ e ∈ K ∧ e.y ≠ x ∧ argsMention x e.zs = false := by
  simp [kill, List.mem_filter, bne_iff_ne]

theorem Inv.kill {K : KEnv} {ρ : IEnv} (h : Inv P S K ρ) (x : FVarId) (w : IVal) :
    Inv P S (Uncurry.kill x K) ((x, w) :: ρ) := by
  intro e hm
  obtain ⟨hm, hy, hz⟩ := mem_kill.mp hm
  obtain ⟨us, h1, h2, h3⟩ := h e hm
  refine ⟨us, ?_, ?_, h3⟩
  · rw [find?_cons_ne (fun e => hy e.symm)]; exact h1
  · rw [argVals_cons_ne hz]; exact h2

theorem mem_killAll : ∀ {ps : List FVarId} {K : KEnv} {e : KE},
    e ∈ Uncurry.killAll ps K → e ∈ K ∧ ∀ p ∈ ps, e.y ≠ p ∧ argsMention p e.zs = false
  | [], _, _, h => ⟨h, fun _ hp => by simp at hp⟩
  | p :: ps, K, e, h => by
    obtain ⟨h1, h2⟩ := mem_killAll (ps := ps) h
    obtain ⟨h3, h4, h5⟩ := mem_kill.mp h1
    refine ⟨h3, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h4, h5⟩
    · exact h2 q hq

theorem Inv.killAll {K : KEnv} {ρ : IEnv} (h : Inv P S K ρ) (ps : List FVarId) (vs : List IVal) :
    Inv P S (Uncurry.killAll ps K) (LcnfProof.Impure.bindParams ρ ps vs) := by
  intro e hm
  obtain ⟨hm, hp⟩ := mem_killAll hm
  obtain ⟨us, h1, h2, h3⟩ := h e hm
  have hk : ∀ q ∈ (ps.zip vs).reverse, q.1 ∈ ps := by
    intro q hq
    exact (List.of_mem_zip (List.mem_reverse.mp hq)).1
  refine ⟨us, ?_, ?_, h3⟩
  · unfold LcnfProof.Impure.bindParams
    rw [find?_append_notin fun q hq e => (hp q.1 (hk q hq)).1 e.symm]
    exact h1
  · unfold LcnfProof.Impure.bindParams
    rw [argVals_append_notin fun q hq => (hp q.1 (hk q hq)).2]
    exact h2

theorem Inv.nil (ρ : IEnv) : Inv P S [] ρ := fun _ h => by cases h

end Middle.Uncurry
