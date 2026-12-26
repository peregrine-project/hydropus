import LcnfProof.Sim.AdequacyNat

/-!
# The environment of the translation (`globals`): preservation and lookups

`addComponent_pres` (the translated constants stay translated), `GDreal` (the content of the
entry of a non-recursive declaration or builtin), `lookup_of_inv`: the first entry of the
environment for the kername of a translated constant is its own, when the kernames of the
constants are distinct, and distinct from those of the mutual inductive blocks (`toKername` is not
injective). The theorem `globals` is `globalsEnv_rec_of` (`Sim/AdequacyGlobalsRec.lean`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

variable {tc : TravCtx} {pc : PureCtx}

theorem pres_insert {s s' : ErasureState} {n m : Name}
    (hc : s'.constants = s.constants.insert n (toKername n))
    (hm : ∃ kn, s.constants[m]? = some kn) : ∃ kn, s'.constants[m]? = some kn := by
  rw [hc, Erasure.AssocMap.getElem?_insert]
  split
  · exact ⟨_, rfl⟩
  · exact hm

theorem pres_insert_self {s s' : ErasureState} {n : Name}
    (hc : s'.constants = s.constants.insert n (toKername n)) : ∃ kn, s'.constants[n]? = some kn := by
  rw [hc]; simp

theorem addAxiom_pres {n : Name} {s u s'}
    (hr : Runs tc pc (addAxiom n : EraseT LcnfPureM Unit) s u s') :
    ∃ kn, s'.constants[n]? = some kn := by
  unfold addAxiom at hr
  obtain ⟨st, s1, h1, k1⟩ := hr.bind
  obtain ⟨rfl, rfl⟩ := h1.get
  dsimp only at k1
  split at k1
  · obtain ⟨u, s2, h2, k2⟩ := k1.bind
    exact h2.fail.elim
  · exact pres_insert_self (by rw [k1.modify])

theorem getConstKn_pres {n : Name} {s kn s'}
    (hr : Runs tc pc (get_constant_kername travFuel n : EraseT LcnfPureM Kername) s kn s') :
    ∃ kn, s'.constants[n]? = some kn := by
  rw [show travFuel = (4294967294 + 1) + 1 from rfl, get_constant_kername] at hr
  obtain ⟨st, s1, h1, k1⟩ := hr.bind
  obtain ⟨rfl, rfl⟩ := h1.get
  split at k1
  · rename_i kn' h
    obtain ⟨rfl, rfl⟩ := k1.pure
    rw [Erasure.AssocMap.get?_eq_getElem?] at h
    exact ⟨_, h⟩
  · obtain ⟨u, s2, h2, k2⟩ := k1.bind
    obtain ⟨b, s3, h3, k3⟩ := k2.bind
    obtain ⟨rfl, rfl⟩ := h3.get
    obtain ⟨h, rfl⟩ := getOrFail_spec k3
    exact ⟨_, h⟩

theorem addFix_pres (g : Std.HashMap Name Node) (names : List Name) {s u s'}
    (hr : Runs tc pc (addComponent.addFix g names : EraseT LcnfPureM Unit) s u s') :
    ∀ n ∈ names, ∃ kn, s'.constants[n]? = some kn := by
  unfold addComponent.addFix at hr
  obtain ⟨ids, s1, h1, k1⟩ := hr.bind
  dsimp only at k1
  obtain ⟨defs, s2, h2, k2⟩ := k1.bind
  obtain ⟨u3, s3, h3, k3⟩ := k2.bind
  obtain ⟨rfl, rfl⟩ := k3.pure
  have := Runs.forIn_list _ (fun (l : List (Name × Nat)) (_ : PUnit) s0 =>
    ∀ n ∈ names, (∃ i, (n, i) ∈ l) ∨ ∃ kn, s0.constants[n]? = some kn) ?_ _ _ _ _ _
    (fun n hn => .inl (by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
      exact ⟨i, List.mem_zipIdx_iff_getElem?.mpr (by simp [hi])⟩)) h3
  · intro n hn
    rcases this n hn with ⟨i, hi⟩ | h
    · cases hi
    · exact h
  · rintro ⟨m, i⟩ l _ s0 r s0' hP h
    dsimp only at h
    obtain ⟨u4, s4, h4, k4⟩ := h.bind
    have hc : s4.constants = s0.constants.insert m (toKername m) := by rw [h4.modify]
    obtain ⟨rfl, rfl⟩ := k4.pure
    refine ⟨_, rfl, fun n hn => ?_⟩
    rcases hP n hn with ⟨j, hj⟩ | h
    · rcases List.mem_cons.mp hj with hj | hj
      · cases hj; exact .inr (pres_insert_self hc)
      · exact .inl ⟨j, hj⟩
    · exact .inr (pres_insert hc h)

theorem addComponent_pres (g : Std.HashMap Name Node) (comp : List Name) {s u s'}
    (hr : Runs tc pc (addComponent .base g comp : EraseT LcnfPureM Unit) s u s') :
    ∀ n ∈ comp, ∃ kn, s'.constants[n]? = some kn := by
  unfold addComponent at hr
  dsimp only at hr
  split at hr
  · rename_i n
    intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    obtain ⟨st, s1, h1, k1⟩ := hr.bind
    obtain ⟨hst, hs1⟩ := h1.get
    rw [hst, hs1] at k1
    split at k1
    · rename_i hcont
      obtain ⟨-, rfl⟩ := k1.pure
      rw [Erasure.AssocMap.contains_eq_isSome_getElem?] at hcont
      cases h : s1.constants[m]? <;> simp_all
    split at k1
    · obtain ⟨c?, s2, h2, k2⟩ := k1.bind
      obtain ⟨rfl, rfl⟩ := h2.find
      split at k2
      · obtain ⟨kn, hkn⟩ := Runs.discard k2
        exact getConstKn_pres hkn
      · obtain ⟨u3, s3, h3, k3⟩ := k2.bind
        have := h3.log; subst this
        exact addAxiom_pres k3
    · dsimp only at k1
      split at k1
      · obtain ⟨t, s2, h2, k2⟩ := k1.bind
        obtain ⟨u3, s3, h3, k3⟩ := k2.bind
        obtain ⟨rfl, rfl⟩ := k3.pure
        exact pres_insert_self (by rw [h3.modify])
      · exact addFix_pres g [m] k1 m (.head _)
  · exact addFix_pres g comp hr

/-! ## The run -/

/-- The content of the entry of a constant `n`: an axiom for a constant without declaration, the
λ-abstraction of a translation of the code, without free variables, for a declaration. -/
def GDrealX (Γ : Ctx) (Xc : Name → Prop) (n : Name) (d : GlobalDecl) : Prop :=
  (Γ.D n = none ∧ d = .constantDecl ⟨none⟩) ∨
  (∃ dd body tb, Γ.D n = some dd ∧ dd.value = .code body ∧ TrCodeX Γ Xc body tb ∧
    NoFV (lambdas dd.params tb) ∧ d = .constantDecl ⟨some (lambdas dd.params tb)⟩)

/-- `GDrealX` without extern constructors. -/
abbrev GDreal (Γ : Ctx) := GDrealX Γ noX

/-- The constants of the components, and the constructors. -/
def KAll (pc : PureCtx) (comps : List Component) (n : Name) : Prop :=
  n ∈ comps.flatten.map (·.1) ∨ ∃ ci, findConst pc.decls n = some (.ctorInfo ci)

theorem Inv.addPres {F K GD P0 P1} {X : InvX} {s : ErasureState} (hI : Inv F K GD P0 X s)
    (h : ∀ n, P1 n → P0 n ∨ ∃ kn, s.constants[n]? = some kn) : Inv F K GD P1 X s :=
  ⟨hI.const, hI.keys, hI.ind, hI.gd, hI.ex, fun n hn => (h n hn).elim (hI.pres n) id, hI.blkIn,
    hI.lo, hI.met, hI.xreg⟩

theorem decl_of_mem {comps : List Component} {F} (hnd : (comps.flatten.map (·.1)).Nodup)
    {n : Name} {e : Option (Decl .pure)} (hm : (n, e) ∈ comps.flatten) :
    (progOfComps F comps).decl? n = e := by
  simp only [progOfComps]
  cases hfind : comps.flatten.find? (·.1 == n) with
  | none =>
    exact absurd hm (by simpa using List.find?_eq_none.mp hfind (n, e))
  | some q =>
    have hq := List.mem_of_find?_eq_some hfind
    have hq1 : q.1 = n := by simpa using List.find?_some hfind
    have := eq_of_nodup_fst hnd hq hm hq1
    subst this
    rfl

/-- The first entry of the environment for the kername of a translated constant `c` is its own
entry, when no other constant and no mutual block has the same kername. -/
theorem lookup_of_inv {F K GD P0} {X : InvX} {s : ErasureState} (hI : Inv F K GD P0 X s) {c : Name}
    (hP : P0 c) (hinj : ∀ n, K n → toKername n = toKername c → n = c)
    (hblk : ∀ n iv, F n = some (.inductInfo iv) → mutualBlockKername iv.all ≠ toKername c)
    (hGD : ∀ n d, GD n d → ∃ cb, d = .constantDecl cb) :
    ∃ cb, lookupConst s.gdecls (toKername c) = some cb ∧ GD c (.constantDecl cb) := by
  obtain ⟨kn, hkn⟩ := hI.pres c hP
  have hkc := hI.const c kn hkn
  subst hkc
  obtain ⟨cb, hmem⟩ := hI.ex c _ hkn
  cases hf : s.gdecls.find? (·.1 == toKername c) with
  | none =>
    exact absurd (List.find?_eq_none.mp hf _ hmem) (by simp [kername_beq_self])
  | some e0 =>
    have he0 := List.mem_of_find?_eq_some hf
    have h0 : (e0.1 == toKername c) = true := List.find?_some (p := fun (x : Kername × GlobalDecl) => x.fst == toKername c) hf
    have hk0 := kername_eq_of_beq h0
    rcases hI.gd e0 he0 with ⟨n', iv, mib, hn', rfl, -⟩ | ⟨n, hn, hkn', hg⟩
    · exact absurd hk0 (hblk n' iv hn')
    · have := hinj n hn (hkn' ▸ hk0)
      subst this
      obtain ⟨k0, d0⟩ := e0
      cases d0 with
      | constantDecl cb0 =>
        refine ⟨cb0, ?_, hg⟩
        simp [lookupConst, hf]
      | inductiveDecl _ =>
        obtain ⟨cb, hcb⟩ := hGD _ _ hg
        cases hcb

end LcnfProof.Sim.Adequacy
