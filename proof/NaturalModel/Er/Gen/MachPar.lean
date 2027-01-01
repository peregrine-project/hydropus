import NaturalModel.Er.Gen.MachDec
import NaturalModel.Er.Gen.WalkFix
import NaturalModel.Er.Gen.AccClose

/-!
# The model over the evaluation with the operations on unary numerals

The model reads the declarations without names of binders. `UR.an`, `EnvUR.mapA`: the simulation of `MachSim` holds for them
too. `ρU`: the parameters of the model at the evaluation `LBEvalS RU`. `lenvOK_U`: they fit the declarations that the walk reads.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N
open LcnfProof.LBEnv.G0.N (AxResOK)
open NaturalModel.LBEvalFuel (BodiesClosed)
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon
open NaturalModel.Tower

variable {T : Prop} {LU L : GlobalDeclarations}

theorem an_numP : ∀ n : Nat, an (numP n) = numP n
  | 0 => rfl
  | n + 1 => by simp only [numP, an, an_numP n]; rfl

/-- The names of the binders of the decoded term do not matter. -/
theorem UR.an {u q : LBTerm} (h : UR T u q) : UR T (an u) q := by
  induction h with
  | box => exact .box
  | bvar i => exact .bvar i
  | lam hn _ ih => exact .lam hn ih
  | letIn _ _ ih1 ih2 => exact .letIn ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | const c => exact .const c
  | construct hi => exact .construct hi
  | @case ind n d d' brs brs' hi _ hlen hbl _ ihd ihb =>
    simp only [Anon.an, anB_eq]
    refine .case hi ihd (by simpa using hlen) ?_ ?_
    · intro i b b' hb hb'
      rw [List.getElem?_map] at hb
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
      simpa using hbl i c b' hc hb'
    · intro i b b' hb hb'
      rw [List.getElem?_map] at hb
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact ihb i c b' hc hb'
  | proj hi _ ih => exact .proj hi ih
  | @fix defs defs' i hlen hra _ ih =>
    simp only [Anon.an, anD_eq]
    refine .fix (by simpa using hlen) ?_ ?_
    · intro i b b' hb hb'
      rw [List.getElem?_map] at hb
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact hra i c b' hc hb'
    · intro i b b' hb hb'
      rw [List.getElem?_map] at hb
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact ih i c b' hc hb'
  | num n => rw [an_numP]; exact .num n
  | casesNat ht hy _ _ _ ihd ihz ihb =>
    rw [an_lbLift] at ihz ihb
    exact .casesNat ht hy ihd ihz ihb
  | casesNatE ht _ _ _ ihd ihz ihs =>
    rw [an_lbLift] at ihz ihs
    simp only [Anon.an, anB, an_lbLift]
    exact .casesNatE ht ihd ihz ihs

/-- **The simulation holds for the declarations without names of binders.** -/
theorem EnvUR.mapA (E : EnvUR T LU L) : EnvUR T (mapLenvA LU) L where
  closed := by
    intro kn cb b hl hb
    rw [lookupConst_mapA] at hl
    obtain ⟨⟨b₀⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨b₁, h2, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [closedn_an]
    exact E.closed kn _ b₁ h1 h2
  res := E.res
  resU := by
    intro c op hl hop xs hx
    rw [lookupConst_mapA] at hl
    obtain ⟨⟨b₀⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hl
    cases b₀ with
    | some b => simp at h2
    | none =>
      have := E.resU c op h1 hop xs hx
      cases hr : op.f xs with
      | nat n => trivial
      | bool b => rw [hr] at this; simpa only [ResOK, lookupCtor_mapA] using this
      | dec b => rw [hr] at this; simpa only [ResOK, lookupCtor_mapA] using this
  test := E.test
  nat i hi c mib oib cb h := E.nat i hi c mib oib cb (by rwa [lookupCtor_mapA] at h)
  natP i hi mib oib h := E.natP i hi mib oib (by rwa [lookupInd_mapA] at h)
  nat0 := by simpa only [lookupCtor_mapA] using E.nat0
  nat1 := by simpa only [lookupCtor_mapA] using E.nat1
  ind i hi := by rw [lookupInd_mapA]; exact E.ind i hi
  body c b hl := by
    rw [lookupConst_mapA] at hl
    obtain ⟨⟨b₀⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hl
    cases b₀ with
    | none => simp at h2
    | some b₀ =>
      simp only [Option.map_some, ConstantBody.mk.injEq, Option.some.injEq] at h2
      subst h2
      obtain ⟨b', h3, h4⟩ := E.body c b₀ h1
      exact ⟨b', h3, h4.an⟩
  ax c hc := by
    rw [E.ax c hc, lookupConst_mapA]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      obtain ⟨⟨b₀⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases b₀ with
      | none => exact h1
      | some b => simp at h2

/-! ## The parameters -/

/-- **The parameters of the model over the evaluation with the operations on unary numerals.** -/
@[reducible] noncomputable def ρU (LU : GlobalDeclarations) (h : StrictGood RU defaultFlags LU) : RParams :=
  { fl := defaultFlags, lenv := LU, pairV := fun a b => .app (.app .box a) b, nodeV := (runP LU).nodeV
    sys := EvSys.strict RU defaultFlags LU rfl h }

theorem ev_ρU {h : StrictGood RU defaultFlags LU} {t v : LBTerm} : Ev (ρU LU h) t v ↔ EvU LU t v := Iff.rfl

/-- The parameters fit the declarations that the walk reads. -/
theorem lenvOK_U (E : EnvUR T LU L) : LEnvOK (ρU (mapLenvA LU) (strictGood_RU E.mapA)) LU where
  fl := rfl
  ev _ _ ht h := evU_closed E.mapA.closed h ht
  decl i k := ctorIsPropParsDecl_mapA LU i k
  body := lookupConst_of_bodyOf

/-! ## The operations as values -/

/-- **The constant `c` of λ□ computes `op` on unary numerals.** -/
structure OpValU (ρ : RParams) (c : Kername) (op : NatOp) : Prop where
  part : ∀ xs : List Nat, xs.length < op.ar → Val ρ (mkApps (.const c) (xs.map numP))
  full : ∀ xs : List Nat, xs.length = op.ar → Ev ρ (mkApps (.const c) (xs.map numP)) (resU (op.f xs))

theorem opValU (E : EnvUR T LU L) (h : StrictGood RU defaultFlags LU) {c : Kername} {op : NatOp}
    (hop : natOpOf c = some op) (hl : lookupConst LU c = some ⟨none⟩) (har : 0 < op.ar) : OpValU (ρU LU h) c op := by
  have hR : RU c = some (op.ar, gU op) := by unfold RU; rw [hop]; rfl
  have hpart : ∀ xs : List Nat, xs.length < op.ar →
      EvU LU (mkApps (.const c) (xs.map numP)) (mkApps (.const c) (xs.map numP)) := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => exact fun _ => .axConst hl hR har
    | append_singleton xs x ih =>
      intro hx
      simp only [List.length_append, List.length_cons, List.length_nil] at hx
      have := LBEvalS.axPartial (ih (by omega)) hl hR (by simpa using hx) (evU_numP E x)
      rw [List.map_append, List.map_cons, List.map_nil]
      rw [LcnfProof.Sim.mkApps_snoc] at this ⊢
      exact this
  constructor
  · intro xs hx
    refine ⟨⟨hpart xs hx, fun w hw => ?_⟩, ?_⟩
    · exact NaturalModel.SetModel.Real.Ev.det (ρ := ρU LU h) hw (hpart xs hx)
    · exact NaturalModel.Struct3.NatI.closedn_mkApps' rfl fun a ha => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
        exact numP_closed x
  · intro xs hx
    induction xs using List.reverseRecOn with
    | nil => simp at hx; omega
    | append_singleton xs x _ =>
      simp only [List.length_append, List.length_cons, List.length_nil] at hx
      rw [List.map_append, List.map_cons, List.map_nil, LcnfProof.Sim.mkApps_snoc]
      refine LBEvalS.axFull (hpart xs (by omega)) hl hR (by simpa using hx) (evU_numP E x) ?_
      have := gU_numP (op := op) (xs := xs ++ (x :: .nil)) (by simpa using hx)
      simpa using this

end NaturalModel.E4.Gen.Mach
