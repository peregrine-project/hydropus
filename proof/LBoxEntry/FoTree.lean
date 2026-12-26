import LBoxEntry.Route

/-!
# The λpure value of a first-order λ□ value

`ReprLB p ds v w` (`Route.lean`) is the composition of the route's value relations. For a
first-order value `v` (`FoVal`: constructor spines over first-order values and `□`) this file
computes what it allows: `w` is a constructor tree with `v`'s constructors (`FoTree`):

* `□` ↦ a partial application of pass B's box function `passB.box` (pass B gives it no argument;
  the λpure passes may add the shared constants as arguments, `Glob`'s `ppG`);
* a saturated constructor `c` of `ind` with arguments `xs` (parameters included, as `keepAll`
  keeps them) ↦ the constructor object of `ctorInfo ind c xs.length` with the fields related to
  `xs`, no scalar field;
* a partial constructor application ↦ a partial application of the constructor's wrapper.

`fotree_of_reprLB`: `ReprLB p ds v w → FoVal v → FoTree p.1 v w`; with it the composite's
conclusion reads: the returned word realises (`Represents`, `Rv`) a constructor tree with the
constructors of `v` (`lbox_veir_correct_tree`).
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E E2E.NatW E2E.NatE2E
open LcnfProof.Impure LcnfProof.LBEnv
open LcnfProof.PassB.N (RNatS W)
open Middle.Contract (RuntimeContract)

namespace LBoxEntry

/-- **The λpure constructor tree of a first-order λ□ value** (see the module docstring). -/
inductive FoTree (lenv : GlobalDeclarations) : LBTerm → IVal → Prop
  | box {args : List IVal} : FoTree lenv .box (.pap LcnfProof.PassB.boxName args)
  | ctor {ind : InductiveId} {c : Nat} {xs : List LBTerm} {ws : List IVal}
      {mib : MutualInductiveBody} {oib : OneInductiveBody} {cb : ConstructorBody} :
      lookupCtor lenv ind c = some (mib, oib, cb) → xs.length = mib.npars + cb.nargs →
      xs.length = ws.length → (∀ x w, (x, w) ∈ xs.zip ws → FoTree lenv x w) →
      FoTree lenv (mkApps (.construct ind c List.nil) xs)
        (.ctor (LcnfProof.PassB.ctorInfo ind c xs.length) ws List.nil)
  | part {ind : InductiveId} {c : Nat} {xs : List LBTerm} {ws : List IVal}
      {mib : MutualInductiveBody} {oib : OneInductiveBody} {cb : ConstructorBody} :
      lookupCtor lenv ind c = some (mib, oib, cb) → xs.length < mib.npars + cb.nargs →
      FoTree lenv (mkApps (.construct ind c List.nil) xs)
        (.pap (LcnfProof.PassB.ctorWrapName lenv ind c) ws)

/-! ## Pass B -/

theorem headOf_ctor_ne {i : InductiveId} {c : Nat} {xs : List LBTerm} {t : LBTerm}
    (h : mkApps (.construct i c List.nil) xs = t)
    (ht : headOf t ≠ .construct i c List.nil) : False := by
  apply ht; rw [← h, headOf_mkApps]; rfl

theorem forall₂_length {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [forall₂_length h]

/-- On a first-order value, pass B's relations (`ReprG` to the λ□env value, `W` to λpure) give
the constructor tree. -/
theorem fotree_of_passB {lenv : GlobalDeclarations} {O : Name → Option LcnfProof.PassB.Origin}
    {v : LBTerm} (hv : FoVal v) :
    ∀ {rv : EVal} {u : IVal}, G0.ReprG rv v → W lenv O rv u → FoTree lenv v u := by
  induction hv with
  | box =>
    intro rv u hr hw
    generalize e : LBTerm.box = t at hr
    cases hr with
    | box => cases hw with
      | box => exact .box
      | num h => cases h
    | prim => cases e
    | clos => cases e
    | cfix => cases e
    | fixApp =>
      exfalso
      have := congrArg headOf e
      rw [LcnfProof.LBEnv.G0.headOf_mkApps_fix] at this
      cases this
    | con =>
      exfalso
      have := congrArg headOf e
      rw [headOf_mkApps] at this
      cases this
  | @ctor i c xs hx ih =>
    intro rv u hr hw
    generalize e : mkApps (LBTerm.construct i c List.nil) xs = t at hr
    cases hr with
    | box => exact (headOf_ctor_ne e (by simp [headOf])).elim
    | prim => exact (headOf_ctor_ne e (by simp [headOf])).elim
    | clos => exact (headOf_ctor_ne e (by simp [headOf])).elim
    | cfix => exact (headOf_ctor_ne e (by simp [headOf])).elim
    | fixApp =>
      exact (headOf_ctor_ne e (by rw [LcnfProof.LBEnv.G0.headOf_mkApps_fix]; simp)).elim
    | @con ind' c' vs ts hts =>
      obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e
      cases hw with
      | num h => cases h
      | @con _ _ _ ws mib oib cb hl hlen hws =>
        have hlx : vs.length = xs.length := forall₂_length hts
        rw [hlx]
        have key : ∀ {vs : List EVal} {xs : List LBTerm} {ws : List IVal},
            List.Forall₂ G0.ReprG vs xs → List.Forall₂ (W lenv O) vs ws →
            (∀ x ∈ xs, ∀ {rv : EVal} {u : IVal}, G0.ReprG rv x → W lenv O rv u → FoTree lenv x u) →
            xs.length = ws.length ∧ ∀ x w, (x, w) ∈ xs.zip ws → FoTree lenv x w := by
          intro vs xs ws h1 h2 hih
          induction h1 generalizing ws with
          | nil => cases h2; exact ⟨rfl, by simp⟩
          | @cons v x vs' xs' hvx _ ihl =>
            cases h2 with
            | @cons _ w _ ws' hw' hws' =>
              obtain ⟨hl', hz⟩ := ihl hws' (fun y hy => hih y (by simp [hy]))
              refine ⟨by simp [hl'], ?_⟩
              intro y z hyz
              simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hyz
              rcases hyz with ⟨rfl, rfl⟩ | hyz
              · exact hih y (by simp) hvx hw'
              · exact hz y z hyz
        obtain ⟨hl2, hz⟩ := key hts hws ih
        exact .ctor hl (by rw [← hlx]; exact hlen) hl2 hz
      | @conPart _ _ _ ws mib oib cb hl hlen hws =>
        have hlx : vs.length = xs.length := forall₂_length hts
        exact .part hl (by rw [← hlx]; exact hlen)

/-! ## The λpure passes -/

/-- Every relation `LPure.V pp J` of the λpure passes maps a constructor tree to a constructor
tree with the same constructors (`pp` and `J` arbitrary: constructor objects keep their
`CtorInfo` and scalars, partial applications their function). -/
theorem FoTree.v {lenv : GlobalDeclarations} {pp : Middle.LPure.PapR} {J : Middle.LPure.JInv}
    {v : LBTerm} {u : IVal} (h : FoTree lenv v u) :
    ∀ {w : IVal}, Middle.LPure.V pp J u w → FoTree lenv v w := by
  induction h with
  | box => intro w hw; cases hw; exact .box
  | @ctor ind c xs ws mib oib cb hl hlen hl2 _ ih =>
    intro w hw
    cases hw with
    | @ctor _ _ objs' _ hvl =>
      have key : ∀ {xs : List LBTerm} {ws objs' : List IVal}, xs.length = ws.length →
          (∀ x w, (x, w) ∈ xs.zip ws → ∀ {w' : IVal}, Middle.LPure.V pp J w w' → FoTree lenv x w') →
          Middle.LPure.VL pp J ws objs' →
          xs.length = objs'.length ∧ ∀ x w, (x, w) ∈ xs.zip objs' → FoTree lenv x w := by
        intro xs ws objs' hl' hih hv
        induction ws generalizing xs objs' with
        | nil =>
          cases hv
          cases xs with
          | nil => exact ⟨rfl, by simp⟩
          | cons _ _ => simp at hl'
        | cons a as ihl =>
          cases hv with
          | @cons _ a' _ as' ha hv' =>
          cases xs with
          | nil => simp at hl'
          | cons x xs' =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hl'
            obtain ⟨hl3, hz⟩ := ihl hl' (fun y z hyz => hih y z (by simp [hyz])) hv'
            refine ⟨by simp [hl3], ?_⟩
            intro y z hyz
            simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hyz
            rcases hyz with ⟨rfl, rfl⟩ | hyz
            · exact hih y a (by simp) ha
            · exact hz y z hyz
      obtain ⟨hl3, hz⟩ := key hl2 ih hvl
      exact .ctor hl hlen hl3 hz
  | part hl hlen => intro w hw; cases hw; exact .part hl hlen

theorem FoTree.relM4 {lenv : GlobalDeclarations} {ds : Array (Decl .impure)} {v : LBTerm}
    {u w : IVal} (h : FoTree lenv v u) (hr : Middle.M4.RelM4 ds u w) : FoTree lenv v w := by
  obtain ⟨w₁, w₂, w₃, w₄, h₁, h₂, h₃, h₄, h₅⟩ := hr
  have t4 := (((h.v h₁).v h₂).v h₃).v h₄
  unfold Middle.M4.Glob.GRel at h₅
  split at h₅
  · exact t4.v h₅
  · subst h₅; exact t4

/-- **The λpure value of a first-order value along the route is its constructor tree.** -/
theorem fotree_of_reprLB {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)}
    {v : LBTerm} {w : IVal} (h : ReprLB p ds v w) (hv : FoVal v) : FoTree p.1 v w := by
  obtain ⟨out, u, -, -, ⟨rv, hr, hW⟩, hrel⟩ := h
  exact (fotree_of_passB hv hr hW).relM4 hrel

/-- **The route from λ□ to VeIR, with the constructor tree.** A first-order result of the λ□
program is returned by the VeIR program, or the run is out of memory; in the first case the
λpure value that the returned word realises is a constructor tree with the constructors of `v`
(`FoTree`, in the environment `pq'.1` of the λ□ passes' output). -/
theorem lbox_veir_correct_tree (C : RuntimeContract) (l n : Nat)
    {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)} {q : VProgN} {v : LBTerm}
    (h : routeLB l n p = .ok (ds, q))
    (hev : LBEval defaultFlags p.1 p.2 v) (hfo : FoVal v) (O : LBOpen C q l) :
    ∃ pq', Middle.LBoxNat.m4ProgK keepAll n p = some pq' ∧
      (C.RunOOM q l ∨ ∃ r, C.runProgram q l = .ok r ∧
        ∃ w, ReprLB pq' ds v w ∧ FoTree pq'.1 v w ∧ C.Represents ds w r) := by
  obtain ⟨pq', hm, hR⟩ := lbox_veir_correct_open C l n h hev hfo O
  refine ⟨pq', hm, ?_⟩
  rcases hR with hO | ⟨r, hr, w, hw, hrep⟩
  · exact .inl hO
  · exact .inr ⟨r, hr, w, hw, fotree_of_reprLB hw hfo, hrep⟩

end LBoxEntry
