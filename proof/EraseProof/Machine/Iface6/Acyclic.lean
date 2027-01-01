import EraseProof.Machine.Iface6.PreScope

/-!
# No constant of a value reaches the constant itself

`DepEdge` is the dependency relation between constants. This file proves that no constant in the
value of a constant `c` reaches `c` through `DepEdge` (`hv_of_ordered`), and the same for the
constants other than `c` in the compiled pre-definition of `c` (`hp_of_ordered`).
The program `P` lists each declaration before the declarations its value mentions
(`ProgEnv.value_suffix`, for every value but a theorem's; `PreDefsB` for a compiled pre-definition, which may mention the constants of its block). The edges
of `DepEdge` therefore lead from a declaration after `c` to declarations after `c`, to the
members of an inductive block, or to a name the closure does not declare (`GoodAfter`), and never
to `c` (`not_goodAfter_self`). Theorems: `ProgEnv` asks of a theorem's value only that it does
not mention the theorem, so that the value may mention an earlier declaration, as the proof in a
definition by well-founded recursion that mentions the definition. No condition on the order is needed
for them: the eraser answers `□` at every spine whose head is a theorem, and no edge of `DepEdge` leaves
a theorem (`ConstVisited`), except `Nat.add` if it were one, which takes the axiom branch (`hadd`).

Counterpart: MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`), where
the environment is erased in its order (MetaRocq's `fresh_global`,
`MR common/theories/EnvironmentTyping.v`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps TravFrame EraseProof.Machine.Iface5

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- The pure backend does not redirect `_unsafe_rec` names. -/
theorem remove_unsafe_rec_pure (n : Name) : remove_unsafe_rec (m := PureM) n = n := rfl

/-- **A declaration of the program other than an inductive or a definition of a block of several functions
has a block of one member** (the `all = [name]` premises of `ProgEnv`'s constructors;
`ConstantInfo.all` of the other kinds). -/
theorem ProgEnv.all_single (h : ProgEnv P ζ E B) {ci : ConstantInfo} (hci : ci ∈ P)
    (hs : ∀ d, ci = .defnInfo d → d.all = [d.name])
    (hk : ∀ iv, ci ≠ .inductInfo iv) : ci.all = [ci.name] := by
  cases hv : ci.value? (allowOpaque := true) with
  | some v => exact (NonRec.ProgEnv.scoped h hci hs hv).1
  | none =>
    cases ci with
    | defnInfo _ | thmInfo _ | opaqueInfo _ => cases hv
    | inductInfo iv => exact absurd rfl (hk iv)
    | axiomInfo _ | quotInfo _ | ctorInfo _ | recInfo _ => rfl

/-! ### The order of theorem values -/

/-- The constants at the positions `nameOccurs` reads. -/
def occNames : Lean.Expr → List Name
  | .const n _ => [n]
  | .lam _ _ e _ | .mdata _ e | .proj _ _ e => occNames e
  | .app a b | .letE _ _ a b _ => occNames a ++ occNames b
  | _ => []

/-- **Theorem values mention only later declarations of the program.** An earlier form of the checks of the
front asked this; no proof needs it (`Middle.ComposeK.Iface15.checksCB_of_ordered` compares the two). -/
def thmOrderedB : List ConstantInfo → Bool
  | [] => true
  | ci :: post => (match ci with
      | .thmInfo t => (occNames t.value).all fun d => post.any (·.name == d)
      | _ => true) && thmOrderedB post

/-! ### The values of `declInfo?` mention only later declarations -/

/-- **The value that `declInfo?` returns for a declaration of the program other than a theorem, whose block
has a member in the end `post` of the program, mentions only members of its block or declarations of
`post`** (`ProgEnv.value_suffix` for a value, `PreDefsB` for a compiled pre-definition: the
declarations that it may mention stand after all members of its block). -/
theorem declInfoOf_value_after (hP : ProgEnv P ζ E B) (hpre : PreDefsB E B view cfg P)
    {pre post : List ConstantInfo} {ci : ConstantInfo} (hthm : IsThm ci = false) (hci : ci ∈ P)
    (hsplit : P = pre ++ post) {g : Name} (hg : g ∈ ci.all) (hgp : g ∈ post.map (·.name))
    {v : Lean.Expr}
    (hv : (declInfoOf view cfg ci).value? (allowOpaque := true) = some v) {d : Name}
    (hd : nameOccurs d v = true) :
    d ∈ ci.all ∨ d ∈ post.map (·.name) := by
  have hnd := ProgEnv.fresh hP
  have hsuf : ∀ {v : Lean.Expr}, ci.value? (allowOpaque := true) = some v →
      (∀ d, ci = .defnInfo d → d.all = [d.name]) → nameOccurs d v = true →
      d ∈ post.map (·.name) := by
    intro v hv hs hd
    rw [(NonRec.ProgEnv.scoped hP hci hs hv).1, List.mem_singleton] at hg
    subst hg
    obtain ⟨cy, hcy, hcyn⟩ := List.mem_map.1 hgp
    have heq : cy = ci := List.inj_on_of_nodup_map hnd
      (by rw [hsplit]; exact List.mem_append_right _ hcy) hci hcyn
    subst heq
    obtain ⟨mid, posty, hpost⟩ := List.append_of_mem hcy
    have h := ConstsIn.nameOccurs (ProgEnv.value_suffix hP hv hthm (pre ++ mid) posty
      (by rw [hsplit, hpost]; simp)) hd
    rw [hpost]
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    exact .inr (.inr h)
  cases ci with
  | defnInfo dv =>
    cases hp : preDef? view cfg (.defnInfo dv) with
    | some p =>
      simp only [declInfoOf, hp, ConstantInfo.value?] at hv
      cases hv
      obtain ⟨-, -, P₁, P₀, hP', hmem, hcons, -⟩ := hpre.pre _ hci _ hp
      rcases ConstsIn.nameOccurs hcons hd with h | h
      · exact .inl h
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
        obtain ⟨hz1, hz2⟩ := findDecl_eq_some hz
        obtain ⟨dg, hdg, -⟩ := hmem g hg
        obtain ⟨hg1, hg2⟩ := findDecl_eq_some hdg
        have hsuffix : P₀ ⊆ post := by
          rcases List.append_eq_append_iff.1 (hP'.symm.trans hsplit) with ⟨a, rfl, ha⟩ | ⟨a, -, rfl⟩
          · -- `g` would stand in both parts
            exfalso
            rw [hP', List.map_append] at hnd
            refine (List.nodup_append.1 hnd).2.2 g (hg2 ▸ List.mem_map_of_mem hg1) g ?_ rfl
            rw [ha, List.map_append]
            exact List.mem_append_right _ hgp
          · exact List.subset_append_right _ _
        exact .inr (hz2 ▸ List.mem_map_of_mem (hsuffix hz1))
    | none =>
      simp only [declInfoOf, hp] at hv
      refine .inr (hsuf hv (fun d hd => ?_) hd)
      cases hd
      rcases hpre.single dv hci with h | h
      · exact h
      · rw [hp] at h; cases h
  | thmInfo t => cases hthm
  | opaqueInfo o =>
    simp only [declInfoOf] at hv
    exact .inr (hsuf hv nofun hd)
  | axiomInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
    simp [declInfoOf, ConstantInfo.value?] at hv

/-! ### No edge leads back -/

/-- The constant of `value!` at a declaration without value is that of `default : Expr`. -/
theorem nameOccurs_value!_none {ci : ConstantInfo} (h : ci.value? (allowOpaque := true) = none)
    {z : Name} (hz : nameOccurs z (ci.value! (allowOpaque := true)) = true) :
    z = `_inhabitedExprDummy := by
  cases ci with
  | defnInfo _ | thmInfo _ | opaqueInfo _ => cases h
  | axiomInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
    exact beq_iff_eq.1 hz

theorem value!_of_some {ci : ConstantInfo} {v : Lean.Expr}
    (h : ci.value? (allowOpaque := true) = some v) : ci.value! (allowOpaque := true) = v := by
  cases ci <;> first | (cases h; simp [ConstantInfo.value!]) | cases h

/-- **The declarations whose block has a member in the end `post` of the program, undeclared names
and inductives**: no edge of `DepEdge` leaves this set (`goodAfter_edge`). -/
def GoodAfter (decls post : List ConstantInfo) (y : Name) : Prop :=
  (∃ cy, findConst decls y = some cy ∧ ∃ g ∈ cy.all, g ∈ post.map (·.name)) ∨
    findConst decls y = none ∨ ∃ iv, findConst decls y = some (.inductInfo iv)

/-- A declaration of `post` is in the set. -/
theorem goodAfter_of_mem (hP : ProgEnv P ζ E B) (hsub : SubEnv decls P) {post : List ConstantInfo}
    {y : Name} (hy : y ∈ post.map (·.name)) : GoodAfter decls post y := by
  cases hc : findConst decls y with
  | none => exact .inr (.inl hc)
  | some cy =>
    by_cases hI : ∃ iv, cy = .inductInfo iv
    · obtain ⟨iv, rfl⟩ := hI
      exact .inr (.inr ⟨iv, hc⟩)
    · obtain ⟨hm, hn⟩ := findDecl_eq_some (l := decls) hc
      exact .inl ⟨cy, hc, y, hn ▸ NonRec.ProgEnv.name_mem_all hP (findDecl_eq_some (hsub _ hm)).1
        fun iv h => hI ⟨iv, h⟩, hy⟩

/-- A name of an inductive block of the closure is undeclared in the closure or an inductive. -/
theorem good_ind_member (hP : ProgEnv P ζ E B) (hsub : SubEnv decls P) {y : Name}
    {iv : InductiveVal} (hy : findConst decls y = some (.inductInfo iv)) {n : Name}
    (hn : n ∈ iv.all) :
    findConst decls n = none ∨ ∃ iv', findConst decls n = some (.inductInfo iv') := by
  cases hcz : findConst decls n with
  | none => exact .inl rfl
  | some cz =>
    refine .inr ?_
    obtain ⟨hzm, hzn⟩ := findDecl_eq_some (l := decls) hcz
    obtain ⟨hym, hyn⟩ := findDecl_eq_some (l := decls) hy
    obtain ⟨-, -, hall⟩ := RegisterInd.ProgEnv.ind_all hP (hyn ▸ hsub _ hym)
    obtain ⟨iv', hiv', -⟩ := hall n hn
    have hPz := hsub _ hzm
    rw [hzn, hiv'] at hPz
    cases hPz
    exact ⟨iv', rfl⟩

theorem declInfo_of_run {pc : PureCtx} {n : Name} {ci'' : ConstantInfo}
    (h : ∃ ps ps', ((Backend.declInfo? (m := PureM) cfg n).run pc).run ps = .ok (some ci'', ps')) :
    ∃ cn, findConst pc.decls n = some cn ∧ ci'' = declInfoOf pc.view cfg cn := by
  obtain ⟨ps, ps', h⟩ := h
  rw [declInfo?_run] at h
  have h' : (findConst pc.decls n).map (declInfoOf pc.view cfg) = some ci'' := by
    injection h with h
    injection h with h
  obtain ⟨cn, hcn, rfl⟩ := Option.map_eq_some_iff.1 h'
  exact ⟨cn, hcn, rfl⟩

/-- **The members of a block have the same block** (`PreDefsB`): a name of the block of a declaration
other than an inductive is undeclared in the closure, or its block is the same and it is no theorem
if the declaration is none. -/
theorem block_member (hP : ProgEnv P ζ E B) (hsub : SubEnv decls P) (hpre : PreDefsB E B view cfg P)
    {cy : ConstantInfo} (hcy : cy ∈ P) (hI : ∀ iv, cy ≠ .inductInfo iv) (hthm : IsThm cy = false)
    {n : Name} (hn : n ∈ cy.all) {cn : ConstantInfo} (hcn : findConst decls n = some cn) :
    cn.all = cy.all ∧ IsThm cn = false := by
  obtain ⟨hm, hnn⟩ := findDecl_eq_some (l := decls) hcn
  have hPn : findDecl P n = some cn := hnn ▸ hsub _ hm
  have hone : cy.all = [cy.name] → cn.all = cy.all ∧ IsThm cn = false := fun h => by
    rw [h, List.mem_singleton] at hn
    have : cn = cy := List.inj_on_of_nodup_map (ProgEnv.fresh hP) (findDecl_eq_some hPn).1 hcy
      (hnn.trans hn)
    exact this ▸ ⟨rfl, this ▸ hthm⟩
  by_cases hd : ∃ d, cy = .defnInfo d
  · obtain ⟨d, rfl⟩ := hd
    rcases hpre.single d hcy with h | h
    · exact hone h
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨-, -, P₁, P₀, hP', hmem, -⟩ := hpre.pre _ hcy _ hp
      obtain ⟨d', hd', hall, -⟩ := hmem n hn
      have : findDecl P n = some (.defnInfo d') := by
        unfold findDecl at hd' ⊢
        rw [hP', List.find?_append, hd']
        rfl
      rw [hPn] at this
      cases this
      exact ⟨hall, rfl⟩
  · exact hone (ProgEnv.all_single hP hcy (fun d h => absurd ⟨d, h⟩ hd) hI)

/-- **No edge leaves `GoodAfter`**: from a declaration whose block has a member in `post`, the edges
lead to its block or to `post` (`declInfoOf_value_after`), or to the constant of `default : Expr` (a value!
of a declaration without value), which the closure does not declare (`hdum0`); from an
inductive, to the inductives of its block; no edge leaves a theorem (`hadd` for `Nat.add`). -/
theorem goodAfter_edge (hP : ProgEnv P ζ E B) (hsub : SubEnv decls P)
    (hpre : PreDefsB E B view cfg P) (hadd : AxBranch ⟨decls, view⟩ cfg ``Nat.add)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {pre post : List ConstantInfo}
    (hsplit : P = pre ++ post) {y z : Name}
    (hy : GoodAfter decls post y) (he : DepEdge ⟨decls, view⟩ cfg y z) :
    GoodAfter decls post z := by
  obtain ⟨hax, hvis, ci', ps, ps', hrun, hcase⟩ := he
  obtain ⟨ci0, hf0, rfl⟩ := declInfo_of_run (pc := ⟨decls, view⟩) ⟨ps, ps', hrun⟩
  have hthm0 : IsThm ci0 = false := by
    rcases hvis with rfl | hvis
    · exact absurd hadd hax
    · cases ci0 with
      | thmInfo t => exact absurd hf0 (hvis t)
      | _ => rfl
  have hind : ∀ iv, ci0 = .inductInfo iv → GoodAfter decls post z := by
    intro iv hiv
    subst hiv
    have hdI : declInfoOf view cfg (.inductInfo iv) = .inductInfo iv := rfl
    rw [hdI] at hcase
    rcases hcase with ⟨n, hn, hzn⟩ | ⟨v, hv, -⟩ | hz | ⟨n, hn, ci'', hci'', hz⟩
    · rw [hzn, remove_unsafe_rec_pure]
      rcases good_ind_member hP hsub hf0 hn with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · cases hv
    · rw [nameOccurs_value!_none rfl hz]
      exact .inr (.inl hdum0)
    · obtain ⟨cn, hcn, rfl⟩ := declInfo_of_run (pc := ⟨decls, view⟩) hci''
      rcases good_ind_member hP hsub hf0 hn with h | ⟨iv', h⟩
      · simp only at hcn
        rw [h] at hcn
        cases hcn
      · simp only at hcn
        rw [h] at hcn
        cases hcn
        rw [nameOccurs_value!_none rfl hz]
        exact .inr (.inl hdum0)
  rcases hy with ⟨cy, hfy, g, hg, hgp⟩ | hy | ⟨iv, hy⟩
  · obtain rfl : cy = ci0 := Option.some.inj (hfy.symm.trans hf0)
    by_cases hI : ∃ iv, cy = .inductInfo iv
    · obtain ⟨iv, rfl⟩ := hI
      exact hind iv rfl
    have hI' : ∀ iv, cy ≠ .inductInfo iv := fun iv h => hI ⟨iv, h⟩
    have hm0P : cy ∈ P := (findDecl_eq_some (hsub _ (findDecl_eq_some (l := decls) hf0).1)).1
    -- the names of the block of `cy` are in the set
    have hblk : ∀ {n : Name}, n ∈ cy.all → GoodAfter decls post n := fun {n} hn => by
      cases hcn : findConst decls n with
      | none => exact .inr (.inl hcn)
      | some cn =>
        exact .inl ⟨cn, hcn, g, (block_member hP hsub hpre hm0P hI' hthm0 hn hcn).1 ▸ hg, hgp⟩
    have hval : ∀ {cx : ConstantInfo}, cx ∈ P → cx.all = cy.all → IsThm cx = false →
        ∀ {v : Lean.Expr}, (declInfoOf view cfg cx).value? (allowOpaque := true) = some v →
        ∀ {z : Name}, nameOccurs z v = true → GoodAfter decls post z := fun hx hxa hxt v hv z hz => by
      rcases declInfoOf_value_after hP hpre hxt hx hsplit (hxa ▸ hg) hgp hv hz with h | h
      · exact hblk (hxa ▸ h)
      · exact goodAfter_of_mem hP hsub h
    have hval! : ∀ {cx : ConstantInfo}, cx ∈ P → cx.all = cy.all → IsThm cx = false →
        ∀ {z : Name}, nameOccurs z ((declInfoOf view cfg cx).value! (allowOpaque := true))
        = true → GoodAfter decls post z := fun {cx} hx hxa hxt z hz => by
      cases hvo : (declInfoOf view cfg cx).value? (allowOpaque := true) with
      | none =>
        rw [nameOccurs_value!_none hvo hz]
        exact .inr (.inl hdum0)
      | some v =>
        rw [value!_of_some hvo] at hz
        exact hval hx hxa hxt hvo hz
    rcases hcase with ⟨n, hn, hzn⟩ | ⟨v, hv, hz⟩ | hz | ⟨n, hn, ci'', hci'', hz⟩
    · rw [declInfoOf_all] at hn
      rw [hzn, remove_unsafe_rec_pure]
      exact hblk hn
    · exact hval hm0P rfl hthm0 hv hz
    · exact hval! hm0P rfl hthm0 hz
    · rw [declInfoOf_all] at hn
      obtain ⟨cn, hcn, rfl⟩ := declInfo_of_run (pc := ⟨decls, view⟩) hci''
      obtain ⟨h1, h2⟩ := block_member hP hsub hpre hm0P hI' hthm0 hn hcn
      exact hval! (findDecl_eq_some (hsub _ (findDecl_eq_some (l := decls) hcn).1)).1 h1 h2 hz
  · rw [hy] at hf0
    cases hf0
  · rw [hy] at hf0
    cases hf0
    exact hind iv rfl

theorem goodAfter_reaches (hP : ProgEnv P ζ E B) (hsub : SubEnv decls P)
    (hpre : PreDefsB E B view cfg P) (hadd : AxBranch ⟨decls, view⟩ cfg ``Nat.add)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {pre post : List ConstantInfo}
    (hsplit : P = pre ++ post) {y z : Name}
    (hr : Reaches ⟨decls, view⟩ cfg y z) (hy : GoodAfter decls post y) : GoodAfter decls post z := by
  induction hr with
  | refl => exact hy
  | step he _ ih => exact ih (goodAfter_edge hP hsub hpre hadd hdum0 hsplit hy he)

/-- **`c` is not `GoodAfter` the members of its block**: they stand before `post` (the names of the
program are distinct), it is declared, and it is no inductive. -/
theorem not_goodAfter_self (hP : ProgEnv P ζ E B) {pre post : List ConstantInfo}
    {ci : ConstantInfo} (hsplit : P = pre ++ post) (hpre : ∀ g ∈ ci.all, g ∈ pre.map (·.name)) {c : Name}
    (hci : findConst decls c = some ci) (hni : ∀ iv, ci ≠ .inductInfo iv) :
    ¬ GoodAfter decls post c := by
  rintro (⟨cy, h, g, hg, hgp⟩ | h | ⟨iv, h⟩)
  · have hnd := ProgEnv.fresh hP
    rw [hci] at h
    cases h
    rw [hsplit, List.map_append] at hnd
    exact (List.nodup_append.1 hnd).2.2 g (hpre g hg) g hgp rfl
  · rw [hci] at h
    cases h
  · rw [hci] at h
    cases h
    exact hni iv rfl

section
variable {Q : Lean.Expr → Prop}

/-- **No constant of a value reaches the constant**, from the program's order, if the constant is alone
in its block. -/
theorem hv_of_ordered (hG : CoreEnvM E B P decls view cfg)
    (hpre : PreDefsB E B view cfg P) (hadd : AxBranch ⟨decls, view⟩ cfg ``Nat.add)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) (hs : ∀ d, ci = .defnInfo d → d.all = [d.name])
    (hthm : IsThm ci = false) {v : Lean.Expr}
    (hv : ci.value? (allowOpaque := true) = some v) :
    ∀ d, nameOccurs d v = true → ¬ Reaches ⟨decls, view⟩ cfg d c := by
  intro d hd hr
  obtain ⟨hm, hn⟩ := findDecl_eq_some hci
  have hmP : ci ∈ P := (findDecl_eq_some (hG.sub _ hm)).1
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmP
  have hni : ∀ iv, ci ≠ .inductInfo iv := by
    rintro iv rfl
    cases hv
  have hsplit' : P = (pre ++ [ci]) ++ post := by rw [hsplit]; simp
  have hgood : GoodAfter decls post d := goodAfter_of_mem hG.prog hG.sub
    (ConstsIn.nameOccurs (ProgEnv.value_suffix hG.prog hv hthm pre post hsplit) hd)
  have hc := goodAfter_reaches hG.prog hG.sub hpre hadd hdum0 hsplit' hr hgood
  refine not_goodAfter_self hG.prog hsplit' (fun g hg => ?_) hci hni hc
  rw [ProgEnv.all_single hG.prog hmP hs hni,
    List.mem_singleton] at hg
  simp [hg]

/-- **No constant of a compiled pre-definition outside the block of the constant reaches the constant**,
from `PreDefsB` and the program's order. -/
theorem hp_of_ordered (hG : CoreEnvM E B P decls view cfg)
    (hpre : PreDefsB E B view cfg P) (hadd : AxBranch ⟨decls, view⟩ cfg ``Nat.add)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) {p : Lean.Expr} (hp : preDef? view cfg ci = some p) :
    ∀ d, nameOccurs d p = true → d ∉ ci.all → ¬ Reaches ⟨decls, view⟩ cfg d c := by
  intro d hd hdc hr
  obtain ⟨hm, hn⟩ := findDecl_eq_some hci
  have hmP : ci ∈ P := (findDecl_eq_some (hG.sub _ hm)).1
  have hni : ∀ iv, ci ≠ .inductInfo iv := by
    rintro iv rfl
    cases hp
  obtain ⟨-, -, P₁, P₀, hsplit, hmem, hcons, -⟩ := hpre.pre _ hmP _ hp
  have hgood : GoodAfter decls P₀ d := by
    rcases ConstsIn.nameOccurs hcons hd with h | h
    · exact absurd h hdc
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨hz1, hz2⟩ := findDecl_eq_some hz
      exact goodAfter_of_mem hG.prog hG.sub (hz2 ▸ List.mem_map_of_mem hz1)
  have hc := goodAfter_reaches hG.prog hG.sub hpre hadd hdum0 hsplit hr hgood
  refine not_goodAfter_self hG.prog hsplit (fun g hg => ?_) hci hni hc
  obtain ⟨dg, hdg, -⟩ := hmem g hg
  obtain ⟨h1, h2⟩ := findDecl_eq_some hdg
  exact h2 ▸ List.mem_map_of_mem h1

end

/-- An undeclared constant takes the axiom branch vacuously (`declInfo?` finds nothing). -/
theorem axBranch_of_none {pc : PureCtx} {d : Name} (h : findConst pc.decls d = none) :
    AxBranch pc cfg d := by
  intro ci ps ps' hr
  obtain ⟨cn, hcn, -⟩ := declInfo_of_run (cfg := cfg) ⟨ps, ps', hr⟩
  rw [h] at hcn
  cases hcn

/-- **`MutualSpecN` from `CoreEnvM`, the program's order and `RealisedAxV`**:
`mutualSpecN_of_noReachG` with the acyclicity from `hv_of_ordered` and `hp_of_ordered`. Open
premises: no declaration `_inhabitedExprDummy`, `hirr`,
`RealisedAxV`, the one-member blocks of the realised operations (`hall`), and that a case on
`Int` is a case on its constructors (`hint`). Counterpart: `erase_global_deps` (`MR E/ErasureFunction.v:1602`) with
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem mutualSpecN_of_ordered (hG : CoreEnvM E B P decls view cfg)
    {Q : Lean.Expr → Prop} (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hcs : casesInfo? decls c = none) (hcX : ¬ NatIntX c)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) :
    MutualSpecN E B view cfg decls (fuel + 1) c := by
  have hadd := axBranch_natIntX hrax hall (axBranch_of_none hdum0) ``Nat.add (.inl rfl)
  have hthm : IsThm ci = false := by
    cases ci with
    | thmInfo v => exact absurd hci (hnt v)
    | _ => rfl
  have hmP : ci ∈ P := (findDecl_eq_some (hG.sub _ (findDecl_eq_some hci).1)).1
  have hB := hM.pre.toB hG.prog
  exact mutualSpecN_of_noReachG hG hM hD ih hci hem hnt hcr hcs hcX hnat hirr hrax hall hint
    (axBranch_of_none hdum0)
    (fun v hv => hv_of_ordered hG hB hadd hdum0 hci (hM.pre.single_of hmP) hthm hv)
    (fun p hp d hd hdc => hp_of_ordered hG hB hadd hdum0 hci hp d hd
      (hM.pre.not_mem_all hmP hp (findDecl_eq_some hci).2 hdc))

end EraseProof.Machine.Iface6
