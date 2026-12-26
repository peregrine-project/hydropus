import EraseProof.Machine.Iface6.PreScope

/-!
# No constant of a value reaches the constant itself

`DepEdge` is the dependency relation between constants. This file proves that no constant in the
value of a constant `c` reaches `c` through `DepEdge` (`hv_of_ordered`), and the same for the
constants other than `c` in the compiled pre-definition of `c` (`hp_of_ordered`).
The program `P` lists each declaration before the declarations its value mentions
(`ProgEnv.value_suffix`, for every value but a theorem's; `PreDefsOK` for a compiled pre-definition, which may mention the constant itself). The edges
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

/-- **A declaration of the program other than an inductive has a block of one member** (the
`all = [name]` premises of `ProgEnv`'s constructors; `ConstantInfo.all` of the other kinds). -/
theorem ProgEnv.all_single (h : ProgEnv P ζ E B) {ci : ConstantInfo} (hci : ci ∈ P)
    (hk : ∀ iv, ci ≠ .inductInfo iv) : ci.all = [ci.name] := by
  induction h with
  | nil => cases hci
  | «axiom» _ _ _ _ _ ih =>
    rcases List.mem_cons.1 hci with rfl | hci
    · rfl
    · exact ih hci
  | defn _ _ _ _ hall _ _ ih =>
    rcases List.mem_cons.1 hci with rfl | hci
    · exact hall
    · exact ih hci
  | thm _ _ _ hall _ _ _ ih =>
    rcases List.mem_cons.1 hci with rfl | hci
    · exact hall
    · exact ih hci
  | «opaque» _ _ _ _ hall _ _ _ ih =>
    rcases List.mem_cons.1 hci with rfl | hci
    · exact hall
    · exact ih hci
  | induct _ _ _ _ _ _ _ ih =>
    rcases List.mem_append.1 hci with hci | hci
    · rcases IndBlock.mem_decls hci with ⟨s, hs⟩ | ⟨s, k, hs⟩ | ⟨s, hs⟩ <;> subst hs <;>
        first | rfl | exact absurd rfl (hk _)
    · exact ih hci
  | quot _ _ _ _ _ _ _ ih =>
    rcases List.mem_append.1 hci with hci | hci
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hci
      rfl
    · exact ih hci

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

/-- **The value that `declInfo?` returns for a declaration of the program other than a theorem mentions
only the declaration itself or later declarations** (`ProgEnv.value_suffix` for a value,
`PreDefsOK` for a compiled pre-definition). -/
theorem declInfoOf_value_after (hP : ProgEnv P ζ E B) (hpre : PreDefsOK E B view cfg P)
    {pre post : List ConstantInfo} {ci : ConstantInfo} (hthm : IsThm ci = false)
    (hsplit : P = pre ++ ci :: post) {v : Lean.Expr}
    (hv : (declInfoOf view cfg ci).value? (allowOpaque := true) = some v) {d : Name}
    (hd : nameOccurs d v = true) : d = ci.name ∨ d ∈ post.map (·.name) := by
  have hsuf : ∀ {v : Lean.Expr}, ci.value? (allowOpaque := true) = some v → IsThm ci = false →
      nameOccurs d v = true → d = ci.name ∨ d ∈ post.map (·.name) := fun hv hthm hd =>
    .inr (ConstsIn.nameOccurs (ProgEnv.value_suffix hP hv hthm pre post hsplit) hd)
  cases ci with
  | defnInfo dv =>
    cases hp : preDef? view cfg (.defnInfo dv) with
    | some p =>
      simp only [declInfoOf, hp, ConstantInfo.value?] at hv
      cases hv
      obtain ⟨hcons, -⟩ := hpre _ _ _ _ hsplit hp
      rcases ConstsIn.nameOccurs hcons hd with h | h
      · exact .inl h
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
        obtain ⟨hz1, hz2⟩ := findDecl_eq_some hz
        exact .inr (hz2 ▸ List.mem_map_of_mem hz1)
    | none =>
      simp only [declInfoOf, hp] at hv
      exact hsuf hv rfl hd
  | thmInfo t => cases hthm
  | opaqueInfo o =>
    simp only [declInfoOf] at hv
    exact hsuf hv rfl hd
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

/-- **The names after `ci` in the program, undeclared names and inductives**: no edge of
`DepEdge` leaves this set (`goodAfter_edge`). -/
def GoodAfter (decls post : List ConstantInfo) (y : Name) : Prop :=
  y ∈ post.map (·.name) ∨ findConst decls y = none ∨ ∃ iv, findConst decls y = some (.inductInfo iv)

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

/-- **No edge leaves `GoodAfter`**: from a declaration after `ci`, the edges lead to itself or to
later declarations (`declInfoOf_value_after`), or to the constant of `default : Expr` (a value!
of a declaration without value), which the closure does not declare (`hdum0`); from an
inductive, to the inductives of its block; no edge leaves a theorem (`hadd` for `Nat.add`). -/
theorem goodAfter_edge (hP : ProgEnv P ζ E B) (hsub : SubEnv decls P)
    (hpre : PreDefsOK E B view cfg P) (hadd : AxBranch ⟨decls, view⟩ cfg ``Nat.add)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {pre post : List ConstantInfo}
    {ci : ConstantInfo} (hsplit : P = pre ++ ci :: post) {y z : Name}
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
  rcases hy with hy | hy | ⟨iv, hy⟩
  · by_cases hI : ∃ iv, ci0 = .inductInfo iv
    · obtain ⟨iv, rfl⟩ := hI
      exact hind iv rfl
    have hI' : ∀ iv, ci0 ≠ .inductInfo iv := fun iv h => hI ⟨iv, h⟩
    obtain ⟨hm0, hn0⟩ := findDecl_eq_some (l := decls) hf0
    have hm0P : ci0 ∈ P := (findDecl_eq_some (hsub _ hm0)).1
    obtain ⟨cy, hcy, hcyn⟩ := List.mem_map.1 hy
    have hnd := ProgEnv.fresh hP
    have hcyP : cy ∈ P := by
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hcy)
    have heq : cy = ci0 := List.inj_on_of_nodup_map hnd hcyP hm0P (hcyn.trans hn0.symm)
    subst heq
    obtain ⟨mid, posty, hpost⟩ := List.append_of_mem hcy
    have hsplit' : P = (pre ++ ci :: mid) ++ cy :: posty := by rw [hsplit, hpost]; simp
    have hin : ∀ d, d ∈ posty.map (·.name) → d ∈ post.map (·.name) := fun d h => by
      rw [hpost]
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      exact .inr (.inr h)
    have hval : ∀ {v : Lean.Expr}, (declInfoOf view cfg cy).value? (allowOpaque := true) = some v →
        ∀ {z : Name}, nameOccurs z v = true → GoodAfter decls post z := fun hv z hz => by
      rcases declInfoOf_value_after hP hpre hthm0 hsplit' hv hz with h | h
      · rw [h, hn0]
        exact .inl hy
      · exact .inl (hin _ h)
    have hval! : ∀ {z : Name}, nameOccurs z ((declInfoOf view cfg cy).value! (allowOpaque := true))
        = true → GoodAfter decls post z := fun hz => by
      cases hvo : (declInfoOf view cfg cy).value? (allowOpaque := true) with
      | none =>
        rw [nameOccurs_value!_none hvo hz]
        exact .inr (.inl hdum0)
      | some v =>
        rw [value!_of_some hvo] at hz
        exact hval hvo hz
    have hall := ProgEnv.all_single hP hm0P hI'
    rcases hcase with ⟨n, hn, hzn⟩ | ⟨v, hv, hz⟩ | hz | ⟨n, hn, ci'', hci'', hz⟩
    · rw [declInfoOf_all, hall, List.mem_singleton] at hn
      rw [hzn, remove_unsafe_rec_pure, hn, hn0]
      exact .inl hy
    · exact hval hv hz
    · exact hval! hz
    · rw [declInfoOf_all, hall, List.mem_singleton] at hn
      subst hn
      obtain ⟨cn, hcn, rfl⟩ := declInfo_of_run (pc := ⟨decls, view⟩) hci''
      have hf0' : findConst decls cy.name = some cy := by rw [hn0]; exact hf0
      rw [hcn] at hf0'
      cases hf0'
      exact hval! hz
  · rw [hy] at hf0
    cases hf0
  · rw [hy] at hf0
    cases hf0
    exact hind iv rfl

theorem goodAfter_reaches (hP : ProgEnv P ζ E B) (hsub : SubEnv decls P)
    (hpre : PreDefsOK E B view cfg P) (hadd : AxBranch ⟨decls, view⟩ cfg ``Nat.add)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {pre post : List ConstantInfo}
    {ci : ConstantInfo} (hsplit : P = pre ++ ci :: post) {y z : Name}
    (hr : Reaches ⟨decls, view⟩ cfg y z) (hy : GoodAfter decls post y) : GoodAfter decls post z := by
  induction hr with
  | refl => exact hy
  | step he _ ih => exact ih (goodAfter_edge hP hsub hpre hadd hdum0 hsplit hy he)

/-- **`c` is not `GoodAfter` itself**: it is no later declaration than itself (the names of the
program are distinct), it is declared, and it is no inductive. -/
theorem not_goodAfter_self (hP : ProgEnv P ζ E B) {pre post : List ConstantInfo}
    {ci : ConstantInfo} (hsplit : P = pre ++ ci :: post)
    (hci : findConst decls ci.name = some ci) (hni : ∀ iv, ci ≠ .inductInfo iv) :
    ¬ GoodAfter decls post ci.name := by
  rintro (h | h | ⟨iv, h⟩)
  · have hnd := ProgEnv.fresh hP
    rw [hsplit, List.map_append, List.map_cons] at hnd
    have := (List.nodup_append.1 hnd).2.1
    rw [List.nodup_cons] at this
    exact this.1 h
  · rw [hci] at h
    cases h
  · rw [hci] at h
    cases h
    exact hni iv rfl

section
variable {Q : Lean.Expr → Prop}

/-- **No constant of a value reaches the constant**, from the program's order. -/
theorem hv_of_ordered (hG : CoreEnvM E B P decls view cfg)
    (hpre : PreDefsOK E B view cfg P) (hadd : AxBranch ⟨decls, view⟩ cfg ``Nat.add)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) (hthm : IsThm ci = false) {v : Lean.Expr}
    (hv : ci.value? (allowOpaque := true) = some v) :
    ∀ d, nameOccurs d v = true → ¬ Reaches ⟨decls, view⟩ cfg d c := by
  intro d hd hr
  obtain ⟨hm, hn⟩ := findDecl_eq_some hci
  have hmP : ci ∈ P := (findDecl_eq_some (hG.sub _ hm)).1
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmP
  have hni : ∀ iv, ci ≠ .inductInfo iv := by
    rintro iv rfl
    cases hv
  have hgood : GoodAfter decls post d :=
    .inl (ConstsIn.nameOccurs (ProgEnv.value_suffix hG.prog hv hthm pre post hsplit) hd)
  have hc := goodAfter_reaches hG.prog hG.sub hpre hadd hdum0 hsplit hr hgood
  rw [← hn] at hc
  exact not_goodAfter_self hG.prog hsplit (by rw [← hn] at hci; exact hci) hni hc

/-- **No constant of a compiled pre-definition other than the constant reaches the constant**,
from `PreDefsOK` and the program's order. -/
theorem hp_of_ordered (hG : CoreEnvM E B P decls view cfg)
    (hpre : PreDefsOK E B view cfg P) (hadd : AxBranch ⟨decls, view⟩ cfg ``Nat.add)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) {p : Lean.Expr} (hp : preDef? view cfg ci = some p) :
    ∀ d, nameOccurs d p = true → d ≠ c → ¬ Reaches ⟨decls, view⟩ cfg d c := by
  intro d hd hdc hr
  obtain ⟨hm, hn⟩ := findDecl_eq_some hci
  have hmP : ci ∈ P := (findDecl_eq_some (hG.sub _ hm)).1
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmP
  have hni : ∀ iv, ci ≠ .inductInfo iv := by
    rintro iv rfl
    cases hp
  obtain ⟨hcons, -⟩ := hpre _ _ _ _ hsplit hp
  have hgood : GoodAfter decls post d := by
    rcases ConstsIn.nameOccurs hcons hd with h | h
    · exact absurd (h.trans hn) hdc
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨hz1, hz2⟩ := findDecl_eq_some hz
      exact .inl (hz2 ▸ List.mem_map_of_mem hz1)
  have hc := goodAfter_reaches hG.prog hG.sub hpre hadd hdum0 hsplit hr hgood
  rw [← hn] at hc
  exact not_goodAfter_self hG.prog hsplit (by rw [← hn] at hci; exact hci) hni hc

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
`RealisedAxV`, the one-member blocks of the realised operations (`hall`), and the axiom branch of
`Int.neg` (`hint`). Counterpart: `erase_global_deps` (`MR E/ErasureFunction.v:1602`) with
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
    (hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) :
    MutualSpecN E B view cfg decls (fuel + 1) c := by
  have hadd := axBranch_natIntX hrax hall hint (axBranch_of_none hdum0) ``Nat.add (.inl rfl)
  have hthm : IsThm ci = false := by
    cases ci with
    | thmInfo v => exact absurd hci (hnt v)
    | _ => rfl
  exact mutualSpecN_of_noReachG hG hM hD ih hci hem hnt hcr hcs hcX hnat hirr hrax hall hint
    (axBranch_of_none hdum0) (fun v hv => hv_of_ordered hG hM.pre hadd hdum0 hci hthm hv)
    (fun p hp => hp_of_ordered hG hM.pre hadd hdum0 hci hp)

end EraseProof.Machine.Iface6
