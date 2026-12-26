import EraseProof.Machine.Iface8.HMutCex
import EraseProof.Machine.Trav.M.Spec

/-!
# The oracle erases the spines of an inductive type

`visitConst` reaches a constant only on a term the oracle does not erase
(`Pure.isErasable … = .ok false`), and a spine `T a₁ … aₖ` of an inductive `T` whose type is
syntactically an arity (`arityShape`, which `PhaseIDecl` asks of every inductive of the closure) is
erased: `Pure.inferType` gives it a Π-telescope ending in a sort (`inferType_spine_arityS`), on
which `Pure.isArity` returns `true` (`isArity_arityS`).

* `ArityS`: a Π-telescope (through metadata) ending in a sort; `arityS_of_shape`,
  `arityS_instLevels`, `arityS_instantiate1'`;
* `whnf_arityS`, `isArity_arityS`, `inferType_spine_arityS`;
* `isErasable_ind`: the oracle does not answer `false` on such a spine; `isErasable_ind_of_core`:
  at every inductive of a closure with `CoreEnvM` (`PhaseIDecl` gives `arityShape`).

Hence a constant that `visitConst` reaches from a non-erasable spine is no inductive of the closure.

Counterpart: MetaRocq's `is_erasableb` on an arity (`MR E/ErasureFunction.v:894`): a term whose type is an
arity is erasable.
-/

open Lean Erasure EraseProof

namespace EraseProof.Machine.Iface8

/-- **A syntactic arity**: a Π-telescope, through metadata, ending in a sort. Counterpart: MetaRocq's
`isArity` (`MR P/PCUICArities.v`). -/
def ArityS : Lean.Expr → Prop
  | .sort _ => True
  | .forallE _ _ b _ => ArityS b
  | .mdata _ e => ArityS e
  | .bvar _ => False
  | .fvar _ => False
  | .mvar _ => False
  | .const _ _ => False
  | .app _ _ => False
  | .lam _ _ _ _ => False
  | .letE _ _ _ _ _ => False
  | .lit _ => False
  | .proj _ _ _ => False

theorem arityS_of_shape : ∀ {e : Lean.Expr} {p : Nat × Level}, arityShape e = some p → ArityS e
  | .sort _, _, _ => trivial
  | .forallE _ _ b _, p, h => by
    simp only [arityShape, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, -⟩ := h
    exact arityS_of_shape (e := b) hq
  | .mdata _ e, p, h => arityS_of_shape (e := e) (p := p) h
  | .bvar _, _, h => by simp [arityShape] at h
  | .fvar _, _, h => by simp [arityShape] at h
  | .mvar _, _, h => by simp [arityShape] at h
  | .const _ _, _, h => by simp [arityShape] at h
  | .app _ _, _, h => by simp [arityShape] at h
  | .lam _ _ _ _, _, h => by simp [arityShape] at h
  | .letE _ _ _ _ _, _, h => by simp [arityShape] at h
  | .lit _, _, h => by simp [arityShape] at h
  | .proj _ _ _, _, h => by simp [arityShape] at h

theorem arityS_instLevels {ps : List Name} {us : List Level} :
    ∀ {e : Lean.Expr}, ArityS e → ArityS (Pure.instLevels ps us e)
  | .sort _, _ => trivial
  | .forallE _ _ b _, h => arityS_instLevels (e := b) h
  | .mdata _ e, h => arityS_instLevels (e := e) h
  | .bvar _, h => h.elim
  | .fvar _, h => h.elim
  | .mvar _, h => h.elim
  | .const _ _, h => h.elim
  | .app _ _, h => h.elim
  | .lam _ _ _ _, h => h.elim
  | .letE _ _ _ _ _, h => h.elim
  | .lit _, h => h.elim
  | .proj _ _ _, h => h.elim

theorem arityS_instantiate1' {a : Lean.Expr} :
    ∀ {e : Lean.Expr} {d : Nat}, ArityS e → ArityS (e.instantiate1' a d)
  | .sort _, _, _ => trivial
  | .forallE _ _ b _, _, h => arityS_instantiate1' (e := b) h
  | .mdata _ e, _, h => arityS_instantiate1' (e := e) h
  | .bvar _, _, h => h.elim
  | .fvar _, _, h => h.elim
  | .mvar _, _, h => h.elim
  | .const _ _, _, h => h.elim
  | .app _ _, _, h => h.elim
  | .lam _ _ _ _, _, h => h.elim
  | .letE _ _ _ _ _, _, h => h.elim
  | .lit _, _, h => h.elim
  | .proj _ _ _, _, h => h.elim

/-- **`whnf` of a syntactic arity is a sort or a Π whose body is an arity.** Counterpart: none. -/
theorem whnf_arityS {cx : Pure.Ctx} {ls : List Local} :
    ∀ {f : Nat} {e w : Lean.Expr}, Pure.whnf cx f ls e = .ok w → ArityS e →
      (∃ u, w = .sort u) ∨ ∃ n t b bi, w = .forallE n t b bi ∧ ArityS b
  | 0, _, _, h, _ => by simp [Pure.whnf] at h
  | f + 1, .sort u, w, h, _ => by
    simp only [Pure.whnf] at h
    cases h
    exact .inl ⟨u, rfl⟩
  | f + 1, .forallE n t b bi, w, h, hb => by
    simp only [Pure.whnf] at h
    cases h
    exact .inr ⟨n, t, b, bi, rfl, hb⟩
  | f + 1, .mdata _ e, w, h, he => by
    simp only [Pure.whnf] at h
    exact whnf_arityS (f := f) h he
  | _ + 1, .bvar _, _, _, h => h.elim
  | _ + 1, .fvar _, _, _, h => h.elim
  | _ + 1, .mvar _, _, _, h => h.elim
  | _ + 1, .const _ _, _, _, h => h.elim
  | _ + 1, .app _ _, _, _, h => h.elim
  | _ + 1, .lam _ _ _ _, _, _, h => h.elim
  | _ + 1, .letE _ _ _ _ _, _, _, h => h.elim
  | _ + 1, .lit _, _, _, h => h.elim
  | _ + 1, .proj _ _ _, _, _, h => h.elim

/-- **`isArity` is `true` on a syntactic arity** (when it answers). Counterpart: none. -/
theorem isArity_arityS {cx : Pure.Ctx} {ls : List Local} :
    ∀ {f : Nat} {T : Lean.Expr} {b : Bool}, Pure.isArity cx f ls T = .ok b → ArityS T → b = true
  | 0, _, _, h, _ => by simp [Pure.isArity] at h
  | f + 1, T, b, h, hT => by
    unfold Pure.isArity at h
    rcases hw : Pure.whnf cx f ls T with e | w
    · rw [hw] at h; cases h
    · rw [hw] at h
      rcases whnf_arityS hw hT with ⟨u, rfl⟩ | ⟨n, t, B, bi, rfl, hB⟩
      · simp only [bind, Except.bind, pure, Except.pure] at h
        cases h
        rfl
      · simp only [bind, Except.bind] at h
        exact isArity_arityS (f := f) h hB

/-- The head of the oracle's spine is `getAppFn`. -/
theorem spine_fst : ∀ e : Lean.Expr, (Erasure.spine e).1 = e.getAppFn
  | .app f _ => by
    simp only [Erasure.spine, Lean.Expr.getAppFn]
    exact spine_fst f
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .mvar _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lam _ _ _ _ => rfl
  | .forallE _ _ _ _ => rfl
  | .letE _ _ _ _ _ => rfl
  | .lit _ => rfl
  | .mdata _ _ => rfl
  | .proj _ _ _ => rfl

/-- **`inferType` gives a spine of a constant with an arity type an arity.** Counterpart:
MetaRocq's `PCUICArities` (the type of an applied inductive type former is an arity). -/
theorem inferType_spine_arityS {cx : Pure.Ctx} {ls : List Local} {Γ : List Lean.Expr} {T : Name}
    {us : List Level} {ci : ConstantInfo} (hiv : findConst cx.decls T = some ci)
    (hT : ArityS ci.type) :
    ∀ {f : Nat} {e A : Lean.Expr}, e.getAppFn = .const T us → Pure.inferType cx f ls Γ e = .ok A →
      ArityS A
  | 0, _, _, _, h => by simp [Pure.inferType] at h
  | f + 1, .const c us', A, he, h => by
    simp only [Lean.Expr.getAppFn, Lean.Expr.const.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Pure.inferType, hiv] at h
    split at h
    · cases h
      exact arityS_instLevels hT
    · cases h
  | f + 1, .app g a, A, he, h => by
    simp only [Lean.Expr.getAppFn] at he
    simp only [Pure.inferType, bind, Except.bind] at h
    rcases hg : Pure.inferType cx f ls Γ g with e | Tg
    · simp only [hg] at h; cases h
    · simp only [hg] at h
      have hTg := inferType_spine_arityS hiv hT (f := f) he hg
      rcases hw : Pure.whnf cx f ls Tg with e | w
      · simp only [hw] at h; cases h
      · simp only [hw] at h
        rcases whnf_arityS hw hTg with ⟨u, rfl⟩ | ⟨n, t, B, bi, rfl, hB⟩
        · cases h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact arityS_instantiate1' hB
  | _ + 1, .bvar _, _, he, _ => by cases he
  | _ + 1, .fvar _, _, he, _ => by cases he
  | _ + 1, .mvar _, _, he, _ => by cases he
  | _ + 1, .sort _, _, he, _ => by cases he
  | _ + 1, .lam _ _ _ _, _, he, _ => by cases he
  | _ + 1, .forallE _ _ _ _, _, he, _ => by cases he
  | _ + 1, .letE _ _ _ _ _, _, he, _ => by cases he
  | _ + 1, .lit _, _, he, _ => by cases he
  | _ + 1, .mdata _ _, _, he, _ => by cases he
  | _ + 1, .proj _ _ _, _, he, _ => by cases he

/-- **The oracle does not answer `false` on a spine of a constant whose type is an arity**
(`PhaseIDecl` asks `arityShape` of every inductive of the closure). Counterpart: MetaRocq's `is_erasableb`
(`MR E/ErasureFunction.v:894`) on a term whose type is an arity. -/
theorem isErasable_arity {cx : Pure.Ctx} {fuel : Nat} {ls : List Local} {e : Lean.Expr} {T : Name}
    {us : List Level} {ci : ConstantInfo} (h : Pure.isErasable cx fuel ls e = .ok false)
    (he : e.getAppFn = .const T us) (hci : findConst cx.decls T = some ci)
    {p : Nat × Level} (hsh : arityShape ci.type = some p) : False := by
  have hT := arityS_of_shape hsh
  unfold Pure.isErasable at h
  have hsp : (Erasure.spine e).1 = .const T us := by rw [spine_fst]; exact he
  obtain ⟨args, hsp'⟩ : ∃ args, Erasure.spine e = (.const T us, args) := ⟨(Erasure.spine e).2, by
    rw [← hsp]⟩
  rw [hsp'] at h
  simp only [hci, bind, Except.bind] at h
  cases ci with
  | thmInfo _ => cases h
  | _ =>
    rcases hA : Pure.inferType cx fuel ls List.nil e with err | A
    · simp only [hA] at h; cases h
    · simp only [hA] at h
      have hAr := inferType_spine_arityS hci hT he hA
      rcases hb : Pure.isArity cx fuel ls A with err | b
      · simp only [hb] at h; cases h
      · rw [isArity_arityS hb hAr] at hb
        simp only [hb] at h
        cases h

/-- **The oracle does not answer `false` on a spine of an inductive whose type is an arity.**
Counterpart: MetaRocq's `is_erasableb` (`MR E/ErasureFunction.v:894`). -/
theorem isErasable_ind {cx : Pure.Ctx} {fuel : Nat} {ls : List Local} {e : Lean.Expr} {T : Name}
    {us : List Level} {iv : InductiveVal} (h : Pure.isErasable cx fuel ls e = .ok false)
    (he : e.getAppFn = .const T us) (hiv : findConst cx.decls T = some (.inductInfo iv))
    {p : Nat × Level} (hsh : arityShape iv.type = some p) : False :=
  isErasable_arity h he hiv hsh

/-- **At every inductive of a closure with `CoreEnvM` the oracle does not answer `false` on its
spines** (`PhaseIDecl` of the closure gives the arity of the inductive's type). Counterpart:
MetaRocq's `is_erasableb` (`MR E/ErasureFunction.v:894`). -/
theorem isErasable_ind_of_core {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (hG : EraseProof.Machine.Trav.M.CoreEnvM E B P decls view cfg) {fuel : Nat} {ls : List Local}
    {e : Lean.Expr} {T : Name} {us : List Level} {iv : InductiveVal}
    (h : Pure.isErasable ⟨decls⟩ fuel ls e = .ok false) (he : e.getAppFn = .const T us)
    (hiv : findConst decls T = some (.inductInfo iv)) : False := by
  have hmem : ConstantInfo.inductInfo iv ∈ decls := List.mem_of_find?_eq_some hiv
  obtain ⟨-, -, ⟨n, u, hsh, -⟩, -⟩ := hG.phase _ hmem
  exact isErasable_ind (cx := ⟨decls⟩) h he hiv hsh

end EraseProof.Machine.Iface8
