import NaturalModel.Er.Gen.ErV
import EraseProof.Bridge.CasesWhred

/-!
# The state of a walk below a recursive definition

`Rc`: a recursive definition with a structural measure: its constant, the context of its arguments, and the argument
on which the recursion runs. The first variable of the scope stands for the definition and has the mark `Rc.mark cur`,
where `cur` are the arguments of the current call (`SelfOK`).

`FactOK f`: the guards of the matches say the fact `f`, an equation between a variable and a constructor at variables.
`TagOK` is `BaseOK` with the fact.

`BaseOK g T`: the term `T` has the tag `g`: it is the argument on which the recursion runs, or it is structurally
smaller. The definition `Rc.Sm` speaks of all typed substitutions, so that it is kept under weakening by definition.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4

variable {ζ : Sigs} {E : Env ζ}

/-- More guards. -/
theorem SubT.mono {n : Nat} {Γ : Ctx ζ 0 0 n} {G G' : Guards ζ n} (hG : ∀ p ∈ G, p ∈ G') {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n} {x y : IxTm ζ ι n}
    (h : SubT E Γ G η ls ps x y) : SubT E Γ G' η ls ps x y := by
  induction h with
  | step c fds recFds f ts T l h1 h2 h3 h4 h5 h6 h7 =>
    exact .step c fds recFds f ts T l h1 h2 h3 (h4.mono hG) h5 h6 fun i => (h7 i).mono hG
  | conv h1 h2 _ ih => exact .conv (fun i => (h1 i).mono hG) (h2.mono hG) ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- **A block of recursive definitions with a structural measure.** `Ns` members; the member `i` is the constant `η i` at
the level arguments `lsf`; `Δ i`: the context of its `K i` arguments; the argument `j i` has the type
`ind ηi (s i) ls (par i) (ix i)`, in one inductive block `ηi`. `o`: the member whose body a walk goes through. The data of a
number `i ≥ Ns` have no meaning. `wf`: a measure by a relation, in place of the structural one. -/
structure Rc (ζ : Sigs) where
  {nl : Nat}
  Ns : Nat
  o : Nat
  η : Nat → Head ζ (.const .def nl)
  lsf : Fin nl → Level 0
  K : Nat → Nat
  Δ : (i : Nat) → Ctx ζ 0 0 (0 + K i)
  {ι : IndSig}
  ηi : Head ζ (.inductive ι)
  s : Nat → Fin ι.nsorts
  ls : Fin ι.nlevels → Level 0
  par : (i : Nat) → Fin ι.nparams → Expr ζ 0 (0 + K i)
  ix : (i : Nat) → Fin (ι.nindices (s i)) → Expr ζ 0 (0 + K i)
  j : (i : Nat) → Fin (K i)
  wf : Option (WfLab ζ) := none

namespace Rc

/-- The measure. -/
def lab (r : Rc ζ) : Lab ζ :=
  match r.wf with
  | none => .str { η := r.ηi, ls := r.ls, k := fun i => 0 + r.K i, Θ := r.Δ, so := r.s,
                   par := r.par, ix := r.ix, maj := fun i => .var (Fin.natAdd 0 (r.j i)) }
  | some l => .wf l

/-- The mark of the member `i`, where the current call, of the member `o`, has the arguments `cur`. -/
def mark (r : Rc ζ) (i : Nat) {n : Nat} (cur : Subst ζ 0 (0 + r.K r.o) n) : Mark ζ (Lab ζ) n :=
  ⟨r.lab, i, r.K i, List.nil, r.o, List.ofFn fun a : Fin (r.K r.o) => cur (Fin.natAdd 0 a)⟩

theorem ofFn_zero_add {α : Type} {K : Nat} (f : Fin (0 + K) → α) :
    List.ofFn f = List.ofFn fun a : Fin K => f (Fin.natAdd 0 a) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn]
  congr 1
  exact Fin.ext (by simp)

theorem mark_over (r : Rc ζ) (i : Nat) {n n' : Nat} (cur : Subst ζ 0 (0 + r.K r.o) n) (w : Expr ζ 0 n → Expr ζ 0 n') :
    (r.mark i cur).over w = r.mark i fun a => w (cur a) := by
  simp [mark, Mark.over, List.map_ofFn, Function.comp_def]

theorem mark_inj {r : Rc ζ} {i i' n : Nat} {cur cur' : Subst ζ 0 (0 + r.K r.o) n} (h : r.mark i cur = r.mark i' cur') :
    cur = cur' := by
  have h1 : List.ofFn cur = List.ofFn cur' := by
    rw [ofFn_zero_add, ofFn_zero_add]; exact congrArg Mark.cur h
  exact List.ofFn_injective h1

/-- What is static in a member of a block of recursive definitions. -/
structure MemOK (E : Env ζ) (r : Rc ζ) (i : Nat) : Prop where
  ctx : E[r.Δ i] ⊢ ok
  type : ∃ T, E[.nil] ⊢ .const (r.η i) r.lsf : (r.Δ i).pi T
  arg : E[r.Δ i] ⊢ .var (Fin.natAdd 0 (r.j i)) : .ind r.ηi (r.s i) r.ls (r.par i) (r.ix i)

/-- What is static in a block of recursive definitions. -/
structure OK (E : Env ζ) (r : Rc ζ) : Prop where
  cur : r.o < r.Ns
  mem : ∀ i, i < r.Ns → r.MemOK E i

/-- The term `T` has the tag, at the arguments `cur` of the current call. A smaller term may have another type of the
inductive block. -/
def Sm₀ (E : Env ζ) (r : Rc ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) (cur : Subst ζ 0 (0 + r.K r.o) n) (T : Expr ζ 0 n) :
    Tag → Prop
  | .no => True
  | .top => ∃ is, (E[Γ] ⊢ T : .ind r.ηi (r.s r.o) r.ls (fun p => (r.par r.o p).subst cur) is) ∧
      (∀ i, CvG E Γ G (is i) ((r.ix r.o i).subst cur)) ∧ CvG E Γ G T (cur (Fin.natAdd 0 (r.j r.o)))
  | .lt => ∃ s is, (E[Γ] ⊢ T : .ind r.ηi s r.ls (fun p => (r.par r.o p).subst cur) is) ∧
      SubT E Γ G r.ηi r.ls (fun p => (r.par r.o p).subst cur) (⟨s, is⟩, T)
        (⟨r.s r.o, fun i => (r.ix r.o i).subst cur⟩, cur (Fin.natAdd 0 (r.j r.o)))

/-- The term `T` has the tag, and keeps it under typed substitutions and more guards. -/
def Sm (E : Env ζ) (r : Rc ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) (cur : Subst ζ 0 (0 + r.K r.o) n) (g : Tag)
    (T : Expr ζ 0 n) : Prop :=
  ∀ (p : Nat) (Δ : Ctx ζ 0 0 p) (τ : Subst ζ 0 n p) (G' : Guards ζ p), E[Δ] ⊢ ok → SubstWF E Γ Δ τ →
    (∀ q ∈ G, (q.1.subst τ, q.2.subst τ) ∈ G') → r.Sm₀ E Δ G' (fun a => (cur a).subst τ) (T.subst τ) g

theorem Sm.sub {r : Rc ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {cur : Subst ζ 0 (0 + r.K r.o) n} {g : Tag}
    {T : Expr ζ 0 n} (h : r.Sm E Γ G cur g T) {p : Nat} {Δ : Ctx ζ 0 0 p} {τ : Subst ζ 0 n p} {G' : Guards ζ p}
    (hτ : SubstWF E Γ Δ τ) (hG : ∀ q ∈ G, (q.1.subst τ, q.2.subst τ) ∈ G') :
    r.Sm E Δ G' (fun a => (cur a).subst τ) g (T.subst τ) := by
  intro p' Δ' τ' G'' hΔ' hτ' hG'
  have hc : SubstWF E Γ Δ' (fun v => (τ v).subst τ') := fun v => by
    have := (hτ v).substitution hτ'; rwa [Expr.subst_subst] at this
  have := h _ _ _ G'' hΔ' hc (fun q hq => by
    have := hG' _ (hG q hq); simp only [Expr.subst_subst] at this; exact this)
  simp only [Expr.subst_subst]
  exact this

theorem Sm.here {r : Rc ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {G : Guards ζ n} {cur : Subst ζ 0 (0 + r.K r.o) n}
    {g : Tag} {T : Expr ζ 0 n} (h : r.Sm E Γ G cur g T) : r.Sm₀ E Γ G cur T g := by
  have := h _ _ Subst.id G hΓ (SubstWF.id hΓ) (fun q hq => by simpa only [Expr.subst_id] using hq)
  simpa only [Expr.subst_id] using this

end Rc

/-! ## The scope -/

variable {m n : Nat}

/-- **The first variables of the scope stand for the recursive definitions**, and the next ones for the arguments of the current
call. -/
def SelfOK (E : Env ζ) (R : Option (Rc ζ)) (C : Cx ζ (Lab ζ) m n) : Prop :=
  ∀ r, R = some r → ∃ cur : Subst ζ 0 (0 + r.K r.o) n, SubstWF E (r.Δ r.o) C.Γ cur ∧
    (∀ i, i < r.Ns → ∃ v : Fin m, v.val = i ∧ C.mk v = some (r.mark i cur) ∧ C.s v = .const (r.η i) r.lsf) ∧
    ∀ a : Fin (r.K r.o), ∃ v : Fin m, v.val = r.Ns + a.val ∧ C.s v = cur (Fin.natAdd 0 a)

/-- **The term `T` has the tag `g`** in the context `C`. -/
def BaseOK (E : Env ζ) (R : Option (Rc ζ)) (C : Cx ζ (Lab ζ) m n) (g : Tag) (T : Expr ζ 0 n) : Prop :=
  g = .no ∨ ∃ r, R = some r ∧ ∃ (v : Fin m) (cur : Subst ζ 0 (0 + r.K r.o) n), v.val = 0 ∧
    C.mk v = some (r.mark 0 cur) ∧ r.Sm E C.Γ C.eqs cur g T

variable {R : Option (Rc ζ)} {C : Cx ζ (Lab ζ) m n}

theorem SelfOK.none (C : Cx ζ (Lab ζ) m n) : SelfOK E Option.none C := fun _ h => by cases h

theorem SelfOK.letv (h : SelfOK E R C) (t : Expr ζ 0 n) : SelfOK E R (C.letv t) := fun r hr => by
  obtain ⟨cur, hc, h, ha⟩ := h r hr
  refine ⟨cur, hc, fun i hi => ?_, fun a => ?_⟩
  · obtain ⟨v, hv, hm, hs⟩ := h i hi
    exact ⟨v.castSucc, hv, (Fin.snoc_castSucc (α := fun _ => Option (Mark ζ (Lab ζ) n)) _ _ _).trans hm,
      (Subst.extend_castSucc ..).trans hs⟩
  · obtain ⟨v, hv, hs⟩ := ha a
    exact ⟨v.castSucc, hv, (Subst.extend_castSucc ..).trans hs⟩

theorem BaseOK.letv {g : Tag} {T : Expr ζ 0 n} (h : BaseOK E R C g T) (t : Expr ζ 0 n) : BaseOK E R (C.letv t) g T := by
  rcases h with h | ⟨r, hr, v, cur, hv, hm, hs⟩
  · exact .inl h
  · exact .inr ⟨r, hr, v.castSucc, cur, hv,
      (Fin.snoc_castSucc (α := fun _ => Option (Mark ζ (Lab ζ) n)) _ _ _).trans hm, hs⟩

theorem ext_mk (C : Cx ζ (Lab ζ) m n) (t : Expr ζ 0 n) (v : Fin m) :
    (C.ext t).mk v.castSucc = (C.mk v).map fun μ => μ.over Expr.wk := by simp [Cx.ext]

theorem SelfOK.ext (h : SelfOK E R C) (hΓ : E[C.Γ] ⊢ ok) (t : Expr ζ 0 n) : SelfOK E R (C.ext t) := fun r hr => by
  obtain ⟨cur, hc, h, ha⟩ := h r hr
  refine ⟨fun a => (cur a).wk, fun a => ?_, fun i hi => ?_, fun a => ?_⟩
  · have := (hc a).substitution (SubstWF.wk t hΓ)
    rw [Expr.subst_subst] at this
    rwa [Expr.subst_wk, show Subst.comp cur Subst.wk = fun a => (cur a).wk from
      funext fun a => Expr.subst_wk (cur a)] at this
  · obtain ⟨v, hv, hm, hs⟩ := h i hi
    refine ⟨v.castSucc, hv, ?_, ?_⟩
    · rw [ext_mk, hm, Option.map_some, Rc.mark_over]
    · show C.s.lift v.castSucc = _
      rw [Subst.lift_castSucc, hs]; rfl
  · obtain ⟨v, hv, hs⟩ := ha a
    refine ⟨v.castSucc, hv, ?_⟩
    show C.s.lift v.castSucc = _
    rw [Subst.lift_castSucc, hs]

theorem BaseOK.ext {g : Tag} {T : Expr ζ 0 n} (h : BaseOK E R C g T) (hΓ : E[C.Γ] ⊢ ok) (t : Expr ζ 0 n) :
    BaseOK E R (C.ext t) g T.wk := by
  rcases h with h | ⟨r, hr, v, cur, hv, hm, hs⟩
  · exact .inl h
  · refine .inr ⟨r, hr, v.castSucc, fun a => (cur a).wk, hv, ?_, ?_⟩
    · rw [ext_mk, hm, Option.map_some, Rc.mark_over]
    · have := hs.sub (G' := (C.ext t).eqs) (SubstWF.wk t hΓ) fun q hq => by
        rw [Expr.subst_wk, Expr.subst_wk]
        exact List.mem_map.2 ⟨q, hq, rfl⟩
      simp only [Expr.subst_wk] at this
      exact this

/-! ## What the matches say -/

theorem fieldsPerm_map {α β : Type} (f : α → β) {nf nr : Nat} {o : List Nat} {fs : List α} {fds : Fin nf → α}
    {recFds : Fin nr → α} (h : CasesWhred.FieldsPerm o fs fds recFds) :
    CasesWhred.FieldsPerm o (fs.map f) (fun a => f (fds a)) fun a => f (recFds a) := by
  intro a
  obtain ⟨j, x, h1, h2, h3⟩ := h a
  refine ⟨j, f x, h1, by rw [List.getElem?_map, h2]; rfl, ?_⟩
  rw [← h3]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]

/-- **The fact holds**: the guards of the context say that the variable at the position `f.y` is equal to the constructor
`f.c` at the variables of the positions from `f.q` on. -/
def FactOK (E : Env ζ) (B : Binds ζ) {L : Type} (C : Cx ζ L m n) (f : Fact) : Prop :=
  ∃ (vy : Fin m) (ι : IndSig) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (o : List Nat)
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) (is : Fin (ι.nindices s) → Expr ζ 0 n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n) (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n)
    (zs : List (Expr ζ 0 n)), vy.val = f.y ∧ B f.c = some (.ctor η s c o) ∧ (E[C.Γ] ⊢ C.s vy : .ind η s ls ps is) ∧
      Typed E C.Γ (.ctor η s c ls ps fds recFds) ∧ CvG E C.Γ C.eqs (C.s vy) (.ctor η s c ls ps fds recFds) ∧
      zs.length = f.n ∧ (∀ i z, zs[i]? = some z → ∃ v : Fin m, v.val = f.q + i ∧ C.s v = z) ∧
      CasesWhred.FieldsPerm o zs fds recFds

/-- **What is known of a variable with the value `T`.** -/
def TagOK (E : Env ζ) (B : Binds ζ) (R : Option (Rc ζ)) (C : Cx ζ (Lab ζ) m n) (g : SlotTag) (T : Expr ζ 0 n) : Prop :=
  BaseOK E R C g.tag T ∧ ∀ f, g.fact = some f → FactOK E B C f

variable {B : Binds ζ}

theorem TagOK.base {g : Tag} {T : Expr ζ 0 n} (h : BaseOK E R C g T) : TagOK E B R C ⟨g, none⟩ T :=
  ⟨h, fun _ h => by cases h⟩

theorem FactOK.letv {f : Fact} (h : FactOK E B C f) (t : Expr ζ 0 n) : FactOK E B (C.letv t) f := by
  obtain ⟨vy, ι, η, s, c, o, ls, ps, is, fds, recFds, zs, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have e : (C.letv t).s vy.castSucc = C.s vy := Subst.extend_castSucc ..
  refine ⟨vy.castSucc, ι, η, s, c, o, ls, ps, is, fds, recFds, zs, h1, h2, e ▸ h3, h4, ?_, h6, fun i z hz => ?_, h8⟩
  · rw [e]; exact h5
  · obtain ⟨v, hv, hs⟩ := h7 i z hz
    exact ⟨v.castSucc, hv, (Subst.extend_castSucc ..).trans hs⟩

/-- The fact in a context that extends `C` along the substitution `σ`. -/
theorem FactOK.sub {f : Fact} (h : FactOK E B C f) {m' n' : Nat} {C' : Cx ζ (Lab ζ) m' n'} {σ : Subst ζ 0 n n'}
    (hσ : SubstWF E C.Γ C'.Γ σ) (hG : ∀ q ∈ C.eqs, (q.1.subst σ, q.2.subst σ) ∈ C'.eqs)
    (hs : ∀ v : Fin m, ∃ v' : Fin m', v'.val = v.val ∧ C'.s v' = (C.s v).subst σ) : FactOK E B C' f := by
  obtain ⟨vy, ι, η, s, c, o, ls, ps, is, fds, recFds, zs, h1, h2, h3, ⟨T, h4⟩, h5, h6, h7, h8⟩ := h
  obtain ⟨vy', hy, ey⟩ := hs vy
  refine ⟨vy', ι, η, s, c, o, ls, fun p => (ps p).subst σ, fun p => (is p).subst σ, fun p => (fds p).subst σ,
    fun p => (recFds p).subst σ, zs.map fun z => z.subst σ, hy.trans h1, h2, ?_, ⟨_, h4.substitution hσ⟩, ?_,
    by rw [List.length_map, h6], fun i z hz => ?_, fieldsPerm_map _ h8⟩
  · rw [ey]; exact h3.substitution hσ
  · rw [ey]
    exact (h5.substitution hσ).mono fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact hG q' hq'
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    obtain ⟨v, hv, hs'⟩ := h7 i z₀ hz₀
    obtain ⟨v', hv', e⟩ := hs v
    exact ⟨v', hv'.trans hv, by rw [e, hs']⟩

theorem TagOK.letv {g : SlotTag} {T : Expr ζ 0 n} (h : TagOK E B R C g T) (t : Expr ζ 0 n) :
    TagOK E B R (C.letv t) g T := ⟨h.1.letv t, fun f hf => (h.2 f hf).letv t⟩

theorem TagOK.ext {g : SlotTag} {T : Expr ζ 0 n} (h : TagOK E B R C g T) (hΓ : E[C.Γ] ⊢ ok) (t : Expr ζ 0 n) :
    TagOK E B R (C.ext t) g T.wk := by
  refine ⟨h.1.ext hΓ t, fun f hf => (h.2 f hf).sub (C' := C.ext t) (SubstWF.wk t hΓ) (fun q hq => ?_) fun v => ?_⟩
  · rw [Expr.subst_wk, Expr.subst_wk]
    exact List.mem_map.2 ⟨q, hq, rfl⟩
  · refine ⟨v.castSucc, rfl, ?_⟩
    show C.s.lift v.castSucc = _
    rw [Subst.lift_castSucc, Expr.subst_wk]

end NaturalModel.E4.Gen
