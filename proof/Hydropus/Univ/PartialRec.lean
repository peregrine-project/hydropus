import Hydropus.Univ.PartialConvTree
import NaturalModel.Er.Gen.SelfTag

/-!
# Recursive calls in a certificate

* `hn`: the head form of an emitted term: a `match` is a constant whose arguments hold the recursive calls, so the check of a call needs its body.
* `MkOK`: **the invariant of the recursive calls**. A variable of the scope that stands for a fixpoint has a mark: a structural measure, and the
  arguments of the call that is being computed. The invariant says that these arguments are a typed substitution for the context of the measure. It
  says nothing about the new arguments: `dcB` checks them at each call.
* `dcB`: **a call is at a smaller argument**: a path of steps from the argument of the current call to a recursive field of its constructor. The
  constructor comes from the equations of the branches, so a call on the same argument has no path.
-/

set_option autoImplicit false
set_option Elab.async false

open Metalean EraseProof

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.Metalean.StructSemantics.Cert
open _root_.NaturalModel.Struct3 (ν0 Val)
open _root_.NaturalModel.SetModel.Real (RParams)
open _root_.NaturalModel.E4.Gen (Guards Cx Mark Lab StrLab IxTm Typed SimE HVal instAt wkF wkF_eq wk2_typed)
open _root_.NaturalModel.E4.Gen.EnvEq (eqE eqE_sound)

/-! ## The head form of an emitted term -/

/-- `a` is a value for all values of the scope. -/
def hvB (L : GlobalDeclarations) (m : ℕ) : LBTerm → Bool
  | .box => true
  | .bvar i => decide (i < m)
  | .lambda .anon b => closedn m (.lambda .anon b)
  | .construct i c .nil => lbAtom defaultFlags L (.construct i c .nil)
  | _ => false

/-- The closed body of a constant of `ks`. -/
def body1 (L : GlobalDeclarations) (ks : List Kername) (k : Kername) : Option LBTerm :=
  if ks.contains k then (lookupConst L k).bind fun cb => cb.cst_body.filter (closedn 0 ·) else none

/-- An argument, or the body if it is a constant of `ks`. -/
def arg1 (L : GlobalDeclarations) (ks : List Kername) : LBTerm → LBTerm
  | .const k => (body1 L ks k).getD (.const k)
  | a => a

/-- **The head form**: the constants of `ks` are unfolded at the head, and `β` with values. -/
def hn (L : GlobalDeclarations) (ks : List Kername) (m : ℕ) : ℕ → LBTerm → LBTerm
  | 0, t => t
  | f + 1, .app g a => match hn L ks m f g with
    | .lambda .anon b => if hvB L m (arg1 L ks a) then hn L ks m f (instAt (arg1 L ks a) 0 b) else .app (.lambda .anon b) a
    | g => .app g a
  | f + 1, .const k => match body1 L ks k with
    | some b => hn L ks m f b
    | none => .const k
  | _ + 1, t => t

section
variable {ρ : RParams} {m : ℕ}

theorem hvB_ok (hfl : ρ.fl = defaultFlags) {a : LBTerm} (h : hvB ρ.lenv m a = true) : HVal ρ m a := by
  unfold hvB at h
  split at h
  · exact .box
  · exact .bvar (of_decide_eq_true h)
  · exact .lam h
  · exact .ctor (by rw [hfl]; exact h)
  · cases h

theorem body1_ok {ks : List Kername} {k : Kername} {b : LBTerm} (h : body1 ρ.lenv ks k = some b) : SimE ρ m (.const k) b := by
  unfold body1 at h
  split at h
  · obtain ⟨cb, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h3, h4⟩ := Option.filter_eq_some_iff.1 h2
    exact .delta h1 h3 h4
  · cases h

theorem arg1_ok {ks : List Kername} (a : LBTerm) : SimE ρ m a (arg1 ρ.lenv ks a) := by
  unfold arg1
  split
  · rename_i k
    cases h : body1 ρ.lenv ks k with
    | none => exact .refl _
    | some b => exact body1_ok h
  · exact .refl _

/-- **Each value of the head form is a value of the term.** -/
theorem hn_ok (hfl : ρ.fl = defaultFlags) (ks : List Kername) : ∀ (f : ℕ) (t : LBTerm), SimE ρ m t (hn ρ.lenv ks m f t) := by
  intro f
  induction f with
  | zero => intro t; exact .refl t
  | succ f ih =>
    intro t
    unfold hn
    split
    · exact .refl _
    · rename_i f' g a hf
      cases hf
      have hg := ih g
      split
      · rename_i b hb
        rw [hb] at hg
        split
        · rename_i hv
          exact ((SimE.app hg (arg1_ok a)).trans (.beta (hvB_ok hfl hv))).trans (ih _)
        · exact .app hg (.refl a)
      · exact .app hg (.refl a)
    · rename_i f' k hf
      cases hf
      split
      · rename_i b hb; exact (body1_ok hb).trans (ih b)
      · exact .refl _
    · exact .refl _

end

/-! ## The invariant -/

variable {ζ : Sigs}

/-- A list of terms as a substitution. -/
def rdL {n k : ℕ} (xs : List (Expr ζ 0 n)) : Subst ζ 0 k n := fun v => xs.getD v.val (.sort .zero)

theorem ofFn_rdL {n k : ℕ} {xs : List (Expr ζ 0 n)} (h : xs.length = k) : List.ofFn (rdL xs : Subst ζ 0 k n) = xs := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [rdL, h2]

theorem rdL_map {n n' k : ℕ} {xs : List (Expr ζ 0 n)} {w : Expr ζ 0 n → Expr ζ 0 n'} {τ : Subst ζ 0 n n'} (hw : ∀ e, w e = e.subst τ) :
    (rdL (xs.map w) : Subst ζ 0 k n') = (rdL xs).comp τ := by
  funext v
  show (xs.map w).getD v.val _ = Expr.subst τ (xs.getD v.val _)
  rw [← hw, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[v.val]? with
  | none => exact (hw (.sort .zero)).symm
  | some a => rfl

/-- The measure of the member `i` is typed. -/
structure LabOK (E : Env ζ) (l : StrLab ζ) (i : ℕ) : Prop where
  ctx : E[l.Θ i] ⊢ ok
  par : ∀ p, Typed E (l.Θ i) (l.par i p)
  ix : ∀ p, Typed E (l.Θ i) (l.ix i p)
  maj : Typed E (l.Θ i) (l.maj i)

/-- **The invariant of a mark**: the measure is structural, and the parameters with the arguments of the current call are a typed substitution for its
context. -/
def MkP (E : Env ζ) {n : ℕ} (Γ : Ctx ζ 0 0 n) (μ : Mark ζ (Lab ζ) n) : Prop :=
  ∃ l, μ.lab = .str l ∧ LabOK E l μ.mem ∧ LabOK E l μ.curMem ∧ (μ.prm ++ μ.cur).length = l.k μ.curMem ∧
    SubstWF E (l.Θ μ.curMem) Γ (rdL (μ.prm ++ μ.cur))

/-- The invariant of a context. -/
abbrev MkOK (E : Env ζ) {m n : ℕ} (C : Cx ζ (Lab ζ) m n) : Prop := ∀ v μ, C.mk v = some μ → MkP E C.Γ μ

section
variable {E : Env ζ} {m n : ℕ} {C : Cx ζ (Lab ζ) m n}

theorem MkP.over {n' : ℕ} {Γ : Ctx ζ 0 0 n} {Γ' : Ctx ζ 0 0 n'} {μ : Mark ζ (Lab ζ) n} (h : MkP E Γ μ) {w : Expr ζ 0 n → Expr ζ 0 n'}
    {τ : Subst ζ 0 n n'} (hw : ∀ e, w e = e.subst τ) (hτ : SubstWF E Γ Γ' τ) : MkP E Γ' (μ.over w) := by
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := h
  refine ⟨l, h1, h2, h3, ?_, ?_⟩
  · simpa [Mark.over] using h4
  · show SubstWF E _ Γ' (rdL (μ.prm.map w ++ μ.cur.map w))
    rw [← List.map_append, rdL_map hw]
    exact h5.comp hτ

theorem MkOK.over (h : MkOK E C) {n' : ℕ} {Δ : Ctx ζ 0 n n'} {w : Expr ζ 0 n → Expr ζ 0 n'} {τ : Subst ζ 0 n n'} (hw : ∀ e, w e = e.subst τ)
    (hτ : SubstWF E C.Γ (C.Γ ++ Δ) τ) : MkOK E (C.over Δ w) := fun v μ hμ => by
  obtain ⟨μ₀, h1, rfl⟩ := Option.map_eq_some_iff.1 hμ
  exact (h v μ₀ h1).over hw hτ

theorem MkOK.bind (h : MkOK E C) {k : ℕ} (xs : Fin k → Expr ζ 0 n) : MkOK E (C.bind xs) := fun v μ hμ => by
  revert hμ
  refine Fin.addCases (fun v => ?_) (fun v => ?_) v <;> simp only [Cx.bind, Fin.append_left, Fin.append_right]
  · exact h v μ
  · exact nofun

theorem MkOK.letv (h : MkOK E C) (a : Expr ζ 0 n) : MkOK E (C.letv a) := fun v μ hμ => by
  revert hμ
  refine Fin.lastCases ?_ (fun v => ?_) v <;> simp only [Cx.letv, Fin.snoc_last, Fin.snoc_castSucc]
  · exact nofun
  · exact h v μ

theorem MkOK.ext (h : MkOK E C) (hΓ : E[C.Γ] ⊢ ok) (t : Expr ζ 0 n) : MkOK E (C.ext t) := fun v μ hμ => by
  revert hμ
  refine Fin.lastCases ?_ (fun v => ?_) v <;> simp only [Cx.ext, Fin.snoc_last, Fin.snoc_castSucc]
  · exact nofun
  · intro hμ
    obtain ⟨μ₀, h1, rfl⟩ := Option.map_eq_some_iff.1 hμ
    exact (h v μ₀ h1).over (fun e => (Expr.subst_wk e).symm) (SubstWF.wk t hΓ)

theorem MkOK.branch (h : MkOK E C) (hΓ : E[C.Γ] ⊢ ok) {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) (is : Fin (ι.nindices si) → Expr ζ 0 n) (maj : Expr ζ 0 n) (ord : List ℕ) :
    MkOK E (C.branch E η si c ls ps is maj ord) :=
  MkOK.bind (C := ((C.over _ (wkF si c)).guards _).guard _ _)
    (MkOK.over (C := C) h (τ := fun v => wkF si c (.var v)) wkF_eq fun v => by rw [← wkF_eq]; exact wk2_typed (CtxWF.var v hΓ)) _

theorem wkN_subst' (e : Expr ζ 0 n) (k : ℕ) : e.wkN k = e.subst fun v => (Expr.var v).wkN k := by
  rw [_root_.NaturalModel.E4.Gen.subst_wkN (fun v => .var v)]; congr 1; exact (Expr.subst_id e).symm

/-- **The invariant holds in the body of a fixpoint**: the current call is at the variables of the body. -/
theorem MkOK.fixBody (h : MkOK E C) (hΓ : E[C.Γ] ⊢ ok) {k : ℕ} {Δ : Ctx ζ 0 n (n + k)} (hΔ : E[C.Γ ++ Δ] ⊢ ok) (e : Expr ζ 0 m) {l : StrLab ζ}
    (hl : LabOK E l 0) (hk : l.k 0 = n + k) (hΘ : l.Θ 0 = hk ▸ (C.Γ ++ Δ)) :
    MkOK E (C.fixBody (Ns := 1) (.str l) (List.ofFn fun v => .var v) (fun _ => e) (fun _ => k) (fun _ => Δ) 0) := by
  refine MkOK.bind (C := (C.over Δ fun e => e.wkN k).bindFix _ _) (fun v μ hμ => ?_) _
  revert hμ
  refine Fin.addCases (fun v => ?_) (fun v => ?_) v <;> simp only [Cx.bindFix, Fin.append_left, Fin.append_right]
  · exact MkOK.over (C := C) h (fun e => wkN_subst' e k) (fun v => by rw [← wkN_subst']; exact (CtxWF.var v hΓ).wkN) v μ
  · rintro ⟨⟩
    obtain rfl : v = 0 := Subsingleton.elim _ _
    refine ⟨l, rfl, hl, hl, by simp [hk], ?_⟩
    have e1 : (List.ofFn fun v : Fin n => (Expr.var v : Expr ζ 0 n)).map (fun e => e.wkN k) ++
        List.ofFn (fun a : Fin k => (Expr.var (Fin.natAdd n a) : Expr ζ 0 (n + k))) = List.ofFn fun v : Fin (n + k) => Expr.var v := by
      rw [List.map_ofFn, ← List.ofFn_fin_append]
      congr 1
      funext v
      refine Fin.addCases (fun v => ?_) (fun v => ?_) v
      all_goals simp
    show SubstWF E (l.Θ 0) (C.Γ ++ Δ) (rdL (_ ++ _))
    rw [e1, hΘ]
    clear hΘ hl
    generalize l.k 0 = q at hk
    subst hk
    have e2 : (rdL (List.ofFn fun v : Fin (n + k) => (Expr.var v : Expr ζ 0 (n + k))) : Subst ζ 0 (n + k) (n + k)) = Subst.id := by
      funext v; simp [rdL, Subst.id]
    rw [e2]
    exact SubstWF.id hΔ

end

/-! ## A smaller argument -/

/-- The terms of `σ` have the types of `Θ`, by the judgements at the places `is`. -/
def subB (js : Array (Jd ζ 0)) (is : List ℕ) {k n : ℕ} (Θ : Ctx ζ 0 0 k) (Γ : Ctx ζ 0 0 n) (σ : Subst ζ 0 k n) : Bool :=
  decide (∀ v : Fin k, (eqAt js (is.getD v.val 0) Γ (σ v) (σ v)).any (eqE · ((Θ.get v).subst σ)) = true)

/-- A step to a recursive field `f` of the constructor `c` with the fields `fds`, `rs`, applied to `ts`; `cv` is the conversion to this constructor. -/
structure SubStep (ζ : Sigs) where
  {m : ℕ}
  c : ℕ
  f : ℕ
  fds : ℕ → Expr ζ 0 m
  rs : ℕ → Expr ζ 0 m
  ts : ℕ → Expr ζ 0 m
  cv : Cvt ζ
  ixs : ℕ → Cvt ζ
  i : ℕ
  j : ℕ
  is : List ℕ
  is' : List ℕ

section
variable (E : Env ζ) (js : Array (Jd ζ 0)) {n : ℕ} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n)

/-- The smaller element that a step gives for `y`. -/
def stB {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) (d : SubStep ζ)
    (y : IxTm ζ ι n) : Option (IxTm ζ ι n) :=
  if h : d.m = n then if hc : d.c < ι.nctors y.1.1 then if hf : d.f < (ι.ctors y.1.1 ⟨d.c, hc⟩).nrecFields then do
    let fds : Fin (ι.ctors y.1.1 ⟨d.c, hc⟩).nfields → Expr ζ 0 n := fun q => h ▸ d.fds q.val
    let rs : Fin (ι.ctors y.1.1 ⟨d.c, hc⟩).nrecFields → Expr ζ 0 n := fun q => h ▸ d.rs q.val
    let ts : Fin ((ι.ctors y.1.1 ⟨d.c, hc⟩).recursiveArity ⟨d.f, hf⟩) → Expr ζ 0 n := fun q => h ▸ d.ts q.val
    let T ← eqAt js d.i Γ (.ctor η y.1.1 ⟨d.c, hc⟩ ls ps fds rs) (.ctor η y.1.1 ⟨d.c, hc⟩ ls ps fds rs)
    let l ← srtAt js d.j Γ T
    guard (l.eval ν0 ≠ 0)
    guard (eqE (← cvk E js d.cv Γ G y.2) (.ctor η y.1.1 ⟨d.c, hc⟩ ls ps fds rs))
    guard (subB js d.is (((E.get η).block.params ++ ((E.get η).block.ctors y.1.1 ⟨d.c, hc⟩).ordinaryTele){ls}) Γ (Fin.append ps fds))
    guard (subB js d.is' (((E.get η).block.params ++ ((E.get η).block.ctors y.1.1 ⟨d.c, hc⟩).ordinaryTele ++
      (((E.get η).block.ctors y.1.1 ⟨d.c, hc⟩).recursive ⟨d.f, hf⟩).tele){ls}) Γ (Fin.append (Fin.append ps fds) ts))
    guard (∀ i, (cvk E js (d.ixs i.val) Γ G (y.1.2 i)).any
      (eqE · (((E.get η).block.ctors y.1.1 ⟨d.c, hc⟩).targetIndex ls ps fds i)) = true)
    return (⟨(ι.ctors y.1.1 ⟨d.c, hc⟩).recursiveTarget ⟨d.f, hf⟩, fun i =>
      ((((E.get η).block.ctors y.1.1 ⟨d.c, hc⟩).recursive ⟨d.f, hf⟩).indices i){ls}.subst (Fin.append (Fin.append ps fds) ts)⟩,
      (rs ⟨d.f, hf⟩).apps ts)
  else none else none else none

/-- A path of steps. -/
def chB {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) :
    SubStep ζ → List (SubStep ζ) → IxTm ζ ι n → Option (IxTm ζ ι n)
  | d, .nil, y => stB E js Γ G η ls ps d y
  | d, d' :: ds, y => do chB η ls ps d' ds (← stB E js Γ G η ls ps d y)

/-- Equality of elements with their indices. -/
def ixB {ι : IndSig} (x y : IxTm ζ ι n) : Bool :=
  if h : x.1.1 = y.1.1 then decide (∀ i, eqE (x.1.2 i) (y.1.2 (h ▸ i)) = true) && eqE x.2 y.2 else false

/-- **The arguments `as` of a call through a variable with the mark `μ` are smaller** than those of the current call. -/
def dcB (μ : Mark ζ (Lab ζ) n) (as : List (Expr ζ 0 n)) (is ps : List ℕ) (d : SubStep ζ) (ds : List (SubStep ζ)) : Bool :=
  match μ.lab with
  | .str l =>
    let σ' : Subst ζ 0 (l.k μ.mem) n := rdL (μ.prm ++ as)
    let σ : Subst ζ 0 (l.k μ.curMem) n := rdL (μ.prm ++ μ.cur)
    decide ((μ.prm ++ as).length = l.k μ.mem) && subB js is (l.Θ μ.mem) Γ σ' &&
      decide (∀ p, (eqAt js (ps.getD p.val 0) Γ ((l.par μ.mem p).subst σ') ((l.par μ.curMem p).subst σ)).isSome = true) &&
      (chB E js Γ G l.η l.ls (fun p => (l.par μ.curMem p).subst σ) d ds
        (⟨l.so μ.curMem, fun p => (l.ix μ.curMem p).subst σ⟩, (l.maj μ.curMem).subst σ)).any
          (ixB · (⟨l.so μ.mem, fun p => (l.ix μ.mem p).subst σ'⟩, (l.maj μ.mem).subst σ'))
  | .wf _ => false

/-- The judgements of an application `f as`: the places of `f`, and of each argument and each part, the last first. -/
def spB (f : Expr ζ 0 n) : {k : ℕ} → List ℕ → (Fin k → Expr ζ 0 n) → Option (Expr ζ 0 n)
  | 0, is, _ => eqAt js (is.headD 0) Γ f f
  | _ + 1, is, as => do
    match ← spB f is.tail.tail fun a => as a.castSucc with
    | .forallE t _ => do
      guard (eqE (← eqAt js (is.headD 0) Γ (as (Fin.last _)) (as (Fin.last _))) t)
      eqAt js (is.tail.headD 0) Γ (f.apps as) (f.apps as)
    | _ => none

/-- The types of a telescope have their sorts at the places `is`, the last first. -/
def tlB : {b : ℕ} → Ctx ζ 0 n b → List ℕ → Bool
  | _, .nil, _ => true
  | _, .snoc Δ A, is => tlB Δ is.tail && (srtAt js (is.headD 0) (Γ ++ Δ) A).isSome

end

section
variable {E : Env ζ} {J : Judg ζ} {js : Array (Jd ζ 0)} (hj : ∀ j ∈ js, J j.Γ j.a j.b j.t)
  (hd : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}, J Γ a b t → E[Γ] ⊢ a ≡ b : t) {n : ℕ} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n}

theorem any_some {α : Type} {x : Option α} {p : α → Bool} (h : x.any p = true) : ∃ a, x = some a ∧ p a = true := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

include hj

theorem subB_ok {is : List ℕ} {k : ℕ} {Θ : Ctx ζ 0 0 k} {σ : Subst ζ 0 k n} (h : subB js is Θ Γ σ = true) : SubstJ J Θ Γ σ := fun v => by
  obtain ⟨T, h1, h2⟩ := any_some (of_decide_eq_true h v)
  exact eqE_sound h2 ▸ eqAt_ok hj h1

theorem spB_ok {f : Expr ζ 0 n} : ∀ {k : ℕ} {is : List ℕ} {as : Fin k → Expr ζ 0 n} {T : Expr ζ 0 n}, spB js Γ f is as = some T →
    SpineJ J Γ f as T
  | 0, _, _, _, h => .nil (eqAt_ok hj h)
  | k + 1, is, as, T, h => by
    simp only [spB, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨T', h1, h2⟩ := h
    split at h2
    · simp only [Option.bind_eq_some_iff, guard_some, exists_const] at h2
      obtain ⟨A, h3, h4, h5⟩ := h2
      obtain rfl := eqE_sound h4
      exact .snoc (spB_ok h1) (eqAt_ok hj h3) (eqAt_ok hj h5)
    · cases h2

theorem tlB_ok : ∀ {b : ℕ} {Δ : Ctx ζ 0 n b} {is : List ℕ}, tlB js Γ Δ is = true → TeleJ J Γ Δ
  | _, .nil, _, _ => trivial
  | _, .snoc Δ A, is, h => by
    simp only [tlB, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨h1, l, h2⟩ := h
    exact ⟨tlB_ok h1, l, srtAt_ok hj h2⟩

include hd

omit hj in
theorem ctx_of_tele(hΓ : E[Γ] ⊢ ok) : ∀ {b : ℕ} {Δ : Ctx ζ 0 n b}, TeleJ J Γ Δ → E[Γ ++ Δ] ⊢ ok
  | _, .nil, _ => hΓ
  | _, .snoc Δ A, h => by
    obtain ⟨h1, l, h2⟩ : TeleJ J Γ Δ ∧ ∃ l, J (Γ ++ Δ) A A (.sort l) := h
    exact (ctx_of_tele hΓ h1).snoc ⟨l, hd h2⟩

theorem stB_ok {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n} {d : SubStep ζ}
    {x y : IxTm ζ ι n} (h : stB E js Γ G η ls ps d y = some x) : SubJ E J Γ G η ls ps x y := by
  unfold stB at h
  split at h <;> try cases h
  rename_i hm
  split at h <;> try cases h
  rename_i hc
  split at h <;> try cases h
  rename_i hf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, exists_const, Option.pure_def, Option.some.injEq] at h
  obtain ⟨T, h1, l, h2, h3, b, h4, h5, h6, h7, h8, rfl⟩ := h
  obtain rfl := eqE_sound h5
  refine .step ⟨d.c, hc⟩ _ _ ⟨d.f, hf⟩ _ T l (eqAt_ok hj h1) (srtAt_ok hj h2) h3 (cvk_ok hj hd _ _ _ _ _ h4)
    (fun v => hd (subB_ok hj h6 v)) (subB_ok hj h7) fun i => ?_
  obtain ⟨b, h9, h10⟩ := any_some (h8 i)
  exact eqE_sound h10 ▸ cvk_ok hj hd _ _ _ _ _ h9

theorem chB_ok {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n} :
    ∀ {ds : List (SubStep ζ)} {d : SubStep ζ} {x y : IxTm ζ ι n}, chB E js Γ G η ls ps d ds y = some x → SubJ E J Γ G η ls ps x y
  | .nil, _, _, _, h => stB_ok hj hd h
  | _ :: _, _, _, _, h => by
    obtain ⟨z, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact .trans (chB_ok h2) (stB_ok hj hd h1)

omit hj hd in
theorem ixB_ok {ι : IndSig} {x y : IxTm ζ ι n} (h : ixB x y = true) : x = y := by
  obtain ⟨⟨s, is⟩, t⟩ := x
  obtain ⟨⟨s', is'⟩, t'⟩ := y
  unfold ixB at h
  split at h
  · rename_i hs
    dsimp only at hs
    subst hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain rfl := eqE_sound h.2
    obtain rfl : is = is' := funext fun i => eqE_sound (h.1 i)
    rfl
  · cases h

/-- **An accepted call is at smaller arguments.** -/
theorem dcB_ok {μ : Mark ζ (Lab ζ) n} (hμ : MkP E Γ μ) {as : List (Expr ζ 0 n)} {is ps : List ℕ} {d : SubStep ζ} {ds : List (SubStep ζ)}
    (h : dcB E js Γ G μ as is ps d ds = true) : DcJ E J Γ G μ as := by
  obtain ⟨lab, i, N, prm, j, cur⟩ := μ
  obtain ⟨l, rfl, hi, hj', h4, h5⟩ := hμ
  simp only [dcB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩ := h
  obtain ⟨x, h10, h11⟩ := any_some h9
  obtain rfl := ixB_ok h11
  refine .str l i j N prm cur as _ _ (ofFn_rdL h6) (ofFn_rdL h4) hi.ctx hj'.ctx (fun v => hd (subB_ok hj h7 v)) h5 hi.par hi.ix hi.maj hj'.par
    hj'.ix hj'.maj (fun p => ?_) (chB_ok hj hd h10)
  obtain ⟨T, h12⟩ := Option.isSome_iff_exists.1 (h8 p)
  exact .defeq (eqAt_ok hj h12)

end

end Pm.NaturalModel.E4.Gen
