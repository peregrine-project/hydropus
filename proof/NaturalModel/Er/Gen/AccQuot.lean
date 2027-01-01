import NaturalModel.Er.Gen.AccCtor

/-!
# Quotients

`Quot.mk r a` is emitted as `a`, and `Quot.lift f h q` as `f q`. The relation of erasure has a rule for each of them
(`ErG.quotMk`, `ErG.quotLift`), and the walk checks them. Here: a run on a head `Quot.mk` or `Quot.lift` with at least its arguments
gives the term of the model, and the walk accepts it.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree EraseProof.TravFrame EraseProof.Steps
open NaturalModel.Struct3.Anon (an)

variable {decls : List ConstantInfo} {S : List At} {view : EnvView} {cfg : ErasureConfig} {Sc : Scp}

/-- What the form of the head says of the constant. -/
theorem headAt_quotMk {c : Name} {us : List Level} (h : headW (sAt decls .nil .nil) (.const c us) = .quotMk) :
    casesInfo? decls c = none ∧ ∃ v, findConst decls c = some (.quotInfo ⟨v, .ctor⟩) := by
  unfold headW at h
  dsimp only [Option.bind] at h
  cases h0 : casesInfo? decls c with
  | some ci =>
    rw [h0] at h
    dsimp only at h
    split at h <;> cases h
  | none =>
    rw [h0] at h
    dsimp only at h
    split at h
    · split at h <;> cases h
    · rename_i q hq
      obtain ⟨v, kind⟩ := q
      cases kind <;> first | exact ⟨rfl, v, hq⟩ | cases h
    all_goals cases h

theorem headAt_quotLift {c : Name} {us : List Level} (h : headW (sAt decls .nil .nil) (.const c us) = .quotLift) :
    casesInfo? decls c = none ∧ ∃ v, findConst decls c = some (.quotInfo ⟨v, .lift⟩) := by
  unfold headW at h
  dsimp only [Option.bind] at h
  cases h0 : casesInfo? decls c with
  | some ci =>
    rw [h0] at h
    dsimp only at h
    split at h <;> cases h
  | none =>
    rw [h0] at h
    dsimp only at h
    split at h
    · split at h <;> cases h
    · rename_i q hq
      obtain ⟨v, kind⟩ := q
      cases kind <;> first | exact ⟨rfl, v, hq⟩ | cases h
    all_goals cases h

/-- The walk does not accept `□` for a term that is data and is not erased. -/
theorem walk_ne_box {lenv : GlobalDeclarations} {lps : List Name} {p : List Bool} {f : Nat} {ls : List Local} {xs : List Slot} {k : Nat}
    {e : Expr} {t : LBTerm} (hb : Src.erased (sAt decls lps p) ls e = .ok false) (hd : (sAt decls lps p).isData ls e = true)
    (h : walk (wAt decls S lenv lps p) f ls xs k e t = true) : t ≠ .box := by
  rintro rfl
  have hbox : (wAt decls S lenv lps p).isBox ls e = false := by
    unfold WCtx.isBox
    unfold WCtx.isData at hd
    rw [show Pure.isErasable ⟨(wAt decls S lenv lps p).decls⟩ oracleFuel ls e = .ok false from erased_ok hb]
    dsimp only at hd ⊢
    split at hd
    · simpa using hd
    · cases hd
  cases f with
  | zero => cases h
  | succ f =>
    have h' : (wAt decls S lenv lps p).isBox ls e = true := by unfold walk walkStep at h; exact h
    exact absurd (h'.symm.trans hbox) (by decide)

/-- **`Quot.mk` with at least its arguments.** -/
theorem visit_quotMk {g : Nat} (ih : ∀ k ≤ g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc) {c : Name} {us : List Level}
    (hh : headW (sAt decls .nil .nil) (.const c us) = .quotMk) :
    KontOK decls S view cfg Sc 3 c us (fun _ args => do
      let a ← getOrFail (m := PureM) args[2]? "visitConstApp: Quot.mk without its argument"
      visitAppArgs g (← visitExpr g a) (args.extract 3)) := by
  intro as hlen hcs w N st st' tc ps' t hw he hst hp hrun
  have he := fvarsIn_mk.1 he
  dsimp only at hrun
  obtain ⟨x0, x1, x2, rest, rfl⟩ : ∃ x0 x1 x2 rest, as = x0 :: x1 :: x2 :: rest := by
    rcases as with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
    all_goals first | exact ⟨_, _, _, _, rfl⟩ | (simp at hlen)
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨a, sa⟩, pa⟩, hg, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨ha, rfl, rfl⟩ := getOrFail_run hg
  simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha
  subst ha
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨t₀, st₁⟩, ps₁⟩, hr1, hrun⟩ := OracleWhnf.ok_of_bind hrun
  rw [show (List.toArray (x0 :: x1 :: x2 :: rest)).extract 3 = rest.toArray by simp] at hrun
  obtain ⟨i, rfl, hr2⟩ := visitAppArgs_run hrun
  have hx : x2 ∈ x0 :: x1 :: x2 :: rest := .tail _ (.tail _ (.head _))
  refine exact_ok hh nofun (as := x0 :: x1 :: x2 :: .nil) rfl (ih i (by omega)) hSc hp hw (N₁ := ps₁.next) (fun f bs hs hin => ?_)
    (fun a ha => ⟨he a (.tail _ (.tail _ (.tail _ ha))), hcs a (.tail _ (.tail _ (.tail _ ha)))⟩) hr2
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  have hs := src_head hh nofun nofun (as := x0 :: x1 :: x2 :: .nil) rfl hs
  unfold Src.head at hs
  dsimp only [List.map] at hs
  obtain ⟨b, hb, hs⟩ := bind_ok hs
  obtain ⟨u, hu, hs⟩ := bind_ok hs
  obtain ⟨u', hu', hs2⟩ := bind_ok hs
  obtain rfl : b = false := by simpa using need_ok hu
  have R := ih _ (Nat.le_refl _) Sc hSc x2 (hcs x2 hx) hw (he x2 hx) hst hp hr1 f bs hs2 hin
  refine ⟨R.toStepOK, R.out, R.reg, fun h0 lenv hl => ?_, ?_⟩
  · have h := R.acc h0 lenv hl
    refine walk_head hh nofun nofun (as := x0 :: x1 :: x2 :: .nil) rfl (walk_ne_box hb (need_ok hu') h) ?_
    unfold walkHead
    exact h
  · unfold ModAt
    rw [mod_head hh nofun nofun (as := x0 :: x1 :: x2 :: .nil) rfl]
    exact R.mod

/-- **`Quot.lift` with at least its arguments.** -/
theorem visit_quotLift {g : Nat} (ih : ∀ k ≤ g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc) {c : Name} {us : List Level}
    (hh : headW (sAt decls .nil .nil) (.const c us) = .quotLift) :
    KontOK decls S view cfg Sc 6 c us (fun _ args => do
      let f ← getOrFail (m := PureM) args[3]? "visitConstApp: Quot.lift without its function"
      visitAppArgs g (← visitExpr g f) (args.extract 5)) := by
  intro as hlen hcs w N st st' tc ps' t hw he hst hp hrun
  have he := fvarsIn_mk.1 he
  dsimp only at hrun
  obtain ⟨x0, x1, x2, x3, x4, x5, rest, rfl⟩ : ∃ x0 x1 x2 x3 x4 x5 rest, as = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest := by
    rcases as with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, rest⟩⟩⟩⟩⟩⟩
    all_goals first | exact ⟨_, _, _, _, _, _, _, rfl⟩ | (simp at hlen)
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨a, sa⟩, pa⟩, hg, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨ha, rfl, rfl⟩ := getOrFail_run hg
  simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha
  subst ha
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨tf, st₁⟩, ps₁⟩, hr1, hrun⟩ := OracleWhnf.ok_of_bind hrun
  rw [show (List.toArray (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest)).extract 5 = (x5 :: rest).toArray by simp] at hrun
  obtain ⟨i, rfl, hr2⟩ := visitAppArgs_run hrun
  rw [List.foldlM_cons, runPure_bind] at hr2
  obtain ⟨⟨⟨y, st₂⟩, ps₂⟩, hy₀, hr2⟩ := OracleWhnf.ok_of_bind hr2
  obtain ⟨ta, rfl, hy⟩ := argStep_run hy₀
  have h3 : x3 ∈ x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest := .tail _ (.tail _ (.tail _ (.head _)))
  have h5 : x5 ∈ x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have h6 : ∀ a ∈ rest, a ∈ x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest := fun a ha =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ ha)))))
  refine exact_ok hh nofun (as := x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: .nil) rfl (ih i (by omega)) hSc hp hw (N₁ := ps₂.next)
    (fun f bs hs hin => ?_) (fun a ha => ⟨he a (h6 a ha), hcs a (h6 a ha)⟩) hr2
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  have hs := src_head hh nofun nofun (as := x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: .nil) rfl hs
  unfold Src.head at hs
  dsimp only [List.map] at hs
  obtain ⟨u, hu, hs⟩ := bind_ok hs
  obtain ⟨bs₁, hs1, hs⟩ := bind_ok hs
  obtain ⟨bs₂, hs2, hs⟩ := bind_ok hs
  cases hs
  have R1 := ih _ (Nat.le_refl _) Sc hSc x3 (hcs x3 h3) hw (he x3 h3) hst hp hr1 f bs₁ hs1 hin.left
  have R2 := ih i (by omega) Sc hSc x5 (hcs x5 h5) (hw.mono R1.next) (he x5 h5) R1.inv hp hy f bs₂ hs2 hin.right
  refine ⟨R1.toStepOK.trans R2.toStepOK, ⟨?_, fun y hy => ?_⟩, (R1.reg.mono R2.ext).append R2.reg, fun h0 lenv hl => ?_, ?_⟩
  · simp only [closedn, Bool.and_eq_true]
    exact ⟨R1.out.closed, R2.out.closed⟩
  · simp only [hasFVar, Bool.or_eq_true] at hy
    exact hy.elim (R1.out.fvs y) (R2.out.fvs y)
  · rw [closeAt_app]
    refine walk_head hh nofun nofun (as := x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: .nil) rfl (fun h => by cases h) ?_
    unfold walkHead
    dsimp only [List.map]
    rw [show (wAt decls S lenv w.lps w.p).isData w.L' _ = true from need_ok hu, R1.acc h0 lenv (R2.ext.later.trans hl), R2.acc h0 lenv hl]
    rfl
  · unfold ModAt
    rw [mod_head hh nofun nofun (as := x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: .nil) rfl, closeAt_app]
    show LBTerm.app (an (closeAt 0 w.scope tf)) (an (closeAt 0 w.scope ta)) = .app _ _
    rw [show an (closeAt 0 w.scope tf) = _ from R1.mod, show an (closeAt 0 w.scope ta) = _ from R2.mod]

end NaturalModel.E4.Gen
