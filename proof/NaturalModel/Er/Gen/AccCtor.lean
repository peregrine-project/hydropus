import NaturalModel.Er.Gen.AccConst

/-!
# A head with exactly its arguments, and a constructor

`exact_ok` reduces the statement for a head with at least its arguments to that for exactly its arguments: the others are visited
one by one (`args_over`). A constructor (`visit_ctor`) registers its type and visits its arguments.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree EraseProof.TravFrame EraseProof.Steps
open NaturalModel.Struct3.Anon (an)

variable {decls : List ConstantInfo} {S : List At} {view : EnvView} {cfg : ErasureConfig} {Sc : Scp}

section head

variable {c : Name} {us : List Level} {h : HeadW} (hh : headW (sAt decls .nil .nil) (.const c us) = h) (hb : h ≠ .bad)
  (ho : h ≠ .other) {as : List Expr} (har : h.arity = as.length)
include hh hb ho har

theorem src_head {w : Wit} {f : Nat} {bs : List At} (hs : SrcAt decls w (f + 1) false (mkAppN (.const c us) as.toArray) bs) :
    Src.head (sAt decls w.lps w.p) (srcOK (sAt decls w.lps w.p) f) h w.L' w.k (ren w.π (mkAppN (.const c us) as.toArray))
      (as.map (ren w.π)) = .ok bs := by
  have hs := src_spine (isApp_ren (isApp_mk _ _ _)) hs
  unfold Src.spineS at hs
  rw [show spine (ren w.π (mkAppN (.const c us) as.toArray)) = (.const c us, as.map (ren w.π)) by rw [spine_ren, spine_mk]; rfl] at hs
  dsimp only at hs
  rw [headW_sAt (lps' := .nil) (p' := .nil), hh, List.length_map] at hs
  cases h <;> first
    | exact absurd rfl hb
    | exact absurd rfl ho
    | (dsimp only at hs; rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hs; exact hs)

theorem walk_head {lenv : GlobalDeclarations} {w : Wit} {f : Nat} {tb : LBTerm} (hbx : tb ≠ .box)
    (hw : walkHead (wAt decls S lenv w.lps w.p) (walk (wAt decls S lenv w.lps w.p) f) h w.L' w.slots w.k
      (ren w.π (mkAppN (.const c us) as.toArray)) (as.map (ren w.π)) tb = true) :
    walk (wAt decls S lenv w.lps w.p) (f + 1) w.L' w.slots w.k (ren w.π (mkAppN (.const c us) as.toArray)) tb = true := by
  rw [walk_spine (isApp_ren (isApp_mk _ _ _)) hbx]
  unfold walkSpine
  rw [show spine (ren w.π (mkAppN (.const c us) as.toArray)) = (.const c us, as.map (ren w.π)) by rw [spine_ren, spine_mk]; rfl]
  dsimp only
  rw [headW_eq (lps' := .nil) (p' := .nil), hh, List.length_map]
  cases h <;> first
    | exact absurd rfl hb
    | exact absurd rfl ho
    | (dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact hw)

/-- The model of a head with exactly its arguments. -/
theorem mod_head {w : Wit} {f : Nat} : srcM decls w.mem (f + 1) false w.zsM w.L' w.k (ren w.π (mkAppN (.const c us) as.toArray)) =
    Mod.head decls w.mem (srcM decls w.mem f) h w.zsM w.L' w.k (as.map (ren w.π)) := by
  rw [srcM_false, node_spine (isApp_ren (isApp_mk _ _ _))]
  unfold Mod.spineS
  rw [show spine (ren w.π (mkAppN (.const c us) as.toArray)) = (.const c us, as.map (ren w.π)) by rw [spine_ren, spine_mk]; rfl]
  dsimp only
  rw [hh, List.length_map]
  cases h <;> first
    | exact absurd rfl hb
    | exact absurd rfl ho
    | (dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)])

omit ho in
/-- The other arguments. -/
theorem exact_ok {g : Nat} (ih : VisitOK decls S view cfg g) (hSc : Scoped decls view cfg Sc) {w : Wit} {tc : TravCtx} (hp : AtPos cfg Sc w tc)
    {st st₁ st₂ : ErasureState} {N N₁ : Nat} {ps₂ : PureState} (hw : w.OK N) {t t' : LBTerm}
    (hr : PRes decls S view cfg Sc st st₁ N N₁ w false (mkAppN (.const c us) as.toArray) t) {bs : List Expr}
    (hbs : ∀ a ∈ bs, FVarsIn w.In a ∧ ConstsIn Sc.all a)
    (hrun : (bs.foldlM (argStep g) t).runPure st₁ tc ⟨decls, view⟩ ⟨N₁⟩ = .ok ((t', st₂), ps₂)) :
    PRes decls S view cfg Sc st st₂ N ps₂.next w false (mkAppN (.const c us) (as ++ bs).toArray) t' := by
  have hv : ∀ cs : List Expr, Src.visitsHead (mkAppN (.const c us) cs.toArray) = false := fun cs => visitsHead_isApp (isApp_mk _ _ _)
  have := args_over ih hSc hp hw bs (e := mkAppN (.const c us) as.toArray) (by rw [hv]; exact hr)
    (.inr (by rw [spine_mk]; dsimp only; rw [hh]; exact ⟨hb, by omega⟩)) hbs hrun
  rw [← mkAppN_append₁, hv] at this
  exact this

end head

theorem mkApps_ne_box : ∀ (ts : List LBTerm) {t : LBTerm}, t ≠ .box → mkApps t ts ≠ .box
  | [], _, h => h
  | _ :: ts, _, _ => mkApps_ne_box ts (fun h => by cases h)

/-- What the form of the head says of the constant. -/
theorem headAt_ctor {c : Name} {us : List Level} {cv : ConstructorVal} {iv : InductiveVal}
    (h : headW (sAt decls .nil .nil) (.const c us) = .ctor cv iv) : casesInfo? decls c = none ∧
      findConst decls c = some (.ctorInfo cv) ∧ findConst decls cv.induct = some (.inductInfo iv) := by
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
    · rename_i cv' hcv
      split at h
      · rename_i iv' hiv
        cases h
        refine ⟨rfl, hcv, ?_⟩
        unfold WCtx.indOf at hiv
        split at hiv <;> cases hiv
        assumption
      · cases h
    · split at h <;> cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h

theorem headAt_cases {c : Name} {us : List Level} {ci : CasesInfo} {iv : InductiveVal}
    (h : headW (sAt decls .nil .nil) (.const c us) = .cases ci iv) : casesInfo? decls c = some ci ∧
      findConst decls ci.indName = some (.inductInfo iv) := by
  unfold headW at h
  dsimp only [Option.bind] at h
  cases h0 : casesInfo? decls c with
  | some ci =>
    rw [h0] at h
    dsimp only at h
    split at h <;> cases h
    rename_i hiv
    exact ⟨rfl, hiv⟩
  | none =>
    rw [h0] at h
    dsimp only at h
    split at h
    · split at h <;> cases h
    · split at h <;> cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h

theorem headAt_recr {c : Name} {us : List Level} {r : RecursorVal}
    (h : headW (sAt decls .nil .nil) (.const c us) = .recr r) : casesInfo? decls c = none ∧
      findConst decls c = some (.recInfo r) := by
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
    · split at h <;> cases h
    · rename_i hr; cases h; exact ⟨rfl, hr⟩
    · cases h
    · cases h
    · cases h
    · cases h

theorem headAt_cst {c c' : Name} {us us' : List Level}
    (h : headW (sAt decls .nil .nil) (.const c us) = .cst c' us') : casesInfo? decls c = none ∧
      ((∃ d, findConst decls c = some (.defnInfo d)) ∨ (∃ d, findConst decls c = some (.opaqueInfo d)) ∨
        ∃ d, findConst decls c = some (.axiomInfo d)) ∧ c' = c ∧ us' = us := by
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
    · split at h <;> cases h
    · cases h
    · rename_i hr; cases h; exact ⟨rfl, .inl ⟨_, hr⟩, rfl, rfl⟩
    · rename_i hr; cases h; exact ⟨rfl, .inr (.inl ⟨_, hr⟩), rfl, rfl⟩
    · rename_i hr; cases h; exact ⟨rfl, .inr (.inr ⟨_, hr⟩), rfl, rfl⟩
    · cases h

theorem lbSpine_mkApps (t : LBTerm) (h : ∀ as, lbSpine t as = (t, as)) (ts : List LBTerm) : lbSpine (mkApps t ts) .nil = (t, ts) := by
  have key : ∀ (ts : List LBTerm) (t : LBTerm) (as : List LBTerm), lbSpine (mkApps t ts) as = lbSpine t (ts ++ as) := by
    intro ts
    induction ts with
    | nil => intro t as; rfl
    | cons a ts ih => intro t as; rw [mkApps, ih]; rfl
  rw [key, List.append_nil, h]

/-- **A constructor with at least its arguments.** -/
theorem visit_ctor (hS : Setting decls S view cfg) {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k)
    (hSc : Scoped decls view cfg Sc) {c : Name} {us : List Level} {cv : ConstructorVal} {iv : InductiveVal} (hc : findConst decls c = some (.ctorInfo cv))
    (hh : headW (sAt decls .nil .nil) (.const c us) = .ctor cv iv) :
    KontOK decls S view cfg Sc (cv.numParams + cv.numFields) c us fun _ args => visitConstructor (m := PureM) g c args := by
  intro as hlen hcs w N st st' tc ps' t hw he hst hp hrun
  have he := fvarsIn_mk.1 he
  dsimp only at hrun
  cases g with
  | zero => rw [visitConstructor] at hrun; cases hrun
  | succ j =>
  obtain ⟨iv', st₁, h1, h2, h3, h4, h5, hrun⟩ := ctor_run hS (Sc := Sc) hc hlen hp.cfg hst hrun
  obtain ⟨i, rfl, hfold⟩ := visitAppArgs_run hrun
  clear hrun
  have ih' := ih i (by omega)
  have hiv := (headAt_ctor hh).2.2
  rw [hiv] at h1; cases h1
  rw [← List.take_append_drop (cv.numParams + cv.numFields) as] at hfold hcs he ⊢
  have hlen' : (as.take (cv.numParams + cv.numFields)).length = cv.numParams + cv.numFields := by
    rw [List.length_take]; omega
  generalize as.take (cv.numParams + cv.numFields) = as₁ at hfold hcs he hlen' ⊢
  generalize as.drop (cv.numParams + cv.numFields) = as₂ at hfold hcs he ⊢
  obtain ⟨y, st₂, ps₂, hr1, hr2⟩ := foldl_append_run hfold
  refine exact_ok hh nofun (as := as₁) (by exact hlen'.symm) ih' hSc hp hw (N₁ := ps₂.next) (fun f bs hs hin => ?_)
    (fun a ha => ⟨he a (List.mem_append_right _ ha), hcs a (List.mem_append_right _ ha)⟩) hr2
  obtain ⟨f, er, rfl, -⟩ := src_false hs
  have hs := src_head hh nofun nofun (as := as₁) (by exact hlen'.symm) hs
  unfold Src.head at hs
  dsimp only at hs
  obtain ⟨u, hu, hs⟩ := bind_ok hs
  obtain ⟨bs₁, hs1, hs⟩ := bind_ok hs
  cases hs
  obtain ⟨ts, rfl, k1, k2, k3, k4, k5⟩ := args_exact ih' hSc hp as₁ hw h2
    (fun a ha => ⟨he a (List.mem_append_left _ ha), hcs a (List.mem_append_left _ ha)⟩) hr1 hs1 hin.right
  have hk : OutOK w (.construct (WCtx.iid iv) cv.cidx .nil) := ⟨rfl, fun y hy => by simp [hasFVar, hasFVarL] at hy⟩
  refine ⟨⟨k1.inv, h3.trans k1.ext, k1.next⟩, .mkApps ts hk k2,
    (Reg.mono (reg_natAt hiv h4) k1.ext).append k3, fun h0 lenv hl => ?_, ?_⟩
  swap
  · unfold ModAt
    rw [mod_head hh nofun nofun (by exact hlen'.symm), closeAt_mkApps, closeAt_ctor, an_mkApps', k5]
    rfl
  rw [closeAt_mkApps, closeAt_ctor]
  refine walk_head hh nofun nofun (by exact hlen'.symm) (mkApps_ne_box _ (fun h => by cases h)) ?_
  unfold walkHead
  rw [lbSpine_mkApps _ fun _ => rfl]
  dsimp only
  have hd : (wAt decls S lenv w.lps w.p).declB iv true = true := h5 lenv (k1.ext.later.trans hl) true hu
  rw [hd, k4 h0 lenv hl]
  simp [iidB]

end NaturalModel.E4.Gen
