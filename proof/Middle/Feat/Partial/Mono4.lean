import EraseProof.Core.Collect

/-!
# The names dropped from the work list of the dependency closure

The fragment test computes the declarations that a term uses, depth first, with a work list of
names and an accumulator of declarations. `dropKnown` shortens the work list. The theorem
`dropKnown_known` says that this loses no name: every name of the work list is still in the
shortened list, or it is the name of a declaration of the accumulator. The proof that the roots
of a closure are in its result uses it (`closureM_roots`).

Counterpart: none.
-/

open Lean Erasure EraseProof
open EraseProof.CollectSub (viewFind_eq dropKnown_sub exprConsts_mem closureStep_cases closureStep_eq)

namespace Middle.Feat.Partial

/-- `dropKnown` drops only names of declarations of the accumulator. -/
theorem dropKnown_known {view : EnvView} {cfg : ErasureConfig} {acc : List ConstantInfo} :
    ∀ {todo todo' : List Name}, dropKnown view cfg acc todo = .ok todo' →
      ∀ m ∈ todo, m ∈ todo' ∨ m ∈ acc.map (·.name)
  | [], _, _, m, hm => by cases hm
  | n :: todo, todo', h, m, hm => by
    rw [dropKnown] at h
    have hk : (findConst acc n).isSome → n ∈ acc.map (·.name) := by
      intro hs
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      unfold findConst at hx
      have hmem := List.mem_of_find?_eq_some hx
      have hn := List.find?_some hx
      exact List.mem_map.2 ⟨x, hmem, by simpa using hn⟩
    split at h
    · rename_i hx
      obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr (hk (by rw [hx]; rfl))
      · exact dropKnown_known h m hm
    · rename_i hx
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr (hk (by rw [hx]; rfl))
      · exact dropKnown_known h m hm
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact .inl hm

/-- The companion a step adds is a recursor that the view answers at its name. -/
theorem closureStep_companion {view : EnvView} {cfg : ErasureConfig} {ci : ConstantInfo}
    {skip : Bool} {ns : List Name} {r : ConstantInfo} (h : closureStep view cfg ci skip = .ok (ns, some r)) :
    (∃ R, r = .recInfo R) ∧ view.find? r.name = some r := by
  replace h := (closureStep_cases h).resolve_right fun ⟨_, h0, _⟩ => nomatch h0
  rw [closureStep_eq] at h
  unfold closureStepV at h
  obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
  obtain ⟨ty, -, h⟩ := OracleWhnf.ok_of_bind h
  cases ci with
  | defnInfo d =>
    dsimp only at h
    split at h
    · rename_i I R ctors hrec
      obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
      cases h
      unfold recognizeCasesOn at hrec
      split at hrec
      · split at hrec
        · rename_i I' R' hI hR
          obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 hrec
          cases he
          obtain ⟨hf, hn⟩ := viewFind_eq hR
          exact ⟨⟨_, rfl⟩, by rw [hn]; exact hf⟩
        · cases hrec
      · cases hrec
    · split at h
      · obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
        obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
        simp [pure, Except.pure] at h
      · obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
        obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
        simp [pure, Except.pure] at h
  | inductInfo iv =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, h⟩ := h
    split at h
    · rename_i r' _ hv
      cases h
      obtain ⟨hf, hn⟩ := viewFind_eq hv
      exact ⟨⟨_, rfl⟩, by rw [hn]; exact hf⟩
    · cases h
  | opaqueInfo o =>
    obtain ⟨_, -, h⟩ := OracleWhnf.ok_of_bind h
    cases h
  | _ => cases h

/-- A step at a recursor reads the constants of its type and its siblings. -/
theorem closureStep_recInfo {view : EnvView} {cfg : ErasureConfig} {R : RecursorVal}
    {skip : Bool} {ns : List Name} {ro : Option ConstantInfo}
    (h : closureStep view cfg (.recInfo R) skip = .ok (ns, ro)) :
    ∃ tys, exprConsts cfg (ConstantInfo.recInfo R).type = .ok tys ∧
      ns = tys ++ companionSiblings view cfg (.recInfo R) ∧ ro = none := by
  replace h := (closureStep_cases h).resolve_right fun ⟨h0, _⟩ => nomatch h0
  rw [closureStep_eq] at h
  unfold closureStepV at h
  obtain ⟨u, hu, h⟩ := OracleWhnf.ok_of_bind h
  obtain ⟨ty, hty, h⟩ := OracleWhnf.ok_of_bind h
  cases h
  have hcs : companionSiblings view cfg (.recInfo R) =
      (R.all.map mkRecName).filter (· != R.name) := by
    simp only [companionSiblings, hu]
  exact ⟨ty, hty, by rw [hcs], rfl⟩

/-- **A declaration's step stays in `D` and the work list `todo`.** -/
def StepIn (view : EnvView) (cfg : ErasureConfig) (skip : Bool) (D : List ConstantInfo) (todo : List Name)
    (x : ConstantInfo) : Prop :=
  (∀ ns ro, closureStep view cfg x skip = .ok (ns, ro) →
    (∀ m ∈ ns, m ∈ D.map (·.name) ∨ m ∈ todo) ∧ ∀ r, ro = some r → r ∈ D) ∧
  ((∃ R, x = .recInfo R) → ∀ tys, exprConsts cfg x.type = .ok tys →
    ∀ m ∈ tys ++ companionSiblings view cfg x, m ∈ D.map (·.name) ∨ m ∈ todo)

theorem StepIn.mono {view : EnvView} {cfg : ErasureConfig} {skip : Bool} {D D' : List ConstantInfo}
    {todo todo' : List Name} {x : ConstantInfo} (h : StepIn view cfg skip D todo x)
    (hD : ∀ y ∈ D, y ∈ D') (ht : ∀ m ∈ todo, m ∈ D'.map (·.name) ∨ m ∈ todo') :
    StepIn view cfg skip D' todo' x := by
  have hm : ∀ m, m ∈ D.map (·.name) ∨ m ∈ todo → m ∈ D'.map (·.name) ∨ m ∈ todo' := by
    rintro m (hm | hm)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
      exact .inl (List.mem_map_of_mem (hD y hy))
    · exact ht m hm
  refine ⟨fun ns ro hs => ?_, fun hR tys ht' m hm' => hm m (h.2 hR tys ht' m hm')⟩
  obtain ⟨h1, h2⟩ := h.1 ns ro hs
  exact ⟨fun m hm' => hm m (h1 m hm'), fun r hr => hD r (h2 r hr)⟩

/-- **The result of a run of the closure is closed under its steps.** -/
theorem closure_closed {view : EnvView} {cfg : ErasureConfig} {skip : Bool} :
    ∀ {f : Nat} {todo : List Name} {acc : List ConstantInfo} {cases : List Name}
      {res : List ConstantInfo × List Name},
    closure view cfg f todo acc cases skip = .ok res →
    (∀ x ∈ acc, view.find? x.name = some x ∧ StepIn view cfg skip acc todo x) →
    ∀ x ∈ res.1, view.find? x.name = some x ∧ StepIn view cfg skip res.1 [] x
  | 0, todo, acc, cases, res, h, hacc => by
    rw [closure] at h
    obtain ⟨todo', hd, h⟩ := OracleWhnf.ok_of_bind h
    have hknown := dropKnown_known hd
    cases todo' with
    | nil =>
      cases h
      intro x hx
      obtain ⟨hf, hs⟩ := hacc x hx
      refine ⟨hf, hs.mono (fun y hy => hy) fun m hm => ?_⟩
      rcases hknown m hm with hm' | hm'
      · cases hm'
      · exact .inl hm'
    | cons => cases h
  | f + 1, todo, acc, cases, res, h, hacc => by
    rw [closure] at h
    obtain ⟨todo', hd, h⟩ := OracleWhnf.ok_of_bind h
    have hknown := dropKnown_known hd
    cases todo' with
    | nil =>
      cases h
      intro x hx
      obtain ⟨hf, hs⟩ := hacc x hx
      refine ⟨hf, hs.mono (fun y hy => hy) fun m hm => ?_⟩
      rcases hknown m hm with hm' | hm'
      · cases hm'
      · exact .inl hm'
    | cons n todo'' =>
      dsimp only at h
      cases hf : view.find? n with
      | none => rw [hf] at h; cases h
      | some ci =>
        rw [hf] at h
        dsimp only at h
        by_cases hname : (ci.name != n) = true
        · rw [ite_eq_left hname] at h; cases h
        rw [ite_eq_right hname] at h
        have hcn : ci.name = n := by simpa using hname
        obtain ⟨⟨ns, ro⟩, hcs, h⟩ := OracleWhnf.ok_of_bind h
        have hold : ∀ (acc' : List ConstantInfo) (tdo : List Name), (∀ y ∈ ci :: acc, y ∈ acc') →
            (∀ m ∈ todo'', m ∈ tdo) → ∀ x ∈ acc, StepIn view cfg skip acc' tdo x := by
          intro acc' tdo hA hT x hx
          refine (hacc x hx).2.mono (fun y hy => hA y (List.mem_cons_of_mem _ hy)) fun m hm => ?_
          rcases hknown m hm with hm' | hm'
          · rcases List.mem_cons.1 hm' with rfl | hm'
            · exact .inl (List.mem_map.2 ⟨ci, hA ci List.mem_cons_self, hcn⟩)
            · exact .inr (hT m hm')
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm'
            exact .inl (List.mem_map_of_mem (hA y (List.mem_cons_of_mem _ hy)))
        have hci : ∀ (acc' : List ConstantInfo) (tdo : List Name), (∀ m ∈ ns, m ∈ tdo) →
            (∀ r, ro = some r → r ∈ acc') → StepIn view cfg skip acc' tdo ci := by
          intro acc' tdo hT hR
          refine ⟨fun ns' ro' hs' => ?_, fun hrec tys htys m hm => ?_⟩
          · rw [hcs] at hs'
            cases hs'
            exact ⟨fun m hm => .inr (hT m hm), hR⟩
          · obtain ⟨R, rfl⟩ := hrec
            obtain ⟨tys', htys', hns, -⟩ := closureStep_recInfo hcs
            rw [htys] at htys'
            cases htys'
            exact .inr (hT m (hns ▸ hm))
        have hcif : view.find? ci.name = some ci := hcn ▸ hf
        cases ro with
        | none =>
          refine closure_closed h fun x hx => ?_
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨hcif, hci _ _ (fun m hm => List.mem_append_left _ hm) (fun r hr => nomatch hr)⟩
          · exact ⟨(hacc x hx).1, hold _ _ (fun y hy => hy) (fun m hm => List.mem_append_right _ hm)
              x hx⟩
        | some r =>
          obtain ⟨⟨R, rfl⟩, hrf⟩ := closureStep_companion hcs
          dsimp only at h
          by_cases hfa : (findConst acc (ConstantInfo.recInfo R).name).isSome = true
          · rw [ite_eq_left hfa] at h
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hfa
            unfold findConst at hy
            have hymem := List.mem_of_find?_eq_some hy
            have hyn : y.name = (ConstantInfo.recInfo R).name := by simpa using List.find?_some hy
            have hyr : y = .recInfo R := by
              have hy1 := (hacc y hymem).1
              rw [hyn, hrf] at hy1
              exact (Option.some.inj hy1).symm
            subst hyr
            refine closure_closed h fun x hx => ?_
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨hcif, hci _ _ (fun m hm => List.mem_append_left _ hm)
                (fun r hr => by cases hr; exact List.mem_cons_of_mem _ hymem)⟩
            · exact ⟨(hacc x hx).1, hold _ _ (fun y hy => hy)
                (fun m hm => List.mem_append_right _ hm) x hx⟩
          · rw [ite_eq_right hfa] at h
            obtain ⟨tys, htys, h⟩ := OracleWhnf.ok_of_bind h
            refine closure_closed h fun x hx => ?_
            have hA : ∀ y ∈ ci :: acc, y ∈ ConstantInfo.recInfo R :: ci :: acc :=
              fun y hy => List.mem_cons_of_mem _ hy
            rcases List.mem_cons.1 hx with rfl | hx
            · refine ⟨hrf, fun ns' ro' hs' => ?_, fun _ tys' htys' m hm => ?_⟩
              · obtain ⟨tys'', htys'', hns', hro'⟩ := closureStep_recInfo hs'
                rw [htys] at htys''
                cases htys''
                refine ⟨fun m hm => .inr ?_, fun r hr => by rw [hro'] at hr; cases hr⟩
                rw [hns'] at hm
                simp only [List.mem_append] at hm ⊢
                rcases hm with hm | hm
                · exact .inl (.inl (.inr hm))
                · exact .inl (.inr hm)
              · rw [htys] at htys'
                cases htys'
                simp only [List.mem_append] at hm ⊢
                rcases hm with hm | hm
                · exact .inr (.inl (.inl (.inr hm)))
                · exact .inr (.inl (.inr hm))
            · rcases List.mem_cons.1 hx with rfl | hx
              · exact ⟨hcif, hci _ _ (fun m hm => by simp [hm])
                  (fun r hr => by cases hr; exact List.mem_cons_self)⟩
              · exact ⟨(hacc x hx).1, hold _ _ hA (fun m hm => by simp [hm]) x hx⟩

/-- **A run whose work list holds names of a closed list stays in it** (as `closure_sub`). -/
theorem closure_within {view : EnvView} {cfg : ErasureConfig} {skip : Bool} {D : List ConstantInfo}
    (hD : ∀ x ∈ D, view.find? x.name = some x ∧ StepIn view cfg skip D [] x) :
    ∀ {f : Nat} {todo : List Name} {acc : List ConstantInfo} {cases : List Name}
      {res : List ConstantInfo × List Name},
    closure view cfg f todo acc cases skip = .ok res → (∀ x ∈ acc, x ∈ D) →
    (∀ m ∈ todo, m ∈ D.map (·.name)) → ∀ x ∈ res.1, x ∈ D
  | 0, todo, acc, cases, res, h, hacc, _ => by
    rw [closure] at h
    obtain ⟨todo', -, h⟩ := OracleWhnf.ok_of_bind h
    split at h
    · cases h; exact hacc
    · cases h
  | f + 1, todo, acc, cases, res, h, hacc, htodo => by
    rw [closure] at h
    obtain ⟨todo', hd, h⟩ := OracleWhnf.ok_of_bind h
    have hsub := dropKnown_sub hd
    cases todo' with
    | nil => cases h; exact hacc
    | cons n todo'' =>
      have hn : n ∈ D.map (·.name) := htodo n (hsub n List.mem_cons_self)
      have htl : ∀ m ∈ todo'', m ∈ D.map (·.name) :=
        fun m hm => htodo m (hsub m (List.mem_cons_of_mem _ hm))
      dsimp only at h
      cases hf : view.find? n with
      | none => rw [hf] at h; cases h
      | some ci =>
        rw [hf] at h
        dsimp only at h
        obtain ⟨y, hyD, hyn⟩ := List.mem_map.1 hn
        have hciD : ci ∈ D := by
          have := (hD y hyD).1
          rw [hyn, hf] at this
          cases this
          exact hyD
        by_cases hname : (ci.name != n) = true
        · rw [ite_eq_left hname] at h; cases h
        rw [ite_eq_right hname] at h
        obtain ⟨⟨ns, ro⟩, hcs, h⟩ := OracleWhnf.ok_of_bind h
        obtain ⟨hns, hro⟩ := (hD ci hciD).2.1 ns ro hcs
        have hns' : ∀ m ∈ ns, m ∈ D.map (·.name) := fun m hm => by
          rcases hns m hm with hm | hm
          · exact hm
          · cases hm
        have hacc' : ∀ x ∈ ci :: acc, x ∈ D := by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hciD
          · exact hacc x hx
        cases ro with
        | none =>
          exact closure_within hD h hacc' fun m hm => by
            rcases List.mem_append.1 hm with hm | hm
            · exact hns' m hm
            · exact htl m hm
        | some r =>
          have hrD := hro r rfl
          obtain ⟨⟨R, rfl⟩, -⟩ := closureStep_companion hcs
          dsimp only at h
          by_cases hfa : (findConst acc (ConstantInfo.recInfo R).name).isSome = true
          · rw [ite_eq_left hfa] at h
            exact closure_within hD h hacc' fun m hm => by
              rcases List.mem_append.1 hm with hm | hm
              · exact hns' m hm
              · exact htl m hm
          · rw [ite_eq_right hfa] at h
            obtain ⟨tys, htys, h⟩ := OracleWhnf.ok_of_bind h
            have hcomp := (hD _ hrD).2.2 ⟨R, rfl⟩ tys htys
            refine closure_within hD h ?_ fun m hm => ?_
            · intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · exact hrD
              · exact hacc' x hx
            · simp only [List.mem_append] at hm
              rcases hm with ((hm | hm) | hm) | hm
              · exact hns' m hm
              · rcases hcomp m (List.mem_append_left _ hm) with h' | h'
                · exact h'
                · cases h'
              · rcases hcomp m (List.mem_append_right _ hm) with h' | h'
                · exact h'
                · cases h'
              · exact htl m hm

/-- **Monotonicity of the fragment test's closure in its root**: the closure of `e` is inside the
closure of a root `e'` whose closure has `e`'s constants (and `Nat` when `e` has a literal). Both closures read
the kernel values of functions with a compiled body, or both do not (`skip`): with these values the closure of `e` can hold declarations
that the closure of `e'` without them does not. -/
theorem collectDepsWith_mono {view : EnvView} {cfg : ErasureConfig} {skip : Bool} {e e' : Lean.Expr}
    {decls decls' : List ConstantInfo} (h : collectDepsWith skip view cfg e = .ok decls)
    (h' : collectDepsWith skip view cfg e' = .ok decls')
    (hc : ConstsIn (fun c => (findDecl decls' c).isSome) e)
    (hnat : HasNatLit e = true → (findDecl decls' ``Nat).isSome) : SubEnv decls decls' := by
  unfold collectDepsWith at h h'
  obtain ⟨cs', -, h'⟩ := OracleWhnf.ok_of_bind h'
  obtain ⟨⟨ds', cases'⟩, hcl', h'⟩ := OracleWhnf.ok_of_bind h'
  have hdecls' : decls' = ds' := by
    dsimp only at h'
    repeat' (first | (cases h'; rfl) | cases h' | split at h')
  subst hdecls'
  have hclosed := closure_closed hcl' (fun x hx => nomatch hx)
  obtain ⟨cs, hcs, h⟩ := OracleWhnf.ok_of_bind h
  obtain ⟨⟨ds, cases⟩, hcl, h⟩ := OracleWhnf.ok_of_bind h
  have hdecls : decls = ds := by
    dsimp only at h
    repeat' (first | (cases h; rfl) | cases h | split at h)
  subst hdecls
  have hname : ∀ c, (findDecl decls' c).isSome → c ∈ decls'.map (·.name) := by
    intro c hc'
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hc'
    obtain ⟨hym, hyn⟩ := findDecl_eq_some hy
    exact List.mem_map.2 ⟨y, hym, hyn⟩
  have hin := closure_within hclosed hcl (fun x hx => nomatch hx)
    (fun m hm => hname m (exprConsts_mem hcs hc hnat m hm))
  intro ci hci
  have hciD := hin ci hci
  cases hfd : findDecl decls' ci.name with
  | none =>
    unfold findDecl at hfd
    have := List.find?_eq_none.1 hfd ci hciD
    simp at this
  | some y =>
    obtain ⟨hym, hyn⟩ := findDecl_eq_some hfd
    have h1 := (hclosed y hym).1
    rw [hyn, (hclosed ci hciD).1] at h1
    cases h1
    rfl

end Middle.Feat.Partial
