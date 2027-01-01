import EraseProof.Machine.SrcRestrict

/-!
# The run of `closureM`

`closureM_ok` describes a successful run of the closure of the `.machine` fragment test (`closureM`,
`LeanToLambdaBox/Erasure/Entry.lean`), whose `@[extern]` leaves (`externLeaf`) contribute the constants of their type only: every
declaration of the result is scanned (`ScannedM`: by `closureStep`, as a companion recursor, or as a
leaf with the names of its type covered), every name of the work list is covered, and the result
is a duplicate-free list of declarations of the program. `collectDepsMachine_ok` reads the checks
of `collectDepsMachine`, which give injective kernames and λ□ block names
(`KernameInj.of_findCollision`, `BlockNamesInj.of_findBlockCollision`).

Counterpart: none (MetaRocq's erasure takes a closed environment).
-/

open Lean Erasure EraseProof
open EraseProof.CollectSpec EraseProof.CollectSub EraseProof.NonRec EraseProof.Extend

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- `CollectSpec.Scanned`, or an `@[extern]` leaf whose type's names satisfy `C`, or a definition with a compiled body, of which the type, that
body and the block are read, and not the value. -/
def ScannedM (view : EnvView) (cfg : ErasureConfig) (C : Name → Prop) (l : List ConstantInfo)
    (cs : List Name) (ci : ConstantInfo) : Prop :=
  Scanned view cfg C l cs ci ∨
    (externLeaf view cfg ci = true ∧ ∃ tys, exprConsts cfg ci.type = .ok tys ∧ ∀ n ∈ tys, C n) ∨
    (compiledLeaf view cfg ci = true ∧ ∃ ns, compiledReads view cfg ci = .ok ns ∧ ∀ n ∈ ns, C n)

theorem ScannedM.mono {view : EnvView} {cfg : ErasureConfig} {C C' : Name → Prop}
    {l l' : List ConstantInfo} {cs cs' : List Name} {ci : ConstantInfo} (hC : ∀ n, C n → C' n)
    (hl : ∀ x ∈ l, x ∈ l') (hcs : ∀ m ∈ cs, m ∈ cs') (h : ScannedM view cfg C l cs ci) :
    ScannedM view cfg C' l' cs' ci := by
  rcases h with h | ⟨hleaf, tys, h1, h2⟩ | ⟨hleaf, tys, h1, h2⟩
  · exact .inl (h.mono hC hl hcs)
  · exact .inr (.inl ⟨hleaf, tys, h1, fun n hn => hC n (h2 n hn)⟩)
  · exact .inr (.inr ⟨hleaf, tys, h1, fun n hn => hC n (h2 n hn)⟩)

/-- What a run of `closureM` returns, from an accumulator of the program whose declarations are
scanned up to the work list and the names `W`, which wait in an outer run. -/
theorem closureM_okW (hP : ProgEnv P ζ E B) {view : EnvView} (hview : ViewAgrees view P)
    {cfg : ErasureConfig} (hpn : PreNames P view cfg) :
    ∀ {f : Nat} {s : Bool} {W : Name → Prop} {todo : List Name} {acc : List ConstantInfo}
    {cases : List Name} {res : List ConstantInfo × List Name},
    closureM view cfg f s todo acc cases = .ok res →(∀ ci ∈ acc, ci ∈ P) →
    (∀ n ∈ todo, n ∈ P.map (·.name)) → (acc.map (·.name)).Nodup →
    (∀ ci ∈ acc, ScannedM view cfg (fun n => Covered view cfg acc n ∨ n ∈ todo ∨ W n) acc cases ci) →
    (∀ ci ∈ res.1, ci ∈ P) ∧ (res.1.map (·.name)).Nodup ∧ (∀ ci ∈ acc, ci ∈ res.1) ∧
      (∀ m ∈ cases, m ∈ res.2) ∧ (∀ n ∈ todo, Covered view cfg res.1 n) ∧
      ∀ ci ∈ res.1, ScannedM view cfg (fun n => Covered view cfg res.1 n ∨ W n) res.1 res.2 ci
  | 0, _, W, todo, acc, cases, res, h, hacc, _, hnd, hsc => by
    rw [closureM] at h
    obtain ⟨todo', hd, h⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨⟨pre, hpre, hcov⟩, -⟩ := dropKnown_ok hd
    split at h
    · cases h
      rw [List.append_nil] at hpre
      subst hpre
      exact ⟨hacc, hnd, fun _ h => h, fun _ h => h, hcov, fun ci hci =>
        (hsc ci hci).mono (fun n hn => hn.elim .inl fun h => h.elim (fun h => .inl (hcov n h)) .inr) (fun _ h => h) (fun _ h => h)⟩
    · cases h
  | f + 1, s, W, todo, acc, cases, res, h0, hacc, htodo, hnd, hsc => by
    rw [closureM] at h0
    obtain ⟨todo', hd, h⟩ := OracleWhnf.ok_of_bind h0
    clear h0
    obtain ⟨⟨pre, hpre, hcov⟩, hnone⟩ := dropKnown_ok hd
    cases todo' with
    | nil =>
      cases h
      rw [List.append_nil] at hpre
      subst hpre
      exact ⟨hacc, hnd, fun _ h => h, fun _ h => h, hcov, fun ci hci =>
        (hsc ci hci).mono (fun n hn => hn.elim .inl fun h => h.elim (fun h => .inl (hcov n h)) .inr) (fun _ h => h) (fun _ h => h)⟩
    | cons n todo'' =>
      subst hpre
      have hn : n ∈ P.map (·.name) := htodo n (by simp)
      have htl : ∀ m ∈ todo'', m ∈ P.map (·.name) := fun m hm => htodo m (by simp [hm])
      have hnacc : findConst acc n = none := hnone n todo'' rfl
      dsimp only at h
      cases hf : view.find? n with
      | none => rw [hf] at h; cases h
      | some ci =>
        rw [hf] at h
        dsimp only at h
        have hciP : ci ∈ P := view_mem hview hn hf
        by_cases hname : (ci.name != n) = true
        · rw [ite_eq_left hname] at h; cases h
        rw [ite_eq_right hname] at h
        have hcn : ci.name = n := by simpa using hname
        have hnd1 : ((ci :: acc).map (·.name)).Nodup := by
          rw [List.map_cons, List.nodup_cons]
          exact ⟨hcn ▸ not_mem_of_findDecl_none hnacc, hnd⟩
        have hacc1 : ∀ cj ∈ ci :: acc, cj ∈ P := by
          intro cj hcj
          rcases List.mem_cons.1 hcj with rfl | hcj
          · exact hciP
          · exact hacc cj hcj
        -- a declaration of which the names `tys` are read, and no companion
        have leaf : ∀ {tys : List Name}, (∃ d, ci = .defnInfo d) → (∀ m ∈ tys, m ∈ P.map (·.name)) →
            closureM view cfg f s (tys ++ todo'') (ci :: acc) cases = .ok res →
            (∀ {C : Name → Prop} {l cs}, (∀ m ∈ tys, C m) → ScannedM view cfg C l cs ci) →
            (∀ ci ∈ res.1, ci ∈ P) ∧ (res.1.map (·.name)).Nodup ∧ (∀ ci ∈ acc, ci ∈ res.1) ∧
              (∀ m ∈ cases, m ∈ res.2) ∧ (∀ m ∈ pre ++ n :: todo'', Covered view cfg res.1 m) ∧
              ∀ ci ∈ res.1, ScannedM view cfg (fun n => Covered view cfg res.1 n ∨ W n) res.1 res.2 ci := by
          intro tys hdef htyP h hsci
          have hcovn : Covered view cfg (ci :: acc) n :=
            ⟨ci, List.mem_cons_self, hcn, fun R hR => by obtain ⟨d, rfl⟩ := hdef; cases hR⟩
          obtain ⟨r1, r2, r3, r4, r5, r6⟩ := closureM_okW hP hview hpn h hacc1
            (fun m hm => by
              rcases List.mem_append.1 hm with hm | hm
              · exact htyP m hm
              · exact htl m hm) hnd1
            (fun cj hcj => by
              rcases List.mem_cons.1 hcj with rfl | hcj
              · exact hsci fun m hm => .inr (.inl (List.mem_append_left _ hm))
              · refine (hsc cj hcj).mono (fun m hm => ?_) (fun x hx => List.mem_cons_of_mem _ hx)
                  (fun _ h => h)
                rcases hm with hm | hm | hm
                · exact .inl (hm.mono fun x hx => List.mem_cons_of_mem _ hx)
                · simp only [List.mem_append, List.mem_cons] at hm
                  rcases hm with hm | rfl | hm
                  · exact .inl ((hcov m hm).mono fun x hx => List.mem_cons_of_mem _ hx)
                  · exact .inl hcovn
                  · exact .inr (.inl (List.mem_append_right _ hm))
                · exact .inr (.inr hm))
          refine ⟨r1, r2, fun x hx => r3 x (List.mem_cons_of_mem _ hx), r4, ?_, r6⟩
          intro m hm
          simp only [List.mem_append, List.mem_cons] at hm
          rcases hm with hm | rfl | hm
          · exact (hcov m hm).mono fun x hx => r3 x (List.mem_cons_of_mem _ hx)
          · exact hcovn.mono r3
          · exact r5 m (List.mem_append_right _ hm)
        by_cases hleaf : externLeaf view cfg ci = true
        · rw [ite_eq_left hleaf] at h
          obtain ⟨tys, htys, h⟩ := OracleWhnf.ok_of_bind h
          exact leaf (by cases ci <;> simp [externLeaf] at hleaf; exact ⟨_, rfl⟩)
            ((ProgEnv.names_closed hP _ hciP).type.exprConsts htys) h fun hC => .inr (.inl ⟨hleaf, tys, htys, hC⟩)
        rw [ite_eq_right hleaf] at h
        -- the kernel value is left out
        have out : compiledLeaf view cfg ci = true →
            (compiledReads view cfg ci >>= fun ns => closureM view cfg f s (ns ++ todo'') (ci :: acc) cases) = .ok res →
            (∀ ci ∈ res.1, ci ∈ P) ∧ (res.1.map (·.name)).Nodup ∧ (∀ ci ∈ acc, ci ∈ res.1) ∧
              (∀ m ∈ cases, m ∈ res.2) ∧ (∀ m ∈ pre ++ n :: todo'', Covered view cfg res.1 m) ∧
              ∀ ci ∈ res.1, ScannedM view cfg (fun n => Covered view cfg res.1 n ∨ W n) res.1 res.2 ci := by
          intro hcl h
          obtain ⟨ns, hns, h⟩ := OracleWhnf.ok_of_bind h
          obtain ⟨d, rfl, hp, -⟩ := compiledLeaf_iff.1 hcl
          refine leaf ⟨d, rfl⟩ (fun m hm => ?_) h fun hC => .inr (.inr ⟨hcl, ns, hns, hC⟩)
          obtain ⟨-, ty, ps, hty, rfl, hps, -⟩ := compiledReads_ok hns
          obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hp
          rcases List.mem_append.1 hm with hm | hm
          · rcases List.mem_append.1 hm with hm | hm
            · exact (ProgEnv.names_closed hP _ hciP).type.exprConsts hty m hm
            · exact (hpn.1 _ hciP p hp).exprConsts (hps p hp) m hm
          · exact hpn.2 d hciP m hm
        by_cases hrl : recursorLeaf view cfg ci = true
        · rw [ite_eq_left hrl] at h
          exact out (Bool.and_eq_true _ _ ▸ hrl).1 h
        rw [ite_eq_right hrl] at h
        by_cases hcl : (!s && compiledLeaf view cfg ci) = true
        · rw [ite_eq_left hcl] at h
          split at h
          -- the kernel value is read, with all that it needs
          · rename_i acc' cases' h'
            obtain ⟨q1, q2, q3, q4, q5, q6⟩ := closureM_okW hP hview hpn (W := fun m => m ∈ todo'' ∨ W m) h' hacc
              (fun m hm => by rw [List.mem_singleton.1 hm]; exact hn) hnd (fun cj hcj => by
                refine (hsc cj hcj).mono (fun m hm => ?_) (fun _ h => h) (fun _ h => h)
                rcases hm with hm | hm | hm
                · exact .inl hm
                · simp only [List.mem_append, List.mem_cons] at hm
                  rcases hm with hm | rfl | hm
                  · exact .inl (hcov m hm)
                  · exact .inr (.inl List.mem_cons_self)
                  · exact .inr (.inr (.inl hm))
                · exact .inr (.inr (.inr hm)))
            obtain ⟨r1, r2, r3, r4, r5, r6⟩ := closureM_okW hP hview hpn h q1 htl q2 q6
            refine ⟨r1, r2, fun x hx => r3 x (q3 x hx), fun m hm => r4 m (q4 m hm), fun m hm => ?_, r6⟩
            simp only [List.mem_append, List.mem_cons] at hm
            rcases hm with hm | rfl | hm
            · exact (hcov m hm).mono fun x hx => r3 x (q3 x hx)
            · exact (q5 m List.mem_cons_self).mono r3
            · exact r5 m hm
          exact out (Bool.and_eq_true _ _ ▸ hcl).2 h
        rw [ite_eq_right hcl] at h
        obtain ⟨⟨ns, ro⟩, hcs, h⟩ := OracleWhnf.ok_of_bind h
        obtain ⟨hns, hro⟩ := closureStep_sub hP hview hciP hpn hcs
        have hspec := closureStep_spec hcs
        have hcovn : Covered view cfg (ci :: acc) n := ⟨ci, List.mem_cons_self, hcn, fun _ _ => hspec.1⟩
        -- the new `cases`
        have hcases : ∀ m ∈ cases,
            m ∈ (if (match ci with | .defnInfo _ => true | _ => false) = true then n :: cases
              else cases) := by
          intro m hm; split <;> simp [hm]
        have hcasesn : ∀ d, ci = .defnInfo d →
            n ∈ (if (match ci with | .defnInfo _ => true | _ => false) = true then n :: cases
              else cases) := by
          intro d hd; subst hd; simp
        -- old declarations stay scanned
        have hold : ∀ (todo1 : List Name) (l : List ConstantInfo) (cs : List Name),
            (∀ m ∈ todo'', m ∈ todo1) → (∀ x ∈ ci :: acc, x ∈ l) → (∀ m ∈ cases, m ∈ cs) →
            ∀ cj ∈ acc, ScannedM view cfg (fun m => Covered view cfg l m ∨ m ∈ todo1 ∨ W m) l cs cj := by
          intro todo1 l cs ht hl hcs' cj hcj
          refine (hsc cj hcj).mono (fun m hm => ?_) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            hcs'
          rcases hm with hm | hm | hm
          · exact .inl (hm.mono fun x hx => hl x (List.mem_cons_of_mem _ hx))
          · simp only [List.mem_append, List.mem_cons] at hm
            rcases hm with hm | rfl | hm
            · exact .inl ((hcov m hm).mono fun x hx => hl x (List.mem_cons_of_mem _ hx))
            · exact .inl (hcovn.mono hl)
            · exact .inr (.inl (ht m hm))
          · exact .inr (.inr hm)
        have hpost : ∀ (l : List ConstantInfo) (cs : List Name), (∀ x ∈ ci :: acc, x ∈ l) →
            (∀ m ∈ todo'', Covered view cfg l m) → ∀ m ∈ pre ++ n :: todo'', Covered view cfg l m := by
          intro l cs hl ht m hm
          simp only [List.mem_append, List.mem_cons] at hm
          rcases hm with hm | rfl | hm
          · exact (hcov m hm).mono fun x hx => hl x (List.mem_cons_of_mem _ hx)
          · exact hcovn.mono hl
          · exact ht m hm
        cases ro with
        | none =>
          obtain ⟨r1, r2, r3, r4, r5, r6⟩ := closureM_okW hP hview hpn h hacc1
            (fun m hm => by
              rcases List.mem_append.1 hm with hm | hm
              · exact hns m hm
              · exact htl m hm) hnd1
            (fun cj hcj => by
              rcases List.mem_cons.1 hcj with rfl | hcj
              · refine .inl ?_; exact .inl ⟨ns, none, hcs, fun m hm => .inr (.inl (List.mem_append_left _ hm)), nofun,
                  nofun⟩
              · exact hold _ _ _ (fun m hm => List.mem_append_right _ hm) (fun _ h => h)
                  (fun _ h => h) cj hcj)
          exact ⟨r1, r2, fun x hx => r3 x (List.mem_cons_of_mem _ hx),
            fun m hm => r4 m hm,
            hpost _ cases r3 (fun m hm => r5 m (List.mem_append_right _ hm)), r6⟩
        | some r =>
          have hrP := hro r rfl
          obtain ⟨R, rfl⟩ := (hspec.2.2.2.2.2.2.2 _ rfl).1
          have hrn : (ConstantInfo.recInfo R).name ≠ ci.name := fun he => by
            have hce := eq_of_name hview hciP hrP he.symm
            rcases (hspec.2.2.2.2.2.2.2 _ rfl).2 with ⟨d, hd⟩ | ⟨iv, hiv⟩
            · rw [hd] at hce; cases hce
            · rw [hiv] at hce; cases hce
          dsimp only at h
          by_cases hfa : (findConst acc (ConstantInfo.recInfo R).name).isSome = true
          · rw [ite_eq_left hfa] at h
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hfa
            obtain ⟨hy1, hy2⟩ := findDecl_eq_some (l := acc) hy
            have hyr : y = .recInfo R := eq_of_name hview (hacc y hy1) hrP hy2
            subst hyr
            obtain ⟨r1, r2, r3, r4, r5, r6⟩ := closureM_okW hP hview hpn h hacc1
              (fun m hm => by
                rcases List.mem_append.1 hm with hm | hm
                · exact hns m hm
                · exact htl m hm) hnd1
              (fun cj hcj => by
                rcases List.mem_cons.1 hcj with rfl | hcj
                · refine .inl ?_; exact .inl ⟨ns, some _, hcs, fun m hm => .inr (.inl (List.mem_append_left _ hm)),
                    fun r hr => by cases hr; exact List.mem_cons_of_mem _ hy1,
                    fun r d _ hd => hcn ▸ hcasesn d hd⟩
                · exact hold _ _ _ (fun m hm => List.mem_append_right _ hm) (fun _ h => h)
                    hcases cj hcj)
            exact ⟨r1, r2, fun x hx => r3 x (List.mem_cons_of_mem _ hx),
              fun m hm => r4 m (hcases m hm),
              hpost _ cases r3 (fun m hm => r5 m (List.mem_append_right _ hm)), r6⟩
          · rw [ite_eq_right hfa] at h
            obtain ⟨tys, htys, h⟩ := OracleWhnf.ok_of_bind h
            have htyP := (ProgEnv.names_closed hP _ hrP).type.exprConsts htys
            have hl2 : ∀ x ∈ ci :: acc, x ∈ ConstantInfo.recInfo R :: ci :: acc :=
              fun x hx => List.mem_cons_of_mem _ hx
            obtain ⟨r1, r2, r3, r4, r5, r6⟩ := closureM_okW hP hview hpn h
              (fun cj hcj => by
                rcases List.mem_cons.1 hcj with rfl | hcj
                · exact hrP
                · exact hacc1 cj hcj)
              (fun m hm => by
                simp only [List.mem_append] at hm
                rcases hm with ((hm | hm) | hm) | hm
                · exact hns m hm
                · exact htyP m hm
                · exact CollectSub.companionSiblings_sub hP hrP m hm
                · exact htl m hm)
              (by
                rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, hnd1⟩
                rw [List.map_cons, List.mem_cons] at hm
                rcases hm with hm | hm
                · exact hrn hm
                · exact hfa (findDecl_isSome_iff.2 hm))
              (fun cj hcj => by
                rcases List.mem_cons.1 hcj with rfl | hcj
                · refine .inl ?_; exact .inr ⟨R, rfl, ⟨tys, htys, fun m hm => .inr (.inl (by simp [hm]))⟩,
                    fun m hm => .inr (.inl (by simp [hm])), ci,
                    List.mem_cons_of_mem _ List.mem_cons_self, ns, hcs⟩
                rcases List.mem_cons.1 hcj with rfl | hcj
                · refine .inl ?_; exact .inl ⟨ns, some _, hcs, fun m hm => .inr (.inl (by simp [hm])),
                    fun r hr => by cases hr; exact List.mem_cons_self,
                    fun r d _ hd => hcn ▸ hcasesn d hd⟩
                · exact hold _ _ _ (fun m hm => by simp [hm]) hl2 hcases cj hcj)
            exact ⟨r1, r2, fun x hx => r3 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
              fun m hm => r4 m (hcases m hm),
              hpost _ cases (fun x hx => r3 x (hl2 x hx))
                (fun m hm => r5 m (by simp [hm])), r6⟩

/-- `closureM_okW` where no name waits. -/
theorem closureM_ok (hP : ProgEnv P ζ E B) {view : EnvView} (hview : ViewAgrees view P)
    {cfg : ErasureConfig} (hpn : PreNames P view cfg) {f : Nat} {s : Bool} {todo : List Name} {acc : List ConstantInfo}
    {cases : List Name} {res : List ConstantInfo × List Name}
    (h : closureM view cfg f s todo acc cases = .ok res) (hacc : ∀ ci ∈ acc, ci ∈ P)
    (htodo : ∀ n ∈ todo, n ∈ P.map (·.name)) (hnd : (acc.map (·.name)).Nodup)
    (hsc : ∀ ci ∈ acc, ScannedM view cfg (fun n => Covered view cfg acc n ∨ n ∈ todo) acc cases ci) :
    (∀ ci ∈ res.1, ci ∈ P) ∧ (res.1.map (·.name)).Nodup ∧ (∀ ci ∈ acc, ci ∈ res.1) ∧
      (∀ m ∈ cases, m ∈ res.2) ∧ (∀ n ∈ todo, Covered view cfg res.1 n) ∧
      ∀ ci ∈ res.1, ScannedM view cfg (Covered view cfg res.1) res.1 res.2 ci := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := closureM_okW (W := fun _ => False) hP hview hpn h hacc htodo hnd fun ci hci =>
    (hsc ci hci).mono (fun _ hn => hn.imp_right .inl) (fun _ h => h) (fun _ h => h)
  exact ⟨r1, r2, r3, r4, r5, fun ci hci => (r6 ci hci).mono (fun _ hn => hn.elim id False.elim) (fun _ h => h) (fun _ h => h)⟩

/-! ## The `casesOn` recognizer reads only some lookups -/
/-- A successful `collectDepsMachine` is a run of `closureM` whose result passes the checks. -/
theorem collectDepsMachine_ok {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    {decls : List ConstantInfo} (h : collectDepsMachine view cfg e = .ok decls) :
    ∃ cs cases, exprConsts { cfg with nat := .peano } e = .ok cs ∧
      closureM view { cfg with nat := .peano } collectFuel false (cs ++ natMachineDeps) List.nil List.nil =
        .ok (decls, cases) ∧
      eliminatedUndecided decls cases = none ∧ findCollision decls = none ∧
      findBlockCollision decls = none := by
  unfold collectDepsMachine at h
  dsimp only at h
  split at h
  · obtain ⟨cs, hcs, h⟩ := OracleWhnf.ok_of_bind h
    split at h
    · cases h
    · obtain ⟨⟨ds, cases⟩, hcl, h⟩ := OracleWhnf.ok_of_bind h
      have key : ∀ x, (match findCollision ds with
          | some (a, b) => (throw (EraseError.nameCollision a b) : Except EraseError _)
          | none => match findBlockCollision ds with
            | some (a, b) => throw (EraseError.nameCollision a b)
            | none => pure ds) = .ok x →
          findCollision ds = none ∧ findBlockCollision ds = none ∧ x = ds := by
        intro x hx
        cases hc : findCollision ds with
        | some p => rw [hc] at hx; cases hx
        | none =>
          rw [hc] at hx
          cases hb : findBlockCollision ds with
          | some p => rw [hb] at hx; cases hx
          | none => rw [hb] at hx; cases hx; exact ⟨rfl, rfl, rfl⟩
      dsimp only at h
      cases he : eliminatedUndecided ds cases with
      | some n => rw [he] at h; cases h
      | none =>
        rw [he] at h
        dsimp only at h
        have fin : ∀ x, findCollision ds = none ∧ findBlockCollision ds = none ∧ x = ds →
            ∃ cs' cases', exprConsts { cfg with nat := .peano } e = .ok cs' ∧
              closureM view { cfg with nat := .peano } collectFuel false (cs' ++ natMachineDeps) List.nil List.nil = .ok (x, cases') ∧
              eliminatedUndecided x cases' = none ∧ findCollision x = none ∧
              findBlockCollision x = none := by
          rintro x ⟨h1, h2, rfl⟩
          exact ⟨cs, cases, hcs, hcl, he, h1, h2⟩
        split at h
        · split at h
          · cases h
          · exact fin _ (key _ h)
        · exact fin _ (key _ h)
  · obtain ⟨_, h1, -⟩ := OracleWhnf.ok_of_bind h
    cases h1

/-- **The closure of `collectDepsMachine`** is a duplicate-free sub-environment of the program with
injective kernames and λ□ block names, when the program declares the constants of
`natMachineDeps` (the roots that the fragment test adds). -/
theorem collectDepsMachine_sub {P decls : List ConstantInfo} {lps : List Name} {e : Lean.Expr}
    {t : Metalean.Expr ζ lps.length 0} {view : EnvView} {cfg : ErasureConfig}
    (henv : ProgEnv P ζ E B) (hview : ViewAgrees view P) (hpre : PreDefsB E B view cfg P)
    (he : TrM E B lps .nil List.nil e t)
    (hroots : ∀ n ∈ natMachineDeps, n ∈ P.map (·.name))
    (h : collectDepsMachine view cfg e = .ok decls) :
    SubEnv decls P ∧ (decls.map (·.name)).Nodup ∧ KernameInj decls ∧ BlockNamesInj decls := by
  obtain ⟨cs, cases, hcs, hcl, -, hcol, hbc⟩ := collectDepsMachine_ok h
  obtain ⟨hsub, hnd, -⟩ := closureM_ok (cfg := { cfg with nat := .peano }) henv hview
    (hpre.names henv) hcl nofun
    (fun n hn => by
      rcases List.mem_append.1 hn with hn | hn
      · exact (TrM.namesIn henv he).exprConsts hcs n hn
      · exact hroots n hn) List.nodup_nil nofun
  exact ⟨fun ci hci => findDecl_of_view hview (hsub ci hci), hnd,
    KernameInj.of_findCollision hcol, BlockNamesInj.of_findBlockCollision hbc⟩

end EraseProof.Machine
