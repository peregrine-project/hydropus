import NaturalModel.Er.Gen.AccVisit

/-!
# What a whole run gives

`srcClose_ok` describes the closure of the kept constants. `run_ok` applies the induction over the traversal (`visit_ok`) to the
main term: the invariant holds at the end of the run, the emitted main term is the term of the model, and every entry of the
closure is registered.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open EraseProof.CollectSpec (collectDeps_ok exprConsts_ok)
open NaturalModel.Struct3.Anon (an)

variable {decls : List ConstantInfo} {val : DefinitionVal → Expr} {blk : DefinitionVal → List Name}

theorem isInd_iff {c : Name} : isInd decls c = true ↔ ∃ iv, findConst decls c = some (.inductInfo iv) := by
  unfold isInd
  split
  · rename_i iv h; exact ⟨fun _ => ⟨iv, h⟩, fun _ => rfl⟩
  · rename_i h; exact ⟨nofun, fun ⟨iv, h'⟩ => absurd h' (h iv)⟩

/-! ## The closure of the kept constants -/

/-- What is known of an entry of the closure: an inductive type, or a definition whose term is in the class; `T` has the entries
of this term and the members of the block. -/
def Entry (val : DefinitionVal → Expr) (blk : DefinitionVal → List Name) (decls : List ConstantInfo) (T : At → Prop) (a : At) : Prop :=
  (∃ iv, findConst decls a.1 = some (.inductInfo iv)) ∨
    ∃ d as, findConst decls a.1 = some (.defnInfo d) ∧ a.2.length = d.levelParams.length ∧
      srcOK (sAt decls d.levelParams a.2) travFuel true .nil 0 (val d) = .ok as ∧ (∀ b ∈ as, T b) ∧ ∀ m ∈ blk d, T (m, a.2)

theorem Entry.mono {T T' : At → Prop} {a : At} (h : Entry val blk decls T a) (ht : ∀ b, T b → T' b) :
    Entry val blk decls T' a := h.imp id fun ⟨d, as, h1, h2, h3, h4, h5⟩ =>
  ⟨d, as, h1, h2, h3, fun b hb => ht b (h4 b hb), fun m hm => ht _ (h5 m hm)⟩

/-- **The closure**: the result has the entries of the work list, it is closed under the step, and it has nothing else. -/
theorem srcClose_ok : ∀ {f : Nat} {todo done S : List At}, srcClose val blk decls f todo done = .ok S →
    (∀ a ∈ done, Entry val blk decls (fun b => b ∈ done ∨ b ∈ todo) a) →
    (∀ a ∈ S, Entry val blk decls (· ∈ S) a) ∧ (∀ a, a ∈ done ∨ a ∈ todo → a ∈ S) ∧
      ∀ Q : At → Prop, (∀ a, a ∈ done ∨ a ∈ todo → Q a) → (∀ a ∈ S, Q a → ∀ d as,
        findConst decls a.1 = some (.defnInfo d) →
        srcOK (sAt decls d.levelParams a.2) travFuel true .nil 0 (val d) = .ok as →
        (∀ b ∈ as, Q b) ∧ ∀ m ∈ blk d, Q (m, a.2)) → ∀ a ∈ S, Q a := by
  have done_ok : ∀ {done : List At}, (∀ a ∈ done, Entry val blk decls (fun b => b ∈ done ∨ b ∈ List.nil) a) →
      (∀ a ∈ done, Entry val blk decls (· ∈ done) a) ∧ (∀ a, a ∈ done ∨ a ∈ List.nil → a ∈ done) ∧
      ∀ Q : At → Prop, (∀ a, a ∈ done ∨ a ∈ List.nil → Q a) → (∀ a ∈ done, Q a → ∀ d as,
        findConst decls a.1 = some (.defnInfo d) →
        srcOK (sAt decls d.levelParams a.2) travFuel true .nil 0 (val d) = .ok as →
        (∀ b ∈ as, Q b) ∧ ∀ m ∈ blk d, Q (m, a.2)) → ∀ a ∈ done, Q a := fun hd =>
    ⟨fun a ha => (hd a ha).mono fun b hb => hb.elim id (fun h => nomatch h), fun a ha => ha.elim id (fun h => nomatch h),
      fun Q hQ _ a ha => hQ a (.inl ha)⟩
  intro f
  induction f with
  | zero =>
    intro todo done S h hd
    cases todo with
    | nil => cases h; exact done_ok hd
    | cons a todo => cases h
  | succ f ih =>
    intro todo done S h hd
    cases todo with
    | nil => cases h; exact done_ok hd
    | cons a todo =>
      have move : ∀ b, b ∈ done ∨ b ∈ a :: todo → b ∈ a :: done ∨ b ∈ todo := by
        rintro b (hb | hb)
        · exact .inl (List.mem_cons_of_mem _ hb)
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact .inl List.mem_cons_self
          · exact .inr hb
      unfold srcClose at h
      split at h
      · -- the entry is known
        rename_i hin
        have hin : a ∈ done := by simpa using hin
        have hcv : ∀ b, b ∈ done ∨ b ∈ a :: todo → b ∈ done ∨ b ∈ todo := by
          intro b hb
          rcases move b hb with hb | hb
          · rcases List.mem_cons.1 hb with rfl | hb
            · exact .inl hin
            · exact .inl hb
          · exact .inr hb
        obtain ⟨h1, h2, h3⟩ := ih h fun b hb => (hd b hb).mono hcv
        exact ⟨h1, fun b hb => h2 b (hcv b hb), fun Q hQ hs =>
          h3 Q (fun b hb => hQ b (hb.imp_right (List.mem_cons_of_mem _))) hs⟩
      · split at h
        case h_3 => cases h
        · -- an inductive type
          rename_i iv hiv
          have hcv' : ∀ b, b ∈ a :: done ∨ b ∈ todo → b ∈ done ∨ b ∈ a :: todo := by
            rintro b (hb | hb)
            · rcases List.mem_cons.1 hb with rfl | hb
              · exact .inr List.mem_cons_self
              · exact .inl hb
            · exact .inr (List.mem_cons_of_mem _ hb)
          obtain ⟨h1, h2, h3⟩ := ih h fun b hb => by
            rcases List.mem_cons.1 hb with rfl | hb
            · exact .inl ⟨iv, hiv⟩
            · exact (hd b hb).mono move
          exact ⟨h1, fun b hb => h2 b (move b hb), fun Q hQ hs => h3 Q (fun b hb => hQ b (hcv' b hb)) hs⟩
        · rename_i d hc
          split at h
          case isTrue => cases h
          rename_i hl
          have hl : a.2.length = d.levelParams.length := by simpa using hl
          split at h
          case h_2 => cases h
          rename_i as hs
          have hcv : ∀ b, b ∈ done ∨ b ∈ a :: todo → b ∈ a :: done ∨ b ∈ as ++ ((blk d).map fun m => (m, a.2)) ++ todo :=
            fun b hb => (move b hb).imp_right (List.mem_append_right _)
          obtain ⟨h1, h2, h3⟩ := ih h fun b hb => by
            rcases List.mem_cons.1 hb with rfl | hb
            · exact .inr ⟨d, as, hc, hl, hs, fun b hb => .inr (List.mem_append_left _ (List.mem_append_left _ hb)),
                fun m hm => .inr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨m, hm, rfl⟩)))⟩
            · exact (hd b hb).mono hcv
          refine ⟨h1, fun b hb => h2 b (hcv b hb), fun Q hQ hst => h3 Q (fun b hb => ?_) hst⟩
          have ha : Q a := hQ a (.inr List.mem_cons_self)
          obtain ⟨q1, q2⟩ := hst a (h2 a (.inl List.mem_cons_self)) ha d as hc hs
          rcases hb with hb | hb
          · rcases List.mem_cons.1 hb with rfl | hb
            · exact ha
            · exact hQ b (.inl hb)
          · rcases List.mem_append.1 hb with hb | hb
            · rcases List.mem_append.1 hb with hb | hb
              · exact q1 b hb
              · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
                exact q2 m hm
            · exact hQ b (.inr (List.mem_cons_of_mem _ hb))

/-! ## The run -/

/-- **The entries of a program**: the kept constants, with blocks of recursive definitions, and the inductive types that the
eraser declares. The definitions are read as the eraser reads them. -/
def srcSV (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Expr) : Src := do
  srcClose (valOf view cfg) (blockOf view cfg) decls (2 ^ 20) (← srcOK (sAt decls .nil .nil) travFuel true .nil 0 e) .nil

/-- The kept constants among the entries. -/
def keptS (decls : List ConstantInfo) (S₀ : List At) : List At := S₀.filter fun a => !isInd decls a.1

theorem mem_keptS {S₀ : List At} {a : At} : a ∈ keptS decls S₀ ↔ a ∈ S₀ ∧ isInd decls a.1 = false := by
  unfold keptS; rw [List.mem_filter]; simp

theorem inS_keptS {S₀ as : List At} (h : ∀ b ∈ as, b ∈ S₀) : InS decls (keptS decls S₀) as := fun b hb => by
  cases hi : isInd decls b.1 with
  | true => exact .inl (isInd_iff.1 hi)
  | false => exact .inr (mem_keptS.2 ⟨h b hb, hi⟩)

variable {view : EnvView} {cfg : ErasureConfig}

/-- What the closure says of a kept constant: the field `src` of `Setting`. -/
theorem src_of_close {e : Expr} {S₀ : List At} (h : srcSV view cfg decls e = .ok S₀)
    (hblk : ∀ {c d}, findConst decls c = some (.defnInfo d) → ∀ m ∈ blockOf view cfg d, isInd decls m = false) :
    ∀ c p, (c, p) ∈ keptS decls S₀ → ∃ d as, findConst decls c = some (.defnInfo d) ∧ p.length = d.levelParams.length ∧
      srcOK (sAt decls d.levelParams p) travFuel true .nil 0 (valOf view cfg d) = .ok as ∧ InS decls (keptS decls S₀) as ∧
      ∀ m ∈ blockOf view cfg d, ∃ p', (m, p') ∈ keptS decls S₀ := by
  unfold srcSV at h
  obtain ⟨as₀, -, h⟩ := bind_ok h
  obtain ⟨k1, -, -⟩ := srcClose_ok h fun _ h => nomatch h
  intro c p hcp
  obtain ⟨hcp, hn⟩ := mem_keptS.1 hcp
  rcases k1 _ hcp with h | ⟨d, as, h1, h2, h3, h4, h5⟩
  · rw [isInd_iff.2 h] at hn; cases hn
  · exact ⟨d, as, h1, h2, h3, inS_keptS h4, fun m hm => ⟨p, mem_keptS.2 ⟨h5 m hm, hblk h1 m hm⟩⟩⟩

theorem constsIn_true : ∀ e : Expr, ConstsIn (fun _ => True) e
  | .app f a => ⟨constsIn_true f, constsIn_true a⟩
  | .lam _ t b _ | .forallE _ t b _ => ⟨constsIn_true t, constsIn_true b⟩
  | .letE _ t v b _ => ⟨constsIn_true t, constsIn_true v, constsIn_true b⟩
  | .mdata _ e => constsIn_true e
  | .proj _ _ e => ⟨trivial, constsIn_true e⟩
  | .const .. | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => trivial

/-- The position at the start of a run. -/
def Wit.start : Wit := valWit .nil .nil .nil .nil

theorem Wit.start_ok (N : Nat) : Wit.start.OK N := valWit_ok _ _ _ VarsOK.nil

/-- **What is known at the end of a run**, for the entries `S₀` of the program. -/
structure RunOK (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Expr) (S₀ : List At)
    (st : ErasureState) (tb : LBTerm) : Prop where
  inv : StOK decls (keptS decls S₀) view cfg st
  /-- The emitted main term is that of the model. -/
  mod : an tb = srcM decls .nil travFuel true .nil .nil 0 e
  out : closedn 0 tb = true ∧ ∀ x, hasFVar x tb = false
  acc : ∀ lenv, Later st.gdecls lenv → walk (wAt decls (keptS decls S₀) lenv .nil .nil) travFuel .nil .nil 0 e tb = true
  /-- Every entry is registered. -/
  reg : ∀ a ∈ S₀, (st.inductives[a.1]?).isSome = true ∨ (st.constants[a.1]?).isSome = true

theorem run_ok {e : Expr} {S₀ : List At} (hS₀ : srcSV view cfg decls e = .ok S₀) (hS : Setting decls (keptS decls S₀) view cfg)
    (hd : collectDeps view cfg e = .ok decls) {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername}
    (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    ∃ st, st.gdecls = lenv ∧ RunOK decls view cfg e S₀ st tb := by
  unfold srcSV at hS₀
  obtain ⟨as₀, h₀, hcl⟩ := bind_ok hS₀
  obtain ⟨-, k2, k3⟩ := srcClose_ok hcl fun _ h => nomatch h
  unfold erasePure at hr
  obtain ⟨⟨⟨t, st'⟩, ps'⟩, hv, hret⟩ := OracleWhnf.ok_of_bind hr
  cases hret
  obtain ⟨cs, _, _, hcs, -⟩ := collectDeps_ok hd
  obtain ⟨-, -, hfE⟩ := exprConsts_ok hcs
  have R := visit_ok (view := view) hS travFuel ⟨fun _ => True, .nil⟩ (fun c d _ _ => ⟨constsIn_true _, fun _ _ => trivial⟩) e
    (NonRec.ConstsIn_mono (fun _ _ => .inl trivial) (constsIn_true e)) (Wit.start_ok 0) (AbsFV.FVarsIn.mono (fun _ h => h.elim) hfE)
    (StOK.empty decls _ view cfg) (tc := { «config» := cfg }) ⟨rfl, rfl, rfl, rfl⟩ hv travFuel as₀
    (by unfold SrcAt; rw [show Wit.start.π = id from rfl, ren_id]; exact h₀)
    (inS_keptS fun b hb => k2 b (.inr hb))
  have hmod := R.mod
  unfold ModAt at hmod
  rw [show Wit.start.π = id from rfl, ren_id, show closeAt 0 Wit.start.scope tb = tb from rfl] at hmod
  refine ⟨st', rfl, R.inv, hmod, ⟨R.out.closed, fun x => ?_⟩, fun lenv hl => ?_, ?_⟩
  · cases h : hasFVar x tb with
    | false => rfl
    | true => rcases R.out.fvs x h with h | ⟨_, h, -⟩ <;> cases h
  · have := R.acc rfl lenv hl
    rw [show Wit.start.π = id from rfl, ren_id, show closeAt 0 Wit.start.zs tb = tb from rfl] at this
    exact this
  · refine k3 _ (fun a ha => ?_) fun a ha hq d as hc hs => ?_
    · rcases ha with ha | ha
      · cases ha
      · exact (R.reg a ha).imp id (·.resolve_left List.not_mem_nil)
    · rcases hq with hq | hq
      · obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 hq
        obtain ⟨iv, h, -⟩ := R.inv.ind a.1 r hr'
        rw [hc] at h; cases h
      · obtain ⟨kn, hkn⟩ := Option.isSome_iff_exists.1 hq
        obtain ⟨-, d', b', hd', -, -, hb, hp⟩ := R.inv.cst a.1 kn hkn
        rw [hc] at hd'; cases hd'
        have hni : isInd decls a.1 = false := by unfold isInd; rw [hc]
        obtain ⟨⟨as', h5, h6⟩, -⟩ := hp a.2 (mem_keptS.2 ⟨ha, hni⟩)
        rw [hs] at h5; cases h5
        exact ⟨fun b hb => (h6 b hb).imp id (·.resolve_left List.not_mem_nil), fun m hm => .inr (hb m hm)⟩

/-- **A kept constant is declared, with the body of the model.** -/
theorem RunOK.body {e : Expr} {S₀ : List At} {st : ErasureState} {tb : LBTerm} (R : RunOK decls view cfg e S₀ st tb) {a : At}
    (ha : a ∈ keptS decls S₀) : ∃ d b, findConst decls a.1 = some (.defnInfo d) ∧
      st.gdecls.find? (·.1 == toKername a.1) = some (toKername a.1, .constantDecl ⟨some b⟩) ∧ an b = srcBody view cfg decls d ∧
      ∀ p, (a.1, p) ∈ keptS decls S₀ → preDef? view cfg (.defnInfo d) = none →
        ∀ lenv, Later st.gdecls lenv →
          walk (wAt decls (keptS decls S₀) lenv d.levelParams p) travFuel .nil .nil 0 d.value b = true := by
  obtain ⟨ha', hn⟩ := mem_keptS.1 ha
  rcases R.reg a ha' with h | h
  · obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨iv, h, -⟩ := R.inv.ind a.1 r hr'
    rw [isInd_iff.2 ⟨iv, h⟩] at hn; cases hn
  · obtain ⟨kn, hkn⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨rfl, d, b, k1, k2, k3, -, k4⟩ := R.inv.cst a.1 kn hkn
    exact ⟨d, b, k1, k2, k3, fun p hp => (k4 p hp).2⟩

end NaturalModel.E4.Gen
