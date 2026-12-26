import EraseProof.Machine.Iface5.RegIn

/-!
# The registration frame of `visitCases`: runs at fuel `0` and loop invariants

`RegIn pc C S x` (`Iface5/RegIn.lean`) says that every run of `x` in a context satisfying `C`
registers only constants of `S`. The visitors at fuel `0` fail, so they register nothing. `AltsIn`
is the invariant of the loop of `visitCases` that stores the alternatives. `casesInfo?_of_run`: a
run of the pure backend's `casesInfo?` returns `Erasure.casesInfo?` of the declarations.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps TravFrame EraseProof.Machine.Iface5

section
variable {pc : PureCtx} {C : TravCtx → Prop} {S : Name → Prop}

/-! ### The runs at fuel `0` -/

theorem RegIn.visitExpr_zero {e : Lean.Expr} : RegIn pc C S (visitExpr (m := PureM) 0 e) := by
  rw [Erasure.visitExpr]
  exact RegIn.liftM

theorem RegIn.visitAppArgs_zero {f : LBTerm} {args : Array Lean.Expr} :
    RegIn pc C S (Erasure.visitAppArgs (m := PureM) 0 f args) := by
  rw [Erasure.visitAppArgs]
  exact RegIn.liftM

theorem RegIn.visitAlt_zero {n : Nat} {am : ConstructorArgMask} {vals : List (Option Lean.Expr)}
    {e : Lean.Expr} : RegIn pc C S (Erasure.visitAlt (m := PureM) 0 n am vals e) := by
  rw [Erasure.visitAlt]
  exact RegIn.liftM

theorem RegIn.visitCasesOn_zero {iv : InductiveVal}
    {ctorAlts : Erasure.AssocMap Name (Nat × Lean.Expr)}
    {idxVals : Erasure.AssocMap Name (List (Option Lean.Expr))}
    {catchAll : Option (Nat × Lean.Expr)} {dnt : LBTerm} :
    RegIn pc C S (Erasure.visitCasesOn (m := PureM) 0 iv ctorAlts idxVals catchAll dnt) := by
  rw [Erasure.visitCasesOn]
  exact RegIn.liftM

theorem RegIn.visitCases_zero {ci : CasesInfo} {args : Array Lean.Expr} :
    RegIn pc C S (Erasure.visitCases (m := PureM) 0 ci args) := by
  rw [Erasure.visitCases]
  exact RegIn.liftM

/-- **A loop over an array (`forIn`) registers what its steps register.** -/
theorem RegIn.forIn_array {α β : Type} {L : Array α} {f : α → β → EraseT PureM (ForInStep β)}
    (hf : ∀ a ∈ L, ∀ b, RegIn pc C S (f a b)) (b : β) : RegIn pc C S (forIn L b f) := by
  rw [← Array.forIn_toList]
  exact RegIn.forIn_list (fun a ha b => hf a (Array.mem_toList_iff.1 ha) b) b

-- `visitCasesOn` has three branches (`Nat`, `Int`, the others); the combinator loop walks each
-- after the join points are extracted (`extract_lets`), which needs more than the default
-- heartbeats (as `RegIn.visitCasesOn`).
set_option maxHeartbeats 4000000 in
/-- **`RegIn.visitCasesOn` at every positive fuel**: the runs of `visitAlt` at the fuel below, on
the stored index values, are a hypothesis (`hAlt`) instead of following from the runs of
`visitExpr` two fuels below, so that the fuel `1` is covered (`visitAlt 0` fails,
`RegIn.visitAlt_zero`), and so that no closure under `Expr.replace` is asked (`replace` is
`replaceImpl`, an `opaque` without equations). Counterpart: the `tCase` case of
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitCasesOnG {cfg : ErasureConfig} {σ : EvalEnv} {k : Nat} {iv : InductiveVal}
    {ctorAlts : Erasure.AssocMap Name (Nat × Lean.Expr)}
    {idxVals : Erasure.AssocMap Name (List (Option Lean.Expr))}
    {catchAll : Option (Nat × Lean.Expr)} {dnt : LBTerm} {B : Lean.Expr → Prop}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : iv.all.Nodup)
    (hbool : ∀ ci, findConst pc.decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (halts : ∀ (c : Name) (n : Nat) (a : Lean.Expr), ctorAlts[c]? = some (n, a) → B a)
    (hcatch : ∀ n a, catchAll = some (n, a) → B a)
    (hsucc : ∀ a y, B a →
      B (.app a (mkAppN (.const ``Nat.sub List.nil) #[.fvar y, .lit (.natVal 1)])))
    (hbeq : ∀ y, B (mkAppN (.const ``Nat.beq List.nil) #[.fvar y, .lit (.natVal 0)]))
    (hint : B (.const ``Int.neg List.nil) ∧ B (.const ``Nat.succ List.nil) ∧
      ∀ y, B (mkAppN (.const ``Nat.ble List.nil) #[.lit (.natVal 0), .fvar y]))
    (hAlt : ∀ c n am a, B a → RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitAlt (m := PureM) k n am (idxVals.getD c List.nil) a))
    (hV1 : ∀ x, B x → RegIn pc (fun tc => tc.config = cfg) S
      (visitExpr (m := PureM) k x)) :
    RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitCasesOn (m := PureM) (k + 1) iv ctorAlts idxVals catchAll dnt) := by
  rw [Erasure.visitCasesOn.eq_def]
  dsimp -zeta only
  extract_lets alts jp
  have hjp : ∀ x, RegIn pc (fun tc => tc.config = cfg) S (jp x) := by
    intro x
    simp only [jp]
    refine RegIn.read_bind fun tc hC => ?_
    split
    · repeat' with_reducible_and_instances first
        | exact RegIn.pure _
        | exact RegIn.liftM
        | exact RegIn.mkAlt
        | refine RegIn.bind_run RegIn.getConst fun _ _ => ?_
        | refine RegIn.bind ?_ fun _ => ?_
        | refine RegIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
        | exact RegIn.mkLetIn
        | (unfold Erasure.withLocalDecl; dsimp only)
        | split
      all_goals first
        | (with_reducible refine hV1 _ ?_
           first
             | exact halts _ _ _ ‹_›
             | exact hsucc _ _ (halts _ _ _ ‹_›)
             | exact hbeq _)
        | (with_reducible refine RegIn.register_inductive hdecls hirr hext ?_
           obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
             (Erasure.getConst (m := PureM) ``Bool).runPure st tc pc ps = _›
           exact hbool _ (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2)
    · repeat' with_reducible_and_instances first
        | exact RegIn.pure _
        | exact RegIn.liftM
        | exact RegIn.mkAlt
        | exact RegIn.register_inductive hdecls hirr hext hnd
        | refine RegIn.read_bind fun _ _ => ?_
        | refine RegIn.bind_run RegIn.getConst fun _ _ => ?_
        | refine RegIn.bind ?_ fun _ => ?_
        | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
        | refine RegIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
        | refine RegIn.forIn_list (fun _ _ _ => ?_) _
        | exact RegIn.mkLetIn
        | (unfold Erasure.withLocalDecl; dsimp only)
        | split
      all_goals first
        | (with_reducible refine hV1 _ ?_
           first
             | exact halts _ _ _ ‹_›
             | exact hint.1
             | exact hint.2.1
             | exact hint.2.2 _)
        | (with_reducible refine hAlt _ _ _ _ ?_
           exact halts _ _ _ ‹_›)
        | (with_reducible refine RegIn.register_inductive hdecls hirr hext ?_
           obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
             (Erasure.getConst (m := PureM) ``Bool).runPure st tc pc ps = _›
           exact hbool _ (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2)
    · repeat' with_reducible_and_instances first
        | exact RegIn.pure _
        | exact RegIn.register_inductive hdecls hirr hext hnd
        | refine RegIn.bind ?_ fun _ => ?_
        | refine RegIn.forIn_list (fun _ _ _ => ?_) _
        | split
      with_reducible refine hAlt _ _ _ _ ?_
      exact halts _ _ _ ‹_›
  split
  · exact RegIn.bind (hV1 _ (hcatch _ _ rfl)) fun _ => RegIn.bind (RegIn.pure _) fun _ => hjp _
  · exact hjp _


/-! ### The loop invariants of `visitCases` -/

/-- **The alternatives and the catch-all that the first loop of `visitCases` stores satisfy `B`**
(the loop reads them from the arguments). -/
def AltsIn (B : Lean.Expr → Prop) (ctorAlts : Erasure.AssocMap Name (Nat × Lean.Expr))
    (catchAll : Option (Nat × Lean.Expr)) : Prop :=
  (∀ (c : Name) (n : Nat) (a : Lean.Expr), ctorAlts[c]? = some (n, a) → B a) ∧
    ∀ n a, catchAll = some (n, a) → B a

/-- **The index values that the second loop of `visitCases` stores satisfy `B`.** -/
def IdxIn (B : Lean.Expr → Prop) (idxVals : Erasure.AssocMap Name (List (Option Lean.Expr))) :
    Prop :=
  ∀ c v, some v ∈ idxVals.getD c List.nil → B v

theorem altsIn_empty {B : Lean.Expr → Prop} : AltsIn B ∅ none :=
  ⟨fun _ _ _ h => by simp at h, fun _ _ h => by cases h⟩

theorem idxIn_empty {B : Lean.Expr → Prop} : IdxIn B ∅ := fun _ _ h => by
  simp [Erasure.AssocMap.getD] at h

theorem AltsIn.insert {B : Lean.Expr → Prop} {ctorAlts : Erasure.AssocMap Name (Nat × Lean.Expr)}
    {catchAll : Option (Nat × Lean.Expr)} (h : AltsIn B ctorAlts catchAll) {c : Name} {n : Nat}
    {a : Lean.Expr} (ha : B a) : AltsIn B (ctorAlts.insert c (n, a)) catchAll := by
  refine ⟨fun c' n' a' h' => ?_, h.2⟩
  rw [Erasure.AssocMap.getElem?_insert] at h'
  split at h'
  · cases h'
    exact ha
  · exact h.1 _ _ _ h'

theorem AltsIn.catch {B : Lean.Expr → Prop} {ctorAlts : Erasure.AssocMap Name (Nat × Lean.Expr)}
    {catchAll : Option (Nat × Lean.Expr)} (h : AltsIn B ctorAlts catchAll) {n : Nat}
    {a : Lean.Expr} (ha : B a) : AltsIn B ctorAlts (some (n, a)) :=
  ⟨h.1, fun _ _ h' => by cases h'; exact ha⟩

theorem IdxIn.insert {B : Lean.Expr → Prop}
    {idxVals : Erasure.AssocMap Name (List (Option Lean.Expr))} (h : IdxIn B idxVals) {c : Name}
    {l : List (Option Lean.Expr)} (hl : ∀ v, some v ∈ l → B v) : IdxIn B (idxVals.insert c l) := by
  intro c' v hv
  simp only [Erasure.AssocMap.getD, Erasure.AssocMap.get?_eq_getElem?,
    Erasure.AssocMap.getElem?_insert] at hv
  split at hv
  · exact hl v hv
  · exact h c' v hv


/-- The stream of a list steps to its head and tail. -/
theorem list_next?_some {α : Type} {l l' : List α} {a : α}
    (h : Std.Stream.next? l = some (a, l')) : l = a :: l' := by
  cases l with
  | nil => cases h
  | cons b l => cases h; rfl

/-- **`visitCases` registers what the runs on its arguments and its `case` register**
(`LeanToLambdaBox/Erasure.lean:1278`), for a term predicate `B` that holds of the arguments: the
discriminant and the alternatives are arguments (`AltsIn`: the invariant of the first loop). The
`CasesInfo` has constructor alternatives only (`hctor`; every `CasesInfo` that `casesInfo?`
recognizes has, `FrameM.casesInfo?_spec`), so there is no catch-all, and no constructor of the
inductive has an index field (`hnoidx`; `collectDepsMachine` rejects a recognized `casesOn` on such a
constructor), so the second loop stores no index value (its invariant: the map stays empty). The
two `Expr.replace` sites of `visitCases` and `visitAlt` are then not reached. The runs at the
fuel below are hypotheses (`hV`, `hCO`, `hAA`), so that the lemma covers every fuel. Counterpart:
the `tCase` case of `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem RegIn.visitCasesG {cfg : ErasureConfig} {k : Nat} {ci : CasesInfo}
    {args : Array Lean.Expr} {B : Lean.Expr → Prop}
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hctor : ∀ a ∈ ci.altNumParams, ∃ c k, a = .ctor c k)
    (hnoidx : ∀ iv, findConst pc.decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors,
      ∀ cv, findConst pc.decls c = some (.ctorInfo cv) →
        (indexFields iv.numParams cv.type).all Option.isNone = true)
    (hargs : ∀ a ∈ args, B a)
    (hV : ∀ x, B x → RegIn pc (fun tc => tc.config = cfg) S (visitExpr (m := PureM) k x))
    (hCO : ∀ iv ctorAlts dnt, iv.all.Nodup →
      (∀ (c : Name) (n : Nat) (a : Lean.Expr), ctorAlts[c]? = some (n, a) → B a) →
      RegIn pc (fun tc => tc.config = cfg) S
        (Erasure.visitCasesOn (m := PureM) k iv ctorAlts ∅ none dnt))
    (hAA : ∀ f, RegIn pc (fun tc => tc.config = cfg) S
      (Erasure.visitAppArgs (m := PureM) k f (args.extract ci.arity args.size))) :
    RegIn pc (fun tc => tc.config = cfg) S (Erasure.visitCases (m := PureM) (k + 1) ci args) := by
  rw [Erasure.visitCases.eq_def]
  dsimp -zeta only
  extract_lets ctorAlts0 catchAll0 s0 idxVals0 jpA jpE
  have hjpA : ∀ b, RegIn pc (fun tc => tc.config = cfg) S (jpA b) := fun b => hAA b
  have hjpE : ∀ r, RegIn pc (fun tc => tc.config = cfg) S (jpE r) := by
    intro r
    simp only [jpE]
    refine RegIn.bind (RegIn.forIn_array (fun a ha b => ?_) _) fun _ => RegIn.pure _
    exact RegIn.bind (hV a (hargs a (FrameM.mem_extract' ha))) fun _ => RegIn.pure _
  refine RegIn.bind_run (RegIn.getOrFail _ _) fun discr hdiscr => ?_
  have hdB : B discr := by
    obtain ⟨_, _, _, _, _, _, hg⟩ := hdiscr
    obtain ⟨-, hs⟩ := RegisterInd.HT.getOrFail (I := fun _ => True) _ _ _ _ _ _ _ trivial hg
    exact hargs _ (Array.mem_of_getElem? hs)
  clear hdiscr
  refine RegIn.bind_run RegIn.getConst fun c1 hc1 => ?_
  split
  · rename_i indVal
    have hfI : findConst pc.decls ci.indName = some (.inductInfo indVal) := by
      obtain ⟨_, _, _, _, _, _, hg⟩ := hc1
      exact (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2
    have hndI : indVal.all.Nodup := hnd _ _ hfI
    clear hc1
    refine RegIn.bind RegIn.getConst fun c2 => ?_
    split
    · refine RegIn.ite (fun _ => RegIn.pure _) fun _ => ?_
      refine RegIn.read_bind fun _ _ => RegIn.read_bind fun _ _ => ?_
      refine RegIn.bind RegIn.liftM fun lvl => ?_
      extract_lets mayBeProp
      refine RegIn.bind_run (RegIn.forIn_list (fun i _ b => ?_) _) fun a ha => ?_
      · dsimp only
        repeat' with_reducible_and_instances first
          | exact RegIn.pure _
          | exact RegIn.getOrFail _ _
          | refine RegIn.bind ?_ fun _ => ?_
          | split
      have hA : AltsIn B a.1 a.2.1 ∧ a.2.1 = none := by
        obtain ⟨st, tc, ps, st', ps', -, hr⟩ := ha
        have := HT_forIn_list (I := fun b _ => (AltsIn B b.1 b.2.1 ∧ b.2.1 = none) ∧
            ∀ x ∈ b.2.2, ∃ c k, x = .ctor c k) (fun i _ b => ?_) _ st ps a st' ps' ?_ hr
        · exact this.1
        · dsimp only
          split
          · exact RegisterInd.HT.pure fun _ h => h
          · rename_i altInfo s' hnx
            have hl := list_next?_some hnx
            split
            · exact RegisterInd.HT.bind (RegisterInd.HT.getOrFail _ _) fun x =>
                RegisterInd.HT.pure fun _ h => ⟨⟨h.1.1.1.insert (hargs _ (Array.mem_of_getElem? h.2)),
                  h.1.1.2⟩, fun y hy => h.1.2 y (by rw [hl]; exact List.mem_cons_of_mem _ hy)⟩
            · rename_i numHyps
              intro st0 ps0 r st1 ps1 hI _
              obtain ⟨c, k, hck⟩ := hI.2 _ (by rw [hl]; exact List.mem_cons_self)
              cases hck
        · exact ⟨⟨altsIn_empty, rfl⟩, fun x hx => hctor x (Array.mem_toList_iff.1 hx)⟩
      clear ha
      extract_lets ctorAlts1 s1 catchAll1 jp2
      have hjp2 : RegIn pc (fun tc => tc.config = cfg) S (jp2 () ∅) := by
        dsimp -zeta only [jp2]
        refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
        · refine RegIn.bind (RegIn.getOrFail _ _) fun ctorName => ?_
          split
          · rename_i n alt halt
            extract_lets jp4
            have hjp4 : ∀ t, RegIn pc (fun tc => tc.config = cfg) S (jp4 t) :=
              fun t => RegIn.bind (RegIn.pure _) fun _ => hjpA _
            have hB' : B alt := hA.1.1 _ _ _ halt
            split
            · rename_i vals hvals
              simp at hvals
            · exact RegIn.bind (hV _ hB') fun _ => hjp4 _
          · rename_i n alt _ hc
            exact RegIn.bind (hV _ (hA.1.2 _ _ hc)) fun _ =>
              RegIn.bind (RegIn.pure _) fun _ => hjpA _
          · exact RegIn.bind (RegIn.pure _) fun _ => hjpA _
        · refine RegIn.bind (hV _ hdB) fun dnt => ?_
          extract_lets jp3
          have hjp3 : ∀ ca, ca = none → RegIn pc (fun tc => tc.config = cfg) S (jp3 () ca) := by
            intro ca hca
            subst hca
            exact RegIn.bind (hCO _ _ _ hndI hA.1.1) fun _ => hjpE _
          refine RegIn.ite (fun _ => hjp3 _ rfl) (fun _ => hjp3 _ hA.2)
      refine RegIn.ite (fun _ => ?_) (fun _ => hjp2)
      refine RegIn.bind_run (RegIn.forIn_list (fun c _ b => ?_) _) fun a ha => ?_
      · dsimp only
        repeat' with_reducible_and_instances first
          | exact RegIn.pure _
          | exact RegIn.liftM
          | exact RegIn.getConst
          | refine RegIn.mapM fun _ _ => ?_
          | refine RegIn.bind ?_ fun _ => ?_
          | refine RegIn.ite (fun _ => ?_) (fun _ => ?_)
          | split
        unfold Option.mapM
        split <;> first
          | exact RegIn.pure _
          | exact RegIn.bind (RegIn.getOrFail _ _) fun _ => RegIn.pure _
      · have ha0 : a = ∅ := by
          obtain ⟨st, tc, ps, st', ps', -, hr⟩ := ha
          refine HT_forIn_list (I := fun b _ => b = ∅) (fun c hc b => ?_) _ st ps a st' ps'
            rfl hr
          dsimp only
          refine RegisterInd.HT.bind (RegisterInd.HT.getConst _) fun c' => ?_
          split
          · rename_i cv
            split
            · exact RegisterInd.HT.pure fun _ h => h.1
            · rename_i hall
              intro st0 ps0 r st1 ps1 hI _
              exact absurd (hnoidx _ hfI c hc cv hI.2) hall
          · exact RegisterInd.HT.bind (RegisterInd.HT.liftM _) fun _ =>
              RegisterInd.HT.pure fun _ h => h.1.1
        subst ha0
        exact hjp2
    · exact RegIn.liftM
  · exact RegIn.liftM

end

end EraseProof.Machine.Iface6
