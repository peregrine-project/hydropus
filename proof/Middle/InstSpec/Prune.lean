import Middle.InstSpec.Scope
import LBBoundary.FoSat

/-!
# Removal of the declarations unreachable from the main term

An addition of the route, not a pass of Peregrine (whose pipeline, `Transforms.v`, keeps the
environment). Pass B compiles every declaration of the λ□ environment, and `satLB` asks
`satT` of every stored body, so the instances that the specialisation leaves unreferenced
(`instAddNat := ⟨Nat.add⟩`: `Nat.add` unapplied) fail it.

* `pruneProgram p`: the inductive declarations and the constants named in `reachNames p` (the
  constants of the main term and, transitively, of the stored bodies, by rounds).
* `pruneCheck p`: distinct names, the main term's constants kept, and the stored body of every kept
  name with its constants kept (the closure; the correctness does not depend on how `reachNames`
  computes it).
* `prune_eval`: under the closure, an evaluation in the source environment is an evaluation in the
  pruned one (same term, same value), with a value whose constants are kept. With distinct names
  (`uniqB`, also in the check) the inductive lookups are unchanged (`lookupInd_prune_eq`), hence
  first-order values (`FoSat_prune`). `pruneProgram_correct` combines the two.
-/

open Lean EraseProof

namespace Middle.InstSpec

/-! ## The pass -/

/-- The names `S` as declarations without bodies, for `constsIn`. -/
def nameEnv (S : List Kername) : GlobalDeclarations := S.map fun c => (c, .constantDecl ⟨none⟩)

mutual
/-- The constants of a term. -/
def constsOf : LBTerm → List Kername
  | .const c => [c]
  | .lambda _ b => constsOf b
  | .letIn _ v b => constsOf v ++ constsOf b
  | .app f a => constsOf f ++ constsOf a
  | .construct _ _ as => constsOfL as
  | .case _ d bs => constsOf d ++ constsOfB bs
  | .proj _ d => constsOf d
  | .fix ds _ => constsOfD ds
  | .box | .bvar _ | .fvar _ | .prim _ => []
def constsOfL : List LBTerm → List Kername
  | [] => []
  | a :: as => constsOf a ++ constsOfL as
def constsOfB : List (List BinderName × LBTerm) → List Kername
  | [] => []
  | (_, b) :: bs => constsOf b ++ constsOfB bs
def constsOfD : List (@FixDef LBTerm) → List Kername
  | [] => []
  | ⟨_, b, _⟩ :: ds => constsOf b ++ constsOfD ds
end

/-- `S` with the names of `cs` not yet in it. -/
def addNames (S : List Kername) (cs : List Kername) : List Kername :=
  cs.foldl (fun S c => if declared (nameEnv S) c then S else c :: S) S

/-- The stored body of a constant. -/
def bodyOf (L : GlobalDeclarations) (c : Kername) : Option LBTerm :=
  (lookupConst L c).bind (·.cst_body)

/-- One round: the constants of the bodies of the names of `S`. -/
def reachStep (L : GlobalDeclarations) (S : List Kername) : List Kername :=
  S.foldl (fun acc c => match bodyOf L c with
    | some b => addNames acc (constsOf b)
    | none => acc) S

def reachN (L : GlobalDeclarations) : Nat → List Kername → List Kername
  | 0, S => S
  | n + 1, S => reachN L n (reachStep L S)

/-- The names reachable from the main term (`|L| + 1` rounds). -/
def reachNames (p : Prog) : List Kername :=
  reachN p.1 (p.1.length + 1) (addNames [] (constsOf p.2))

/-- Inductive declarations are kept; constants when named in `S`. -/
def keepDecl (S : List Kername) (e : Kername × GlobalDecl) : Bool :=
  match e.2 with
  | .inductiveDecl _ => true
  | .constantDecl _ => declared (nameEnv S) e.1

def pruneEnv (S : List Kername) (L : GlobalDeclarations) : GlobalDeclarations :=
  L.filter (keepDecl S)

/-- **The removal of the unreachable constants.** -/
def pruneProgram (p : Prog) : Prog := (pruneEnv (reachNames p) p.1, p.2)

/-- The stored body of every name of `S` has its constants in `S`. -/
def closedNames (L : GlobalDeclarations) (S : List Kername) : Bool :=
  S.all fun c => match bodyOf L c with
    | some b => constsIn (nameEnv S) b
    | none => true

/-- The names of the declarations are distinct. -/
def uniqB : GlobalDeclarations → Bool
  | [] => true
  | e :: L => !declared L e.1 && uniqB L

/-- The check of the pass: distinct names, the main term's constants kept, the kept names closed. -/
def pruneCheck (p : Prog) : Bool :=
  uniqB p.1 && constsIn (nameEnv (reachNames p)) p.2 && closedNames p.1 (reachNames p)

/-! ## Lookups in the pruned environment -/

theorem find?_filter_of {α : Type} {p q : α → Bool} : ∀ {L : List α} {x : α},
    L.find? p = some x → q x = true → (L.filter q).find? p = some x
  | [], _, h, _ => by simp at h
  | y :: L, x, h, hq => by
    by_cases hy : p y = true
    · rw [List.find?_cons_of_pos hy] at h
      cases h
      rw [List.filter_cons_of_pos hq, List.find?_cons_of_pos hy]
    · rw [List.find?_cons_of_neg hy] at h
      by_cases hqy : q y = true
      · rw [List.filter_cons_of_pos hqy, List.find?_cons_of_neg hy]
        exact find?_filter_of h hq
      · rw [List.filter_cons_of_neg hqy]
        exact find?_filter_of h hq

theorem declared_nameEnv {S : List Kername} {c : Kername} (h : declared (nameEnv S) c = true) :
    c ∈ S := by
  unfold declared at h
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  have h1 := _root_.List.find?_some (p := fun x : Kername × GlobalDecl => x.1 == c) he
  have h2 := List.mem_of_find?_eq_some he
  simp only [nameEnv, List.mem_map] at h2
  obtain ⟨s, hs, rfl⟩ := h2
  have := kn_beq_iff.mp h1
  exact this ▸ hs

theorem lookupConst_prune {S : List Kername} {L : GlobalDeclarations} {c : Kername}
    {d : ConstantBody} (hc : declared (nameEnv S) c = true) (h : lookupConst L c = some d) :
    lookupConst (pruneEnv S L) c = some d := by
  unfold lookupConst at h ⊢
  split at h
  · rename_i n cb hf
    cases h
    have hn := kn_beq_iff.mp (_root_.List.find?_some (p := fun x : Kername × GlobalDecl => x.1 == c) hf)
    subst hn
    unfold pruneEnv
    rw [find?_filter_of (q := keepDecl S) hf (by simp only [keepDecl]; exact hc)]
  · cases h

theorem lookupInd_prune {S : List Kername} {L : GlobalDeclarations} {ind : InductiveId}
    {r : MutualInductiveBody × OneInductiveBody} (h : lookupInd L ind = some r) :
    lookupInd (pruneEnv S L) ind = some r := by
  unfold lookupInd at h ⊢
  split at h
  · rename_i n mib hf
    unfold pruneEnv
    rw [find?_filter_of (q := keepDecl S) hf (by simp only [keepDecl])]
    exact h
  · cases h

theorem lookupCtor_prune {S : List Kername} {L : GlobalDeclarations} {ind : InductiveId} {c : Nat}
    {r : MutualInductiveBody × OneInductiveBody × ConstructorBody} (h : lookupCtor L ind c = some r) :
    lookupCtor (pruneEnv S L) ind c = some r := by
  unfold lookupCtor at h ⊢
  cases hi : lookupInd L ind with
  | none => rw [hi] at h; simp at h
  | some r' => rw [lookupInd_prune hi]; rw [hi] at h; exact h

theorem ctorIsPropParsDecl_prune {S : List Kername} {L : GlobalDeclarations} {ind : InductiveId}
    {c : Nat} {r : Bool × Nat × ConstructorBody} (h : ctorIsPropParsDecl L ind c = some r) :
    ctorIsPropParsDecl (pruneEnv S L) ind c = some r := by
  unfold ctorIsPropParsDecl at h ⊢
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp h
  rw [lookupCtor_prune hx]
  exact congrArg _ e

theorem indIsPropAndPars_prune {S : List Kername} {L : GlobalDeclarations} {ind : InductiveId}
    {r : Bool × Nat} (h : indIsPropAndPars L ind = some r) :
    indIsPropAndPars (pruneEnv S L) ind = some r := by
  unfold indIsPropAndPars at h ⊢
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp h
  rw [lookupInd_prune hx]
  exact congrArg _ e

theorem lbAtom_prune {S : List Kername} {L : GlobalDeclarations} {fl : WcbvFlags} {t : LBTerm}
    (h : lbAtom fl L t = true) : lbAtom fl (pruneEnv S L) t = true := by
  match t, h with
  | .box, _ | .lambda .., _ | .fix .., _ => rfl
  | .construct ind c [], h =>
    simp only [lbAtom, Bool.and_eq_true, Option.isSome_iff_exists] at h ⊢
    obtain ⟨h1, r, hr⟩ := h
    exact ⟨h1, r, lookupCtor_prune hr⟩

theorem find?_filter_none' {α : Type} {p q : α → Bool} {L : List α} (h : L.find? p = none) :
    (L.filter q).find? p = none := by
  rw [List.find?_eq_none] at h ⊢
  intro x hx
  exact h x (List.mem_filter.mp hx).1

theorem find?_filter_none {q : Kername × GlobalDecl → Bool} {n : Kername} :
    ∀ {L : GlobalDeclarations} {x : Kername × GlobalDecl}, uniqB L = true →
      L.find? (·.1 == n) = some x → q x = false → (L.filter q).find? (·.1 == n) = none
  | [], _, _, h, _ => by simp at h
  | y :: L, x, hu, h, hq => by
    simp only [uniqB, Bool.and_eq_true, Bool.not_eq_true'] at hu
    by_cases hy : (y.1 == n) = true
    · rw [List.find?_cons_of_pos (p := fun x : Kername × GlobalDecl => x.1 == n) (a := y) hy] at h
      cases h
      rw [List.filter_cons_of_neg (by simp [hq])]
      apply find?_filter_none'
      have hn := kn_beq_iff.mp hy
      subst hn
      unfold declared at hu
      cases hf : L.find? (·.1 == y.1) with
      | none => rfl
      | some z => rw [hf] at hu; cases hu.1
    · rw [List.find?_cons_of_neg (p := fun x : Kername × GlobalDecl => x.1 == n) (a := y) hy] at h
      by_cases hqy : q y = true
      · rw [List.filter_cons_of_pos hqy, List.find?_cons_of_neg (p := fun x : Kername × GlobalDecl => x.1 == n) (a := y) hy]
        exact find?_filter_none hu.2 h hq
      · rw [List.filter_cons_of_neg hqy]
        exact find?_filter_none hu.2 h hq

/-- With distinct names, the inductive lookups are those of the source. -/
theorem lookupInd_prune_eq {S : List Kername} {L : GlobalDeclarations} (hu : uniqB L = true)
    (ind : InductiveId) : lookupInd (pruneEnv S L) ind = lookupInd L ind := by
  unfold lookupInd pruneEnv
  cases hf : L.find? (·.1 == ind.mutualBlockName) with
  | none => rw [find?_filter_none' hf]
  | some x =>
    cases hk : keepDecl S x with
    | true => rw [find?_filter_of hf hk]
    | false =>
      rw [find?_filter_none hu hf hk]
      obtain ⟨n, d⟩ := x
      cases d with
      | constantDecl _ => rfl
      | inductiveDecl _ => simp [keepDecl] at hk

theorem lookupCtor_prune_eq {S : List Kername} {L : GlobalDeclarations} (hu : uniqB L = true)
    (ind : InductiveId) (c : Nat) : lookupCtor (pruneEnv S L) ind c = lookupCtor L ind c := by
  unfold lookupCtor
  rw [lookupInd_prune_eq hu]

theorem FoSat_prune {S : List Kername} {L : GlobalDeclarations} (hu : uniqB L = true) {v : LBTerm}
    (h : Boundary.FoSat L v) : Boundary.FoSat (pruneEnv S L) v := by
  induction h with
  | box => exact .box
  | prim => exact .prim
  | construct ha _ ih =>
    refine .construct ?_ ih
    unfold Boundary.foArity at ha ⊢
    rw [lookupCtor_prune_eq hu]
    exact ha

/-! ## Constants of subterms -/

theorem constsInL_mem {K : GlobalDeclarations} : ∀ {as : List LBTerm} {a : LBTerm},
    constsInL K as = true → a ∈ as → constsIn K a = true
  | [], _, _, h => by cases h
  | b :: bs, a, h, hm => by
    simp only [constsInL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact constsInL_mem h.2 hm

theorem constsInL_of_mem {K : GlobalDeclarations} : ∀ {as : List LBTerm},
    (∀ a ∈ as, constsIn K a = true) → constsInL K as = true
  | [], _ => rfl
  | b :: bs, h => by
    simp only [constsInL, Bool.and_eq_true]
    exact ⟨h b (List.mem_cons_self ..), constsInL_of_mem fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem constsInB_mem {K : GlobalDeclarations} : ∀ {bs : List (List BinderName × LBTerm)}
    {br : List BinderName × LBTerm}, constsInB K bs = true → br ∈ bs → constsIn K br.2 = true
  | [], _, _, h => by cases h
  | (n, b) :: bs, br, h, hm => by
    simp only [constsInB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact constsInB_mem h.2 hm

theorem constsInD_mem {K : GlobalDeclarations} : ∀ {ds : List (@FixDef LBTerm)} {d : @FixDef LBTerm},
    constsInD K ds = true → d ∈ ds → constsIn K d.body = true
  | [], _, _, h => by cases h
  | ⟨n, b, r⟩ :: ds, d, h, hm => by
    simp only [constsInD, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact constsInD_mem h.2 hm

theorem constsIn_cunfoldFix {K : GlobalDeclarations} {mfix : List (@FixDef LBTerm)} {idx n : Nat}
    {fn : LBTerm} (h : constsInD K mfix = true) (hu : cunfoldFix mfix idx = some (n, fn)) :
    constsIn K fn = true := by
  unfold cunfoldFix at hu
  obtain ⟨d, hd, he⟩ := Option.map_eq_some_iff.mp hu
  have hfn := (Prod.mk.inj he).2
  subst hfn
  refine constsIn_substl _ _ (fun t ht => ?_) (constsInD_mem h (List.mem_of_getElem? hd))
  simp only [fixSubst, List.mem_map] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact h

/-! ## Evaluation in the pruned environment -/

/-- **Evaluation is preserved by the removal of unreachable constants.** Under the closure of `S`
(the stored body of every name of `S` has its constants in `S`), an evaluation of a term whose
constants are in `S` is an evaluation in `pruneEnv S L`, to a value whose constants are in `S`. -/
theorem prune_eval {S : List Kername} {L : GlobalDeclarations} (hS : closedNames L S = true)
    {t v : LBTerm} (h : constsIn (nameEnv S) t = true) (hev : LBEval defaultFlags L t v) :
    LBEval defaultFlags (pruneEnv S L) t v ∧ constsIn (nameEnv S) v = true := by
  induction hev using LBEval.ind with
  | box h₁ h₂ ih₁ ih₂ =>
    simp only [constsIn, Bool.and_eq_true] at h
    exact ⟨.box (ih₁ h.1).1 (ih₂ h.2).1, rfl⟩
  | beta h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ h.2
    obtain ⟨e₃, c₃⟩ := ih₃ (constsIn_csubst c₂ _ 0 c₁)
    exact ⟨.beta e₁ e₂ e₃, c₃⟩
  | zeta h₁ h₂ ih₁ ih₂ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ (constsIn_csubst c₁ _ 0 h.2)
    exact ⟨.zeta e₁ e₂, c₂⟩
  | iota hf h₂ h₃ h₄ h₅ h₆ h₇ ihd ihr =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ihd h.1
    have hargs := (constsIn_mkApps.mp c₁).2
    obtain ⟨e₂, c₂⟩ := ihr (constsIn_substl _ _
      (fun u hu => hargs u (List.mem_of_mem_drop (List.mem_reverse.mp hu)))
      (constsInB_mem h.2 (List.mem_of_getElem? h₄)))
    exact ⟨.iota hf e₁ (ctorIsPropParsDecl_prune h₃) h₄ h₅ h₆ e₂, c₂⟩
  | iotaBlock hb => exact absurd hb (by decide)
  | iotaSing hf h₂ h₃ h₄ h₅ ihd ihr =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, -⟩ := ihd h.1
    subst h₄
    have hb := constsInB_mem h.2 (List.mem_cons_self ..)
    obtain ⟨e₂, c₂⟩ := ihr (constsIn_substl _ _
      (fun u hu => by rw [List.eq_of_mem_replicate hu]; rfl) hb)
    exact ⟨.iotaSing hf e₁ (indIsPropAndPars_prune h₃) rfl e₂, c₂⟩
  | fix hf h₁ h₂ hunf h₃ ih₁ ih₂ ih₃ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ h.2
    obtain ⟨cfix, cargs⟩ := constsIn_mkApps.mp c₁
    have cfn := constsIn_cunfoldFix (by simpa only [constsIn] using cfix) hunf
    obtain ⟨e₃, c₃⟩ := ih₃ (by
      simp only [constsIn, Bool.and_eq_true]
      exact ⟨constsIn_mkApps.mpr ⟨cfn, cargs⟩, c₂⟩)
    exact ⟨.fix hf e₁ e₂ hunf e₃, c₃⟩
  | fixValue hf h₁ h₂ hunf hlt ih₁ ih₂ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ h.2
    refine ⟨.fixValue hf e₁ e₂ hunf hlt, ?_⟩
    simp only [constsIn, Bool.and_eq_true]
    exact ⟨c₁, c₂⟩
  | fix' hb => exact absurd hb (by decide)
  | @delta c decl body res hc hbody h₁ ih =>
    have hm : c ∈ S := declared_nameEnv (by simpa only [constsIn] using h)
    have hcl := List.all_eq_true.mp hS c hm
    have hb : bodyOf L c = some body := by simp [bodyOf, hc, hbody]
    rw [hb] at hcl
    obtain ⟨e₁, c₁⟩ := ih hcl
    exact ⟨.delta (lookupConst_prune (by simpa only [constsIn] using h) hc) hbody e₁, c₁⟩
  | proj hf h₁ h₂ h₃ hget h₄ ihd ihr =>
    simp only [constsIn] at h
    obtain ⟨e₁, c₁⟩ := ihd h
    obtain ⟨e₂, c₂⟩ := ihr ((constsIn_mkApps.mp c₁).2 _ (List.mem_of_getElem? hget))
    exact ⟨.proj hf e₁ (ctorIsPropParsDecl_prune h₂) h₃ hget e₂, c₂⟩
  | projBlock hb => exact absurd hb (by decide)
  | projProp hf h₁ h₂ ih =>
    simp only [constsIn] at h
    exact ⟨.projProp hf (ih h).1 (indIsPropAndPars_prune h₂), rfl⟩
  | construct hf hl h₁ hlt h₂ ih₁ ih₂ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ h.2
    refine ⟨.construct hf (lookupCtor_prune hl) e₁ hlt e₂, ?_⟩
    simp only [constsIn, Bool.and_eq_true]
    exact ⟨c₁, c₂⟩
  | constructBlock hb => exact absurd hb (by decide)
  | appCong h₁ hnot h₂ ih₁ ih₂ =>
    simp only [constsIn, Bool.and_eq_true] at h
    obtain ⟨e₁, c₁⟩ := ih₁ h.1
    obtain ⟨e₂, c₂⟩ := ih₂ h.2
    refine ⟨.appCong e₁ hnot e₂, ?_⟩
    simp only [constsIn, Bool.and_eq_true]
    exact ⟨c₁, c₂⟩
  | prim => exact ⟨.prim, h⟩
  | atom ha => exact ⟨.atom (lbAtom_prune ha), h⟩

/-- **The pass preserves evaluation and first-order results.** -/
theorem pruneProgram_correct {p : Prog} {v : LBTerm} (hk : pruneCheck p = true)
    (hev : LBEval defaultFlags p.1 p.2 v) (hs : Boundary.FoSat p.1 v) :
    LBEval defaultFlags (pruneProgram p).1 (pruneProgram p).2 v ∧
      Boundary.FoSat (pruneProgram p).1 v := by
  simp only [pruneCheck, Bool.and_eq_true] at hk
  exact ⟨(prune_eval hk.2 hk.1.2 hev).1, FoSat_prune hk.1.1 hs⟩

end Middle.InstSpec
