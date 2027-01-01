import Middle.ComposeK.NestFront.Tree
import Middle.ComposeK.NestFront.Sim
import Middle.Feat.WF.TyTrans
import EraseProof.MachineEnv.EnvBuildD

/-!
# The recursive calls of a program with nested types, by its own values

`Takes ds ts a b`: the term `a` is a call `f vs` of a recursive function, and the values `vs` have the constructors that the tree of `f` asks for
(`Fits`). It speaks of the program of the user only: of its functions, its values and its constructors.

`convAt_of_takes`: if the check `recsB` holds for the translated program, such a call has the property that the simulation needs (`ConvAt`): the
corresponding calls `f' ws` of the translated program are convertible to the body of `f'` at `ws`.

* `Fits.corr`: corresponding values fit the same tree.
* `recB`: the check of one recursive function on open terms, with the typed translation of its compiled body.
-/

open Lean Erasure EraseProof EraseProof.Machine
open Pipeline.Spec
open Metalean (EnvWF Sigs Env Param Subst IndSig Defeq TypeEq)
open EraseProof.ProgModel.SlowC
open EraseProof.ProgModel.SlowF (deqR?)

namespace Middle.NestFront

/-- For each recursive function its number of arguments and the tree of its case distinctions. -/
abbrev Trees := Name → Option (Nat × STree)

/-- **A call of a recursive function whose arguments are taken apart by the recursion.** -/
def Takes (ds : List ConstantInfo) (ts : Trees) (a _b : Lean.Expr) : Prop :=
  ∃ (f : Name) (us : List Level) (vs : List Lean.Expr) (m : Nat) (tr : STree),
    a = mkAppN (.const f us) vs.toArray ∧ ts f = some (m, tr) ∧ vs.length = m ∧ Fits ds tr vs

/-! ## Corresponding values fit the same tree -/

section corr
variable {u : Bool} {T : Tab} {V : Lean.Expr → Prop} {σ σ' : EvalEnv}

/-- A constructor of the source with all its arguments corresponds to one of `p'` with the same index and the same number of fields. -/
theorem ctor_corr (H : TabOK u T σ σ') {C : Name} {us : List Level} {xs : List Lean.Expr} {cv : ConstructorVal} {w : Lean.Expr}
    (hC : findDecl σ.decls C = some (.ctorInfo cv)) (hl : xs.length = cv.numParams + cv.numFields)
    (h : NCorr T V (mkAppN (.const C us) xs.toArray) w) :
    ∃ (C' : Name) (us' : List Level) (ys : List Lean.Expr) (cv' : ConstructorVal), w= mkAppN (.const C' us') ys.toArray ∧ findDecl σ'.decls C' = some (.ctorInfo cv') ∧
      ys.length = cv'.numParams + cv'.numFields ∧ cv.cidx = cv'.cidx ∧
      List.Forall₂ (NCorr T V) (xs.drop cv.numParams) (ys.drop cv'.numParams) := by
  have hsp : specialArity σ C ≠ none := by simp [specialArity, hC]
  have h0 : T.at₀ C = false := by
    cases h0 : T.at₀ C with
    | false => rfl
    | true => exact absurd (SimIota.isAtom_spec (H.at₀ C h0).1).2 hsp
  obtain ⟨g, us', ps, qs, as, bs, HS, rfl, rfl, rfl⟩ := h.spine_left h0
  cases hkd : g.k with
  | con => exact absurd (H.con g HS.mem hkd).ar hsp
  | op => exact absurd (H.op g HS.mem hkd).ar hsp
  | cases =>
    obtain ⟨_, _, _, h2⟩ := H.cases g HS.mem hkd
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn h2.cases
    rw [hC] at hd; cases hd
  | recr => obtain ⟨_, _, h2⟩ := H.recr g HS.mem hkd; rw [h2.decl] at hC; cases hC
  | ctor =>
    obtain ⟨cv₁, cv', h2⟩ := H.ctor g HS.mem hkd
    rw [h2.decl] at hC; cases hC
    have e1 : ps.length = cv.numParams := HS.len.trans h2.n
    have e2 : qs.length = cv'.numParams := HS.len'.trans h2.n'
    refine ⟨g.c', us', qs ++ bs, cv', rfl, h2.decl', ?_, h2.cidx, ?_⟩
    · rw [List.length_append] at hl ⊢
      have := HS.args.length_eq
      have := h2.fields
      omega
    · rw [← e1, ← e2, List.drop_left, List.drop_left]
      exact HS.args

theorem Fits.corr (H : TabOK u T σ σ') : ∀ (tr : STree) {vs ws : List Lean.Expr}, List.Forall₂ (NCorr T V) vs ws → Fits σ.decls tr vs → Fits σ'.decls tr ws
  | .leaf, _, _, _, _ => trivial
  | .eval, _, _, _, _ => trivial
  | .stop, _, _, _, hf => hf.elim
  | .split i brs, vs, ws, h, hf => by
    obtain ⟨v, hv, hf⟩ := hf
    obtain ⟨w, hw, hr⟩ := CasesWhred.forall₂_getElem? h hv
    refine ⟨w, hw, ?_⟩
    rcases hf with ⟨C, us, xs, cv, rfl, hC, hlen, hfit⟩ | ⟨rfl, hfit⟩ | ⟨m, rfl, hfit⟩
    · obtain ⟨C', us', ys, cv', rfl, hC', hlen', hcx, ha⟩ := ctor_corr H hC hlen hr
      exact .inl ⟨C', us', ys, cv', rfl, hC', hlen', hcx ▸ Fits.corr H (brs cv.cidx) (List.rel_append h ha) hfit⟩
    · exact .inr (.inl ⟨hr.lit_inv, Fits.corr H _ h hfit⟩)
    · exact .inr (.inr ⟨m, hr.lit_inv, Fits.corr H _ (List.rel_append h (.cons (.lit m) .nil)) hfit⟩)

end corr

/-! ## The check of one function -/

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- Terms with their types, from the type of a function that is applied to them. -/
def argSlots (E : Env ζ) (k : Nat) {ℓ n : Nat} : List (Metalean.Expr ζ ℓ n) → Metalean.Expr ζ ℓ n → List (Slot ζ ℓ n)
  | [], _ => []
  | e :: es, T => match (whTo E isPiB k T).1 with
    | .forallE A C => (e, some A) :: argSlots E k es (C.inst e)
    | _ => (e :: es).map fun e => (e, none)

/-- The variables. -/
def varList (ζ : Sigs) (ℓ m : Nat) : List (Metalean.Expr ζ ℓ m) := List.ofFn fun i => .var i

/-- **The equation of the constant `η` and its compiled body `v`** at `m` variables. -/
def eqnB (E : Env ζ) (B : Binds ζ) (ns : List Name) (k : Nat) {kd : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kd nl))
    (v : Metalean.Expr ζ nl 0) (m : Nat) (tr : STree) : Bool :=
  treeB E B ns k tr (argSlots E k (varList ζ nl m) (E.get η).constType.wkClosed)
    ((Metalean.Expr.const η Metalean.Level.param).appList (varList ζ nl m)) (v.wkClosed.appList (varList ζ nl m))

/-- The check of one recursive function with its compiled body `pre`, after its translation. -/
def recTB (E : Env ζ) (B : Binds ζ) (ns : List Name) (k : Nat) (c : Name) (nl : Nat) (t v : Metalean.Expr ζ nl 0) (m : Nat) (tr : STree) : Bool :=
  match B c with
  | some (.const (nl := nl') η) =>
    if h : nl' = nl then
      let η := h ▸ η
      (match deqR? t (E.get η).constType with
        | .ok _ => true
        | .error _ => false) && eqnB E B ns k η v m tr
    else false
  | _ => false

def recB {P : List ConstantInfo} (henv : ProgEnv P ζ E B) (hE : EnvWF E) (fs : List Nat) (ns : List Name) (k : Nat) (ci : ConstantInfo)
    (pre : Lean.Expr) (m : Nat) (tr : STree) : Bool :=
  match fs.findSome? fun f => MachineEnv.Lazy.declAt henv hE f ci.levelParams ci.type pre with
  | some r => recTB E B ns k ci.name ci.levelParams.length r.1.1 r.1.2.1 m tr
  | none => false

/-! ## Soundness -/

section sound
variable {lps : List Name} {P : List ConstantInfo} {σ : EvalEnv} {u : Bool}

theorem argSlots_ok (hE : EnvWF E) {k ℓ n : Nat} (L : Param ℓ → Metalean.Level lps.length) (ρ : Subst ζ lps.length n 0) :
    ∀ (es : List (Metalean.Expr ζ ℓ n)) (T : Metalean.Expr ζ ℓ n) (ws : List Lean.Expr) {g U : Metalean.Expr ζ lps.length 0},
      List.Forall₂ (fun w e => TrM E B lps .nil List.nil w (e{L}.subst ρ)) ws es → E[.nil] ⊢ g : T{L}.subst ρ →
      E[.nil] ⊢ g.appList (es.map fun e => e{L}.subst ρ) : U → List.Forall₂ (SlotOK E B lps L ρ) ws (argSlots E k es T)
  | [], _, _, _, _, h, _, _ => by cases h; exact .nil
  | e :: es, T, _, g, U, h, hg, hU => by
    cases h with
    | @cons w _ ws _ h1 h2 =>
      unfold argSlots
      split
      · rename_i A C hw
        have hred := (whTo E isPiB k T).2
        rw [hw] at hred
        have hred := EraseProof.CongRed.WHRedS.subst (whredS_instL L hred) ρ
        obtain ⟨l, hl⟩ := hg.regular
        have hTy : E[.nil] ⊢ T{L}.subst ρ ≡ .forallE (A{L}.subst ρ) (C{L}.subst ρ.lift) typ :=
          .ofDefEq (Metalean.WHRedS.defeq hE SrcDefeq.nil_ok hred hl)
        have hg' := hTy.conv hg
        obtain ⟨F, hF⟩ := (InstPre.appList_inv (f := g.app (e{L}.subst ρ)) hU).1
        obtain ⟨t₁, t', hg₁, hx, -⟩ := hF.app_inv
        have hd := (TypeEq.forallE_inj hE SrcDefeq.nil_ok (Defeq.uniqTy hE SrcDefeq.nil_ok hg₁ hg')).1
        have hx' := hd.conv hx
        have happ := Middle.Feat.WF.app_typed' hg' hx'
        have hinst : (C{L}.subst ρ.lift).inst (e{L}.subst ρ) = (C.inst e){L}.subst ρ := by
          rw [Metalean.Expr.instL_inst, Metalean.Expr.inst_subst]
        rw [hinst] at happ
        refine .cons ⟨h1, fun T' hT' => ?_⟩ (argSlots_ok hE L ρ es _ ws h2 happ hU)
        cases hT'
        exact hx'
      · rw [List.forall₂_map_right_iff]
        have h3 : List.Forall₂ (fun w e => TrM E B lps .nil List.nil w (e{L}.subst ρ)) (w :: ws) (e :: es) := .cons h1 h2
        exact h3.imp fun w e h => ⟨h, fun T' hT' => by cases hT'⟩

/-- The values as terms for the variables. -/
def valS {ℓ : Nat} (ws : List (Metalean.Expr ζ ℓ 0)) : Subst ζ ℓ ws.length 0 := fun i => ws[i]

theorem varList_inst {ℓ : Nat} (L : Param ℓ → Metalean.Level lps.length) (ws : List (Metalean.Expr ζ lps.length 0)) :
    (varList ζ ℓ ws.length).map (fun e => e{L}.subst (valS ws)) = ws := by
  unfold varList
  rw [List.map_ofFn]
  refine Eq.trans ?_ (List.ofFn_getElem (xs := ws))
  congr 1

theorem appList_inst {ℓ : Nat} (L : Param ℓ → Metalean.Level lps.length) (ws : List (Metalean.Expr ζ lps.length 0)) (g : Metalean.Expr ζ ℓ 0) :
    (g.wkClosed.appList (varList ζ ℓ ws.length)){L}.subst (valS ws) = g{L}.appList ws := by
  have h := varList_inst (ζ := ζ) L ws
  rw [EraseProof.ML.Expr.instL_appList, EraseProof.ML.Expr.subst_appList, Metalean.Expr.instL_wkClosed, Metalean.Expr.wkClosed_subst]
  congr 1
  refine Eq.trans ?_ h
  show List.map _ (List.map _ _) = _
  rw [List.map_map]
  rfl

/-- **The equation holds at typed values that fit.** -/
theorem eqnB_sound (S : Tgt u E B P lps σ) {ns : List Name} {k : Nat} (hz : ``Nat.zero ∈ ns) (hsu : ``Nat.succ ∈ ns)
    (hns : ∀ C cv, findDecl σ.decls C = some (.ctorInfo cv) → C ∈ ns) {kd : Metalean.ConstKind} {nl : Nat} {η : Metalean.Head ζ (.const kd nl)}
    {v : Metalean.Expr ζ nl 0} {m : Nat} {tr : STree} (h : eqnB E B ns k η v m tr = true) (hv : E[.nil] ⊢ v : (E.get η).constType)
    (ls : Fin nl → Metalean.Level lps.length) {ws : List Lean.Expr} {ws' : List (Metalean.Expr ζ lps.length 0)}
    (hws : List.Forall₂ (TrM E B lps .nil List.nil) ws ws') (hm : ws.length = m) (hf : Fits σ.decls tr ws) {T : Metalean.Expr ζ lps.length 0}
    (hT : E[.nil] ⊢ (Metalean.Expr.const η ls).appList ws' : T) :
    E[.nil] ⊢ (Metalean.Expr.const η ls).appList ws' ≡ v{ls}.appList ws' : T := by
  have hE := S.wf
  obtain rfl : ws'.length = m := hws.length_eq.symm.trans hm
  obtain ⟨⟨F, hF⟩, -⟩ := InstPre.appList_inv hT
  have hc : E[.nil] ⊢ Metalean.Expr.const η ls : (E.get η).constType{ls} := by
    have := hF.const_inv
    exact this.conv hF
  have hv' : E[.nil] ⊢ v{ls} : (E.get η).constType{ls} := Defeq.instLevel ls hv
  have hr := Middle.Feat.WF.appList_head_replace hE hc hv' ws' hT
  have ha : ((Metalean.Expr.const η Metalean.Level.param).appList (varList ζ nl ws'.length)){ls}.subst (valS ws') =
      (Metalean.Expr.const η ls).appList ws' := by
    have := appList_inst (ζ := ζ) ls ws' (Metalean.Expr.const η Metalean.Level.param)
    have e : (Metalean.Expr.const η Metalean.Level.param : Metalean.Expr ζ nl 0){ls} = .const η ls := by
      rw [Metalean.Expr.inst_const]
      exact congrArg _ (funext fun p => Metalean.Level.inst_param _ _)
    rw [Metalean.Expr.wkClosed_const, e] at this
    exact this
  have hs : List.Forall₂ (SlotOK E B lps ls (valS ws')) ws (argSlots E k (varList ζ nl ws'.length) (E.get η).constType.wkClosed) := by
    refine argSlots_ok (g := .const η ls) (U := T) hE ls (valS ws') _ _ ws ?_ ?_ ?_
    · have := varList_inst (ζ := ζ) ls ws'
      rw [← this, List.forall₂_map_right_iff] at hws
      exact hws
    · rw [Metalean.Expr.instL_wkClosed, Metalean.Expr.wkClosed_subst]
      exact hc
    · rw [varList_inst]
      exact hT
  have hj := treeB_sound S hz hsu hns tr _ _ _ ls (valS ws') ws h hs hf
  rw [ha, appList_inst] at hj
  exact (hj.sound hE SrcDefeq.nil_ok ⟨_, hT⟩ ⟨_, hr⟩).at hE SrcDefeq.nil_ok hT

/-- **A call of a recursive function at values that fit is convertible to its compiled body.** -/
theorem recB_sound (S : Tgt u E B P lps σ) {fs : List Nat} {ns : List Name} {k : Nat} (hz : ``Nat.zero ∈ ns) (hsu : ``Nat.succ ∈ ns)
    (hns : ∀ C cv, findDecl σ.decls C = some (.ctorInfo cv) → C ∈ ns) {c : Name} {d : DefinitionVal} {pre : Lean.Expr} {m : Nat} {tr : STree}
    (hd : findDecl σ.decls c = some (.defnInfo d)) (h : recB S.env S.wf fs ns k (.defnInfo d) pre m tr = true) {us : List Level}
    {ws : List Lean.Expr} (hm : ws.length = m) (hf : Fits σ.decls tr ws) :
    SrcConv E B lps (mkAppN (.const c us) ws.toArray) (mkAppN (Pure.instLevels d.levelParams us pre) ws.toArray) := by
  intro t T ht hT
  obtain rfl : d.name = c := (findDecl_eq_some hd).2
  unfold recB at h
  split at h
  swap
  · cases h
  rename_i r _
  obtain ⟨⟨ty, v, l⟩, hty, hv, hl, hvt⟩ := r
  simp only at h
  unfold recTB at h
  split at h
  swap
  · cases h
  rename_i kd nl' η hB
  split at h
  swap
  · cases h
  rename_i hnl
  change nl' = d.levelParams.length at hnl
  change Metalean.Expr ζ d.levelParams.length 0 at ty v
  change TrM E B d.levelParams .nil List.nil pre v at hv
  change E[.nil] ⊢ v : ty at hvt
  change B d.name = _ at hB
  subst hnl
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h1
  swap
  · cases h1
  rename_i he _
  rw [he.down] at hvt
  obtain ⟨g, ws', hg, hws, rfl⟩ := CasesWhred.trM_spine_inv (S.defn_ns hd) ws ht
  obtain ⟨ls, rfl, hls⟩ := SrcDefeq.trM_const_inv' hB hg
  have hc := eqnB_sound S hz hsu hns h2 hvt ls hws hm hf hT
  obtain ⟨t', ht', hred⟩ := TrM.apps (hv.instLevels hls) hws
  exact ⟨t', ht', hc.trans (Metalean.WHRedS.defeq S.wf SrcDefeq.nil_ok hred hc.right)⟩

/-! ## All recursive functions -/

/-- The names of the constructors of the program, each once: `treeB` does its work for each name. -/
def ctorNames (P : List ConstantInfo) : List Name := ``Nat.zero :: ``Nat.succ :: P.filterMap fun
  | .ctorInfo cv => if cv.name = ``Nat.zero ∨ cv.name = ``Nat.succ then none else some cv.name
  | _ => none

theorem mem_ctorNames {P : List ConstantInfo} {C : Name} {cv : ConstructorVal} (h : findDecl P C = some (.ctorInfo cv)) : C ∈ ctorNames P := by
  obtain ⟨h1, h2⟩ := findDecl_eq_some h
  obtain rfl : cv.name = C := h2
  by_cases h : cv.name = ``Nat.zero ∨ cv.name = ``Nat.succ
  · rcases h with h | h <;> rw [h]
    · exact .head _
    · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (List.mem_filterMap.2 ⟨_, h1, if_neg h⟩))

/-- **The check of the recursive functions of the translated program** along the trees of the functions of the source. -/
def recsB (u : Bool) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (fs : List Nat) (k : Nat) (T : Tab) (σ' : EvalEnv) (ts : Trees) : Bool :=
  T.heads.all fun h => match recBody? σ' h.c' with
    | some (ci, pre) => match ts h.c with
      | some (m, tr) => recB henv hE fs (ctorNames σ'.decls) k ci pre m tr
      | none => (kop u h.c).isSome
    | none => true

theorem convAt_of_takes {T : Tab} {V : Lean.Expr → Prop} {σ σ' : EvalEnv} {ts : Trees} {fs : List Nat} {k : Nat} (H : TabOK u T σ σ')
    (S : Tgt u E B P lps σ') (h : recsB u S.env S.wf fs k T σ' ts = true) {a b : Lean.Expr} (ht : Takes σ.decls ts a b) :
    ConvAt T V σ' (SrcConv E B lps) a b := by
  intro c' us' ci pre ws hrb hr
  obtain ⟨f, us, vs, m, tr, rfl, htr, hm, hf⟩ := ht
  obtain ⟨hd', -, hdef, hcs, hat, -, -⟩ := recBody?_spec.1 hrb
  obtain ⟨d, rfl⟩ := isDefinition_defn hdef
  have h1 : T.at₁ c' = false := by
    cases h1 : T.at₁ c' with
    | false => rfl
    | true => rw [(H.at₁ c' h1).1] at hat; cases hat
  obtain ⟨g, us₁, ps, qs, as, bs, HS, rfl, rfl, he⟩ := hr.spine_right h1
  obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj he
  have hn : ps = List.nil ∧ qs = List.nil := by
    cases hkd : g.k with
    | con => exact ⟨List.eq_nil_of_length_eq_zero (HS.len.trans (H.con g HS.mem hkd).n), List.eq_nil_of_length_eq_zero (HS.len'.trans (H.con g HS.mem hkd).n')⟩
    | op => exact ⟨List.eq_nil_of_length_eq_zero (HS.len.trans (H.op g HS.mem hkd).n), List.eq_nil_of_length_eq_zero (HS.len'.trans (H.op g HS.mem hkd).n')⟩
    | ctor => obtain ⟨_, _, h2⟩ := H.ctor g HS.mem hkd; rw [h2.decl'] at hd'; cases hd'
    | cases => obtain ⟨_, _, _, h2⟩ := H.cases g HS.mem hkd; rw [h2.cases'] at hcs; cases hcs
    | recr => obtain ⟨_, _, h2⟩ := H.recr g HS.mem hkd; rw [h2.decl'] at hd'; cases hd'
  obtain ⟨rfl, rfl⟩ := hn
  have h2 := List.all_eq_true.1 h g HS.mem
  simp only [hrb, htr] at h2
  rw [List.nil_append] at hm hf ⊢
  intro t U h3 h4
  exact recB_sound S (.head _) (.tail _ (.head _)) (fun _ _ => mem_ctorNames) hd' h2 (HS.args.length_eq.symm.trans hm) (Fits.corr H tr HS.args hf)
    h3 h4

end sound

end Middle.NestFront
