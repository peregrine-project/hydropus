import Middle.LBoxNat.PSPasses

/-!
# Realisers of the unapplied `Nat` operations: η-expansion

`satLB` (`LcnfProof/PassBN/EndToEnd.lean`) asks `satT` of every stored body: a realised
operation (`natOpOf c ≠ none`) occurs only saturated. Instance bodies (`instAddNat := Add.mk □
Nat.add`, `instDecidableEqNat := Nat.decEq`, …) and η-reduced arguments (`List.foldl Nat.add`)
have it unapplied. The realiser of such an occurrence is the η-expansion `etaP c [] ar`
(`λ x₁ … x_ar. c x₁ … x_ar`, binders `anon`); `etaA` replaces each occurrence of an axiom `c` of the
environment realised by `RNatS` (arity `ar`) applied to fewer than `ar` arguments by it, in the
main term and in every stored body (`etaProg`).

`ER lenv lenv' t t'`: `t'` is `t` with some realised-axiom spines `c v₁ … vⱼ` (values,
`j < ar`) replaced by `etaP c [w₁ … wⱼ] (ar - j)` (`wᵢ` related values): the congruence on every
node and the rule `eta`. The source of `eta` is stated by an equation, so that `cases` on `ER`
applies at any source term.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS natOpOf)

namespace Middle.SatLBInst

/-! ## The realisers -/

/-- `k` anonymous binders. -/
def lams : Nat → LBTerm → LBTerm
  | 0, b => b
  | k + 1, b => .lambda .anon (lams k b)

/-- `bvar (k-1), …, bvar 0`. -/
def bvs : Nat → List LBTerm
  | 0 => []
  | k + 1 => .bvar k :: bvs k

/-- `λ x₁ … x_k. c w₁ … wⱼ x₁ … x_k`: the operation `c` applied to the values `ws`, expecting `k`
more arguments. `etaP c ws 0` is the application `c ws`. -/
def etaP (c : Kername) (ws : List LBTerm) (k : Nat) : LBTerm :=
  lams k (mkApps (.const c) (ws ++ bvs k))

/-- The arity of `c` when it is an axiom of `lenv` realised by `RNatS`, else `0`. -/
def etaAr (lenv : GlobalDeclarations) (c : Kername) : Nat :=
  match natOpOf c with
  | some op => if (lookupConst lenv c).any (·.cst_body.isNone) then op.ar else 0
  | none => 0

mutual
/-- η-expansion of the realised axioms applied to fewer arguments than their arity; `n` is the
number of arguments the term is applied to. -/
def etaA (lenv : GlobalDeclarations) : Nat → LBTerm → LBTerm
  | n, .const c => if n < etaAr lenv c then etaP c [] (etaAr lenv c) else .const c
  | n, .app f a => .app (etaA lenv (n + 1) f) (etaA lenv 0 a)
  | _, .lambda na b => .lambda na (etaA lenv 0 b)
  | _, .letIn na b b' => .letIn na (etaA lenv 0 b) (etaA lenv 0 b')
  | _, .construct i c args => .construct i c (etaAL lenv args)
  | _, .case ip d brs => .case ip (etaA lenv 0 d) (etaAB lenv brs)
  | _, .proj p d => .proj p (etaA lenv 0 d)
  | _, .fix defs i => .fix (etaAD lenv defs) i
  | _, .box => .box
  | _, .bvar n => .bvar n
  | _, .fvar x => .fvar x
  | _, .prim p => .prim p
/-- `etaA` on argument lists. -/
def etaAL (lenv : GlobalDeclarations) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => etaA lenv 0 a :: etaAL lenv as
/-- `etaA` on case branches. -/
def etaAB (lenv : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, etaA lenv 0 b) :: etaAB lenv bs
/-- `etaA` on fixpoint bodies. -/
def etaAD (lenv : GlobalDeclarations) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, etaA lenv 0 b, r⟩ :: etaAD lenv ds
end

/-- `f` on every constant body. -/
def mapBodiesE (f : LBTerm → LBTerm) (lenv : GlobalDeclarations) : GlobalDeclarations :=
  lenv.map fun (kn, d) => (kn, match d with
    | .constantDecl cb => .constantDecl ⟨cb.cst_body.map f⟩
    | d => d)

/-- **The pass**: every stored body and the main term η-expanded at the unapplied realised
axioms of the source environment. -/
def etaProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (mapBodiesE (etaA p.1 0) p.1, etaA p.1 0 p.2)

theorem find?_mapBodiesE (f : LBTerm → LBTerm) (lenv : GlobalDeclarations) (q : Kername → Bool) :
    (mapBodiesE f lenv).find? (fun e => q e.1) = (lenv.find? (fun e => q e.1)).map
      (fun e => (e.1, match e.2 with
        | .constantDecl cb => .constantDecl ⟨cb.cst_body.map f⟩
        | d => d)) := by
  unfold mapBodiesE
  rw [List.find?_map]
  rfl

theorem lookupConst_mapBodiesE (f : LBTerm → LBTerm) (lenv : GlobalDeclarations) (c : Kername) :
    lookupConst (mapBodiesE f lenv) c =
      (lookupConst lenv c).map (fun cb => ⟨cb.cst_body.map f⟩) := by
  unfold lookupConst
  rw [find?_mapBodiesE f lenv (· == c)]
  cases lenv.find? (fun e => e.1 == c) with
  | none => rfl
  | some e =>
    obtain ⟨kn, d⟩ := e
    cases d <;> rfl

theorem lookupInd_mapBodiesE (f : LBTerm → LBTerm) (lenv : GlobalDeclarations) (i : InductiveId) :
    lookupInd (mapBodiesE f lenv) i = lookupInd lenv i := by
  unfold lookupInd
  rw [find?_mapBodiesE f lenv (· == i.mutualBlockName)]
  cases lenv.find? (fun e => e.1 == i.mutualBlockName) with
  | none => rfl
  | some e =>
    obtain ⟨kn, d⟩ := e
    cases d <;> rfl

/-! ## The relation -/

mutual
/-- `t'` is `t` with realised-axiom spines of values replaced by their η-expansions. -/
inductive ER (lenv lenv' : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : ER lenv lenv' .box .box
  | bvar (n : Nat) : ER lenv lenv' (.bvar n) (.bvar n)
  | fvar (x : FVarId) : ER lenv lenv' (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : ER lenv lenv' b b' →
      ER lenv lenv' (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {b b' c c' : LBTerm} : ER lenv lenv' b b' → ER lenv lenv' c c' →
      ER lenv lenv' (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : ER lenv lenv' f f' → ER lenv lenv' a a' →
      ER lenv lenv' (.app f a) (.app f' a')
  | const (kn : Kername) : ER lenv lenv' (.const kn) (.const kn)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : ERL lenv lenv' as as' →
      ER lenv lenv' (.construct i c as) (.construct i c as')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      ER lenv lenv' d d' → ERB lenv lenv' bs bs' → ER lenv lenv' (.case ip d bs) (.case ip d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : ER lenv lenv' d d' →
      ER lenv lenv' (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : ERD lenv lenv' ds ds' →
      ER lenv lenv' (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : ER lenv lenv' (.prim p) (.prim p)
  | eta {t : LBTerm} {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
      {vs ws : List LBTerm} {k : Nat} : t = mkApps (.const c) vs →
      lookupConst lenv c = some ⟨none⟩ → RNatS c = some (ar, g) → ERL lenv lenv' vs ws →
      ws.length + (k + 1) = ar → (∀ v ∈ vs, closedn 0 v = true) →
      (∀ w ∈ ws, closedn 0 w = true) → (∀ v ∈ vs, LBEvalS RNatS defaultFlags lenv v v) →
      (∀ w ∈ ws, LBEvalS RNatS defaultFlags lenv' w w) → ER lenv lenv' t (etaP c ws (k + 1))
/-- `ER` on argument lists. -/
inductive ERL (lenv lenv' : GlobalDeclarations) : List LBTerm → List LBTerm → Prop
  | nil : ERL lenv lenv' [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : ER lenv lenv' a a' → ERL lenv lenv' as as' →
      ERL lenv lenv' (a :: as) (a' :: as')
/-- `ER` on case branches (same binders). -/
inductive ERB (lenv lenv' : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : ERB lenv lenv' [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      ER lenv lenv' b b' → ERB lenv lenv' bs bs' →
      ERB lenv lenv' ((ns, b) :: bs) ((ns, b') :: bs')
/-- `ER` on fixpoint bodies (same names and recursive-argument indices). -/
inductive ERD (lenv lenv' : GlobalDeclarations) :
    List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : ERD lenv lenv' [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      ER lenv lenv' b b' → ERD lenv lenv' ds ds' →
      ERD lenv lenv' (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

variable {lenv lenv' : GlobalDeclarations}

/-! ## Reflexivity and the pass -/

mutual
theorem ER.refl : ∀ t : LBTerm, ER lenv lenv' t t
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => .lambda (ER.refl b)
  | .letIn _ b c => .letIn (ER.refl b) (ER.refl c)
  | .app f a => .app (ER.refl f) (ER.refl a)
  | .const kn => .const kn
  | .construct _ _ as => .construct (ERL.refl as)
  | .case _ d bs => .case (ER.refl d) (ERB.refl bs)
  | .proj _ d => .proj (ER.refl d)
  | .fix ds _ => .fix (ERD.refl ds)
  | .prim p => .prim p
theorem ERL.refl : ∀ as : List LBTerm, ERL lenv lenv' as as
  | [] => .nil
  | a :: as => .cons (ER.refl a) (ERL.refl as)
theorem ERB.refl : ∀ bs : List (List BinderName × LBTerm), ERB lenv lenv' bs bs
  | [] => .nil
  | (_, b) :: bs => .cons (ER.refl b) (ERB.refl bs)
theorem ERD.refl : ∀ ds : List (@FixDef LBTerm), ERD lenv lenv' ds ds
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (ER.refl b) (ERD.refl ds)
end

theorem etaAr_pos {c : Kername} (h : 0 < etaAr lenv c) :
    lookupConst lenv c = some ⟨none⟩ ∧ ∃ g, RNatS c = some (etaAr lenv c, g) := by
  unfold etaAr at h ⊢
  cases hop : natOpOf c with
  | none => rw [hop] at h; exact absurd h (Nat.lt_irrefl 0)
  | some op =>
    rw [hop] at h
    by_cases ha : (lookupConst lenv c).any (·.cst_body.isNone) = true
    · simp only [ha, ↓reduceIte]
      refine ⟨?_, LcnfProof.PassB.N.gS op, ?_⟩
      · cases hl : lookupConst lenv c with
        | none => rw [hl] at ha; cases ha
        | some cb =>
          rw [hl] at ha
          obtain ⟨b⟩ := cb
          simp only [Option.any_some, Option.isNone_iff_eq_none] at ha
          subst ha
          rfl
      · have hf : AsmNat.natOps.find? (fun op => toKername op.name == c) = some op := hop
        simp only [RNatS, hf, Option.map_some]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (Nat.lt_irrefl 0)

mutual
theorem ER_etaA : ∀ (n : Nat) (t : LBTerm), ER lenv lenv' t (etaA lenv n t)
  | n, .const c => by
    simp only [etaA]
    split
    · rename_i h
      obtain ⟨hl, g, hR⟩ := etaAr_pos (Nat.lt_of_le_of_lt (Nat.zero_le n) h)
      obtain ⟨k, hk⟩ : ∃ k, etaAr lenv c = k + 1 := ⟨etaAr lenv c - 1, by omega⟩
      rw [hk] at hR ⊢
      exact .eta (vs := []) (ws := []) rfl hl hR .nil (by simp) (by simp) (by simp) (by simp)
        (by simp)
    · exact .const c
  | _, .app f a => .app (ER_etaA _ f) (ER_etaA 0 a)
  | _, .lambda _ b => .lambda (ER_etaA 0 b)
  | _, .letIn _ b c => .letIn (ER_etaA 0 b) (ER_etaA 0 c)
  | _, .construct _ _ as => .construct (ERL_etaAL as)
  | _, .case _ d bs => .case (ER_etaA 0 d) (ERB_etaAB bs)
  | _, .proj _ d => .proj (ER_etaA 0 d)
  | _, .fix ds _ => .fix (ERD_etaAD ds)
  | _, .box => .box
  | _, .bvar n => .bvar n
  | _, .fvar x => .fvar x
  | _, .prim p => .prim p
theorem ERL_etaAL : ∀ as : List LBTerm, ERL lenv lenv' as (etaAL lenv as)
  | [] => .nil
  | a :: as => .cons (ER_etaA 0 a) (ERL_etaAL as)
theorem ERB_etaAB : ∀ bs : List (List BinderName × LBTerm), ERB lenv lenv' bs (etaAB lenv bs)
  | [] => .nil
  | (_, b) :: bs => .cons (ER_etaA 0 b) (ERB_etaAB bs)
theorem ERD_etaAD : ∀ ds : List (@FixDef LBTerm), ERD lenv lenv' ds (etaAD lenv ds)
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (ER_etaA 0 b) (ERD_etaAD ds)
end

/-! ## Lists -/

theorem ERL.length {as as' : List LBTerm} (h : ERL lenv lenv' as as') : as.length = as'.length := by
  induction as generalizing as' with
  | nil => cases h; rfl
  | cons a as ih => cases h with | cons _ h' => simp [ih h']

theorem ERD.length {ds ds' : List (@FixDef LBTerm)} (h : ERD lenv lenv' ds ds') :
    ds.length = ds'.length := by
  induction ds generalizing ds' with
  | nil => cases h; rfl
  | cons d ds ih => cases h with | cons _ h' => simp [ih h']

theorem ERL.get {as as' : List LBTerm} (h : ERL lenv lenv' as as') {i : Nat} {a : LBTerm}
    (hi : as[i]? = some a) : ∃ a', as'[i]? = some a' ∧ ER lenv lenv' a a' := by
  induction as generalizing as' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem ERB.get {bs bs' : List (List BinderName × LBTerm)} (h : ERB lenv lenv' bs bs') {i : Nat}
    {br : List BinderName × LBTerm} (hi : bs[i]? = some br) :
    ∃ b', bs'[i]? = some (br.1, b') ∧ ER lenv lenv' br.2 b' := by
  induction bs generalizing bs' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem ERD.get {ds ds' : List (@FixDef LBTerm)} (h : ERD lenv lenv' ds ds') {i : Nat}
    {d : @FixDef LBTerm} (hi : ds[i]? = some d) :
    ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ ER lenv lenv' d.body b' := by
  induction ds generalizing ds' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem ERL.append : ∀ {as as' bs bs' : List LBTerm}, ERL lenv lenv' as as' →
    ERL lenv lenv' bs bs' → ERL lenv lenv' (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h' => h'
  | _ :: _, _ :: _, _, _, .cons ha h, h' => .cons ha (ERL.append h h')

theorem ERL.drop : ∀ {as as' : List LBTerm}, ERL lenv lenv' as as' → ∀ n : Nat,
    ERL lenv lenv' (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp only [List.drop_nil]; exact .nil
  | _ :: _, _ :: _, .cons ha h, 0 => .cons ha h
  | _ :: _, _ :: _, .cons _ h, n + 1 => ERL.drop h n

theorem ERL.reverse : ∀ {as as' : List LBTerm}, ERL lenv lenv' as as' →
    ERL lenv lenv' as.reverse as'.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ha h => by
    simp only [List.reverse_cons]
    exact (ERL.reverse h).append (.cons ha .nil)

theorem ER.apps : ∀ {as as' : List LBTerm}, ERL lenv lenv' as as' → ∀ {f f' : LBTerm},
    ER lenv lenv' f f' → ER lenv lenv' (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | [], [], .nil, _, _, hf => hf
  | _ :: _, _ :: _, .cons ha h, _, _, hf => ER.apps h (.app hf ha)

theorem erL_replicate_box : ∀ n : Nat,
    ERL lenv lenv' (List.replicate n LBTerm.box) (List.replicate n LBTerm.box)
  | 0 => .nil
  | n + 1 => .cons .box (erL_replicate_box n)

/-! ## The realisers: closedness and substitution -/

theorem closedn_lams : ∀ (n k : Nat) (b : LBTerm), closedn k (lams n b) = closedn (k + n) b
  | 0, k, b => rfl
  | n + 1, k, b => by
    simp only [lams, closedn]
    rw [closedn_lams n (k + 1) b, Nat.add_assoc, Nat.add_comm 1 n]

theorem closedn_bvs : ∀ (n : Nat), ∀ x ∈ bvs n, closedn n x = true
  | 0 => by simp [bvs]
  | n + 1 => by
    intro x hx
    simp only [bvs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [closedn]
    · exact closedn_mono _ _ _ (closedn_bvs n x hx) (by omega)

theorem etaP_closed {c : Kername} {ws : List LBTerm} (hws : ∀ w ∈ ws, closedn 0 w = true)
    (j k : Nat) : closedn k (etaP c ws j) = true := by
  simp only [etaP, closedn_lams]
  rw [cl_mkApps]
  refine ⟨rfl, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact closedn_mono _ _ _ (hws x hx) (by omega)
  · exact closedn_mono _ _ _ (closedn_bvs j x hx) (by omega)

theorem csubst_lams (u : LBTerm) : ∀ (n j : Nat) (b : LBTerm),
    csubst u j (lams n b) = lams n (csubst u (j + n) b)
  | 0, j, b => rfl
  | n + 1, j, b => by
    simp only [lams, EraseProof.csubst]
    rw [csubst_lams u n (j + 1) b, Nat.add_assoc, Nat.add_comm 1 n]

theorem csubstL_map (u : LBTerm) (j : Nat) : ∀ as : List LBTerm,
    csubstL u j as = as.map (csubst u j)
  | [] => rfl
  | a :: as => by simp [csubstL, csubstL_map u j as]

theorem csubst_mkAppsE (u : LBTerm) (j : Nat) : ∀ (f : LBTerm) (as : List LBTerm),
    csubst u j (EraseProof.mkApps f as) = EraseProof.mkApps (csubst u j f) (as.map (csubst u j))
  | f, [] => rfl
  | f, a :: as => by
    simp only [EraseProof.mkApps, List.map_cons]
    rw [csubst_mkAppsE u j (.app f a) as]
    rfl

theorem csubst_bvs_lt (u : LBTerm) : ∀ (n j : Nat), n ≤ j → (bvs n).map (csubst u j) = bvs n
  | 0, _, _ => rfl
  | n + 1, j, h => by
    simp only [bvs, List.map_cons, EraseProof.csubst]
    rw [csubst_bvs_lt u n j (by omega)]
    rw [if_neg (by omega), if_neg (by omega)]

theorem csubst_closed0 (u : LBTerm) {t : LBTerm} (ht : closedn 0 t = true) (j : Nat) :
    csubst u j t = t :=
  csubst_closedn u t 0 j ht (Nat.zero_le _)

/-- **β of a realiser**: applying `etaP c ws (k+1)` to a closed value `u` gives
`etaP c (ws ++ [u]) k`. -/
theorem csubst_etaP_body (c : Kername) {ws : List LBTerm} (hws : ∀ w ∈ ws, closedn 0 w = true)
    {u : LBTerm} (k : Nat) :
    csubst u 0 (lams k (EraseProof.mkApps (.const c) (ws ++ bvs (k + 1)))) =
      etaP c (ws ++ [u]) k := by
  rw [csubst_lams, Nat.zero_add, csubst_mkAppsE]
  simp only [etaP, EraseProof.csubst, List.map_append, bvs, List.map_cons]
  have hw : ws.map (csubst u k) = ws := by
    conv_rhs => rw [← List.map_id ws]
    exact List.map_congr_left fun w hw => csubst_closed0 u (hws w hw) k
  rw [hw, csubst_bvs_lt u k k (Nat.le_refl _)]
  simp

theorem etaP_succ (c : Kername) (ws : List LBTerm) (k : Nat) :
    etaP c ws (k + 1) = .lambda .anon (lams k (EraseProof.mkApps (.const c) (ws ++ bvs (k + 1)))) :=
  rfl

/-! ## Closedness and substitution of related terms -/

mutual
theorem ER.cl {t t' : LBTerm} : ER lenv lenv' t t' → ∀ k, closedn k t = true →
    closedn k t' = true
  | .box, _, _ => rfl
  | .bvar _, _, h => h
  | .fvar _, _, _ => rfl
  | .lambda hb, k, h => ER.cl hb (k + 1) h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨ER.cl hb k h.1, ER.cl hc (k + 1) h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨ER.cl hf k h.1, ER.cl ha k h.2⟩
  | .const _, _, _ => rfl
  | .construct has, k, h => ERL.cl has k h
  | .case hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨ER.cl hd k h.1, ERB.cl hbs k h.2⟩
  | .proj hd, k, h => ER.cl hd k h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢
    rw [← ERD.length hds]
    exact ERD.cl hds _ h
  | .prim _, _, _ => rfl
  | .eta _ _ _ _ _ _ hws _ _, k, _ => etaP_closed hws _ k
theorem ERL.cl {as as' : List LBTerm} : ERL lenv lenv' as as' → ∀ k, closednL k as = true →
    closednL k as' = true
  | .nil, _, _ => rfl
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢
    exact ⟨ER.cl ha k h.1, ERL.cl has k h.2⟩
theorem ERB.cl {bs bs' : List (List BinderName × LBTerm)} : ERB lenv lenv' bs bs' → ∀ k,
    closednB k bs = true → closednB k bs' = true
  | .nil, _, _ => rfl
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢
    exact ⟨ER.cl hb _ h.1, ERB.cl hbs k h.2⟩
theorem ERD.cl {ds ds' : List (@FixDef LBTerm)} : ERD lenv lenv' ds ds' → ∀ k,
    closednD k ds = true → closednD k ds' = true
  | .nil, _, _ => rfl
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢
    exact ⟨ER.cl hb k h.1, ERD.cl hds k h.2⟩
end

mutual
theorem ER.clr {t t' : LBTerm} : ER lenv lenv' t t' → ∀ k, closedn k t' = true →
    closedn k t = true
  | .box, _, _ => rfl
  | .bvar _, _, h => h
  | .fvar _, _, _ => rfl
  | .lambda hb, k, h => ER.clr hb (k + 1) h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨ER.clr hb k h.1, ER.clr hc (k + 1) h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨ER.clr hf k h.1, ER.clr ha k h.2⟩
  | .const _, _, _ => rfl
  | .construct has, k, h => ERL.clr has k h
  | .case hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨ER.clr hd k h.1, ERB.clr hbs k h.2⟩
  | .proj hd, k, h => ER.clr hd k h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢
    rw [ERD.length hds]
    exact ERD.clr hds _ h
  | .prim _, _, _ => rfl
  | .eta he _ _ _ _ hvs _ _ _, k, _ => by
    rw [he, cl_mkApps]
    exact ⟨rfl, fun x hx => closedn_mono _ _ _ (hvs x hx) (Nat.zero_le _)⟩
theorem ERL.clr {as as' : List LBTerm} : ERL lenv lenv' as as' → ∀ k,
    closednL k as' = true → closednL k as = true
  | .nil, _, _ => rfl
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢
    exact ⟨ER.clr ha k h.1, ERL.clr has k h.2⟩
theorem ERB.clr {bs bs' : List (List BinderName × LBTerm)} : ERB lenv lenv' bs bs' → ∀ k,
    closednB k bs' = true → closednB k bs = true
  | .nil, _, _ => rfl
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢
    exact ⟨ER.clr hb _ h.1, ERB.clr hbs k h.2⟩
theorem ERD.clr {ds ds' : List (@FixDef LBTerm)} : ERD lenv lenv' ds ds' → ∀ k,
    closednD k ds' = true → closednD k ds = true
  | .nil, _, _ => rfl
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢
    exact ⟨ER.clr hb k h.1, ERD.clr hds k h.2⟩
end

mutual
/-- **`ER` is closed under the closed substitution of related closed terms.** -/
theorem ER.sub {u u' : LBTerm} (hu : closedn 0 u = true) (hu' : closedn 0 u' = true)
    (huu : ER lenv lenv' u u') {t t' : LBTerm} :
    ER lenv lenv' t t' → ∀ k, ER lenv lenv' (csubst u k t) (csubst u' k t')
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split
      · exact .bvar _
      · exact .bvar _
  | .fvar x, _ => .fvar x
  | .lambda hb, k => .lambda (ER.sub hu hu' huu hb (k + 1))
  | .letIn hb hc, k => .letIn (ER.sub hu hu' huu hb k) (ER.sub hu hu' huu hc (k + 1))
  | .app hf ha, k => .app (ER.sub hu hu' huu hf k) (ER.sub hu hu' huu ha k)
  | .const kn, _ => .const kn
  | .construct has, k => by
    simp only [EraseProof.csubst]
    exact .construct (ERL.sub hu hu' huu has k)
  | .case hd hbs, k => .case (ER.sub hu hu' huu hd k) (ERB.sub hu hu' huu hbs k)
  | .proj hd, k => .proj (ER.sub hu hu' huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]
    rw [← ERD.length hds]
    exact .fix (ERD.sub hu hu' huu hds _)
  | .prim p, _ => .prim p
  | .eta he hl hR hvw hlen hvs hws hvv hww, k => by
    subst he
    rw [csubst_closed0 u (cl_mkApps.mpr ⟨rfl, hvs⟩) k, csubst_closed0 u' (etaP_closed hws _ 0) k]
    exact .eta rfl hl hR hvw hlen hvs hws hvv hww
theorem ERL.sub {u u' : LBTerm} (hu : closedn 0 u = true) (hu' : closedn 0 u' = true)
    (huu : ER lenv lenv' u u') {as as' : List LBTerm} :
    ERL lenv lenv' as as' → ∀ k, ERL lenv lenv' (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (ER.sub hu hu' huu ha k) (ERL.sub hu hu' huu has k)
theorem ERB.sub {u u' : LBTerm} (hu : closedn 0 u = true) (hu' : closedn 0 u' = true)
    (huu : ER lenv lenv' u u') {bs bs' : List (List BinderName × LBTerm)} :
    ERB lenv lenv' bs bs' → ∀ k, ERB lenv lenv' (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (ER.sub hu hu' huu hb _) (ERB.sub hu hu' huu hbs k)
theorem ERD.sub {u u' : LBTerm} (hu : closedn 0 u = true) (hu' : closedn 0 u' = true)
    (huu : ER lenv lenv' u u') {ds ds' : List (@FixDef LBTerm)} :
    ERD lenv lenv' ds ds' → ∀ k, ERD lenv lenv' (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (ER.sub hu hu' huu hb k) (ERD.sub hu hu' huu hds k)
end

/-- `ER` is closed under `substl` of related closed terms. -/
theorem ER.subl : ∀ {us us' : List LBTerm}, ERL lenv lenv' us us' →
    (∀ u ∈ us, EraseProof.closedn 0 u = true) → (∀ u ∈ us', EraseProof.closedn 0 u = true) →
    ∀ {t t' : LBTerm}, ER lenv lenv' t t' →
      ER lenv lenv' (EraseProof.substl us t) (EraseProof.substl us' t')
  | [], [], _, _, _, _, _, h => h
  | u :: us, u' :: us', .cons hu hus, hc, hc', t, t', h => by
    show ER lenv lenv' (EraseProof.substl us (EraseProof.csubst u 0 t))
      (EraseProof.substl us' (EraseProof.csubst u' 0 t'))
    exact ER.subl hus (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      (fun v hv => hc' v (List.mem_cons_of_mem _ hv))
      (ER.sub (hc u List.mem_cons_self) (hc' u' List.mem_cons_self) hu h 0)

theorem erL_fixSubst {mfix mfix' : List (@FixDef LBTerm)} (hd : ERD lenv lenv' mfix mfix') :
    ∀ l : List Nat, ERL lenv lenv' (l.map fun i => LBTerm.fix mfix i)
      (l.map fun i => LBTerm.fix mfix' i)
  | [] => .nil
  | _ :: l => .cons (.fix hd) (erL_fixSubst hd l)

theorem cunfoldFix_er {mfix mfix' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : ERD lenv lenv' mfix mfix') (hc : closednD (0 + mfix.length) mfix = true)
    (h : cunfoldFix mfix idx = some (n, fn)) :
    ∃ fn', cunfoldFix mfix' idx = some (n, fn') ∧ ER lenv lenv' fn fn' := by
  have hc' : closednD (0 + mfix'.length) mfix' = true := by
    rw [← ERD.length hd]; exact ERD.cl hd _ hc
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  refine ⟨EraseProof.substl (fixSubst mfix') b', by simp [cunfoldFix, hb'], ?_⟩
  refine ER.subl ?_ ?_ ?_ hs
  · simp only [fixSubst, ← ERD.length hd]; exact erL_fixSubst hd _
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc'

end Middle.SatLBInst
