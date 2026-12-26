import EraseProof.TargetFacts
import EraseProof.TargetLift

/-!
# Unwinding of λ□ fixpoints

A fixpoint block `defs` (principal argument `0` in every member, closed bodies) and its finite
approximations: `apxDefs defs 0` has the bodies `λ _. Ω` (`Ω` a free variable, which does not
evaluate), and `apxDefs defs (l + 1)` has the bodies of `defs` with the recursive references
replaced by the members of `apxDefs defs l` (`substl (fixSubst (apxDefs defs l)) body`). The
approximation of level `l` of member `j` is `fix (apxDefs defs l) j`.

`unwind`: if `app (fix defs j) v ⇓ w`, then for some level `l`, `app (fix (apxDefs defs l) j) v ⇓
w'`, where `w'` is `w` with the occurrences of `fix defs i` replaced by approximations
(`w = fill (fixG defs) S`, `w' = fill (apxG defs) S` for a skeleton `S`). For data values `w`
(`DataV`), every filling of `S` gives the same term (`fill_eq_of_dataV`).

The proof is a simulation over a *skeleton*: a term `S` whose holes (free variables `holeV j l`) are
filled with `fix defs j` on the left (`fixG`) and with `fix (apxDefs defs l) j` on the right
(`apxG`). Each left evaluation that uses `u` unfoldings is simulated on the right from skeletons
whose holes have levels at least `k + u`, giving a result skeleton with levels at least `k`
(`sim`). Only the flags `with_guarded_fix = true`, `with_constructor_as_block = false` (those of
`defaultFlags`) are treated.
-/

open Lean

namespace NaturalModel.Unwind

open EraseProof EraseProof.TargetLift

/-! ## Holes and filling -/

/-- The name of the hole of member `j` at level `l`. -/
def holeName (j l : Nat) : Name := .num (.num (.str .anonymous "_lbapx") j) l

/-- The hole of member `j` at level `l`. -/
def holeV (j l : Nat) : LBTerm := .fvar ⟨holeName j l⟩

/-- Decoding of hole names. -/
def holeOf? : FVarId → Option (Nat × Nat)
  | ⟨.num (.num (.str .anonymous "_lbapx") j) l⟩ => some (j, l)
  | _ => none

theorem holeOf?_holeName (j l : Nat) : holeOf? ⟨holeName j l⟩ = some (j, l) := rfl

theorem holeOf?_spec {x : FVarId} {j l : Nat} (h : holeOf? x = some (j, l)) :
    x = ⟨holeName j l⟩ := by
  obtain ⟨n⟩ := x
  unfold holeOf? at h
  split at h
  · rename_i heq; cases h; exact heq
  · cases h

mutual
/-- Fill the holes: `holeV j l ↦ G j l`. -/
def fill (G : Nat → Nat → LBTerm) : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => match holeOf? x with
    | some (j, l) => G j l
    | none => .fvar x
  | .lambda na b => .lambda na (fill G b)
  | .letIn na b b' => .letIn na (fill G b) (fill G b')
  | .app u v => .app (fill G u) (fill G v)
  | .const kn => .const kn
  | .construct i n args => .construct i n (fillL G args)
  | .case ip c brs => .case ip (fill G c) (fillB G brs)
  | .proj p c => .proj p (fill G c)
  | .fix defs i => .fix (fillD G defs) i
  | .prim p => .prim p
def fillL (G : Nat → Nat → LBTerm) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => fill G a :: fillL G as
def fillB (G : Nat → Nat → LBTerm) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, fill G b) :: fillB G bs
def fillD (G : Nat → Nat → LBTerm) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, fill G b, r⟩ :: fillD G ds
end

mutual
/-- Every hole has level at least `k`. -/
def hge (k : Nat) : LBTerm → Bool
  | .fvar x => match holeOf? x with
    | some (_, l) => decide (k ≤ l)
    | none => true
  | .lambda _ b => hge k b
  | .letIn _ b b' => hge k b && hge k b'
  | .app u v => hge k u && hge k v
  | .construct _ _ args => hgeL k args
  | .case _ c brs => hge k c && hgeB k brs
  | .proj _ c => hge k c
  | .fix defs _ => hgeD k defs
  | _ => true
def hgeL (k : Nat) : List LBTerm → Bool
  | [] => true
  | a :: as => hge k a && hgeL k as
def hgeB (k : Nat) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => hge k b && hgeB k bs
def hgeD (k : Nat) : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => hge k b && hgeD k ds
end

theorem fillL_eq (G : Nat → Nat → LBTerm) : ∀ as : List LBTerm, fillL G as = as.map (fill G)
  | [] => rfl
  | a :: as => by simp [fillL, fillL_eq G as]

theorem fillB_eq (G : Nat → Nat → LBTerm) :
    ∀ bs : List (List BinderName × LBTerm), fillB G bs = bs.map fun p => (p.1, fill G p.2)
  | [] => rfl
  | (ns, b) :: bs => by simp [fillB, fillB_eq G bs]

theorem fillD_eq (G : Nat → Nat → LBTerm) :
    ∀ ds : List (@FixDef LBTerm), fillD G ds = ds.map fun d => { d with body := fill G d.body }
  | [] => rfl
  | ⟨nm, b, r⟩ :: ds => by simp [fillD, fillD_eq G ds]

theorem length_fillD (G : Nat → Nat → LBTerm) (ds : List (@FixDef LBTerm)) :
    (fillD G ds).length = ds.length := by
  simp [fillD_eq]

theorem hgeL_eq (k : Nat) : ∀ as : List LBTerm, hgeL k as = as.all (hge k)
  | [] => rfl
  | a :: as => by simp [hgeL, hgeL_eq k as]

theorem hgeB_eq (k : Nat) :
    ∀ bs : List (List BinderName × LBTerm), hgeB k bs = bs.all fun p => hge k p.2
  | [] => rfl
  | (ns, b) :: bs => by simp [hgeB, hgeB_eq k bs]

theorem hgeD_eq (k : Nat) : ∀ ds : List (@FixDef LBTerm), hgeD k ds = ds.all fun d => hge k d.body
  | [] => rfl
  | ⟨nm, b, r⟩ :: ds => by simp [hgeD, hgeD_eq k ds]

/-! ## Filling commutes with closed substitution -/

section Closed

variable {G : Nat → Nat → LBTerm} (hG : ∀ j l, closedn 0 (G j l) = true)
include hG

open TargetSubst in
mutual
theorem fill_csubst (a : LBTerm) : ∀ (b : LBTerm) (k : Nat),
    fill G (csubst a k b) = csubst (fill G a) k (fill G b)
  | .box, _ => rfl
  | .bvar n, k => by
    by_cases h1 : k = n <;> by_cases h2 : k < n <;> simp [csubst, fill, h1, h2]
  | .fvar x, k => by
    simp only [csubst, fill]
    split
    · next j l _ => exact (csubst_closedn _ _ 0 k (hG j l) (Nat.zero_le _)).symm
    · rfl
  | .lambda _ b, k => by simp only [csubst, fill, fill_csubst a b (k + 1)]
  | .letIn _ b b', k => by simp only [csubst, fill, fill_csubst a b k, fill_csubst a b' (k + 1)]
  | .app u v, k => by simp only [csubst, fill, fill_csubst a u k, fill_csubst a v k]
  | .const _, _ => rfl
  | .construct _ _ args, k => by simp only [csubst, fill, fillL_csubst a args k]
  | .case _ c brs, k => by simp only [csubst, fill, fill_csubst a c k, fillB_csubst a brs k]
  | .proj _ c, k => by simp only [csubst, fill, fill_csubst a c k]
  | .fix defs _, k => by
    simp only [csubst, fill, fillD_csubst a defs (k + defs.length), length_fillD]
  | .prim _, _ => rfl
theorem fillL_csubst (a : LBTerm) : ∀ (as : List LBTerm) (k : Nat),
    fillL G (csubstL a k as) = csubstL (fill G a) k (fillL G as)
  | [], _ => rfl
  | b :: bs, k => by simp only [csubstL, fillL, fill_csubst a b k, fillL_csubst a bs k]
theorem fillB_csubst (a : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    fillB G (csubstB a k bs) = csubstB (fill G a) k (fillB G bs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [csubstB, fillB, fill_csubst a b (k + ns.length), fillB_csubst a bs k]
theorem fillD_csubst (a : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    fillD G (csubstD a k ds) = csubstD (fill G a) k (fillD G ds)
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by
    simp only [csubstD, fillD, fill_csubst a b k, fillD_csubst a ds k]
end

theorem fill_substl : ∀ (ts : List LBTerm) (b : LBTerm),
    fill G (substl ts b) = substl (ts.map (fill G)) (fill G b)
  | [], _ => rfl
  | t :: ts, b => by
    show fill G (substl ts (csubst t 0 b)) = substl (ts.map (fill G)) (csubst (fill G t) 0 (fill G b))
    rw [fill_substl ts, fill_csubst hG]

end Closed

theorem fill_mkApps (G : Nat → Nat → LBTerm) :
    ∀ (f : LBTerm) (args : List LBTerm), fill G (mkApps f args) = mkApps (fill G f) (args.map (fill G))
  | _, [] => rfl
  | f, a :: as => by simp only [mkApps, List.map_cons]; rw [fill_mkApps G (.app f a) as]; rfl

/-! ## Levels -/

mutual
theorem hge_mono {k k' : Nat} (hk : k' ≤ k) : ∀ S : LBTerm, hge k S = true → hge k' S = true
  | .box, _ | .bvar _, _ | .const _, _ | .prim _, _ => rfl
  | .fvar x, h => by
    simp only [hge] at h ⊢
    split at h
    · simp only [decide_eq_true_eq] at h ⊢; omega
    · rfl
  | .lambda _ b, h => hge_mono hk b h
  | .letIn _ b b', h => by
    simp only [hge, Bool.and_eq_true] at h ⊢; exact ⟨hge_mono hk b h.1, hge_mono hk b' h.2⟩
  | .app u v, h => by
    simp only [hge, Bool.and_eq_true] at h ⊢; exact ⟨hge_mono hk u h.1, hge_mono hk v h.2⟩
  | .construct _ _ args, h => hgeL_mono hk args h
  | .case _ c brs, h => by
    simp only [hge, Bool.and_eq_true] at h ⊢; exact ⟨hge_mono hk c h.1, hgeB_mono hk brs h.2⟩
  | .proj _ c, h => hge_mono hk c h
  | .fix defs _, h => hgeD_mono hk defs h
theorem hgeL_mono {k k' : Nat} (hk : k' ≤ k) : ∀ as : List LBTerm, hgeL k as = true → hgeL k' as = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [hgeL, Bool.and_eq_true] at h ⊢; exact ⟨hge_mono hk a h.1, hgeL_mono hk as h.2⟩
theorem hgeB_mono {k k' : Nat} (hk : k' ≤ k) :
    ∀ bs : List (List BinderName × LBTerm), hgeB k bs = true → hgeB k' bs = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [hgeB, Bool.and_eq_true] at h ⊢; exact ⟨hge_mono hk b h.1, hgeB_mono hk bs h.2⟩
theorem hgeD_mono {k k' : Nat} (hk : k' ≤ k) :
    ∀ ds : List (@FixDef LBTerm), hgeD k ds = true → hgeD k' ds = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [hgeD, Bool.and_eq_true] at h ⊢; exact ⟨hge_mono hk b h.1, hgeD_mono hk ds h.2⟩
end

mutual
theorem hge_csubst {k : Nat} {a : LBTerm} (ha : hge k a = true) :
    ∀ (b : LBTerm) (j : Nat), hge k b = true → hge k (csubst a j b) = true
  | .box, _, _ | .const _, _, _ | .prim _, _, _ => rfl
  | .fvar _, _, h => h
  | .bvar n, j, _ => by
    simp only [csubst]
    split
    · exact ha
    · split <;> rfl
  | .lambda _ b, j, h => hge_csubst ha b (j + 1) h
  | .letIn _ b b', j, h => by
    simp only [hge, csubst, Bool.and_eq_true] at h ⊢
    exact ⟨hge_csubst ha b j h.1, hge_csubst ha b' (j + 1) h.2⟩
  | .app u v, j, h => by
    simp only [hge, csubst, Bool.and_eq_true] at h ⊢
    exact ⟨hge_csubst ha u j h.1, hge_csubst ha v j h.2⟩
  | .construct _ _ args, j, h => hgeL_csubst ha args j h
  | .case _ c brs, j, h => by
    simp only [hge, csubst, Bool.and_eq_true] at h ⊢
    exact ⟨hge_csubst ha c j h.1, hgeB_csubst ha brs j h.2⟩
  | .proj _ c, j, h => hge_csubst ha c j h
  | .fix defs _, j, h => hgeD_csubst ha defs (j + defs.length) h
theorem hgeL_csubst {k : Nat} {a : LBTerm} (ha : hge k a = true) :
    ∀ (as : List LBTerm) (j : Nat), hgeL k as = true → hgeL k (csubstL a j as) = true
  | [], _, _ => rfl
  | b :: bs, j, h => by
    simp only [hgeL, csubstL, Bool.and_eq_true] at h ⊢
    exact ⟨hge_csubst ha b j h.1, hgeL_csubst ha bs j h.2⟩
theorem hgeB_csubst {k : Nat} {a : LBTerm} (ha : hge k a = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (j : Nat), hgeB k bs = true →
      hgeB k (csubstB a j bs) = true
  | [], _, _ => rfl
  | (ns, b) :: bs, j, h => by
    simp only [hgeB, csubstB, Bool.and_eq_true] at h ⊢
    exact ⟨hge_csubst ha b (j + ns.length) h.1, hgeB_csubst ha bs j h.2⟩
theorem hgeD_csubst {k : Nat} {a : LBTerm} (ha : hge k a = true) :
    ∀ (ds : List (@FixDef LBTerm)) (j : Nat), hgeD k ds = true → hgeD k (csubstD a j ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, j, h => by
    simp only [hgeD, csubstD, Bool.and_eq_true] at h ⊢
    exact ⟨hge_csubst ha b j h.1, hgeD_csubst ha ds j h.2⟩
end

theorem hge_substl {k : Nat} : ∀ (ts : List LBTerm) (b : LBTerm), (∀ t ∈ ts, hge k t = true) →
    hge k b = true → hge k (substl ts b) = true
  | [], _, _, h => h
  | t :: ts, b, hts, h =>
    hge_substl ts (csubst t 0 b) (fun x hx => hts x (.tail _ hx))
      (hge_csubst (hts t (.head _)) b 0 h)

theorem hge_mkApps {k : Nat} : ∀ (f : LBTerm) (args : List LBTerm),
    hge k (mkApps f args) = (hge k f && args.all (hge k))
  | _, [] => by simp [mkApps]
  | f, a :: as => by
    simp only [mkApps, hge_mkApps (.app f a) as, hge, List.all_cons, Bool.and_assoc]


theorem mkApps_snoc' : ∀ (t : LBTerm) (l : List LBTerm) (x : LBTerm),
    mkApps t (l ++ [x]) = .app (mkApps t l) x
  | _, [], _ => rfl
  | t, a :: l, x => mkApps_snoc' (.app t a) l x

/-! ## Hole-free terms -/

mutual
theorem fill_noHole (G : Nat → Nat → LBTerm) :
    ∀ S : LBTerm, (∀ k, hge k S = true) → fill G S = S
  | .box, _ | .bvar _, _ | .const _, _ | .prim _, _ => rfl
  | .fvar x, h => by
    simp only [fill]
    split
    · next j l heq =>
      have := h (l + 1)
      simp only [hge, heq, decide_eq_true_eq] at this
      omega
    · rfl
  | .lambda _ b, h => by simp only [fill, fill_noHole G b (fun k => h k)]
  | .letIn _ b b', h => by
    simp only [hge, Bool.and_eq_true] at h
    simp only [fill, fill_noHole G b (fun k => (h k).1), fill_noHole G b' (fun k => (h k).2)]
  | .app u v, h => by
    simp only [hge, Bool.and_eq_true] at h
    simp only [fill, fill_noHole G u (fun k => (h k).1), fill_noHole G v (fun k => (h k).2)]
  | .construct _ _ args, h => by simp only [fill, fillL_noHole G args (fun k => h k)]
  | .case _ c brs, h => by
    simp only [hge, Bool.and_eq_true] at h
    simp only [fill, fill_noHole G c (fun k => (h k).1), fillB_noHole G brs (fun k => (h k).2)]
  | .proj _ c, h => by simp only [fill, fill_noHole G c (fun k => h k)]
  | .fix defs _, h => by simp only [fill, fillD_noHole G defs (fun k => h k)]
theorem fillL_noHole (G : Nat → Nat → LBTerm) :
    ∀ as : List LBTerm, (∀ k, hgeL k as = true) → fillL G as = as
  | [], _ => rfl
  | a :: as, h => by
    simp only [hgeL, Bool.and_eq_true] at h
    simp only [fillL, fill_noHole G a (fun k => (h k).1), fillL_noHole G as (fun k => (h k).2)]
theorem fillB_noHole (G : Nat → Nat → LBTerm) :
    ∀ bs : List (List BinderName × LBTerm), (∀ k, hgeB k bs = true) → fillB G bs = bs
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [hgeB, Bool.and_eq_true] at h
    simp only [fillB, fill_noHole G b (fun k => (h k).1), fillB_noHole G bs (fun k => (h k).2)]
theorem fillD_noHole (G : Nat → Nat → LBTerm) :
    ∀ ds : List (@FixDef LBTerm), (∀ k, hgeD k ds = true) → fillD G ds = ds
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [hgeD, Bool.and_eq_true] at h
    simp only [fillD, fill_noHole G b (fun k => (h k).1), fillD_noHole G ds (fun k => (h k).2)]
end

/-! ## Inversion of filling by a fix-valued filling -/

/-- Every hole is filled with a fixpoint. -/
def FixVal (G : Nat → Nat → LBTerm) : Prop := ∀ j l, ∃ D i, G j l = .fix D i

section Inv

variable {G : Nat → Nat → LBTerm} (hG : FixVal G)
include hG

theorem fill_fvar (x : FVarId) :
    (∃ j l D i, holeOf? x = some (j, l) ∧ G j l = .fix D i ∧ fill G (.fvar x) = .fix D i) ∨
      fill G (.fvar x) = .fvar x := by
  simp only [fill]
  split
  · next j l h => obtain ⟨D, i, e⟩ := hG j l; exact .inl ⟨j, l, D, i, h, e, e⟩
  · exact .inr rfl

theorem inv_app {S f a : LBTerm} (h : fill G S = .app f a) :
    ∃ Sf Sa, S = .app Sf Sa ∧ fill G Sf = f ∧ fill G Sa = a := by
  cases S with
  | app Sf Sa => simp only [fill, LBTerm.app.injEq] at h; exact ⟨Sf, Sa, rfl, h.1, h.2⟩
  | fvar x => rcases fill_fvar hG x with ⟨_, _, _, _, _, _, e⟩ | e <;> rw [e] at h <;> cases h
  | _ => simp [fill] at h

theorem inv_lambda {S : LBTerm} {na : BinderName} {b : LBTerm} (h : fill G S = .lambda na b) :
    ∃ Sb, S = .lambda na Sb ∧ fill G Sb = b := by
  cases S with
  | lambda na' Sb => simp only [fill, LBTerm.lambda.injEq] at h; obtain ⟨rfl, h⟩ := h; exact ⟨Sb, rfl, h⟩
  | fvar x => rcases fill_fvar hG x with ⟨_, _, _, _, _, _, e⟩ | e <;> rw [e] at h <;> cases h
  | _ => simp [fill] at h

theorem inv_box {S : LBTerm} (h : fill G S = .box) : S = .box := by
  cases S with
  | box => rfl
  | fvar x => rcases fill_fvar hG x with ⟨_, _, _, _, _, _, e⟩ | e <;> rw [e] at h <;> cases h
  | _ => simp [fill] at h

theorem inv_const {S : LBTerm} {c : Kername} (h : fill G S = .const c) : S = .const c := by
  cases S with
  | const c' => simp only [fill, LBTerm.const.injEq] at h; rw [h]
  | fvar x => rcases fill_fvar hG x with ⟨_, _, _, _, _, _, e⟩ | e <;> rw [e] at h <;> cases h
  | _ => simp [fill] at h

theorem inv_prim {S : LBTerm} {p : PrimVal} (h : fill G S = .prim p) : S = .prim p := by
  cases S with
  | prim p' => simp only [fill, LBTerm.prim.injEq] at h; rw [h]
  | fvar x => rcases fill_fvar hG x with ⟨_, _, _, _, _, _, e⟩ | e <;> rw [e] at h <;> cases h
  | _ => simp [fill] at h

theorem inv_letIn {S : LBTerm} {na : BinderName} {b b' : LBTerm} (h : fill G S = .letIn na b b') :
    ∃ Sb Sb', S = .letIn na Sb Sb' ∧ fill G Sb = b ∧ fill G Sb' = b' := by
  cases S with
  | letIn na' Sb Sb' =>
    simp only [fill, LBTerm.letIn.injEq] at h; obtain ⟨rfl, h1, h2⟩ := h; exact ⟨Sb, Sb', rfl, h1, h2⟩
  | fvar x => rcases fill_fvar hG x with ⟨_, _, _, _, _, _, e⟩ | e <;> rw [e] at h <;> cases h
  | _ => simp [fill] at h

theorem inv_case {S : LBTerm} {ip : InductiveId × Nat} {c : LBTerm}
    {brs : List (List BinderName × LBTerm)} (h : fill G S = .case ip c brs) :
    ∃ Sc Sbrs, S = .case ip Sc Sbrs ∧ fill G Sc = c ∧ fillB G Sbrs = brs := by
  cases S with
  | case ip' Sc Sbrs =>
    simp only [fill, LBTerm.case.injEq] at h; obtain ⟨rfl, h1, h2⟩ := h; exact ⟨Sc, Sbrs, rfl, h1, h2⟩
  | fvar x => rcases fill_fvar hG x with ⟨_, _, _, _, _, _, e⟩ | e <;> rw [e] at h <;> cases h
  | _ => simp [fill] at h

theorem inv_proj {S : LBTerm} {p : ProjectionInfo} {c : LBTerm} (h : fill G S = .proj p c) :
    ∃ Sc, S = .proj p Sc ∧ fill G Sc = c := by
  cases S with
  | proj p' Sc => simp only [fill, LBTerm.proj.injEq] at h; obtain ⟨rfl, h⟩ := h; exact ⟨Sc, rfl, h⟩
  | fvar x => rcases fill_fvar hG x with ⟨_, _, _, _, _, _, e⟩ | e <;> rw [e] at h <;> cases h
  | _ => simp [fill] at h

theorem inv_construct {S : LBTerm} {i : InductiveId} {n : Nat} {args : List LBTerm}
    (h : fill G S = .construct i n args) :
    ∃ Sargs, S = .construct i n Sargs ∧ fillL G Sargs = args := by
  cases S with
  | construct i' n' Sargs =>
    simp only [fill, LBTerm.construct.injEq] at h; obtain ⟨rfl, rfl, h⟩ := h; exact ⟨Sargs, rfl, h⟩
  | fvar x => rcases fill_fvar hG x with ⟨_, _, _, _, _, _, e⟩ | e <;> rw [e] at h <;> cases h
  | _ => simp [fill] at h

theorem inv_fix {S : LBTerm} {mfix : List (@FixDef LBTerm)} {i : Nat}
    (h : fill G S = .fix mfix i) :
    (∃ j l, S = holeV j l ∧ G j l = .fix mfix i) ∨ (∃ D, S = .fix D i ∧ fillD G D = mfix) := by
  cases S with
  | fix D i' => simp only [fill, LBTerm.fix.injEq] at h; obtain ⟨h, rfl⟩ := h; exact .inr ⟨D, rfl, h⟩
  | fvar x =>
    rcases fill_fvar hG x with ⟨j, l, D, i', hx, e1, e⟩ | e
    · refine .inl ⟨j, l, ?_, ?_⟩
      · rw [holeOf?_spec hx]; rfl
      · rw [e1, ← e, h]
    · rw [e] at h; cases h
  | _ => simp [fill] at h

theorem inv_mkApps (args : List LBTerm) : ∀ {S h : LBTerm}, fill G S = mkApps h args →
    (∀ p q, h ≠ .app p q) →
    ∃ Sh Sargs, S = mkApps Sh Sargs ∧ fill G Sh = h ∧ Sargs.map (fill G) = args := by
  induction args using List.reverseRecOn with
  | nil => intro S h e _; exact ⟨S, [], rfl, e, rfl⟩
  | append_singleton as a ih =>
    intro S h e hh
    rw [mkApps_snoc'] at e
    obtain ⟨Sf, Sa, rfl, e1, e2⟩ := inv_app hG e
    obtain ⟨Sh, Sargs, rfl, e3, e4⟩ := ih e1 hh
    exact ⟨Sh, Sargs ++ [Sa], by rw [mkApps_snoc'], e3, by simp [e4, e2]⟩

theorem inv_mkApps_construct {S : LBTerm} {i : InductiveId} {c : Nat} {args : List LBTerm}
    (h : fill G S = mkApps (.construct i c []) args) :
    ∃ Sargs, S = mkApps (.construct i c []) Sargs ∧ Sargs.map (fill G) = args := by
  obtain ⟨Sh, Sargs, rfl, e1, e2⟩ := inv_mkApps hG args h (fun _ _ h => by cases h)
  obtain ⟨L, rfl, hL⟩ := inv_construct hG e1
  rw [fillL_eq, List.map_eq_nil_iff] at hL
  subst hL
  exact ⟨Sargs, rfl, e2⟩

end Inv

/-! ## Shapes are preserved between two fix-valued fillings -/

/-- The head constructor. -/
def tagOf : LBTerm → Nat
  | .box => 0 | .bvar _ => 1 | .fvar _ => 2 | .lambda .. => 3 | .letIn .. => 4 | .app .. => 5
  | .const _ => 6 | .construct .. => 7 | .case .. => 8 | .proj .. => 9 | .fix .. => 10
  | .prim _ => 11

theorem isLambdaT_tag (t : LBTerm) : isLambdaT t = (tagOf t == 3) := by cases t <;> rfl
theorem isFixT_tag (t : LBTerm) : isFixT t = (tagOf t == 10) := by cases t <;> rfl
theorem isBoxT_tag (t : LBTerm) : isBoxT t = (tagOf t == 0) := by cases t <;> rfl
theorem isConstructApp_tag (t : LBTerm) : isConstructApp t = (tagOf (headOf t) == 7) := by
  unfold isConstructApp; cases headOf t <;> rfl
theorem isPrimApp_tag (t : LBTerm) : isPrimApp t = (tagOf (headOf t) == 11) := by
  unfold isPrimApp; cases headOf t <;> rfl

section Shape

variable {G G' : Nat → Nat → LBTerm} (hG : FixVal G) (hG' : FixVal G')
include hG hG'

theorem tag_fill (S : LBTerm) : tagOf (fill G S) = tagOf (fill G' S) := by
  cases S with
  | fvar x =>
    simp only [fill]
    split
    · next j l _ =>
      obtain ⟨D, i, e⟩ := hG j l; obtain ⟨D', i', e'⟩ := hG' j l; rw [e, e']; rfl
    · rfl
  | _ => rfl

omit hG' in
theorem headOf_fill : ∀ S : LBTerm, headOf (fill G S) = fill G (headOf S)
  | .app f _ => by simp only [fill, headOf]; exact headOf_fill f
  | .fvar x => by
    rcases fill_fvar hG x with ⟨_, _, _, _, _, _, e⟩ | e <;> simp only [headOf, e]
  | .box | .bvar _ | .lambda .. | .letIn .. | .const _ | .construct .. | .case .. | .proj ..
  | .fix .. | .prim _ => rfl

theorem cond_fill (b : Bool) (S : LBTerm) :
    (isLambdaT (fill G S) || (if b then isFixApp (fill G S) else isFixT (fill G S)) ||
      isBoxT (fill G S) || isConstructApp (fill G S) || isPrimApp (fill G S)) =
    (isLambdaT (fill G' S) || (if b then isFixApp (fill G' S) else isFixT (fill G' S)) ||
      isBoxT (fill G' S) || isConstructApp (fill G' S) || isPrimApp (fill G' S)) := by
  simp only [isFixApp, isLambdaT_tag, isFixT_tag, isBoxT_tag, isConstructApp_tag, isPrimApp_tag,
    headOf_fill hG, headOf_fill hG', tag_fill hG hG' S, tag_fill hG hG' (headOf S)]

theorem lbAtom_fill (fl : WcbvFlags) (lenv : GlobalDeclarations) (S : LBTerm) :
    lbAtom fl lenv (fill G S) = lbAtom fl lenv (fill G' S) := by
  cases S with
  | fvar x =>
    simp only [fill]
    split
    · next j l _ =>
      obtain ⟨D, i, e⟩ := hG j l; obtain ⟨D', i', e'⟩ := hG' j l; rw [e, e']; rfl
    · rfl
  | construct i c args => cases args <;> rfl
  | _ => rfl

end Shape


/-! ## The approximations -/

/-- A closed term that does not evaluate. -/
def omegaT : LBTerm := .fvar ⟨.str .anonymous "_lbomega"⟩

/-- The blocks of approximations: level `0` diverges on every argument; level `l + 1` is the body
of `defs` with the recursive references replaced by level `l`. -/
def apxDefs (defs : List (@FixDef LBTerm)) : Nat → List (@FixDef LBTerm)
  | 0 => defs.map fun d => { d with body := .lambda .anon omegaT }
  | l + 1 => defs.map fun d => { d with body := substl (fixSubst (apxDefs defs l)) d.body }

/-- Holes filled with the fixpoint. -/
def fixG (defs : List (@FixDef LBTerm)) : Nat → Nat → LBTerm := fun j _ => .fix defs j

/-- Holes filled with the approximations. -/
def apxG (defs : List (@FixDef LBTerm)) : Nat → Nat → LBTerm := fun j l => .fix (apxDefs defs l) j

/-- The substitution of the holes of level `l` for the recursive references. -/
def holeS (n l : Nat) : List LBTerm := (List.range n).reverse.map fun i => holeV i l

theorem fixVal_fixG (defs : List (@FixDef LBTerm)) : FixVal (fixG defs) :=
  fun j _ => ⟨defs, j, rfl⟩

theorem fixVal_apxG (defs : List (@FixDef LBTerm)) : FixVal (apxG defs) :=
  fun j l => ⟨apxDefs defs l, j, rfl⟩

theorem length_apxDefs (defs : List (@FixDef LBTerm)) (l : Nat) :
    (apxDefs defs l).length = defs.length := by
  cases l <;> simp [apxDefs]

theorem closednD_iff (k : Nat) : ∀ ds : List (@FixDef LBTerm),
    closednD k ds = ds.all fun d => closedn k d.body
  | [] => rfl
  | ⟨_, b, _⟩ :: ds => by simp [closednD, closednD_iff k ds]

theorem closed_fixSubst {D : List (@FixDef LBTerm)} (h : closednD D.length D = true) :
    ∀ t ∈ fixSubst D, closedn 0 t = true := by
  intro t ht
  simp only [fixSubst, List.mem_map, List.mem_reverse, List.mem_range] at ht
  obtain ⟨i, _, rfl⟩ := ht
  simpa [closedn] using h

theorem closed_apxDefs {defs : List (@FixDef LBTerm)} (h : closednD defs.length defs = true) :
    ∀ l, closednD (apxDefs defs l).length (apxDefs defs l) = true := by
  intro l
  rw [length_apxDefs, closednD_iff]
  cases l with
  | zero => simp [apxDefs, closedn, omegaT]
  | succ l =>
    have ih := closed_apxDefs h l
    rw [closednD_iff] at h
    simp only [apxDefs, List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq] at h ⊢
    intro d hd
    have hc : closedn 0 (substl (fixSubst (apxDefs defs l)) d.body) = true := by
      refine closedn_substl _ _ 0 (closed_fixSubst ih) ?_
      simpa [fixSubst, length_apxDefs] using h d hd
    exact closedn_mono _ 0 _ hc (Nat.zero_le _)

theorem closed_fixG {defs : List (@FixDef LBTerm)} (h : closednD defs.length defs = true) :
    ∀ j l, closedn 0 (fixG defs j l) = true := by
  intro j l; simpa [fixG, closedn] using h

theorem closed_apxG {defs : List (@FixDef LBTerm)} (h : closednD defs.length defs = true) :
    ∀ j l, closedn 0 (apxG defs j l) = true := by
  intro j l; simpa [apxG, closedn] using closed_apxDefs h l

theorem map_fill_holeS (G : Nat → Nat → LBTerm) (n l : Nat) :
    (holeS n l).map (fill G) = (List.range n).reverse.map fun i => G i l := by
  simp [holeS, fill, holeV, holeOf?_holeName]

theorem map_fixG_holeS (defs : List (@FixDef LBTerm)) (l : Nat) :
    (holeS defs.length l).map (fill (fixG defs)) = fixSubst defs := by
  rw [map_fill_holeS]; rfl

theorem map_apxG_holeS (defs : List (@FixDef LBTerm)) (l : Nat) :
    (holeS defs.length l).map (fill (apxG defs)) = fixSubst (apxDefs defs l) := by
  rw [map_fill_holeS, fixSubst, length_apxDefs]; rfl

theorem hge_holeS {k l n : Nat} (h : k ≤ l) : ∀ t ∈ holeS n l, hge k t = true := by
  intro t ht
  simp only [holeS, List.mem_map] at ht
  obtain ⟨i, _, rfl⟩ := ht
  simp [holeV, hge, holeOf?_holeName, h]

/-! ## Unfolding -/

theorem cunfold_fillD {G : Nat → Nat → LBTerm} (hG : ∀ j l, closedn 0 (G j l) = true)
    (D : List (@FixDef LBTerm)) (i : Nat) :
    cunfoldFix (fillD G D) i = (cunfoldFix D i).map fun p => (p.1, fill G p.2) := by
  have hs : fixSubst (fillD G D) = (fixSubst D).map (fill G) := by
    simp [fixSubst, length_fillD, fill]
  unfold cunfoldFix
  rw [hs]
  simp only [fillD_eq, List.getElem?_map, Option.map_map]
  cases D[i]? with
  | none => rfl
  | some d => simp [fill_substl hG]

theorem hge_cunfold {k : Nat} {D : List (@FixDef LBTerm)} {i n : Nat} {fn : LBTerm}
    (hD : hgeD k D = true) (h : cunfoldFix D i = some (n, fn)) : hge k fn = true := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, e⟩ := h
  cases e
  have hD2 := hD
  rw [hgeD_eq, List.all_eq_true] at hD2
  refine hge_substl _ _ ?_ (hD2 d (List.mem_of_getElem? hd))
  intro t ht
  simp only [fixSubst, List.mem_map, List.mem_reverse, List.mem_range] at ht
  obtain ⟨j, _, rfl⟩ := ht
  exact hD


theorem substl_closed0 : ∀ (σ : List LBTerm) (t : LBTerm), closedn 0 t = true → substl σ t = t
  | [], _, _ => rfl
  | s :: σ, t, h => by
    show substl σ (csubst s 0 t) = t
    rw [TargetSubst.csubst_closedn s t 0 0 h (Nat.le_refl _)]
    exact substl_closed0 σ t h

theorem fill_iotaRed {G : Nat → Nat → LBTerm} (hG : ∀ j l, closedn 0 (G j l) = true)
    (pars : Nat) (as : List LBTerm) (br : List BinderName × LBTerm) :
    fill G (iotaRed pars as br) = iotaRed pars (as.map (fill G)) (br.1, fill G br.2) := by
  simp [iotaRed, fill_substl hG, List.map_reverse, List.map_drop]

theorem all_hge_mono {k k' : Nat} (hk : k' ≤ k) {as : List LBTerm} (h : as.all (hge k) = true) :
    as.all (hge k') = true := by
  rw [List.all_eq_true] at h ⊢
  exact fun x hx => hge_mono hk x (h x hx)

/-! ## The simulation -/

section Sim

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {defs : List (@FixDef LBTerm)}

variable (fl lenv defs) in
/-- The hypotheses of the unwinding theorem: the flags of `defaultFlags` for fixpoints and
constructors; a closed block whose members have principal argument `0` and no holes; global
bodies without holes. -/
structure UHyps : Prop where
  guarded : fl.with_guarded_fix = true
  noBlock : fl.with_constructor_as_block = false
  closed : closednD defs.length defs = true
  principal : ∀ d ∈ defs, d.principalArgIdx = 0
  noHole : ∀ d ∈ defs, ∀ k, hge k d.body = true
  lenvNoHole : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b →
    ∀ k, hge k b = true

variable (fl lenv defs) in
/-- The simulation: a left evaluation `t ⇓ w` with `u` unfoldings is simulated from every skeleton
of `t` whose holes have levels at least `k + u`, with a result skeleton of levels at least `k`. -/
def Sim (t w : LBTerm) : Prop :=
  ∃ u, ∀ k S, hge (k + u) S = true → fill (fixG defs) S = t →
    ∃ S', hge k S' = true ∧ fill (fixG defs) S' = w ∧
      LBEval fl lenv (fill (apxG defs) S) (fill (apxG defs) S')

theorem cunfold_defs (H : UHyps fl lenv defs) {j n : Nat} {fn : LBTerm}
    (h : cunfoldFix defs j = some (n, fn)) :
    ∃ d, defs[j]? = some d ∧ n = 0 ∧ fn = substl (fixSubst defs) d.body := by
  simp only [cunfoldFix, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨d, hd, hn, hf⟩ := h
  exact ⟨d, hd, hn ▸ H.principal d (List.mem_of_getElem? hd), hf.symm⟩

theorem cunfold_apx (H : UHyps fl lenv defs) {j l : Nat} {d : @FixDef LBTerm}
    (hd : defs[j]? = some d) :
    cunfoldFix (apxDefs defs (l + 1)) j = some (0, substl (fixSubst (apxDefs defs l)) d.body) := by
  have hc : closedn 0 (substl (fixSubst (apxDefs defs l)) d.body) = true := by
    have h := H.closed
    rw [closednD_iff, List.all_eq_true] at h
    refine closedn_substl _ _ 0 (closed_fixSubst (closed_apxDefs H.closed l)) ?_
    simpa [fixSubst, length_apxDefs] using h d (List.mem_of_getElem? hd)
  simp only [cunfoldFix, apxDefs, List.getElem?_map, hd, Option.map_some]
  rw [substl_closed0 _ _ hc, H.principal d (List.mem_of_getElem? hd)]

theorem sim (H : UHyps fl lenv defs) {t w : LBTerm} (h : LBEval fl lenv t w) :
    Sim fl lenv defs t w := by
  have FF := fixVal_fixG defs
  have FA := fixVal_apxG defs
  have CF := closed_fixG H.closed
  have CA := closed_apxG H.closed
  induction h using LBEval.ind with
  | box h₁ h₂ ih₁ ih₂ =>
    obtain ⟨u₁, ih₁⟩ := ih₁; obtain ⟨u₂, ih₂⟩ := ih₂
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sa, St, rfl, ha, ht⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sa', -, ha', ev₁⟩ := ih₁ k Sa (hge_mono (by omega) _ hS.1) ha
    obtain ⟨St', -, -, ev₂⟩ := ih₂ k St (hge_mono (by omega) _ hS.2) ht
    rw [inv_box FF ha'] at ev₁
    exact ⟨.box, rfl, rfl, .box ev₁ ev₂⟩
  | beta h₁ h₂ h₃ ihf iha ih₃ =>
    obtain ⟨u₁, ihf⟩ := ihf; obtain ⟨u₂, iha⟩ := iha; obtain ⟨u₃, ih₃⟩ := ih₃
    refine ⟨u₁ + u₂ + u₃, fun k S hS hf => ?_⟩
    obtain ⟨Sf, Sa, rfl, e₁, e₂⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sf', hf', ef', evf⟩ := ihf (k + u₂ + u₃) Sf (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sa', ha', ea', eva⟩ := iha (k + u₃) Sa (hge_mono (by omega) _ hS.2) e₂
    obtain ⟨Sb, rfl, eb⟩ := inv_lambda FF ef'
    obtain ⟨S', hS', eS', ev₃⟩ := ih₃ k (csubst Sa' 0 Sb)
      (hge_csubst ha' Sb 0 (hge_mono (by omega) _ hf')) (by rw [fill_csubst CF, ea', eb])
    rw [fill_csubst CA] at ev₃
    exact ⟨S', hS', eS', .beta evf eva ev₃⟩
  | zeta h₁ h₂ ih₁ ih₂ =>
    obtain ⟨u₁, ih₁⟩ := ih₁; obtain ⟨u₂, ih₂⟩ := ih₂
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sb, Sb', rfl, e₁, e₂⟩ := inv_letIn FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨S₀, h₀, e₀, ev₀⟩ := ih₁ (k + u₂) Sb (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨S', hS', eS', ev⟩ := ih₂ k (csubst S₀ 0 Sb')
      (hge_csubst h₀ Sb' 0 (hge_mono (by omega) _ hS.2)) (by rw [fill_csubst CF, e₀, e₂])
    rw [fill_csubst CA] at ev
    exact ⟨S', hS', eS', .zeta ev₀ ev⟩
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ihd ih₇ =>
    obtain ⟨u₁, ihd⟩ := ihd; obtain ⟨u₂, ih₇⟩ := ih₇
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sd, Sbrs, rfl, e₁, e₂⟩ := inv_case FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sd', hd', ed', evd⟩ := ihd (k + u₂) Sd (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sargs, rfl, eargs⟩ := inv_mkApps_construct FF ed'
    subst eargs e₂
    rw [fillB_eq, List.getElem?_map, Option.map_eq_some_iff] at h₄
    obtain ⟨sbr, hsbr, rfl⟩ := h₄
    rw [hge_mkApps, Bool.and_eq_true] at hd'
    have hb : hge (k + u₂) sbr.2 = true := by
      have := hS.2
      rw [hgeB_eq, List.all_eq_true] at this
      exact hge_mono (by omega) _ (this sbr (List.mem_of_getElem? hsbr))
    have h₇S : hge (k + u₂) (iotaRed pars Sargs sbr) = true := by
      refine hge_substl _ _ (fun t ht => ?_) hb
      rw [List.mem_reverse] at ht
      exact (List.all_eq_true.mp hd'.2) t (List.mem_of_mem_drop ht)
    obtain ⟨S', hS', eS', ev₇⟩ := ih₇ k _ h₇S (by rw [fill_iotaRed CF])
    rw [fill_iotaRed CA] at ev₇
    rw [fill_mkApps] at evd
    refine ⟨S', hS', eS', .iota h₁ evd h₃ ?_ (by simpa using h₅) (by simpa using h₆) ev₇⟩
    rw [fillB_eq, List.getElem?_map, hsbr]; rfl
  | iotaBlock h₁ => exact (Bool.false_ne_true (H.noBlock.symm.trans h₁)).elim
  | iotaSing h₁ h₂ h₃ h₄ h₅ ihd ih₅ =>
    obtain ⟨u₁, ihd⟩ := ihd; obtain ⟨u₂, ih₅⟩ := ih₅
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sd, Sbrs, rfl, e₁, e₂⟩ := inv_case FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sd', -, ed', evd⟩ := ihd k Sd (hge_mono (by omega) _ hS.1) e₁
    rw [inv_box FF ed'] at evd
    subst h₄
    rcases Sbrs with _ | ⟨⟨n', Sf⟩, _ | ⟨_, _⟩⟩ <;> simp [fillB] at e₂
    obtain ⟨rfl, rfl⟩ := e₂
    have hSf : hge (k + u₂) Sf = true := by
      have := hS.2
      simp only [hgeB, Bool.and_eq_true] at this
      exact hge_mono (by omega) _ this.1
    have h₅S : hge (k + u₂) (substl (List.replicate n'.length .box) Sf) = true :=
      hge_substl _ _ (fun t ht => by rw [List.eq_of_mem_replicate ht]; rfl) hSf
    obtain ⟨S', hS', eS', ev₅⟩ := ih₅ k _ h₅S (by rw [fill_substl CF, List.map_replicate]; rfl)
    rw [fill_substl CA, List.map_replicate] at ev₅
    exact ⟨S', hS', eS', .iotaSing h₁ evd h₃ rfl ev₅⟩
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ihf iha ih₅ =>
    obtain ⟨u₁, ihf⟩ := ihf; obtain ⟨u₂, iha⟩ := iha; obtain ⟨u₅, ih₅⟩ := ih₅
    refine ⟨u₁ + u₂ + u₅ + 1, fun k S hS hf => ?_⟩
    obtain ⟨Sf, Sa, rfl, e₁, e₂⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sf', hf', ef', evf⟩ := ihf (k + u₂ + u₅ + 1) Sf (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sa', ha', ea', eva⟩ := iha (k + u₅) Sa (hge_mono (by omega) _ hS.2) e₂
    obtain ⟨Sh, Sargs, rfl, eh, eargs⟩ := inv_mkApps FF _ ef' (fun _ _ h => by cases h)
    subst eargs
    rw [hge_mkApps, Bool.and_eq_true] at hf'
    rcases inv_fix FF eh with ⟨j, l, rfl, ej⟩ | ⟨D, rfl, eD⟩
    · simp only [fixG, LBTerm.fix.injEq] at ej
      obtain ⟨rfl, rfl⟩ := ej
      obtain ⟨d, hd, hn, rfl⟩ := cunfold_defs H h₄
      have hS0 : Sargs = [] := by simpa using hn
      subst hS0
      have hl : k + u₂ + u₅ + 1 ≤ l := by simpa [holeV, hge, holeOf?_holeName] using hf'.1
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      have hb := H.noHole d (List.mem_of_getElem? hd)
      have e₅ : fill (fixG defs) (.app (substl (holeS defs.length l') d.body) Sa') =
          .app (mkApps (substl (fixSubst defs) d.body) []) av := by
        show LBTerm.app (fill _ (substl _ _)) (fill _ Sa') = _
        rw [fill_substl CF, map_fixG_holeS, fill_noHole _ _ hb, ea']; rfl
      have h₅S : hge (k + u₅) (.app (substl (holeS defs.length l') d.body) Sa') = true := by
        show (hge _ (substl _ _) && hge _ Sa') = true
        rw [Bool.and_eq_true]
        exact ⟨hge_substl _ _ (hge_holeS (by omega)) (hb _), ha'⟩
      obtain ⟨S', hS', eS', ev₅⟩ := ih₅ k _ h₅S e₅
      have ea : fill (apxG defs) (.app (substl (holeS defs.length l') d.body) Sa') =
          .app (mkApps (substl (fixSubst (apxDefs defs l')) d.body) []) (fill (apxG defs) Sa') := by
        show LBTerm.app (fill _ (substl _ _)) (fill _ Sa') = _
        rw [fill_substl CA, map_apxG_holeS, fill_noHole _ _ hb]; rfl
      rw [ea] at ev₅
      have evf' : LBEval fl lenv (fill (apxG defs) Sf)
          (mkApps (.fix (apxDefs defs (l' + 1)) j) []) := evf
      exact ⟨S', hS', eS', .fix H.guarded evf' eva (cunfold_apx H hd) ev₅⟩
    · subst eD
      rw [cunfold_fillD CF, Option.map_eq_some_iff] at h₄
      obtain ⟨⟨n', fnS⟩, hun, he⟩ := h₄
      simp only [Prod.mk.injEq] at he
      obtain ⟨hn', rfl⟩ := he
      have hDk : hgeD (k + u₂ + u₅ + 1) D = true := hf'.1
      have e₅ : fill (fixG defs) (.app (mkApps fnS Sargs) Sa') =
          .app (mkApps (fill (fixG defs) fnS) (Sargs.map (fill (fixG defs)))) av := by
        show LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa') = _
        rw [fill_mkApps, ea']
      have h₅S : hge (k + u₅) (.app (mkApps fnS Sargs) Sa') = true := by
        show (hge _ (mkApps _ _) && hge _ Sa') = true
        rw [hge_mkApps, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨hge_mono (by omega) _ (hge_cunfold hDk hun), all_hge_mono (by omega) hf'.2⟩, ha'⟩
      obtain ⟨S', hS', eS', ev₅⟩ := ih₅ k _ h₅S e₅
      have ea : fill (apxG defs) (.app (mkApps fnS Sargs) Sa') =
          .app (mkApps (fill (apxG defs) fnS) (Sargs.map (fill (apxG defs)))) (fill (apxG defs) Sa') := by
        show LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa') = _
        rw [fill_mkApps]
      rw [ea] at ev₅
      have hun' : cunfoldFix (fillD (apxG defs) D) idx =
          some ((Sargs.map (fill (apxG defs))).length, fill (apxG defs) fnS) := by
        rw [cunfold_fillD CA, hun, List.length_map]
        simp only [List.length_map] at hn'
        rw [hn']; rfl
      rw [fill_mkApps] at evf
      exact ⟨S', hS', eS', .fix H.guarded evf eva hun' ev₅⟩
  | @fixValue f mfix idx argsv a av narg fn h₁ h₂ h₃ h₄ h₅ ihf iha =>
    obtain ⟨u₁, ihf⟩ := ihf; obtain ⟨u₂, iha⟩ := iha
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sf, Sa, rfl, e₁, e₂⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sf', hf', ef', evf⟩ := ihf k Sf (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sa', ha', ea', eva⟩ := iha k Sa (hge_mono (by omega) _ hS.2) e₂
    obtain ⟨Sh, Sargs, rfl, eh, eargs⟩ := inv_mkApps FF _ ef' (fun _ _ h => by cases h)
    subst eargs
    rcases inv_fix FF eh with ⟨j, l, rfl, ej⟩ | ⟨D, rfl, eD⟩
    · simp only [fixG, LBTerm.fix.injEq] at ej
      obtain ⟨rfl, rfl⟩ := ej
      obtain ⟨d, _, hn, _⟩ := cunfold_defs H h₄
      omega
    · subst eD
      rw [cunfold_fillD CF, Option.map_eq_some_iff] at h₄
      obtain ⟨⟨n', fnS⟩, hun, he⟩ := h₄
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨.app (mkApps (.fix D idx) Sargs) Sa', ?_, ?_, ?_⟩
      · show (hge k (mkApps _ _) && hge k Sa') = true
        rw [hf', ha']; rfl
      · show LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa') = _
        rw [fill_mkApps, ea']; rfl
      · show LBEval fl lenv _ (LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa'))
        rw [fill_mkApps] at evf ⊢
        exact .fixValue H.guarded evf eva (by rw [cunfold_fillD CA, hun]; rfl) (by simpa using h₅)
  | fix' h₁ => exact (Bool.false_ne_true (h₁.symm.trans H.guarded)).elim
  | delta h₁ h₂ h₃ ih =>
    obtain ⟨u, ih⟩ := ih
    refine ⟨u, fun k S hS hf => ?_⟩
    rw [inv_const FF hf]
    have hb := H.lenvNoHole _ _ _ h₁ h₂
    obtain ⟨S', hS', eS', ev⟩ := ih k _ (hb _) (fill_noHole _ _ hb)
    rw [fill_noHole _ _ hb] at ev
    exact ⟨S', hS', eS', .delta h₁ h₂ ev⟩
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ihd iha =>
    obtain ⟨u₁, ihd⟩ := ihd; obtain ⟨u₂, iha⟩ := iha
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sd, rfl, e₁⟩ := inv_proj FF hf
    obtain ⟨Sd', hd', ed', evd⟩ := ihd (k + u₂) Sd (hge_mono (by omega) _ hS) e₁
    obtain ⟨Sargs, rfl, eargs⟩ := inv_mkApps_construct FF ed'
    subst eargs
    rw [List.getElem?_map, Option.map_eq_some_iff] at h₅
    obtain ⟨Sa, hSa, rfl⟩ := h₅
    rw [hge_mkApps, Bool.and_eq_true, List.all_eq_true] at hd'
    obtain ⟨S', hS', eS', ev⟩ := iha k Sa (hd'.2 Sa (List.mem_of_getElem? hSa)) rfl
    rw [fill_mkApps] at evd
    exact ⟨S', hS', eS', .proj h₁ evd h₃ (by simpa using h₄)
      (by rw [List.getElem?_map, hSa]; rfl) ev⟩
  | projBlock h₁ => exact (Bool.false_ne_true (H.noBlock.symm.trans h₁)).elim
  | projProp h₁ h₂ h₃ ihd =>
    obtain ⟨u, ihd⟩ := ihd
    refine ⟨u, fun k S hS hf => ?_⟩
    obtain ⟨Sd, rfl, e₁⟩ := inv_proj FF hf
    obtain ⟨Sd', -, ed', evd⟩ := ihd k Sd hS e₁
    rw [inv_box FF ed'] at evd
    exact ⟨.box, rfl, rfl, .projProp h₁ evd h₃⟩
  | @construct ind c mdecl idecl cdecl f args a a' h₁ h₂ h₃ h₄ h₅ ihf iha =>
    obtain ⟨u₁, ihf⟩ := ihf; obtain ⟨u₂, iha⟩ := iha
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sf, Sa, rfl, e₁, e₂⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sf', hf', ef', evf⟩ := ihf k Sf (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sa', ha', ea', eva⟩ := iha k Sa (hge_mono (by omega) _ hS.2) e₂
    obtain ⟨Sargs, rfl, eargs⟩ := inv_mkApps_construct FF ef'
    subst eargs
    refine ⟨.app (mkApps (.construct ind c []) Sargs) Sa', ?_, ?_, ?_⟩
    · show (hge k (mkApps _ _) && hge k Sa') = true
      rw [hf', ha']; rfl
    · show LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa') = _
      rw [fill_mkApps, ea']; rfl
    · show LBEval fl lenv _ (LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa'))
      rw [fill_mkApps] at evf ⊢
      exact .construct h₁ h₂ evf (by simpa using h₄) eva
  | constructBlock h₁ => exact (Bool.false_ne_true (H.noBlock.symm.trans h₁)).elim
  | appCong h₁ h₂ h₃ ihf iha =>
    obtain ⟨u₁, ihf⟩ := ihf; obtain ⟨u₂, iha⟩ := iha
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sf, Sa, rfl, e₁, e₂⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sf', hf', ef', evf⟩ := ihf k Sf (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sa', ha', ea', eva⟩ := iha k Sa (hge_mono (by omega) _ hS.2) e₂
    refine ⟨.app Sf' Sa', ?_, ?_, ?_⟩
    · show (hge k Sf' && hge k Sa') = true
      rw [hf', ha']; rfl
    · show LBTerm.app _ _ = _
      rw [ef', ea']
    · refine .appCong evf ?_ eva
      rw [cond_fill FA FF, ef']
      exact h₂
  | prim =>
    exact ⟨0, fun k S _ hf => by rw [inv_prim FF hf]; exact ⟨.prim _, rfl, rfl, .prim⟩⟩
  | atom ha =>
    exact ⟨0, fun k S hS hf => ⟨S, hS, hf, .atom (by rw [lbAtom_fill FA FF, hf]; exact ha)⟩⟩

/-- **Unwinding.** An evaluation of the fixpoint applied to a hole-free argument is an evaluation of
one of its approximations, with the result's fixpoints replaced by approximations. -/
theorem unwind (H : UHyps fl lenv defs) {j : Nat} {v w : LBTerm} (hv : ∀ k, hge k v = true)
    (h : LBEval fl lenv (.app (.fix defs j) v) w) :
    ∃ l S, fill (fixG defs) S = w ∧
      LBEval fl lenv (.app (.fix (apxDefs defs l) j) v) (fill (apxG defs) S) := by
  obtain ⟨u, hs⟩ := sim H h
  obtain ⟨S', -, e, ev⟩ := hs 0 (.app (holeV j u) v)
    (by simp [hge, holeV, holeOf?_holeName, hv])
    (by show LBTerm.app (fill _ (holeV j u)) (fill _ v) = _; rw [fill_noHole _ _ hv]; rfl)
  refine ⟨u, S', e, ?_⟩
  have ea : fill (apxG defs) (.app (holeV j u) v) = .app (.fix (apxDefs defs u) j) v := by
    show LBTerm.app (fill _ (holeV j u)) (fill _ v) = _
    rw [fill_noHole _ _ hv]; rfl
  rw [ea] at ev
  exact ev

end Sim


/-! ## Data values contain no fixpoint -/

/-- Data values: `□`, primitive values and constructors applied to data values. -/
inductive DataV : LBTerm → Prop
  | box : DataV .box
  | prim (p : PrimVal) : DataV (.prim p)
  | ctor (ind : InductiveId) (c : Nat) (args : List LBTerm) :
    (∀ a ∈ args, DataV a) → DataV (mkApps (.construct ind c []) args)

/-- A data value filled by a fix-valued filling is the same term under every other filling. -/
theorem fill_eq_of_dataV {G G' : Nat → Nat → LBTerm} (hG : FixVal G) (_hG' : FixVal G')
    {S : LBTerm} (h : DataV (fill G S)) : fill G' S = fill G S := by
  suffices key : ∀ t, DataV t → ∀ S, fill G S = t → fill G' S = t from key _ h S rfl
  intro t ht
  induction ht with
  | box => intro S e; rw [inv_box hG e]; rfl
  | prim p => intro S e; rw [inv_prim hG e]; rfl
  | ctor ind c args _ ih =>
    intro S e
    obtain ⟨Sargs, rfl, rfl⟩ := inv_mkApps_construct hG e
    rw [fill_mkApps]
    show mkApps (.construct ind c []) _ = _
    congr 1
    refine List.map_congr_left fun a ha => ih _ (List.mem_map_of_mem ha) a rfl

theorem name_beq_refl : ∀ n : Name, Name.beq n n = true
  | .anonymous => rfl
  | .str p s => by simp [Name.beq, name_beq_refl p]
  | .num p k => by simp [Name.beq, name_beq_refl p]

theorem fvarId_beq_refl (y : FVarId) : (y == y) = true := by
  cases y with | mk n =>
  have e : ({ name := n } == ({ name := n } : FVarId)) = (n == n) := rfl
  rw [e]; exact name_beq_refl n

mutual
/-- Terms without free variables have no holes. -/
theorem hge_of_noFVar (k : Nat) : ∀ S : LBTerm, (∀ x, hasFVar x S = false) → hge k S = true
  | .box, _ | .bvar _, _ | .const _, _ | .prim _, _ => rfl
  | .fvar y, h => by
    have := h y
    simp only [hasFVar, fvarId_beq_refl] at this
    cases this
  | .lambda _ b, h => hge_of_noFVar k b (fun x => by simpa [hasFVar] using h x)
  | .letIn _ b b', h => by
    simp only [hge, Bool.and_eq_true]
    exact ⟨hge_of_noFVar k b (fun x => by simp_all [hasFVar]),
      hge_of_noFVar k b' (fun x => by simp_all [hasFVar])⟩
  | .app u v, h => by
    simp only [hge, Bool.and_eq_true]
    exact ⟨hge_of_noFVar k u (fun x => by simp_all [hasFVar]),
      hge_of_noFVar k v (fun x => by simp_all [hasFVar])⟩
  | .construct _ _ args, h => hgeL_of_noFVar k args (fun x => by simpa [hasFVar] using h x)
  | .case _ c brs, h => by
    simp only [hge, Bool.and_eq_true]
    exact ⟨hge_of_noFVar k c (fun x => by simp_all [hasFVar]),
      hgeB_of_noFVar k brs (fun x => by simp_all [hasFVar])⟩
  | .proj _ c, h => hge_of_noFVar k c (fun x => by simpa [hasFVar] using h x)
  | .fix defs _, h => hgeD_of_noFVar k defs (fun x => by simpa [hasFVar] using h x)
theorem hgeL_of_noFVar (k : Nat) :
    ∀ as : List LBTerm, (∀ x, hasFVarL x as = false) → hgeL k as = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [hgeL, Bool.and_eq_true]
    exact ⟨hge_of_noFVar k a (fun x => by simp_all [hasFVarL]),
      hgeL_of_noFVar k as (fun x => by simp_all [hasFVarL])⟩
theorem hgeB_of_noFVar (k : Nat) :
    ∀ bs : List (List BinderName × LBTerm), (∀ x, hasFVarB x bs = false) → hgeB k bs = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [hgeB, Bool.and_eq_true]
    exact ⟨hge_of_noFVar k b (fun x => by simp_all [hasFVarB]),
      hgeB_of_noFVar k bs (fun x => by simp_all [hasFVarB])⟩
theorem hgeD_of_noFVar (k : Nat) :
    ∀ ds : List (@FixDef LBTerm), (∀ x, hasFVarD x ds = false) → hgeD k ds = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [hgeD, Bool.and_eq_true]
    exact ⟨hge_of_noFVar k b (fun x => by simp_all [hasFVarD]),
      hgeD_of_noFVar k ds (fun x => by simp_all [hasFVarD])⟩
end

/-- The hypothesis on global bodies holds for an environment of closed, free-variable-free
bodies. -/
theorem lenvNoHole_of_closed {lenv : GlobalDeclarations} (h : LenvClosed lenv) :
    ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → ∀ k, hge k b = true :=
  fun kn cb b h1 h2 k => hge_of_noFVar k b (h kn cb b h1 h2).2

end NaturalModel.Unwind
