import NaturalModel.Er.Gen.AccSim
import NaturalModel.Er.Gen.MachFix

/-!
# The walk against a term with machine numbers

A decoded term may have a machine number in place of a unary numeral (`xp`). The checks run on such terms with `walkC`. `checkProgM_xp`: if they
accept, then the checks with `walkY`, for which the theorems hold, accept the same program with unary numerals. So a literal costs its digits.

The proof is `walkStep_rel` (`WalkRel.lean`) for the relation `XR`.

Counterpart: none.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof EraseProof.TargetLift AsmNat NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon (an anL anB anD)

/-! ## The relation -/

/-- `t'` is `t` with unary numerals. -/
def XR (t t' : LBTerm) : Prop := t' = xp t

theorem xp_mkApps : ∀ (as : List LBTerm) (h : LBTerm), xp (mkApps h as) = mkApps (xp h) (as.map xp)
  | [], _ => rfl
  | a :: as, h => by simp only [mkApps, xp_mkApps as, List.map_cons]; rfl

theorem instAt_numP (a : LBTerm) (k : Nat) : ∀ n : Nat, instAt a k (numP n) = numP n
  | 0 => rfl
  | n + 1 => by simp only [numP, instAt, instAtL, instAt_numP a k n]

mutual
theorem xp_instAt (a : LBTerm) : ∀ (t : LBTerm) (k : Nat), xp (instAt a k t) = instAt (xp a) k (xp t)
  | .box, _ | .fvar _, _ | .const _, _ => rfl
  | .prim p, k => (instAt_numP _ k _).symm
  | .bvar i, k => by
    simp only [instAt, xp]
    split
    · rfl
    · split
      · exact xp_lbLift k a 0
      · rfl
  | .lambda na b, k => by simp only [instAt, xp, xp_instAt a b (k + 1)]
  | .letIn na b b', k => by simp only [instAt, xp, xp_instAt a b k, xp_instAt a b' (k + 1)]
  | .app u v, k => by simp only [instAt, xp, xp_instAt a u k, xp_instAt a v k]
  | .construct i c as, k => by simp only [instAt, xp, xpL_instAt a as k]
  | .case ip c brs, k => by simp only [instAt, xp, xp_instAt a c k, xpB_instAt a brs k]
  | .proj p c, k => by simp only [instAt, xp, xp_instAt a c k]
  | .fix defs i, k => by simp only [instAt, xp, length_xpD, xpD_instAt a defs (k + defs.length)]
theorem xpL_instAt (a : LBTerm) : ∀ (as : List LBTerm) (k : Nat), xpL (instAtL a k as) = instAtL (xp a) k (xpL as)
  | [], _ => rfl
  | b :: as, k => by simp only [instAtL, xpL, xp_instAt a b k, xpL_instAt a as k]
theorem xpB_instAt (a : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), xpB (instAtB a k bs) = instAtB (xp a) k (xpB bs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by simp only [instAtB, xpB, xp_instAt a b (k + ns.length), xpB_instAt a bs k]
theorem xpD_instAt (a : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), xpD (instAtD a k ds) = instAtD (xp a) k (xpD ds)
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by simp only [instAtD, xpD, xp_instAt a b k, xpD_instAt a ds k]
end

mutual
theorem an_xp : ∀ t : LBTerm, an (xp t) = xp (an t)
  | .box | .bvar _ | .fvar _ | .const _ => rfl
  | .prim p => an_numP _
  | .lambda na b => by simp only [xp, an, an_xp b]
  | .letIn na b b' => by simp only [xp, an, an_xp b, an_xp b']
  | .app u v => by simp only [xp, an, an_xp u, an_xp v]
  | .construct i c as => by simp only [xp, an, anL_xp as]
  | .case ip c brs => by simp only [xp, an, an_xp c, anB_xp brs]
  | .proj p c => by simp only [xp, an, an_xp c]
  | .fix defs i => by simp only [xp, an, anD_xp defs]
theorem anL_xp : ∀ as : List LBTerm, anL (xpL as) = xpL (anL as)
  | [] => rfl
  | a :: as => by simp only [xpL, anL, an_xp a, anL_xp as]
theorem anB_xp : ∀ bs : List (List BinderName × LBTerm), anB (xpB bs) = xpB (anB bs)
  | [] => rfl
  | (ns, b) :: bs => by simp only [xpB, anB, an_xp b, anB_xp bs]
theorem anD_xp : ∀ ds : List (@FixDef LBTerm), anD (xpD ds) = xpD (anD ds)
  | [] => rfl
  | ⟨nm, b, r⟩ :: ds => by simp only [xpD, anD, an_xp b, anD_xp ds]
end

/-- The fixpoint of a recursor has no numeral. -/
theorem xp_recFixG (N np : Nat) (ivs : List InductiveVal) (minors : List RecMinor) (j : Nat) :
    xp (recFixG N np ivs minors j) = recFixG N np ivs minors j := by
  have halt : ∀ (n gi : Nat) (mi : RecMinor), (recAltG N n gi mi).2 = xp (recAltG N n gi mi).2 := by
    intro n gi mi
    simp only [recAltG, xp_mkApps, List.map_append, List.map_map]
    rfl
  unfold recFixG
  simp only [xp, xpD_eq, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp, xp, xpB_eq, List.map_map]
  congr 4
  funext c
  exact Prod.ext rfl (halt _ _ _).symm

theorem headNum : ∀ n : Nat, ∃ c as, lbSpine (numP n) .nil = (.construct natIndP c .nil, as)
  | 0 => ⟨0, _, rfl⟩
  | _ + 1 => ⟨1, _, rfl⟩

theorem headNum' (as : List LBTerm) : ∀ n : Nat, ∃ c as', lbSpine (numP n) as = (.construct natIndP c .nil, as')
  | 0 => ⟨0, _, rfl⟩
  | _ + 1 => ⟨1, _, rfl⟩

/-- The spines: the head is related, or it is a number. -/
theorem lbSpine_xp : ∀ (t : LBTerm) (as : List LBTerm),
    lbSpine (xp t) (as.map xp) = (xp (lbSpine t as).1, (lbSpine t as).2.map xp) ∨
      ((∃ p, (lbSpine t as).1 = .prim p) ∧ ∃ c as', lbSpine (xp t) (as.map xp) = (.construct natIndP c .nil, as'))
  | .app f a, as => by
    have := lbSpine_xp f (a :: as)
    rw [List.map_cons] at this
    exact this
  | .prim p, as => .inr ⟨⟨p, rfl⟩, headNum' _ _⟩
  | .box, _ | .bvar _, _ | .fvar _, _ | .lambda .., _ | .letIn .., _ | .const _, _ | .construct .., _ | .case .., _ | .proj .., _
  | .fix .., _ => .inl rfl

theorem brs_xp : ∀ bs : List (List BinderName × LBTerm), List.Forall₂ (BrR XR) bs (xpB bs)
  | [] => .nil
  | (_, _) :: bs => .cons ⟨rfl, rfl⟩ (brs_xp bs)

theorem defs_xp : ∀ ds : List (@FixDef LBTerm), List.Forall₂ (DefR XR) ds (xpD ds)
  | [] => .nil
  | ⟨_, _, _⟩ :: ds => .cons ⟨rfl, rfl⟩ (defs_xp ds)

theorem list_xp : ∀ {ts ts' : List LBTerm}, List.Forall₂ XR ts ts' ↔ ts' = ts.map xp
  | [], [] => ⟨fun _ => rfl, fun _ => .nil⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | t :: ts, t' :: ts' => by
    rw [List.map_cons, List.cons.injEq, List.forall₂_cons, list_xp (ts := ts) (ts' := ts')]
    exact Iff.rfl

theorem isNum_xp {nat : InductiveId} : ∀ {n : Nat} {t : LBTerm}, isNum nat n t = true → isNum nat n (xp t) = true
  | 0, t, h => by
    unfold isNum at h
    split at h
    · exact h
    · rename_i e; cases e
    · cases h
  | n + 1, t, h => by
    unfold isNum at h
    split at h
    · rename_i e; cases e
    · rename_i i b e
      cases e
      rw [Bool.and_eq_true] at h
      show (iidB i nat && isNum nat n (xp b)) = true
      rw [Bool.and_eq_true]
      exact ⟨h.1, isNum_xp h.2⟩
    · cases h

theorem numP_ne {n : Nat} {t : LBTerm} (h : t = numP n) : t ≠ .box ∧ (∀ kn, t ≠ .const kn) ∧ ∀ x b, t ≠ .lambda x b := by
  subst h
  cases n <;> exact ⟨nofun, nofun, nofun⟩

/-- A term and the same term with unary numerals are related for the walk. -/
theorem xr_rel : TRel XR where
  box h := h
  box' {t} h := by
    cases t with
    | box => rfl
    | prim p => exact ((numP_ne (h.symm.symm : _ = numP (primNat p))).1 rfl).elim
    | _ => cases h
  bvar h := h
  const h := h
  const' {kn t} h := by
    cases t with
    | const _ => exact h.symm
    | prim p => exact ((numP_ne (h.symm.symm : _ = numP (primNat p))).2.1 _ rfl).elim
    | _ => cases h
  lambda h := ⟨_, _, h, rfl⟩
  lambda' {x b t} h := by
    cases t with
    | lambda x' b' => exact ⟨x', b', rfl⟩
    | prim p => exact ((numP_ne (h.symm.symm : _ = numP (primNat p))).2.2 _ _ rfl).elim
    | _ => cases h
  letIn h := ⟨_, _, _, h, rfl, rfl⟩
  app h := ⟨_, _, h, rfl, rfl⟩
  proj h := ⟨_, h, rfl⟩
  construct h := h
  case {p m bs t} h := ⟨_, _, h, rfl, brs_xp bs⟩
  fix {ds i t} h := ⟨_, h, defs_xp ds⟩
  spine {t t'} h := by
    rw [show t' = xp t from h]
    rcases lbSpine_xp t .nil with h1 | ⟨⟨p, h1⟩, c, as', h2⟩
    · rw [List.map_nil] at h1
      rw [h1]
      exact .inl ⟨rfl, list_xp.2 rfl⟩
    · rw [List.map_nil] at h2
      rw [h1, h2]
      exact .inr ⟨⟨nofun, nofun, nofun, nofun⟩, nofun, nofun⟩
  mkApps {f f' ts ts'} h hs := by
    rw [show f' = xp f from h, list_xp.1 hs]
    exact (xp_mkApps ts f).symm
  lift {t t'} h := by
    rw [show t' = xp t from h]
    exact (xp_lbLift 1 t 0).symm
  inst {a a' b b'} ha hb := by
    rw [show a' = xp a from ha, show b' = xp b from hb]
    exact (xp_instAt a b 0).symm
  closed {t t' n} h hc := by
    rw [show t' = xp t from h, an_xp, closedn_xp]
    exact hc
  cast {t t'} h hc := by
    have e := NaturalModel.Struct3.EmitTLP.lbEqB_sound hc
    rw [show t' = xp t from h, an_xp, e, show xp castFix = an t from e.symm]
    exact hc
  recFix {t t' N np ivs minors j} h hc := by
    have e := NaturalModel.Struct3.EmitTLP.lbEqB_sound hc
    rw [show t' = xp t from h, an_xp]
    have e' : xp (an t) = an t := by rw [e, xp_recFixG]
    rw [e']
    exact hc
  num {nat n t t'} h hn := by
    rw [show t' = xp t from h]
    exact isNum_xp hn

theorem ctorIsPropParsDecl_xp (L : GlobalDeclarations) (i : InductiveId) (c : Nat) :
    ctorIsPropParsDecl (xpEnv L) i c = ctorIsPropParsDecl L i c := by
  unfold ctorIsPropParsDecl; rw [lookupCtor_xp]

theorem bodyOf_xp (L : GlobalDeclarations) (kn : Kername) : bodyOf? (xpEnv L) kn = (bodyOf? L kn).map xp := by
  unfold bodyOf?
  rw [find_xpEnv]
  cases L.find? (·.1 == kn) with
  | none => rfl
  | some d =>
    obtain ⟨kn', d⟩ := d
    cases d <;> rfl

theorem xpEnv_rel (L : GlobalDeclarations) : LRel XR L (xpEnv L) where
  ctor i c b np cd h := ⟨cd, by rw [ctorIsPropParsDecl_xp, h], rfl⟩
  body kn b h := ⟨xp b, by rw [bodyOf_xp, h]; rfl, rfl⟩

/-! ## The walk -/

section walk

variable {L : GlobalDeclarations} {decls : List ConstantInfo} {S : List At} {lps : List Name} {p : List Bool} {self : Option SelfW}

local notation "w₁" => WCtx.mk decls L S lps p self
local notation "w₂" => WCtx.mk decls (xpEnv L) S lps p self

theorem walkStep_lit {w : WCtx} {rec : WalkT} {ls : List Local} {xs : List Slot} {k n : Nat} {tb : LBTerm} (h : tb ≠ .box) :
    walkStep w rec ls xs k (.lit (.natVal n)) tb = match findConst w.decls ``Nat with
      | some (.inductInfo iv) => w.declB iv true && isNum (WCtx.iid iv) n tb
      | _ => false := by
  cases tb <;> first | rfl | exact absurd rfl h

theorem litArm_rel {rec : WalkT} {ls : List Local} {xs : List Slot} {k : Nat} {e : Lean.Expr} {tb : LBTerm} (h : litArm w₁ e tb = true) :
    walkStep w₂ rec ls xs k e (xp tb) = true := by
  unfold litArm at h
  split at h
  · rename_i n q
    dsimp only at h
    split at h
    · rename_i iv hiv
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, rfl⟩ := h
      show walkStep w₂ rec ls xs k (.lit (.natVal (primNat q))) (numP (primNat q)) = true
      rw [walkStep_lit (numP_ne rfl).1]
      dsimp only
      rw [hiv]
      simp only [Bool.and_eq_true]
      exact ⟨declB_rel (xpEnv_rel L) h1, by rw [iidB_eq h2]; exact isNum_numP _⟩
    · cases h
  · cases h

theorem succArm_rel {rec rec' : WalkT} (hr : RecRel XR rec rec') {ls : List Local} {xs : List Slot} {k : Nat} {e : Lean.Expr} {tb : LBTerm}
    (h : succArm w₁ rec ls xs k e tb = true) : succArm w₂ rec' ls xs k e (xp tb) = true := by
  unfold succArm at h
  split at h
  · simp only [xp, xpL, succArm]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hr _ _ _ _ _ _ rfl h.2⟩
  · cases h

/-- **`walkC` accepts no more than `walkY`** against the term with unary numerals. -/
theorem walkC_rel (y : Bool) : ∀ f : Nat, RecRel XR (walkC y w₁ f) (walkY y w₂ f)
  | 0 => fun _ _ _ _ _ _ _ h => by cases h
  | f + 1 => fun ls xs k e tb tb' ht h => by
    have ih := walkC_rel y f
    obtain rfl : tb' = xp tb := ht
    simp only [walkC, Bool.or_eq_true, Bool.and_eq_true] at h
    cases y with
    | false =>
      show walkStep w₂ (walk w₂ f) ls xs k e (xp tb) = true
      rcases h with (h | h) | h
      · exact walkStep_rel xr_rel (xpEnv_rel L) ih rfl h
      · cases h.1
      · exact litArm_rel h
    | true =>
      show (walkStep w₂ (walkM w₂ f) ls xs k e (xp tb) || succArm w₂ (walkM w₂ f) ls xs k e (xp tb)) = true
      rw [Bool.or_eq_true]
      rcases h with (h | h) | h
      · exact .inl (walkStep_rel xr_rel (xpEnv_rel L) ih rfl h)
      · exact .inr (succArm_rel ih h.2)
      · exact .inl (litArm_rel h)

end walk

/-! ## The checks -/

section checks

variable {L : GlobalDeclarations} {decls : List ConstantInfo} {S : List At} {y : Bool}

theorem checkValAtM_xp {a : At} (h : checkValAtM walkC y decls L S a = true) : checkValAtM walkY y decls (xpEnv L) S a = true := by
  unfold checkValAtM at h ⊢
  rw [bodyOf_xp]
  split at h
  case h_2 => cases h
  rename_i d b hd hb
  rw [hd, hb]
  simp only [Option.map_some, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, walkC_rel y _ _ _ _ _ _ _ rfl h.2⟩

theorem checkMemM_rel {lps : List Name} {p : List Bool} {self : Option SelfW} {v₀ : Lean.Expr} {all : List Name} {vs : List Level}
    {sw : SelfW} {m : SelfM} {ra : Nat} {tb tb' : LBTerm} (ht : XR tb tb')
    (h : checkMemM walkC y ⟨decls, L, S, lps, p, self⟩ v₀ all vs sw m ra tb = true) :
    checkMemM walkY y ⟨decls, xpEnv L, S, lps, p, self⟩ v₀ all vs sw m ra tb' = true := by
  unfold checkMemM at h ⊢
  dsimp only at h ⊢
  split at h
  case h_2 => cases h
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h := h.2
  split at h
  case h_2 => cases h
  rename_i ls t tb₁ ho hs
  obtain ⟨tb₁', hs', h1⟩ := stripLams_rel xr_rel ht hs
  rw [ho, hs']
  dsimp only
  split at h
  case h_2 => cases h
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, walkC_rel y _ _ _ _ _ _ _ h1 h.2⟩

theorem checkRecAtM_xp {sw : SelfW} {a : At} (h : checkRecAtM walkC y decls L S sw a = true) :
    checkRecAtM walkY y decls (xpEnv L) S sw a = true := by
  unfold checkRecAtM at h ⊢
  rw [bodyOf_xp]
  split at h
  case h_2 => cases h
  rename_i d ds i all vs hd hb hr
  rw [hd, hb, hr]
  simp only [Option.map_some, xp] at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, checkMems_rel (chk := checkMemM walkC y ⟨decls, L, S, d.levelParams, a.2, some sw⟩ d.value all vs sw) ?_ (defs_xp ds) h.2⟩
  exact fun _ _ _ _ ht h => checkMemM_rel ht h

theorem checkAtM_xp {sws : List SelfW} {a : At} (h : checkAtM walkC y decls L S sws a = true) :
    checkAtM walkY y decls (xpEnv L) S sws a = true := by
  unfold checkAtM at h ⊢
  rw [bodyOf_xp]
  cases hb : bodyOf? L (toKername a.1) with
  | none => rw [hb] at h; exact checkValAtM_xp h
  | some b =>
    rw [hb] at h
    cases b with
    | fix ds i =>
      simp only [Option.map_some, xp, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
      rcases h with ⟨sw, h1, h2, h3⟩ | h
      · exact .inl ⟨sw, h1, h2, checkRecAtM_xp h3⟩
      · exact .inr (checkValAtM_xp h)
    | prim q =>
      have h := checkValAtM_xp h
      show (match some (numP (primNat q)) with
        | some (.fix _ _) => _
        | _ => _) = true
      cases primNat q <;> exact h
    | _ => exact checkValAtM_xp h

theorem opsAt_xp (L : GlobalDeclarations) : opsAt (xpEnv L) = opsAt L := by
  unfold opsAt
  congr 1
  funext op
  rw [lookupConst_xp]
  cases lookupConst L (toKername op.name) with
  | none => rfl
  | some cb =>
    obtain ⟨b⟩ := cb
    cases b <;> rfl

theorem natCk_xp (h : natCk decls L = true) : natCk decls (xpEnv L) = true := by
  unfold natCk at h ⊢
  split at h
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, declB_rel (xpEnv_rel L) h.1.2⟩, declB_rel (xpEnv_rel L) h.2⟩
  · cases h

theorem ctorCk_xp {lps : List Name} {p : List Bool} {self : Option SelfW} {c : Name} {i : InductiveId} {t np nf : Nat}
    (h : ctorCk ⟨decls, L, S, lps, p, self⟩ c i t np nf = true) : ctorCk ⟨decls, xpEnv L, S, lps, p, self⟩ c i t np nf = true := by
  unfold ctorCk at h ⊢
  dsimp only at h ⊢
  split at h
  · rw [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h := h.2
    split at h
    · rw [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, declB_rel (xpEnv_rel L) h.2⟩
    · cases h
  · cases h

theorem opsCk_xp (h : opsCk decls L = true) : opsCk decls (xpEnv L) = true := by
  unfold opsCk at h ⊢
  rw [opsAt_xp]
  rw [List.all_eq_true] at h ⊢
  intro a ha
  have h := h a ha
  unfold opCk boolCk at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.1.2.imp id fun h => ⟨ctorCk_xp h.1, ctorCk_xp h.2⟩⟩, h.2.imp id ctorCk_xp⟩

/-- **The checks with machine numbers imply those with unary numerals.** -/
theorem checkProgM_xp {yg : Name → Bool} {S₀ : List At} {sws : List SelfW} {e : Lean.Expr} {tb : LBTerm}
    (h : checkProgM walkC yg decls L S₀ sws e tb = .ok ()) : checkProgM walkY yg decls (xpEnv L) S₀ sws e (xp tb) = .ok () := by
  unfold checkProgM at h ⊢
  dsimp only at h ⊢
  rw [opsAt_xp]
  split at h
  · cases h
  · rename_i hf
    split at h
    · rename_i hw
      have hf' : (S₀.find? fun a => !checkAtM walkY (yg a.1) decls (xpEnv L) (S₀ ++ opsAt L) sws a) = none := by
        rw [List.find?_eq_none] at hf ⊢
        intro a ha
        have h1 := hf a ha
        simp only [Bool.not_eq_true, Bool.not_eq_false'] at h1 ⊢
        exact checkAtM_xp h1
      rw [hf']
      dsimp only
      rw [ite_eq_left (walkC_rel true _ _ _ _ _ _ _ rfl hw)]
    · cases h

end checks

end NaturalModel.E4.Gen.Mach
