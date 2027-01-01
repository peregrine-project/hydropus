import EraseProof.Relation.FixSubst
import EraseProof.Core.Steps

/-!
# From a constant to the variable of a fixpoint

An erasure of the pre-definition of a recursive definition `d` in which the recursive calls are the λ□ constant of `d` gives one in which they are
the variable `x` of the λ□ fixpoint (`Erases.toFixVar`). It is the direction opposite to `Erases.fixSubstE`. `constF (some kn) x` replaces the
constant `kn` by the free variable `x`. It leaves the bodies of inner fixpoints as they are: the fixpoints of the recursors have no constants, and a
constant that stays is correct too.
-/

open Lean Erasure

namespace EraseProof

local notation "[]" => List.nil

mutual
/-- The constant `o` by the free variable `x`, outside the bodies of fixpoints. -/
def constF (o : Option Kername) (x : FVarId) : LBTerm → LBTerm
  | .const k => if o = some k then .fvar x else .const k
  | .lambda na b => .lambda na (constF o x b)
  | .letIn na v b => .letIn na (constF o x v) (constF o x b)
  | .app f a => .app (constF o x f) (constF o x a)
  | .construct i c as => .construct i c (constFL o x as)
  | .case ip d bs => .case ip (constF o x d) (constFB o x bs)
  | .proj p d => .proj p (constF o x d)
  | .fix ds j => .fix ds j
  | .box => .box
  | .bvar n => .bvar n
  | .fvar y => .fvar y
  | .prim p => .prim p
/-- `constF` on argument lists. -/
def constFL (o : Option Kername) (x : FVarId) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => constF o x a :: constFL o x as
/-- `constF` on case branches. -/
def constFB (o : Option Kername) (x : FVarId) : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, constF o x b) :: constFB o x bs
end

variable {o : Option Kername} {x : FVarId}

mutual
theorem constF_none : ∀ t : LBTerm, constF none x t = t
  | .const k => by simp [constF]
  | .lambda _ b => by simp [constF, constF_none b]
  | .letIn _ v b => by simp [constF, constF_none v, constF_none b]
  | .app f a => by simp [constF, constF_none f, constF_none a]
  | .construct _ _ as => by simp [constF, constFL_none as]
  | .case _ d bs => by simp [constF, constF_none d, constFB_none bs]
  | .proj _ d => by simp [constF, constF_none d]
  | .fix _ _ | .box | .bvar _ | .fvar _ | .prim _ => by simp [constF]
theorem constFL_none : ∀ as : List LBTerm, constFL none x as = as
  | [] => by simp [constFL]
  | a :: as => by simp [constFL, constF_none a, constFL_none as]
theorem constFB_none : ∀ bs : List (List BinderName × LBTerm), constFB none x bs = bs
  | [] => by simp [constFB]
  | (_, b) :: bs => by simp [constFB, constF_none b, constFB_none bs]
end

theorem constFL_eq : ∀ as : List LBTerm, constFL o x as = as.map (constF o x)
  | [] => rfl
  | a :: as => by simp [constFL, constFL_eq as]

theorem constFB_eq : ∀ bs : List (List BinderName × LBTerm), constFB o x bs = bs.map fun br => (br.1, constF o x br.2)
  | [] => rfl
  | (_, b) :: bs => by simp [constFB, constFB_eq bs]

theorem constF_mkApps : ∀ (as : List LBTerm) (f : LBTerm), constF o x (mkApps f as) = mkApps (constF o x f) (as.map (constF o x))
  | [], _ => rfl
  | a :: as, f => by
    show constF o x (mkApps (.app f a) as) = _
    rw [constF_mkApps as (.app f a)]
    simp [constF, mkApps]

mutual
theorem constF_lbLift (n : Nat) : ∀ (t : LBTerm) (k : Nat), constF o x (lbLift n k t) = lbLift n k (constF o x t)
  | .const c, k => by
    simp only [lbLift, constF]
    split <;> simp [lbLift]
  | .lambda _ b, k => by simp [constF, lbLift, constF_lbLift n b]
  | .letIn _ v b, k => by simp [constF, lbLift, constF_lbLift n v, constF_lbLift n b]
  | .app f a, k => by simp [constF, lbLift, constF_lbLift n f, constF_lbLift n a]
  | .construct _ _ as, k => by simp [constF, lbLift, constFL_lbLift n as]
  | .case _ d bs, k => by simp [constF, lbLift, constF_lbLift n d, constFB_lbLift n bs]
  | .proj _ d, k => by simp [constF, lbLift, constF_lbLift n d]
  | .bvar i, k => by
    simp only [constF, lbLift]
    split <;> simp [constF]
  | .fix _ _, _ | .box, _ | .fvar _, _ | .prim _, _ => by simp [constF, lbLift]
theorem constFL_lbLift (n : Nat) : ∀ (as : List LBTerm) (k : Nat), constFL o x (lbLiftL n k as) = lbLiftL n k (constFL o x as)
  | [], _ => by simp [constFL, lbLiftL]
  | a :: as, k => by simp [constFL, lbLiftL, constF_lbLift n a, constFL_lbLift n as]
theorem constFB_lbLift (n : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    constFB o x (lbLiftB n k bs) = lbLiftB n k (constFB o x bs)
  | [], _ => by simp [constFB, lbLiftB]
  | (_, b) :: bs, k => by simp [constFB, lbLiftB, constF_lbLift n b, constFB_lbLift n bs]
end

theorem constF_recLets : ∀ (ms : List (LBTerm × RecMinor)) (d : Nat) (b : LBTerm),
    constF o x (recLets d ms b) = recLets d (ms.map (Prod.map (constF o x) id)) (constF o x b)
  | [], _, _ => rfl
  | (m, mi) :: ms, d, b => by
    rw [List.map_cons, Prod.map, RecLam.recLets_cons, RecLam.recLets_cons]
    simp only [constF, id, constF_lbLift, constF_recLets ms (d + 1) b]

/-- The fixpoint of a recursor is a fixpoint. -/
theorem RecFixOf.isFix {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {rv : RecursorVal} {us : List Level}
    {minors : List RecMinor} {F : LBTerm} (h : RecFixOf E B σ rv us minors F) : ∃ ds j, F = .fix ds j := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, rfl, -, -⟩ := h
  exact ⟨_, _, rfl⟩

theorem substl_isFix : ∀ (ws : List LBTerm) {F : LBTerm}, (∃ ds j, F = .fix ds j) → ∃ ds j, substl ws F = .fix ds j
  | [], _, h => h
  | w :: ws, _, ⟨ds, j, h⟩ => by
    subst h
    exact substl_isFix ws ⟨_, _, rfl⟩

theorem constF_recLetTerm (N : Nat) {mins' : List LBTerm} {minors : List RecMinor} {F : LBTerm} {is' : List LBTerm} {maj' : LBTerm}
    {extra' : List LBTerm} (hF : ∃ ds j, F = .fix ds j) :
    constF o x (RecLam.recLetTerm N mins' minors F is' maj' extra') =
      RecLam.recLetTerm N (mins'.map (constF o x)) minors F (is'.map (constF o x)) (constF o x maj') (extra'.map (constF o x)) := by
  obtain ⟨ds, j, rfl⟩ := hF
  unfold RecLam.recLetTerm
  rw [constF_mkApps, constF_recLets, constF_mkApps, ← List.zip_map_left]
  congr 3
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, constF_lbLift]
  congr 1
  exact List.map_congr_left fun a _ => constF_lbLift N a 0

section
open FixSubst
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- **An erasure with the constant of `c₀` gives one with the fix variable `x`**, for a term that mentions `c₀` only at the levels `us₀` and no
other constant with the λ□ name of `c₀`. Reference: the converse of `Erases.fixSubstE`. -/
theorem Erases.toFixVarO {σ : EvalEnv} {c₀ : Name} {us₀ : List Level} {kind : Metalean.ConstKind} {nl : Nat}
    {ηx : Metalean.Head ζ (.const kind nl)} {lsx : Fin nl → Metalean.Level lps.length}
    (hty : ∀ c ci, findDecl σ.decls c = some ci → FVarsIn (fun _ => False) ci.type) (hat₀ : σ.isAtom c₀ = false)
    (hT : ∀ {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n), TrM E B lps Γ Δ (.const c₀ us₀) (.const ηx lsx))
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Expr} {r : LBTerm} (h : Erases E B lps σ Γ Δ e r) :
    ∀ (o : Option Kername) (Δ₀ : MLCtx ζ lps.length n), (o = none ∨ o = some (toKername c₀)) → Δ.findFix x = none →
      Δ₀.findFix x = some (.const ηx lsx) → MLCtx.Drop x Δ Δ₀ → FVarsIn (· ≠ x) e →
      (∀ c us, (c = c₀ ∧ us = us₀) ∨ (c ≠ c₀ ∧ toKername c = toKername c₀) → ConstAtE c us e) →
      Erases E B lps σ Γ Δ₀ e (constF o x r) := by
  have pushX : ∀ {n : Nat} {Δ : MLCtx ζ lps.length n}, Δ.findFix x = some (.const ηx lsx) →
      (Δ.pushLam none).findFix x = some (.const ηx lsx) := by
    intro _ _ h
    simp [MLCtx.pushLam, MLCtx.findFix, MLCtx.findFix_map_wk, h, Metalean.Expr.wk, Metalean.Expr.wkFrom, Metalean.Expr.rename]
  have pushN : ∀ {n : Nat} {Δ : MLCtx ζ lps.length n}, Δ.findFix x = none → (Δ.pushLam none).findFix x = none := by
    intro _ _ h
    simp [MLCtx.pushLam, MLCtx.findFix, MLCtx.findFix_map_wk, h]
  have spineF : ∀ {c : Name} {us : List Level} {as : List Expr},
      FVarsIn (· ≠ x) (mkAppN (.const c us) as.toArray) → ∀ a ∈ as, FVarsIn (· ≠ x) a := by
    intro _ _ _ h
    rw [mkAppN_toArray, FVarsIn_foldl] at h
    exact h.2
  let R : Name → List Level → Prop := fun c us => (c = c₀ ∧ us = us₀) ∨ (c ≠ c₀ ∧ toKername c = toKername c₀)
  have spineQ : ∀ {c : Name} {us : List Level} {as : List Expr},
      (∀ c' us', R c' us' → ConstAtE c' us' (mkAppN (.const c us) as.toArray)) → ∀ a ∈ as, ∀ c' us', R c' us' → ConstAtE c' us' a := by
    intro _ _ _ h a ha c' us' hR
    have := h c' us' hR
    rw [mkAppN_toArray, ConstAtE_foldl] at this
    exact this.2 a ha
  have gmapB : ∀ {o : Option Kername} {l : List LBTerm} {i : Nat} {y : LBTerm},
      (l.map (constF o x))[i]? = some y → ∃ y₀, l[i]? = some y₀ ∧ constF o x y₀ = y :=
    fun h => by simpa only [List.getElem?_map, Option.map_eq_some_iff] using h
  have mem : ∀ {l : List Expr} {i : Nat} {y : Expr}, l[i]? = some y → y ∈ l := fun h => List.mem_of_getElem? h
  refine Erases.rec
    (motive_1 := fun Γ Δ e r _ => ∀ (o : Option Kername) Δ₀, (o = none ∨ o = some (toKername c₀)) → Δ.findFix x = none →
      Δ₀.findFix x = some (.const ηx lsx) → MLCtx.Drop x Δ Δ₀ → FVarsIn (· ≠ x) e → (∀ c us, R c us → ConstAtE c us e) →
      Erases E B lps σ Γ Δ₀ e (constF o x r))
    (motive_2 := fun Γ Δ m e br _ => ∀ (o : Option Kername) Δ₀, (o = none ∨ o = some (toKername c₀)) → Δ.findFix x = none →
      Δ₀.findFix x = some (.const ηx lsx) → MLCtx.Drop x Δ Δ₀ → FVarsIn (· ≠ x) e → (∀ c us, R c us → ConstAtE c us e) →
      ErasesAlt E B lps σ Γ Δ₀ m e (br.1, constF o x br.2))
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h
  case bvar => intros; exact .bvar
  case fvar => intros; exact .fvar
  case lam =>
    intro _ _ _ _ _ _ _ _ _ hA hAt _ ih o _ ho hn hx W he hq
    exact .lam (TrM.dropF hA W he.1) hAt (ih o _ ho (pushN hn) (pushX hx) W.pushLam he.2 hq)
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hvt _ _ ihv ihb o _ ho hn hx W he hq
    exact .letE (TrM.dropF hv W he.2.1) hvt (ihv o _ ho hn hx W he.2.1 fun c us h => (hq c us h).1)
      (ihb o _ ho hn hx (W.cons _) he.2.2 fun c us h => (hq c us h).2)
  case app =>
    intro _ _ _ _ _ _ _ hns _ _ ihf iha o _ ho hn hx W he hq
    exact .app hns (ihf o _ ho hn hx W he.1 fun c us h => (hq c us h).1) (iha o _ ho hn hx W he.2 fun c us h => (hq c us h).2)
  case const =>
    intro c _ _ _ us hat hsa hnr o _ ho hn hx W he hq
    simp only [constF]
    split
    · rename_i hk
      rcases ho with rfl | rfl
      · cases hk
      · have hk : toKername c₀ = toKername c := Option.some.inj hk
        by_cases hc : c = c₀
        · subst hc
          obtain rfl : us = us₀ := hq c us₀ (.inl ⟨rfl, rfl⟩) rfl
          exact .fixVar hat (hT _ _) hx
        · have h1 : us = [] := hq c [] (.inr ⟨hc, hk.symm⟩) rfl
          have h2 : us = .zero :: [] := hq c (.zero :: []) (.inr ⟨hc, hk.symm⟩) rfl
          rw [h1] at h2; cases h2
    · exact .const hat hsa hnr
  case fixVar =>
    intro _ c _ _ us y _ hat hTr hF o _ _ hn _ W _ _
    refine .fixVar hat (TrM.dropF hTr W trivial) (W.2.2 y _ ?_ hF)
    rintro rfl
    rw [hn] at hF; cases hF
  case constFix =>
    intro _ _ _ _ _ _ _ _ _ _ hci hdef hcas hat hax hpre hca hp ht hb hcl' hfv _ o _ _ _ _ _ _ _
    exact .constFix hci hdef hcas hat hax hpre hca hp ht hb hcl' hfv
  case ctor =>
    intro _ _ _ _ _ _ _ as _ hcv hnp hid hle hlen _ ih o _ ho hn hx W he hq
    rw [constF_mkApps]
    refine .ctor hcv hnp hid hle (by simpa using hlen) fun i a a' ha ha' => ?_
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ih i a a₀' ha ha₀' o _ ho hn hx W (spineF he a (mem ha)) (spineQ hq a (mem ha))
  case cases =>
    intro c iv _ _ _ _ _ maj _ pre alts extra _ _ hco hnr hss hid hpre halts _ hbrs hcf _ hlex _
      ihm iha ihe o _ ho hn hx W he hq
    have he' := spineF he
    have hq' := spineQ hq
    rw [constF_mkApps]
    simp only [constF, constFB_eq]
    refine .cases hco hnr hss hid hpre halts (ihm o _ ho hn hx W (he' maj (by simp)) (hq' maj (by simp)))
      (by simp [hbrs]) hcf (fun i cn alt br m h1 h2 h3 h4 => ?_) (by simpa using hlex) (fun i a a' ha ha' => ?_)
    · rw [List.getElem?_map, Option.map_eq_some_iff] at h3
      obtain ⟨br₀, hbr₀, rfl⟩ := h3
      exact iha i cn alt br₀ m h1 h2 hbr₀ h4 o _ ho hn hx W (he' alt (by simp [mem h2])) (hq' alt (by simp [mem h2]))
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihe i a a₀' ha ha₀' o _ ho hn hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
  case casesReduced =>
    intro c iv _ _ _ _ _ alt _ _ maj pre extra _ hco hfe hcs hcv hidx hpre _ hlex _ iha ihe o _ ho hn hx W he hq
    have he' := spineF he
    have hq' := spineQ hq
    rw [constF_mkApps]
    simp only [List.map_append, List.map_replicate, show constF o x .box = .box from rfl]
    refine .casesReduced hco hfe hcs hcv hidx hpre (iha o _ ho hn hx W (he' alt (by simp)) (hq' alt (by simp)))
      (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ihe i a a₀' ha ha₀' o _ ho hn hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
  case eta =>
    intro c _ _ _ _ _ _ _ heta _ ih o _ ho hn hx W he hq
    exact .eta heta (ih o _ ho hn hx W (FVarsIn_etaSpine (hty c) heta (spineF he)) fun c' us' h => ConstAtE_etaSpine heta (hq c' us' h))
  case proj =>
    intro _ _ _ _ _ _ _ _ _ hss hid hS hsort _ ih o _ ho hn hx W he hq
    exact .proj hss hid hS hsort (ih o _ ho hn hx W he hq)
  case litZero => intro _ _ _ _ hid _ _ _ _ _ _ _ _; exact .litZero hid
  case litSucc =>
    intro _ _ _ _ _ _ hid _ ih o _ ho hn hx W _ _
    simp only [constF, constFL]
    exact .litSucc hid (ih o _ ho hn hx W trivial fun _ _ _ => trivial)
  case quotMk =>
    intros; rename_i hcq hk _ hlex _ iha ihe o _ ho hn hx W he hq
    have he' := spineF he
    have hq' := spineQ hq
    rw [constF_mkApps]
    refine .quotMk hcq hk (iha o _ ho hn hx W (he' _ (by simp)) (hq' _ (by simp))) (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ihe i a a₀' ha ha₀' o _ ho hn hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
  case quotLift =>
    intros; rename_i hcq hk _ _ hlex _ ihf ihq ihe o _ ho hn hx W he hq
    have he' := spineF he
    have hq' := spineQ hq
    rw [constF_mkApps, List.map_cons]
    refine .quotLift hcq hk (ihf o _ ho hn hx W (he' _ (by simp)) (hq' _ (by simp)))
      (ihq o _ ho hn hx W (he' _ (by simp)) (hq' _ (by simp))) (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ihe i a a₀' ha ha₀' o _ ho hn hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
  case recLet =>
    intro c rv us minors F' _ _ _ maj maj' ps ms mins is extra mins' is' extra' hcr hF' hps hms
      hmins his hlm _ hli _ _ hle _ ihmin ihis ihmaj ihext o _ ho hn hx W he hq
    have he' := spineF he
    have hq' := spineQ hq
    rw [constF_recLetTerm rv.numMinors hF'.isFix]
    refine .recLet hcr hF' hps hms hmins his (by simpa using hlm) (fun i a a' ha ha' => ?_)
      (by simpa using hli) (fun i a a' ha ha' => ?_) (ihmaj o _ ho hn hx W (he' _ (by simp)) (hq' _ (by simp))) (by simpa using hle)
      (fun i a a' ha ha' => ?_)
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihmin i a a₀' ha ha₀' o _ ho hn hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihis i a a₀' ha ha₀' o _ ho hn hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihext i a a₀' ha ha₀' o _ ho hn hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
  case recFix =>
    intro c rv us minors F' _ _ _ maj maj' ps ms mins is extra ws is' extra' hcr hF' hps hms
      hmins his hlw _ hws hli _ _ hle _ ihmin ihis ihmaj ihext o _ ho hn hx W he hq
    have he' := spineF he
    have hq' := spineQ hq
    obtain ⟨ds, j, hG⟩ := substl_isFix ws.reverse hF'.isFix
    have hG' : constF o x (substl ws.reverse F') = substl ws.reverse F' := by rw [hG]; rfl
    rw [constF_mkApps, hG', List.map_append, List.map_append, List.map_singleton]
    refine .recFix hcr hF' hps hms hmins his hlw (fun i a a' ha ha' => ?_) hws
      (by simpa using hli) (fun i a a' ha ha' => ?_) (ihmaj o _ ho hn hx W (he' _ (by simp)) (hq' _ (by simp))) (by simpa using hle)
      (fun i a a' ha ha' => ?_)
    · have := ihmin i a a' ha ha' none _ (.inl rfl) hn hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
      rwa [constF_none] at this
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihis i a a₀' ha ha₀' o _ ho hn hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihext i a a₀' ha ha₀' o _ ho hn hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
  case mdata => intro _ _ _ _ _ _ _ ih o _ ho hn hx W he hq; exact .mdata (ih o _ ho hn hx W he hq)
  case box =>
    intro _ _ _ _ hb o _ _ _ _ W he _
    obtain ⟨t, ht, hie⟩ := hb
    exact .box ⟨t, TrM.dropF ht W he, hie⟩
  case done => intro _ _ _ _ _ _ ih o _ ho hn hx W he hq; exact .done (ih o _ ho hn hx W he hq)
  case alam =>
    intro _ _ _ _ _ _ _ _ _ _ _ hA hAt _ ih o _ ho hn hx W he hq
    exact .lam (TrM.dropF hA W he.1) hAt (ih o _ ho (pushN hn) (pushX hx) W.pushLam he.2 hq)
  case intro =>
    intro _ _ _ _ _ _ _ _ _ _ _ he' hty' _ ih o _ ho hn hx W he hq
    exact .intro (TrM.dropF he' W he) hty' (ih o _ ho (pushN hn) (pushX hx) W.pushLam ⟨FVarsIn_lift he, trivial⟩
      fun c us h => ⟨ConstAtE_lift (hq c us h), trivial⟩)

end

end EraseProof
