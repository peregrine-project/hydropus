import LcnfProof.Sim.Adequacy

/-!
# Scoping: the translation of well-scoped code has no free variable outside its scope

`scopedC xs c`: every variable that `c` uses is bound in `c` or is in `xs`. `codeTerm_fv`: the
translation of `scopedC xs c` (with no fixpoint variables) has no free variable outside `xs`. For
the root declaration (`xs = []`) its translation has no free variable, so the substitution of the
main theorem leaves it unchanged.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

variable {tc : TravCtx} {pc : PureCtx} {K : Name → Prop} {GD : Name → GlobalDecl → Prop}
  {P0 : Name → Prop} {X : InvX} {fix : Std.HashMap Name FVarId} {xs0 : List FVarId} {ic : Bool}

def argScoped (xs : List FVarId) : Arg .pure → Bool
  | .fvar x => xs.contains x
  | _ => true

def scopedL (xs : List FVarId) : LetValue .pure → Bool
  | .proj _ _ x _ => xs.contains x
  | .const _ _ args _ => args.all (argScoped xs)
  | .fvar f args => xs.contains f && args.all (argScoped xs)
  | _ => true

/-- Every variable that the code uses is bound in it or is in `xs`. -/
def scopedC (xs : List FVarId) : Code .pure → Bool
  | .let d k => scopedL xs d.value && scopedC (d.fvarId :: xs) k
  | .fun d k _ => scopedC (funParams d ++ xs) d.value && scopedC (d.fvarId :: xs) k
  | .jp d k => scopedC (funParams d ++ xs) d.value && scopedC (d.fvarId :: xs) k
  | .jmp j args => xs.contains j && args.all (argScoped xs)
  | .cases c => xs.contains c.discr && c.alts.attach.all fun ⟨alt, _⟩ =>
      scopedC ((altParts alt).1.toList.map (·.fvarId) ++ xs) (altParts alt).2
  | .return x => xs.contains x
  | .unreach _ => true
  | _ => true
termination_by c => sizeOf c
decreasing_by all_goals lcnf_decreasing

/-- No free variable outside `xs`. -/
def FVIn (xs : List FVarId) (t : LBTerm) : Prop := ∀ y, y ∉ xs → hasFVar y t = false

mutual
theorem hasFVar_toBvar (y x : FVarId) : ∀ (t : LBTerm) (d : Nat), (hasFVar y t = false ∨ y = x) →
    hasFVar y (toBvar x d t) = false
  | .box, _, _ => rfl
  | .bvar _, _, _ => rfl
  | .fvar z, d, h => by
    simp only [toBvar]
    split
    · rfl
    · rename_i hz
      simp only [hasFVar] at h ⊢
      rcases h with h | rfl
      · exact h
      · cases hyz : (y == z)
        · rfl
        · rw [fvarId_beq_iff] at hyz; subst hyz
          exact absurd ((fvarId_beq_iff _ _).mpr rfl) hz
  | .lambda na b, d, h => by
    simp only [toBvar, hasFVar]
    exact hasFVar_toBvar y x b _ (by simpa [hasFVar] using h)
  | .letIn na b b', d, h => by
    simp only [toBvar, hasFVar, Bool.or_eq_false_iff]
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    exact ⟨hasFVar_toBvar y x b _ (h.imp And.left id), hasFVar_toBvar y x b' _ (h.imp And.right id)⟩
  | .app u v, d, h => by
    simp only [toBvar, hasFVar, Bool.or_eq_false_iff]
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    exact ⟨hasFVar_toBvar y x u _ (h.imp And.left id), hasFVar_toBvar y x v _ (h.imp And.right id)⟩
  | .const _, _, _ => rfl
  | .construct i c args, d, h => by
    simp only [toBvar, hasFVar]
    exact hasFVarL_toBvar y x args d (by simpa [hasFVar] using h)
  | .case (_, _) c brs, d, h => by
    simp only [toBvar, hasFVar, Bool.or_eq_false_iff]
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    exact ⟨hasFVar_toBvar y x c _ (h.imp And.left id), hasFVarB_toBvar y x brs _ (h.imp And.right id)⟩
  | .proj p c, d, h => by
    simp only [toBvar, hasFVar]
    exact hasFVar_toBvar y x c d (by simpa [hasFVar] using h)
  | .fix defs i, d, h => by
    simp only [toBvar, hasFVar]
    exact hasFVarD_toBvar y x defs _ (by simpa [hasFVar] using h)
  | .prim _, _, _ => rfl
theorem hasFVarL_toBvar (y x : FVarId) : ∀ (as : List LBTerm) (d : Nat),
    (hasFVarL y as = false ∨ y = x) → hasFVarL y (toBvarList x d as) = false
  | [], _, _ => rfl
  | a :: as, d, h => by
    simp only [toBvarList, hasFVarL, Bool.or_eq_false_iff]
    simp only [hasFVarL, Bool.or_eq_false_iff] at h
    exact ⟨hasFVar_toBvar y x a d (h.imp And.left id), hasFVarL_toBvar y x as d (h.imp And.right id)⟩
theorem hasFVarB_toBvar (y x : FVarId) : ∀ (bs : List (List BinderName × LBTerm)) (d : Nat),
    (hasFVarB y bs = false ∨ y = x) → hasFVarB y (toBvarAlts x d bs) = false
  | [], _, _ => rfl
  | (ns, b) :: bs, d, h => by
    simp only [toBvarAlts, hasFVarB, Bool.or_eq_false_iff]
    simp only [hasFVarB, Bool.or_eq_false_iff] at h
    exact ⟨hasFVar_toBvar y x b _ (h.imp And.left id), hasFVarB_toBvar y x bs d (h.imp And.right id)⟩
theorem hasFVarD_toBvar (y x : FVarId) : ∀ (ds : List (@FixDef LBTerm)) (d : Nat),
    (hasFVarD y ds = false ∨ y = x) → hasFVarD y (toBvarDefs x d ds) = false
  | [], _, _ => rfl
  | ⟨nm, b, r⟩ :: ds, d, h => by
    simp only [toBvarDefs, hasFVarD, Bool.or_eq_false_iff]
    simp only [hasFVarD, Bool.or_eq_false_iff] at h
    exact ⟨hasFVar_toBvar y x b d (h.imp And.left id), hasFVarD_toBvar y x ds d (h.imp And.right id)⟩
end

theorem FVIn.toBvar {xs : List FVarId} {x : FVarId} {t : LBTerm} (h : FVIn (x :: xs) t) (d : Nat) :
    FVIn xs (toBvar x d t) := by
  intro y hy
  by_cases hyx : y = x
  · exact hasFVar_toBvar y x t d (.inr hyx)
  · exact hasFVar_toBvar y x t d (.inl (h y (by simp [hyx, hy])))

theorem FVIn.mkApps {xs : List FVarId} {f : LBTerm} {as : List LBTerm} (hf : FVIn xs f)
    (has : ∀ a ∈ as, FVIn xs a) : FVIn xs (EraseProof.mkApps f as) :=
  fun y hy => (hasFVar_mkApps y f as).mpr ⟨hf y hy, fun a ha => has a ha y hy⟩

theorem argT_fv {xs : List FVarId} {a : Arg .pure} (h : argScoped xs a = true) : FVIn xs (argT a) := by
  intro y hy
  cases a with
  | fvar x =>
    simp only [argScoped, List.contains_iff_mem] at h
    simp only [argT, hasFVar]
    cases hyx : (y == x)
    · rfl
    · rw [fvarId_beq_iff] at hyx; subst hyx; exact absurd h hy
  | _ => rfl

theorem argsT_fv {xs : List FVarId} {args : Array (Arg .pure)} (h : args.all (argScoped xs) = true) :
    ∀ a ∈ argsT args, FVIn xs a := by
  intro a ha
  simp only [argsT, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact argT_fv (Array.all_eq_true_iff_forall_mem.mp h b (by simpa using hb))

theorem fvar_fv {xs : List FVarId} {x : FVarId} (h : xs.contains x = true) : FVIn xs (.fvar x) := by
  intro y hy
  simp only [hasFVar]
  cases hyx : (y == x)
  · rfl
  · rw [fvarId_beq_iff] at hyx; subst hyx; exact absurd (by simpa using h) hy

theorem natTerm_fv {xs : List FVarId} {n : Nat} : FVIn xs (natTerm n) := fun y _ => noFV_natTerm n y

theorem NatLitT.fv {Γ : Ctx} {xs : List FVarId} (hH : ∀ c h, Γ.H c h → FVIn xs h) {n : Nat} {t : LBTerm} (h : NatLitT Γ n t) : FVIn xs t := by
  induction h with
  | small => exact natTerm_fv
  | split ha hs _ ih =>
    intro y hy
    simp only [hasFVar, Bool.or_eq_false_iff]
    exact ⟨⟨hH _ _ ha y hy, ⟨hH _ _ hs y hy, ih y hy⟩, natTerm_fv y hy⟩, natTerm_fv y hy⟩

theorem TrLetX.fv {Γ : Ctx} {Xc : Name → Prop} {xs : List FVarId} (hH : ∀ c h, Γ.H c h → FVIn xs h)
    {v : LetValue .pure} {t : LBTerm} (h : TrLetX Γ Xc v t) (hs : scopedL xs v = true) : FVIn xs t := by
  cases h with
  | natLit h => exact NatLitT.fv hH h
  | strLit | erased => exact fun _ _ => rfl
  | zero => exact natTerm_fv
  | proj => intro y hy; exact fvar_fv (by simpa [scopedL] using hs) y hy
  | ctor | ctorX => exact FVIn.mkApps (fun _ _ => rfl) (argsT_fv (by simpa [scopedL] using hs))
  | succ hh =>
    intro y hy
    simp only [hasFVar, Bool.or_eq_false_iff]
    refine ⟨⟨hH _ _ hh y hy, argT_fv ?_ y hy⟩, natTerm_fv y hy⟩
    simpa [scopedL] using hs
  | global _ _ hh => exact FVIn.mkApps (hH _ _ hh) (argsT_fv (by simpa [scopedL] using hs))
  | fvar =>
    simp only [scopedL, Bool.and_eq_true] at hs
    exact FVIn.mkApps (fvar_fv hs.1) (argsT_fv hs.2)

theorem Lams.fv {ps : List FVarId} {t u : LBTerm} (h : Lams ps t u) {xs : List FVarId}
    (ht : FVIn (ps ++ xs) t) : FVIn xs u := by
  induction h generalizing xs with
  | nil => simpa using ht
  | @cons ps t u p na _ ih =>
    intro y hy
    simp only [hasFVar]
    refine FVIn.toBvar (ih (xs := p :: xs) (fun z hz => ht z (fun hc => hz ?_))) 0 y hy
    simp only [List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with (rfl | h) | h
    · exact .inr (.inl rfl)
    · exact .inl h
    · exact .inr (.inr h)

theorem alt_scoped {xs : List FVarId} {c : Cases .pure} {a : Alt .pure} (ha : a ∈ c.alts)
    (hs : scopedC xs (.cases c) = true) :
    xs.contains c.discr = true ∧
      scopedC ((altParts a).1.toList.map (·.fvarId) ++ xs) (altParts a).2 = true := by
  simp only [scopedC, Bool.and_eq_true] at hs
  refine ⟨hs.1, ?_⟩
  have := Array.all_eq_true_iff_forall_mem.mp hs.2 ⟨a, ha⟩ (Array.mem_attach _ _)
  simpa using this

/-- The free-variable statement for code of size below `n`. -/
def CodeFV (tc : TravCtx) (pc : PureCtx) (K : Name → Prop) (GD : Name → GlobalDecl → Prop)
    (P0 : Name → Prop) (X : InvX) (fix : Std.HashMap Name FVarId) (xs0 : List FVarId) (n : Nat)
    (ic : Bool := false) : Prop :=
  ∀ c : Code .pure, sizeOf c < n → codeOk c = true → codeWf (findConst pc.decls) c ic = true →
    ∀ xs, (∀ y ∈ xs0, y ∈ xs) → scopedC xs c = true → ∀ s t s', Inv (findConst pc.decls) K GD P0 X s →
      Runs tc pc (codeTerm fix c) s t s' → FVIn xs t

theorem withValue_fv {Γ : Ctx} {Xc : Name → Prop} (H : HypsX tc pc Γ Xc fix K ic) {c : Cases .pure}
    (ih : CodeFV tc pc K GD P0 X fix xs0 (sizeOf (Code.cases c)) ic)
    (hok : codeOk (.cases c) = true) (hwf : codeWf (findConst pc.decls) (.cases c) ic = true)
    {xs : List FVarId} (hxs : ∀ y ∈ xs0, y ∈ xs) (hs : scopedC xs (.cases c) = true)
    {n : Name} (hn : ctorFields (findConst pc.decls) n ≤ 1) {val : LBTerm} (hval : FVIn xs val)
    (hX : X.decls = pc.decls) {s t s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (withValue fix c (FromLCNF.altFor c n) val : EraseT LcnfPureM LBTerm) s t s') :
    FVIn xs t := by
  unfold withValue at hr
  split at hr
  · rename_i a ha hf
    obtain ⟨hok', hwf', halt, hsz⟩ := alt_mem_facts ha hok hwf
    have hps : (altParts a).1.size = ctorFields (findConst pc.decls) n ∨ (altParts a).1.size = 0 := by
      rcases altFor_shape hf with ⟨ps, code, h', rfl⟩ | ⟨code, rfl⟩
      · simp only [altWf, Bool.and_eq_true, beq_iff_eq] at halt
        exact .inl halt.2
      · exact .inr rfl
    obtain ⟨-, hsa⟩ := alt_scoped ha hs
    dsimp only at hr
    split at hr
    · rename_i hp1
      obtain ⟨b, s1, h1, k1⟩ := hr.bind
      obtain ⟨rfl, rfl⟩ := k1.pure
      have hps : (altParts a).1.toList.map (·.fvarId) = [(altParts a).1[0].fvarId] := by
        apply List.ext_getElem (by simp [hp1])
        intro i h1 h2; simp at h2; subst h2; simp
      rw [hps] at hsa
      have hb := ih _ hsz hok' hwf' _ (fun y hy => List.mem_append_right _ (hxs y hy)) hsa _ _ _ hI h1
      intro y hy
      simp only [hasFVar, Bool.or_eq_false_iff]
      exact ⟨hval y hy, FVIn.toBvar hb 0 y hy⟩
    · rename_i hp1
      have h0 : (altParts a).1.size = 0 := by omega
      rw [Array.size_eq_zero_iff.mp h0] at hsa
      exact ih _ hsz hok' hwf' _ hxs (by simpa using hsa) _ _ _ hI hr
  · obtain ⟨rfl, rfl⟩ := hr.pure
    exact fun _ _ => rfl

theorem boxLets_fv {xs : List FVarId} : ∀ (ps : List FVarId) {t : LBTerm}, FVIn (ps ++ xs) t →
    FVIn xs (boxLets ps t)
  | [], t, h => by simpa [boxLets] using h
  | p :: ps, t, h => by
    have ih := boxLets_fv (xs := p :: xs) ps (t := t) (fun z hz => h z (fun hc => hz (by
      simp only [List.mem_append, List.mem_cons] at hc ⊢
      rcases hc with (rfl | h) | h
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h))))
    intro y hy
    simp only [boxLets, List.foldr_cons, hasFVar, Bool.false_or]
    exact FVIn.toBvar ih 0 y hy

theorem brBody_fv {xs : List FVarId} (ps : List FVarId) {t : LBTerm} (h : FVIn (ps ++ xs) t) :
    FVIn xs (brBody ps t) := by
  unfold brBody
  have h' : FVIn (ps.reverse ++ xs) t := fun y hy => h y (by simpa using hy)
  generalize ps.reverse = qs at h'
  suffices ∀ (qs : List FVarId) k t, FVIn (qs ++ xs) t →
      FVIn xs ((qs.zipIdx k).foldl (fun b (p, i) => toBvar p i b) t) from this qs 0 t h'
  intro qs
  induction qs with
  | nil => intro k t h; simpa using h
  | cons q qs ih =>
    intro k t h
    simp only [List.zipIdx_cons, List.foldl_cons]
    refine ih _ _ (FVIn.toBvar (x := q) (fun z hz => h z (fun hc => hz ?_)) _)
    simp only [List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem fvarB_of {y : FVarId} : ∀ (l : List (List BinderName × LBTerm)),
    (∀ x ∈ l, hasFVar y x.2 = false) → hasFVarB y l = false
  | [], _ => rfl
  | (ns, b) :: l, h => by
    simp only [hasFVarB, Bool.or_eq_false_iff]
    exact ⟨h _ (.head _), fvarB_of l (fun x hx => h x (.tail _ hx))⟩

theorem casesTerm_fv {Γ : Ctx} {Xc : Name → Prop} (H : HypsX tc pc Γ Xc fix K ic) (hHnf : ∀ c h, Γ.H c h → FVIn xs0 h)
    (hG : GDx pc Xc GD) (hM : MetX pc Xc X)
    {c : Cases .pure} (ih : CodeFV tc pc K GD P0 X fix xs0 (sizeOf (Code.cases c)) ic)
    (hok : codeOk (.cases c) = true) (hwf : codeWf (findConst pc.decls) (.cases c) ic = true)
    {xs : List FVarId} (hxs : ∀ y ∈ xs0, y ∈ xs) (hs : scopedC xs (.cases c) = true)
    (hX : X.decls = pc.decls) {s t s'} (hI : Inv (findConst pc.decls) K GD P0 X s)
    (hr : Runs tc pc (casesTerm fix c : EraseT LcnfPureM LBTerm) s t s') : FVIn xs t := by
  have hdis : FVIn xs (.fvar c.discr) := by
    simp only [scopedC, Bool.and_eq_true] at hs; exact fvar_fv hs.1
  unfold casesTerm at hr
  obtain ⟨ind, s1, h1, k1⟩ := hr.bind
  obtain ⟨hind, rfl⟩ := h1.inductInfo
  obtain ⟨b2, s2, h2, k2⟩ := k1.bind
  obtain ⟨hb2, rfl⟩ := h2.read
  rw [hb2, H.cfg] at k2
  dsimp only at k2
  have hcw := hwf
  simp only [codeWf, casesWf, Bool.and_eq_true, bne_iff_ne, ne_eq] at hcw
  obtain ⟨⟨⟨hnotInt, halts⟩, hprop⟩, -⟩ := hcw
  have hA := codeTerm_specX (GD := GD) (P0 := P0) H.allC hG
  split at k2
  · -- `cases` on `Nat`
    obtain ⟨z, hz, -, -, hz0⟩ := H.env.natZero
    obtain ⟨sc, hsc, -, -, hs1⟩ := H.env.natSucc
    have hz1 : ctorFields (findConst pc.decls) ``Nat.zero ≤ 1 := by simp [ctorFields, hz, hz0]
    have hs1' : ctorFields (findConst pc.decls) ``Nat.succ ≤ 1 := by simp [ctorFields, hsc, hs1]
    obtain ⟨tz, s3, h3, k3⟩ := k2.bind
    have htz := withValue_fv H ih hok hwf hxs hs hz1 (fun _ _ => rfl) hX hI h3
    have hI3 := (withValue_specX (hA _) hok hwf hz1 hX hM (fun _ _ _ _ _ _ _ => trivial) hI h3).1
    obtain ⟨hsub, s4, h4, k4⟩ := k3.bind
    obtain ⟨rfl, hsubH⟩ := knOf_head H (H.env.builtinNotCtor _ (by simp [builtinNames])) hI3 h4
    obtain ⟨one, s5, h5, k5⟩ := k4.bind
    obtain ⟨rfl, -, rfl⟩ := primInt_spec h5
    obtain ⟨ts, s6, h6, k6⟩ := k5.bind
    have hval : FVIn xs (.app (.app hsub (.fvar c.discr)) (natTerm 1)) := fun y hy => by
      simp only [hasFVar, Bool.or_eq_false_iff]
      exact ⟨⟨hHnf _ _ hsubH y (fun h' => hy (hxs _ h')), hdis y hy⟩, rfl⟩
    have hts := withValue_fv H ih hok hwf hxs hs hs1' hval hX hI3 h6
    have hI6 := (withValue_specX (hA _) hok hwf hs1' hX hM (fun _ _ _ _ _ _ _ => trivial) hI3 h6).1
    obtain ⟨hbeq, s7, h7, k7⟩ := k6.bind
    obtain ⟨rfl, hbeqH⟩ := knOf_head H (H.env.builtinNotCtor _ (by simp [builtinNames])) hI6 h7
    obtain ⟨zero, s8, h8, k8⟩ := k7.bind
    obtain ⟨rfl, -, rfl⟩ := primInt_spec h8
    obtain ⟨bid, s9, h9, k9⟩ := k8.bind
    obtain ⟨hI9, rfl, -⟩ := boolId_specX H hX hG hM hI6 h9
    obtain ⟨rfl, rfl⟩ := k9.pure
    intro y hy
    simp only [hasFVar, hasFVarB, Bool.or_eq_false_iff]
    exact ⟨⟨⟨hHnf _ _ hbeqH y (fun h' => hy (hxs _ h')), hdis y hy⟩, rfl⟩, hts y hy, htz y hy,
      trivial⟩
  split at k2
  · rename_i hint
    exact absurd hnotInt (by simp_all)
  split at k2
  · -- `cases` on a proposition-like inductive
    split at k2
    · rename_i a ha hf
      obtain ⟨hok', hwf', -, hsz⟩ := alt_mem_facts ha hok hwf
      obtain ⟨-, hsa⟩ := alt_scoped ha hs
      obtain ⟨tb, s3, h3, k3⟩ := k2.bind
      have htb := ih _ hsz hok' hwf' _ (fun y hy => List.mem_append_right _ (hxs y hy)) hsa _ _ _ hI h3
      obtain ⟨rfl, rfl⟩ := k3.pure
      rw [foldr_boxLets]
      exact boxLets_fv _ htb
    · obtain ⟨b, s3, h3, k3⟩ := k2.bind
      obtain ⟨rfl, rfl⟩ := h3.pure
      obtain ⟨rfl, rfl⟩ := k3.pure
      exact fun _ _ => rfl
  -- `cases` on another inductive
  have hindn : ind.name = c.typeName := findConst_name hind
  have hiv : findConst pc.decls ind.name = some (.inductInfo ind) := by
    rw [hindn]; exact hind
  obtain ⟨⟨indid, masks⟩, s3, h3, k3⟩ := k2.bind
  obtain ⟨hI3, hid, hms, -⟩ := register_spec rfl hX H.env.blocks (by rw [H.cfg]) (by rw [H.cfg]) hM.xa H.env.ctorsF (xK_of H.env H.keyC hG hM) ind hiv hI h3
  rw [hindn] at hid hms
  simp only [masksOf, hind, Option.some.injEq] at hms
  subst hms
  dsimp only at k3
  obtain ⟨st, s4, h4, k4⟩ := k3.bind
  obtain ⟨rfl, rfl⟩ := k4.pure
  let F := findConst pc.decls
  let maskOf := fun c => Array.replicate (ctorFields F c) ConstructorArgRelevance.keep
  have hfin := Runs.forIn_list _ (fun (l : List Name)
      (b : Array (List BinderName × LBTerm) × List ConstructorArgMask) s =>
      Inv F K GD P0 X s ∧ b.2 = l.map maskOf ∧ ∀ br ∈ b.1.toList, FVIn xs br.2) ?_ _ _ _ _ _
      ⟨hI3, rfl, fun br h => by simp at h⟩ h4
  · obtain ⟨-, -, hbr⟩ := hfin
    intro y hy
    simp only [hasFVar, Bool.or_eq_false_iff]
    exact ⟨hdis y hy, fvarB_of _ (fun x hx => hbr x hx y hy)⟩
  · rintro a l ⟨acc, st⟩ s0 r s0' ⟨hI0, hst, hbr⟩ hstep
    dsimp only at hst hbr
    subst hst
    suffices hB : Runs tc pc (match FromLCNF.altFor c a with
        | none => do
          let branch ← pure (List.replicate (Array.count ConstructorArgRelevance.keep (maskOf a))
            BinderName.anon, LBTerm.box)
          pure (ForInStep.yield (acc.push branch, l.map maskOf))
        | some ⟨alt, _h⟩ =>
          if (altParts alt).fst.isEmpty = true then do
            let __do_lift ← codeTerm fix (altParts alt).snd
            let branch ← pure (List.replicate (Array.count ConstructorArgRelevance.keep (maskOf a))
              BinderName.anon, __do_lift)
            pure (ForInStep.yield (acc.push branch, l.map maskOf))
          else do
            let body ← codeTerm fix (altParts alt).snd
            let branch ←
              pure
                  (List.map (fun x => binder x.binderName) (filter (maskOf a) (altParts alt).fst).toList,
                    List.foldl (fun b x => toBvar x.fst.fvarId x.snd b)
                      (Array.foldr
                        (fun x b =>
                          if (x.snd == ConstructorArgRelevance.erase) = true then
                            LBTerm.letIn BinderName.anon LBTerm.box (abstract x.fst.fvarId b)
                          else b)
                        body ((altParts alt).fst.zip (maskOf a)))
                      (filter (maskOf a) (altParts alt).fst).toList.reverse.zipIdx)
            pure (ForInStep.yield (acc.push branch, l.map maskOf))) s0 r s0' →
        ∃ br b', r = .yield b' ∧ b'.2 = l.map maskOf ∧ b'.1 = acc.push br ∧ Inv F K GD P0 X s0' ∧
          FVIn xs br.2 by
      obtain ⟨br, ⟨acc', st'⟩, rfl, hst', hacc', hI', hbr'⟩ := hB hstep
      dsimp only at hst' hacc'
      subst hst' hacc'
      refine ⟨_, rfl, hI', rfl, fun x hx => ?_⟩
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hbr x hx
      · exact hbr'
    intro h
    split at h
    · obtain ⟨br, s5, h5, k5⟩ := h.bind
      obtain ⟨rfl, rfl⟩ := h5.pure
      obtain ⟨rfl, rfl⟩ := k5.pure
      exact ⟨_, _, rfl, rfl, rfl, hI0, fun _ _ => rfl⟩
    · rename_i alt ha hf
      obtain ⟨hok', hwf', halt, hsz⟩ := alt_mem_facts ha hok hwf
      obtain ⟨-, hsa⟩ := alt_scoped ha hs
      split at h
      · rename_i hemp
        obtain ⟨tb, s5, h5, k5⟩ := h.bind
        have hI5 := (hA _ _ hsz hok' hwf' (fun _ _ _ _ => trivial) _ _ _ _ hX hM hI0 h5).1
        have hps : (altParts alt).1 = #[] := Array.isEmpty_iff.mp (by simpa using hemp)
        rw [hps] at hsa
        have htb := ih _ hsz hok' hwf' _ hxs (by simpa using hsa) _ _ _ hI0 h5
        obtain ⟨br, s6, h6, k6⟩ := k5.bind
        obtain ⟨rfl, rfl⟩ := h6.pure
        obtain ⟨rfl, rfl⟩ := k6.pure
        exact ⟨_, _, rfl, rfl, rfl, hI5, htb⟩
      · rename_i hne
        obtain ⟨tb, s5, h5, k5⟩ := h.bind
        have hI5 := (hA _ _ hsz hok' hwf' (fun _ _ _ _ => trivial) _ _ _ _ hX hM hI0 h5).1
        have htb := ih _ hsz hok' hwf' _ (fun y hy => List.mem_append_right _ (hxs y hy)) hsa _ _ _
          hI0 h5
        obtain ⟨br, s6, h6, k6⟩ := k5.bind
        obtain ⟨rfl, rfl⟩ := h6.pure
        obtain ⟨rfl, rfl⟩ := k6.pure
        refine ⟨_, _, rfl, rfl, rfl, hI5, ?_⟩
        have hsz' : (altParts alt).1.size = ctorFields F a := by
          rcases altFor_shape hf with ⟨ps, code, h', rfl⟩ | ⟨code, rfl⟩
          · simp only [altWf, Bool.and_eq_true, beq_iff_eq] at halt
            exact halt.2
          · simp [altParts] at hne
        simp only [maskOf]
        rw [foldr_keep, filter_keep _ _ (by omega), brBody_params]
        exact brBody_fv _ htb

theorem codeTerm_fvX {Γ : Ctx} {Xc : Name → Prop} (H : HypsX tc pc Γ Xc fix K ic)
    (hHnf : ∀ c h, Γ.H c h → FVIn xs0 h) (hG : GDx pc Xc GD) (hM : MetX pc Xc X)
    (hX : X.decls = pc.decls) : ∀ n, CodeFV tc pc K GD P0 X fix xs0 n ic := by
  intro n
  induction n with
  | zero => intro c h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro c hsz hok hwf xs hxs hs s t s' hI hr
    have hA := codeTerm_specX (GD := GD) (P0 := P0) H.allC hG
    cases c with
    | «let» d k =>
      simp only [codeTerm] at hr
      simp only [codeOk, Bool.and_eq_true] at hok
      simp only [codeWf, Bool.and_eq_true] at hwf
      simp only [scopedC, Bool.and_eq_true] at hs
      obtain ⟨tv, s1, h1, k1⟩ := hr.bind
      obtain ⟨hI1, htv, -⟩ := letValueTerm_specX (Γ := Γ.allC) H.env H.F H.cfg H.headC H.headF H.keyC hwf.1 hok.1 hX hG hM
        (fun _ _ _ _ => trivial) hI h1
      obtain ⟨tk, s2, h2, k2⟩ := k1.bind
      have hk : sizeOf k < n := by simp at hsz; omega
      have htk := ih k hk hok.2 hwf.2 _ (fun y hy => .tail _ (hxs y hy)) hs.2 _ _ _ hI1 h2
      obtain ⟨rfl, rfl⟩ := k2.pure
      intro y hy
      simp only [hasFVar, Bool.or_eq_false_iff]
      exact ⟨TrLetX.fv (Γ := Γ.allC) (fun c h hh y hy => hHnf c h hh y (fun h' => hy (hxs _ h'))) htv hs.1 y hy,
        FVIn.toBvar htk 0 y hy⟩
    | «fun» d k h =>
      simp only [codeTerm, funTerm] at hr
      simp only [codeOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
      simp only [codeWf, Bool.and_eq_true] at hwf
      simp only [scopedC, Bool.and_eq_true] at hs
      obtain ⟨tb, s1, h1, k1⟩ := hr.bind
      have hd : sizeOf d.value < n := by
        have := sizeOf_funDecl_value d; simp at hsz; omega
      have htb := ih _ hd hok.1.2 hwf.1 _ (fun y hy => List.mem_append_right _ (hxs y hy)) hs.1 _ _ _
        hI h1
      have hI1 := (hA _ _ hd hok.1.2 hwf.1 (fun _ _ _ _ => trivial) _ _ _ _ hX hM hI h1).1
      obtain ⟨tk, s2, h2, k2⟩ := k1.bind
      have hk : sizeOf k < n := by simp at hsz; omega
      have htk := ih k hk hok.2 hwf.2 _ (fun y hy => .tail _ (hxs y hy)) hs.2 _ _ _ hI1 h2
      obtain ⟨rfl, rfl⟩ := k2.pure
      rw [if_neg (by simpa using hok.1.1)]
      intro y hy
      simp only [hasFVar, Bool.or_eq_false_iff]
      exact ⟨Lams.fv (lambdas_Lams _ _) htb y hy, FVIn.toBvar htk 0 y hy⟩
    | jp d k =>
      simp only [codeTerm, funTerm] at hr
      simp only [codeOk, Bool.and_eq_true] at hok
      simp only [codeWf, Bool.and_eq_true] at hwf
      simp only [scopedC, Bool.and_eq_true] at hs
      obtain ⟨tb, s1, h1, k1⟩ := hr.bind
      have hd : sizeOf d.value < n := by
        have := sizeOf_funDecl_value d; simp at hsz; omega
      have htb := ih _ hd hok.1 hwf.1 _ (fun y hy => List.mem_append_right _ (hxs y hy)) hs.1 _ _ _
        hI h1
      have hI1 := (hA _ _ hd hok.1 hwf.1 (fun _ _ _ _ => trivial) _ _ _ _ hX hM hI h1).1
      obtain ⟨tk, s2, h2, k2⟩ := k1.bind
      have hk : sizeOf k < n := by simp at hsz; omega
      have htk := ih k hk hok.2 hwf.2 _ (fun y hy => .tail _ (hxs y hy)) hs.2 _ _ _ hI1 h2
      obtain ⟨rfl, rfl⟩ := k2.pure
      intro y hy
      simp only [hasFVar, Bool.or_eq_false_iff]
      refine ⟨?_, FVIn.toBvar htk 0 y hy⟩
      by_cases hp : d.params.isEmpty
      · rw [if_pos hp]
        have : funParams d = [] := by simpa [funParams] using hp
        rw [this] at htb
        exact htb y hy
      · rw [if_neg hp]
        exact Lams.fv (lambdas_Lams _ _) htb y hy
    | jmp j args =>
      simp only [codeTerm] at hr
      simp only [scopedC, Bool.and_eq_true] at hs
      obtain ⟨rfl, rfl⟩ := hr.pure
      by_cases ha : args.isEmpty
      · rw [if_pos ha]
        intro y hy
        simp only [hasFVar, Bool.or_eq_false_iff]
        exact ⟨fvar_fv hs.1 y hy, trivial⟩
      · rw [if_neg ha, mkApps_eq, map_argTerm]
        exact FVIn.mkApps (fvar_fv hs.1) (argsT_fv hs.2)
    | cases cs =>
      simp only [codeTerm] at hr
      exact casesTerm_fv H hHnf hG hM (fun c' h' => ih c' (by omega)) hok hwf hxs hs hX hI hr
    | «return» x =>
      simp only [codeTerm] at hr
      obtain ⟨rfl, rfl⟩ := hr.pure
      exact fvar_fv (by simpa [scopedC] using hs)
    | unreach ty =>
      simp only [codeTerm] at hr
      obtain ⟨rfl, rfl⟩ := hr.pure
      exact fun _ _ => rfl
    | _ => contradiction

/-- `TrLetX.fv` without extern constructors. -/
theorem TrLet.fv {Γ : Ctx} {xs : List FVarId} (hH : ∀ c h, Γ.H c h → FVIn xs h)
    {v : LetValue .pure} {t : LBTerm} (h : TrLet Γ v t) (hs : scopedL xs v = true) : FVIn xs t :=
  TrLetX.fv hH h hs

/-- `codeTerm_fvX` without extern constructors. -/
theorem codeTerm_fv {Γ : Ctx} (H : Hyps tc pc Γ fix K ic) (hHnf : ∀ c h, Γ.H c h → FVIn xs0 h)
    (hX : X.decls = pc.decls) (hxa : ∀ c, X.xa c → ExtC pc c) :
    ∀ n, CodeFV tc pc K GD P0 X fix xs0 n ic :=
  codeTerm_fvX H hHnf gdx_noX (metX_noX hxa) hX

end LcnfProof.Sim.Adequacy
