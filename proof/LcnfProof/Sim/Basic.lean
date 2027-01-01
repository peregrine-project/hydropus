import LcnfProof.Sim.Statement

/-!
# Basic facts for the simulation

Closedness of the translation (`TrCodeX.closed`), the β and ζ steps on translated terms
(`csubst_subst_toBvar`), values are closed (`VX.closed`) and evaluate to themselves (`VX.eval`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.Sim

theorem mkApps_append (f : LBTerm) (as bs : List LBTerm) :
    mkApps f (as ++ bs) = mkApps (mkApps f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem mkApps_snoc (f : LBTerm) (as : List LBTerm) (b : LBTerm) :
    mkApps f (as ++ [b]) = .app (mkApps f as) b := mkApps_append f as [b]

theorem subst_mkApps (g : FVarId → LBTerm) (f : LBTerm) (as : List LBTerm) :
    subst g (mkApps f as) = mkApps (subst g f) (as.map (subst g)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem closedn_mkApps (k : Nat) (f : LBTerm) (as : List LBTerm) :
    closedn k (mkApps f as) = true ↔ closedn k f = true ∧ ∀ a ∈ as, closedn k a = true := by
  induction as generalizing f with
  | nil => simp [mkApps]
  | cons a as ih =>
    simp only [mkApps, ih, closedn, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem hasFVar_mkApps (y : FVarId) (f : LBTerm) (as : List LBTerm) :
    hasFVar y (mkApps f as) = false ↔ hasFVar y f = false ∧ ∀ a ∈ as, hasFVar y a = false := by
  induction as generalizing f with
  | nil => simp [mkApps]
  | cons a as ih =>
    simp only [mkApps, ih, hasFVar, Bool.or_eq_false_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

mutual
theorem closedn_toBvar (x : FVarId) : ∀ (t : LBTerm) (k j : Nat), closedn k t = true → j ≤ k →
    closedn (k + 1) (toBvar x j t) = true
  | .box, _, _, _, _ => rfl
  | .bvar m, k, j, h, _ => by simp only [closedn, decide_eq_true_eq, toBvar] at h ⊢; omega
  | .fvar y, k, j, _, hj => by
    simp only [toBvar]; split <;> simp [closedn] <;> omega
  | .lambda _ b, k, j, h, hj => closedn_toBvar x b (k + 1) (j + 1) h (by omega)
  | .letIn _ b b', k, j, h, hj => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [toBvar, closedn, Bool.and_eq_true]
    exact ⟨closedn_toBvar x b k j h.1 hj, closedn_toBvar x b' (k + 1) (j + 1) h.2 (by omega)⟩
  | .app u v, k, j, h, hj => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [toBvar, closedn, Bool.and_eq_true]
    exact ⟨closedn_toBvar x u k j h.1 hj, closedn_toBvar x v k j h.2 hj⟩
  | .const _, _, _, _, _ => rfl
  | .construct _ _ args, k, j, h, hj => closednL_toBvar x args k j h hj
  | .case (_, _) c brs, k, j, h, hj => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [toBvar, closedn, Bool.and_eq_true]
    exact ⟨closedn_toBvar x c k j h.1 hj, closednB_toBvar x brs k j h.2 hj⟩
  | .proj _ c, k, j, h, hj => closedn_toBvar x c k j h hj
  | .fix defs _, k, j, h, hj => by
    simp only [closedn] at h
    simp only [toBvar, closedn, length_toBvarDefs]
    have := closednD_toBvar x defs (k + defs.length) (j + defs.length) h (by omega)
    rwa [show k + defs.length + 1 = k + 1 + defs.length by omega] at this
  | .prim _, _, _, _, _ => rfl
theorem closednL_toBvar (x : FVarId) : ∀ (as : List LBTerm) (k j : Nat), closednL k as = true →
    j ≤ k → closednL (k + 1) (toBvarList x j as) = true
  | [], _, _, _, _ => rfl
  | a :: as, k, j, h, hj => by
    simp only [closednL, Bool.and_eq_true] at h
    simp only [toBvarList, closednL, Bool.and_eq_true]
    exact ⟨closedn_toBvar x a k j h.1 hj, closednL_toBvar x as k j h.2 hj⟩
theorem closednB_toBvar (x : FVarId) : ∀ (bs : List (List BinderName × LBTerm)) (k j : Nat),
    closednB k bs = true → j ≤ k → closednB (k + 1) (toBvarAlts x j bs) = true
  | [], _, _, _, _ => rfl
  | (ns, b) :: bs, k, j, h, hj => by
    simp only [closednB, Bool.and_eq_true] at h
    simp only [toBvarAlts, closednB, Bool.and_eq_true]
    have := closedn_toBvar x b (k + ns.length) (j + ns.length) h.1 (by omega)
    exact ⟨by rwa [show k + ns.length + 1 = k + 1 + ns.length by omega] at this,
      closednB_toBvar x bs k j h.2 hj⟩
theorem closednD_toBvar (x : FVarId) : ∀ (ds : List (@FixDef LBTerm)) (k j : Nat),
    closednD k ds = true → j ≤ k → closednD (k + 1) (toBvarDefs x j ds) = true
  | [], _, _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, j, h, hj => by
    simp only [closednD, Bool.and_eq_true] at h
    simp only [toBvarDefs, closednD, Bool.and_eq_true]
    exact ⟨closedn_toBvar x b k j h.1 hj, closednD_toBvar x ds k j h.2 hj⟩
end

theorem Lams.closed {ps : List FVarId} {t u : LBTerm} (h : Lams ps t u) (ht : closedn 0 t = true) :
    closedn 0 u = true := by
  induction h with
  | nil => exact ht
  | cons _ ih => exact closedn_toBvar _ _ 0 0 (ih ht) (Nat.le_refl _)

theorem Lams.lambda {ps : List FVarId} {t u : LBTerm} (h : Lams ps t u) (hps : ps ≠ []) :
    ∃ na b, u = .lambda na b := by
  cases h with
  | nil => exact absurd rfl hps
  | cons _ => exact ⟨_, _, rfl⟩

theorem brBody_closed (ps : List FVarId) (t : LBTerm) (ht : closedn 0 t = true) :
    closedn ps.length (brBody ps t) = true := by
  unfold brBody
  rw [← List.length_reverse]
  generalize ps.reverse = qs
  suffices ∀ (qs : List FVarId) (k : Nat) (t : LBTerm), closedn k t = true →
      closedn (k + qs.length) ((qs.zipIdx k).foldl (fun b (p, i) => toBvar p i b) t) = true by
    simpa using this qs 0 t ht
  intro qs
  induction qs with
  | nil => intro k t h; simpa using h
  | cons q qs ih =>
    intro k t h
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
    rw [show k + (qs.length + 1) = k + 1 + qs.length by omega]
    exact ih (k + 1) _ (closedn_toBvar q t k k h (Nat.le_refl _))

theorem boxLets_closed (ps : List FVarId) (t : LBTerm) (ht : closedn 0 t = true) :
    closedn 0 (boxLets ps t) = true := by
  induction ps with
  | nil => exact ht
  | cons p ps ih =>
    simp only [boxLets, List.foldr_cons] at ih ⊢
    simp only [closedn, Bool.true_and]
    exact closedn_toBvar p _ 0 0 ih (Nat.le_refl _)

theorem argT_closed (a : Arg .pure) : closedn 0 (argT a) = true := by
  cases a <;> rfl

theorem closedn_natTerm (k n : Nat) : closedn k (natTerm n) = true := by unfold natTerm; split <;> rfl

theorem noFV_natTerm (n : Nat) : NoFV (natTerm n) := by unfold natTerm; split <;> exact fun _ => rfl

theorem subst_natTerm (g : FVarId → LBTerm) (k : Nat) : subst g (natTerm k) = natTerm k := by unfold natTerm; split <;> rfl

theorem NatLitT.closed {Γ : Ctx} (hH : ∀ c h, Γ.H c h → closedn 0 h = true) {n : Nat} {t : LBTerm} (h : NatLitT Γ n t) : closedn 0 t = true := by
  induction h with
  | small => exact closedn_natTerm _ _
  | split ha hs _ ih => simp [closedn, hH _ _ ha, hH _ _ hs, closedn_natTerm, ih]

theorem TrLetX.closed {Γ : Ctx} {X : Name → Prop} (hH : ∀ c h, Γ.H c h → closedn 0 h = true) {lv : LetValue .pure}
    {t : LBTerm} (h : TrLetX Γ X lv t) : closedn 0 t = true := by
  cases h with
  | natLit h => exact h.closed hH
  | strLit | erased => rfl
  | zero => exact closedn_natTerm _ _
  | proj => rfl
  | ctor | ctorX =>
    rw [closedn_mkApps]; exact ⟨rfl, fun a ha => by
      simp only [argsT, List.mem_map] at ha; obtain ⟨b, _, rfl⟩ := ha; exact argT_closed b⟩
  | succ hh => simp [closedn, hH _ _ hh, argT_closed, closedn_natTerm]
  | global _ _ hh =>
    rw [closedn_mkApps]; exact ⟨hH _ _ hh, fun a ha => by
      simp only [argsT, List.mem_map] at ha; obtain ⟨b, _, rfl⟩ := ha; exact argT_closed b⟩
  | fvar =>
    rw [closedn_mkApps]; exact ⟨rfl, fun a ha => by
      simp only [argsT, List.mem_map] at ha; obtain ⟨b, _, rfl⟩ := ha; exact argT_closed b⟩

mutual
theorem TrCodeX.closed {Γ : Ctx} {X : Name → Prop} (hH : ∀ c h, Γ.H c h → closedn 0 h = true) :
    ∀ {c : Code .pure} {t : LBTerm}, TrCodeX Γ X c t → closedn 0 t = true
  | _, _, .let_ hv hk => by
    simp only [closedn, Bool.and_eq_true]
    exact ⟨hv.closed hH, closedn_toBvar _ _ 0 0 (TrCodeX.closed hH hk) (Nat.le_refl _)⟩
  | _, _, .fun_ _ hb hl hk => by
    simp only [closedn, Bool.and_eq_true]
    exact ⟨hl.closed (TrCodeX.closed hH hb), closedn_toBvar _ _ 0 0 (TrCodeX.closed hH hk) (Nat.le_refl _)⟩
  | _, _, .jp _ hb hl hk => by
    simp only [closedn, Bool.and_eq_true]
    exact ⟨hl.closed (TrCodeX.closed hH hb), closedn_toBvar _ _ 0 0 (TrCodeX.closed hH hk) (Nat.le_refl _)⟩
  | _, _, .jp0 _ hb hk => by
    simp only [closedn, Bool.and_eq_true]
    exact ⟨closedn_mono _ 0 1 (TrCodeX.closed hH hb) (by omega),
      closedn_toBvar _ _ 0 0 (TrCodeX.closed hH hk) (Nat.le_refl _)⟩
  | _, _, .jmp0 => rfl
  | _, _, .jmp _ => by
    rw [closedn_mkApps]; exact ⟨rfl, fun a ha => by
      simp only [argsT, List.mem_map] at ha; obtain ⟨b, _, rfl⟩ := ha; exact argT_closed b⟩
  | _, _, .return_ => rfl
  | _, _, .unreach => rfl
  | _, _, .cases _ _ _ _ hbrs => by simp only [closedn, Bool.true_and]; exact hbrs
  | _, _, .casesNat _ hb hs _ _ _ hz hsu => by
    simp only [closedn, Bool.and_eq_true, closednB, hH _ _ hb, closedn_natTerm,
      Nat.add_zero, List.length_nil, Bool.true_and, Bool.and_true]
    exact ⟨TrNatX.closed hH hsu (by simp [closedn, hH _ _ hs, closedn_natTerm]),
      TrNatX.closed hH hz rfl⟩
  | _, _, .casesProp _ _ _ _ _ _ hc => boxLets_closed _ _ (TrCodeX.closed hH hc)
theorem TrNatX.closed {Γ : Ctx} {X : Name → Prop} (hH : ∀ c h, Γ.H c h → closedn 0 h = true) :
    ∀ {val : LBTerm} {a : Option (List FVarId × Code .pure)} {t : LBTerm}, TrNatX Γ X val a t →
      closedn 0 val = true → closedn 0 t = true
  | _, _, _, .none, _ => rfl
  | _, _, _, .one hc, hv => by
    simp only [closedn, Bool.and_eq_true]
    exact ⟨hv, closedn_toBvar _ _ 0 0 (TrCodeX.closed hH hc) (Nat.le_refl _)⟩
  | _, _, _, .other hc, _ => TrCodeX.closed hH hc
end

end LcnfProof.Sim

namespace LcnfProof.Sim

section
variable {Γ : Ctx} {X : Name → Prop} {R : Realizer} {lenv : GlobalDeclarations}

/-- Closed, without free variables. -/
def CF (t : LBTerm) : Prop := closedn 0 t = true ∧ NoFV t

theorem VLX.length : ∀ {vs : List Val} {ts : List LBTerm}, VLX Γ X vs ts → vs.length = ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [VLX.length h]

mutual
theorem VX.closed (hH : ∀ c h, Γ.H c h → closedn 0 h = true) :
    ∀ {v : Val} {t : LBTerm}, VX Γ X v t → CF t
  | _, _, .erased => ⟨rfl, fun _ => rfl⟩
  | _, _, .nat => ⟨closedn_natTerm _ _, noFV_natTerm _⟩
  | _, _, .str => ⟨rfl, fun _ => rfl⟩
  | _, _, .ctor _ _ _ _ _ hl => by
    have := VLX.closed hH hl
    refine ⟨(closedn_mkApps 0 _ _).2 ⟨rfl, fun a ha => (this a ha).1⟩, fun y => ?_⟩
    exact (hasFVar_mkApps y _ _).2 ⟨rfl, fun a ha => (this a ha).2 y⟩
  | _, _, .clo _ _ hg hb hl => by
    refine ⟨closedn_subst _ (fun z => (hg z).1) _ 0 (hl.closed (TrCodeX.closed hH hb)),
      fun y => hasFVar_subst _ y (fun z => (hg z).2 y) _⟩
  | _, _, .clo0 _ hg hb => by
    refine ⟨?_, fun y => hasFVar_subst _ y (fun z => (hg z).2 y) _⟩
    show closedn 1 _ = true
    exact closedn_mono _ 0 1 (closedn_subst _ (fun z => (hg z).1) _ 0 (TrCodeX.closed hH hb)) (by omega)
  | _, _, .fnDecl _ _ _ h => VX.closed hH h
  | _, _, .fnFix _ _ _ _ _ h1 h2 => ⟨h1, h2⟩
  | _, _, .fnPrim _ _ _ _ _ _ hl => by
    have := VLX.closed hH hl
    refine ⟨(closedn_mkApps 0 _ _).2 ⟨rfl, fun a ha => (this a ha).1⟩, fun y => ?_⟩
    exact (hasFVar_mkApps y _ _).2 ⟨rfl, fun a ha => (this a ha).2 y⟩
theorem VLX.closed (hH : ∀ c h, Γ.H c h → closedn 0 h = true) :
    ∀ {vs : List Val} {ts : List LBTerm}, VLX Γ X vs ts → ∀ t ∈ ts, CF t
  | _, _, .nil => by simp
  | _, _, .cons hv hl => by
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with h | ht
    · exact h ▸ VX.closed hH hv
    · exact VLX.closed hH hl t ht
end

/-- A realized axiom applied to fewer values than its arity evaluates to itself. -/
theorem axApps_eval {kn : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (hax : lookupConst lenv kn = some ⟨none⟩) (hR : R kn = some (ar, g)) (har : 0 < ar) :
    ∀ ts : List LBTerm, ts.length < ar → (∀ t ∈ ts, Ev R lenv t t) →
      Ev R lenv (mkApps (.const kn) ts) (mkApps (.const kn) ts) := by
  intro ts
  rw [← List.reverse_reverse ts]
  generalize ts.reverse = rs
  induction rs with
  | nil => intro _ _; exact .axConst hax hR har
  | cons a rs ih =>
    intro hlen hev
    simp only [List.reverse_cons, List.length_append, List.length_reverse, List.length_cons,
      List.length_nil] at hlen
    simp only [List.reverse_cons, List.mem_append, List.mem_reverse, List.mem_singleton] at hev
    rw [List.reverse_cons]
    conv => lhs; rw [mkApps_snoc]
    exact .axPartial (ih (by simp; omega) (fun t ht => hev t (.inl (by simpa using ht)))) hax hR
      (by simp; omega) (hev a (.inr rfl))

/-- A constructor applied to at most its number of arguments evaluates to itself. -/
theorem ctorApps_eval {ind : InductiveId} {cidx : Nat} {mib : MutualInductiveBody}
    {oib : OneInductiveBody} {cb : ConstructorBody}
    (hlook : lookupCtor lenv ind cidx = some (mib, oib, cb)) :
    ∀ ts : List LBTerm, ts.length ≤ mib.npars + cb.nargs → (∀ t ∈ ts, Ev R lenv t t) →
      Ev R lenv (mkApps (.construct ind cidx []) ts) (mkApps (.construct ind cidx []) ts) := by
  intro ts
  rw [← List.reverse_reverse ts]
  generalize ts.reverse = rs
  induction rs with
  | nil =>
    intro _ _
    exact .atom (by simp [mkApps, lbAtom, defaultFlags, hlook])
  | cons a rs ih =>
    intro hlen hev
    simp only [List.reverse_cons, List.length_append, List.length_reverse, List.length_cons,
      List.length_nil] at hlen
    simp only [List.reverse_cons, List.mem_append, List.mem_reverse, List.mem_singleton] at hev
    rw [List.reverse_cons, mkApps_snoc]
    exact .construct rfl hlook (ih (by simp; omega) (fun t ht => hev t (.inl (by simpa using ht))))
      (by simp; omega) (hev a (.inr rfl))


/-- A number evaluates to itself. -/
theorem natTerm_eval (n : Nat) : Ev R lenv (natTerm n) (natTerm n) := by
  unfold natTerm; split
  · exact .prim
  · exact .atom rfl

mutual
theorem VX.eval (henv : EnvOk Γ lenv) (hG : PrimOk Γ R lenv) :
    ∀ {v : Val} {t : LBTerm}, VX Γ X v t → Ev R lenv t t
  | _, _, .erased => .atom rfl
  | _, _, .nat => natTerm_eval _
  | _, _, .str => .atom rfl
  | _, _, .ctor hz hs htab hc hlen hl => by
    obtain ⟨mib, oib, cb, hlook, hnp, hnf, _⟩ := henv.ctor _ _ _ _ _ hc htab hz hs
    exact ctorApps_eval hlook _ (by rw [← hl.length, hlen, hnp, hnf]; exact Nat.le_refl _) (VLX.eval henv hG hl)
  | _, _, .clo hps _ _ _ hl => by
    obtain ⟨na, b, rfl⟩ := hl.lambda hps
    exact .atom rfl
  | _, _, .clo0 _ _ _ => .atom rfl
  | _, _, .fnDecl _ _ _ h => VX.eval henv hG h
  | _, _, .fnFix .. => .atom rfl
  | _, _, .fnPrim hd hnc hns har hlt hh hl => by
    obtain ⟨har0, hax, gr, hR⟩ := hG _ _ _ hd hnc hns har hh
    exact axApps_eval hax hR har0 _ (by rw [← hl.length]; exact hlt) (VLX.eval henv hG hl)
theorem VLX.eval (henv : EnvOk Γ lenv) (hG : PrimOk Γ R lenv) :
    ∀ {vs : List Val} {ts : List LBTerm}, VLX Γ X vs ts → ∀ t ∈ ts, Ev R lenv t t
  | _, _, .nil => by simp
  | _, _, .cons hv hl => by
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with h | ht
    · exact h ▸ VX.eval henv hG hv
    · exact VLX.eval henv hG hl t ht
end


end

/-! ## Environments and β -/

theorem Env.find?_cons (x y : FVarId) (v : Val) (ρ : Env) :
    Env.find? ((x, v) :: ρ) y = if x = y then some v else Env.find? ρ y := by
  by_cases h : x = y
  · subst h; simp [Env.find?]
  · simp [Env.find?, h]

/-- `g` with `ps` mapped to `ts`, the last binding of a variable winning (as `bindParams`). -/
def updMany (g : FVarId → LBTerm) : List FVarId → List LBTerm → FVarId → LBTerm
  | p :: ps, t :: ts => updMany (upd g p t) ps ts
  | _, _ => g

theorem bindParams_cons (ρ : Env) (p : FVarId) (ps : List FVarId) (v : Val) (vs : List Val) :
    bindParams ρ (p :: ps) (v :: vs) = bindParams ((p, v) :: ρ) ps vs := by
  simp [bindParams]

theorem upd_CF {g : FVarId → LBTerm} (hg : ∀ z, CF (g z)) {t : LBTerm} (ht : CF t) (x : FVarId) :
    ∀ z, CF (upd g x t z) := by
  intro z; unfold upd; split
  · exact ht
  · exact hg z

theorem updMany_CF {g : FVarId → LBTerm} (hg : ∀ z, CF (g z)) :
    ∀ (ps : List FVarId) (ts : List LBTerm), (∀ t ∈ ts, CF t) → ∀ z, CF (updMany g ps ts z)
  | p :: ps, t :: ts, h => by
    simp only [updMany]
    exact updMany_CF (upd_CF hg (h t (.head _)) p) ps ts (fun t' ht' => h t' (.tail _ ht'))
  | [], _, _ => hg
  | _ :: _, [], _ => hg

theorem EnvRelX.cons {Γ : Ctx} {X : Name → Prop} {ρ : Env} {g : FVarId → LBTerm} (h : EnvRelX Γ X ρ g) {x : FVarId}
    {v : Val} {t : LBTerm} (hv : VX Γ X v t) (ht : CF t) : EnvRelX Γ X ((x, v) :: ρ) (upd g x t) where
  rel y w hy := by
    rw [Env.find?_cons] at hy
    unfold upd
    split at hy
    · cases hy; simp [*]
    · have : (x == y) = false := beq_false_of_ne ‹_›
      simp only [this]; exact h.rel y w hy
  closed := upd_CF h.closed ht x

theorem EnvRelX.bind {Γ : Ctx} {X : Name → Prop} (hH : ∀ c h, Γ.H c h → closedn 0 h = true) :
    ∀ {ρ : Env} {g : FVarId → LBTerm} (ps : List FVarId) {vs : List Val} {ts : List LBTerm},
      EnvRelX Γ X ρ g → VLX Γ X vs ts → EnvRelX Γ X (bindParams ρ ps vs) (updMany g ps ts)
  | _, _, p :: ps, _, _, h, .cons hv hl => by
    rw [bindParams_cons]
    exact EnvRelX.bind hH ps (h.cons hv (VX.closed hH hv)) hl
  | ρ, g, [], vs, _, h, _ => by simpa [bindParams, updMany] using h
  | ρ, g, _ :: _, _, _, h, .nil => by simpa [bindParams, updMany] using h

/-- One β step on a translated body: instantiating the abstracted parameter. -/
theorem csubst_subst_toBvar {g : FVarId → LBTerm} (hg : ∀ z, CF (g z)) {a : LBTerm} (ha : CF a)
    (p : FVarId) {u : LBTerm} (hu : closedn 0 u = true) :
    csubst a 0 (subst g (toBvar p 0 u)) = subst (upd g p a) u := by
  rw [subst_toBvar g p (fun z _ => (hg z).2 p)]
  rw [csubst_toBvar a ha.1 p _ 0 (closedn_subst _ (fun z => by
    unfold upd; split
    · rfl
    · exact (hg z).1) u 0 hu)]
  rw [subst_subst]
  apply subst_congr
  intro z
  unfold upd
  by_cases h : p = z
  · subst h; simp [subst, upd]
  · have : (p == z) = false := beq_false_of_ne h
    simp only [this, Bool.false_eq_true, ite_false]
    exact subst_noFVar _ _ (hg z).2

/-! ## The lemmas at `X = ⊥` under their names -/

section
variable {Γ : Ctx}
theorem TrLet.closed (hH : ∀ c h, Γ.H c h → closedn 0 h = true) {lv : LetValue .pure} {t : LBTerm}
    (h : TrLet Γ lv t) : closedn 0 t = true := TrLetX.closed hH h
theorem TrCode.closed (hH : ∀ c h, Γ.H c h → closedn 0 h = true) {c : Code .pure} {t : LBTerm}
    (h : TrCode Γ c t) : closedn 0 t = true := TrCodeX.closed hH h
theorem VL.length {vs : List Val} {ts : List LBTerm} (h : VL Γ vs ts) : vs.length = ts.length :=
  VLX.length h
theorem V.closed (hH : ∀ c h, Γ.H c h → closedn 0 h = true) {v : Val} {t : LBTerm} (h : V Γ v t) :
    CF t := VX.closed hH h
end

end LcnfProof.Sim
