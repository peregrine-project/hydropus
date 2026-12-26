import EraseProof.Simulation.Rec

/-!
# The λ□ fixpoint of a recursor of an indexed block

`recFix` (`LeanToLambdaBox/Erasure.lean`) binds, in the function of a member with `k` indices,
one λ per index before the major premise, and its principal argument is the major premise (at
position `k`). `SimRec.recFix_shape` describes this fixpoint when there are no indices. This file
does it for a block of one inductive type with indices whose constructors have no recursive fields
(for example `Eq`, `HEq`):

* `recFix_idx_eq`: `recFix` of such a block in the shape `altG` of the index-free case, with the
  minors' references shifted by the `k` index λs.
* `substl_recFix_idx`: the same fixpoint after the substitution of closed terms for the minors.
* `rec_minors_idx`: the motive binds the indices and the major premise, and each constructor has a
  minor that binds its fields (`RecWhred.rec_minors` with indices).
* `recFix_shape_idx`: the fixpoint of `RecFixOf` is the one of `recFix_idx_eq`.
-/

open Lean Erasure EraseProof EraseProof.TargetSubst EraseProof.TargetLift EraseProof.RecEval
  EraseProof.RecFix

namespace EraseProof.RecIdx

variable {lenv : GlobalDeclarations}

/-! ## λ□: a fixpoint with index λs -/

/-- `csubst` moves under a list of λs, at the depth increased by their number. -/
theorem csubst_lams (t : LBTerm) : ∀ (ys : List BinderName) (d : Nat) (b : LBTerm),
    csubst t d (ys.foldr .lambda b) = ys.foldr .lambda (csubst t (d + ys.length) b)
  | [], d, b => rfl
  | y :: ys, d, b => by
    simp only [List.foldr_cons, csubst, List.length_cons]
    rw [csubst_lams t ys (d + 1) b, Nat.add_assoc, Nat.add_comm 1]

/-- A list of λs around a body with at most `j` loose variables is closed at `j - |ys|`. -/
theorem closedn_lams : ∀ (ys : List BinderName) (j : Nat) (b : LBTerm),
    closedn (j + ys.length) b = true → closedn j (ys.foldr .lambda b) = true
  | [], j, b, h => h
  | y :: ys, j, b, h => by
    simp only [List.foldr_cons, closedn]
    exact closedn_lams ys (j + 1) b (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)

/-- The partial applications of a fixpoint below its principal argument evaluate to the fixpoint
applied to the arguments' values (`eval_fix_value`). -/
theorem eval_fix_prefix {mfix : List (@FixDef LBTerm)} {narg : Nat} {fn : LBTerm}
    (hcu : cunfoldFix mfix 0 = some (narg, fn)) :
    ∀ {as vs : List LBTerm} {f : LBTerm} {vs₀ : List LBTerm},
      List.Forall₂ (LBEval defaultFlags lenv) as vs →
      LBEval defaultFlags lenv f (mkApps (.fix mfix 0) vs₀) → vs₀.length + as.length ≤ narg →
      LBEval defaultFlags lenv (mkApps f as) (mkApps (.fix mfix 0) (vs₀ ++ vs))
  | [], [], f, vs₀, .nil, hf, _ => by simpa [mkApps] using hf
  | a :: as, v :: vs, f, vs₀, .cons hav hrest, hf, hlen => by
    have h1 : LBEval defaultFlags lenv (.app f a) (mkApps (.fix mfix 0) (vs₀ ++ [v])) := by
      rw [mkApps_snoc]
      exact .fixValue rfl hf hav hcu (by simp at hlen; omega)
    have := eval_fix_prefix hcu hrest h1 (by simp at hlen ⊢; omega)
    simpa [mkApps, List.append_assoc] using this

/-- A list of λs around a λ whose body reads only its own variable, applied to values, evaluates
to that λ. -/
theorem eval_lams_apply {x : BinderName} {I : LBTerm} (hI : closedn 1 I = true) :
    ∀ {ys : List BinderName} {vs : List LBTerm} {f : LBTerm}, ys.length = vs.length →
      (∀ v ∈ vs, LBEval defaultFlags lenv v v) →
      LBEval defaultFlags lenv f (ys.foldr .lambda (.lambda x I)) →
      LBEval defaultFlags lenv (mkApps f vs) (.lambda x I)
  | [], [], f, _, _, hf => hf
  | y :: ys, v :: vs, f, hl, hv, hf => by
    refine eval_lams_apply hI (ys := ys) (vs := vs) (f := .app f v) (by simpa using hl)
      (fun w hw => hv w (List.mem_cons_of_mem _ hw)) ?_
    refine .beta hf (hv v (.head _)) ?_
    rw [csubst_closedn v _ 0 0 (closedn_lams ys 0 _ (by
      simp only [closedn]; exact closedn_mono I 1 _ hI (by omega))) (Nat.le_refl _)]
    cases ys with
    | nil => exact .atom rfl
    | cons _ _ => exact .atom rfl

/-- The arguments of a `Forall₂` evaluation are values. -/
theorem forall₂_values {as vs : List LBTerm} (has : List.Forall₂ (LBEval defaultFlags lenv) as vs) :
    ∀ v ∈ vs, LBEval defaultFlags lenv v v := by
  induction has with
  | nil => intro v hv; cases hv
  | cons hab _ ih =>
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact LBEval.self hab
    · exact ih v hv

/-- `eval_fix_lams_unf`: a fixpoint whose body is `k` λs and the major's λ around `I`, applied to
`k` arguments and a major, where the unfolding (`cunfoldFix`: the fixpoint substituted for its
variable) turns `I` into `I'`, which reads only the major: the arguments are evaluated and
discarded, and `I'` continues at the major's value. -/
theorem eval_fix_lams_unf {nm : BinderName} {ys : List BinderName} {x : BinderName} {I I' : LBTerm}
    (hunf : substl (fixSubst [⟨nm, ys.foldr .lambda (.lambda x I), ys.length⟩])
      (ys.foldr .lambda (.lambda x I)) = ys.foldr .lambda (.lambda x I'))
    (hI : closedn 1 I' = true) {as vs : List LBTerm} {maj mb r : LBTerm}
    (hl : ys.length = as.length) (has : List.Forall₂ (LBEval defaultFlags lenv) as vs)
    (hmaj : LBEval defaultFlags lenv maj mb)
    (h : LBEval defaultFlags lenv (csubst mb 0 I') r) :
    LBEval defaultFlags lenv
      (mkApps (.fix [⟨nm, ys.foldr .lambda (.lambda x I), ys.length⟩] 0) (as ++ [maj])) r := by
  have hcu : cunfoldFix [⟨nm, ys.foldr .lambda (.lambda x I), ys.length⟩] 0 =
      some (ys.length, ys.foldr .lambda (.lambda x I')) := by
    simp only [cunfoldFix, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, true_and]
    exact hunf
  have hvl : vs.length = as.length := has.length_eq.symm
  have hpre := eval_fix_prefix (vs₀ := []) hcu has (.atom rfl) (by simp; omega)
  rw [mkApps_snoc]
  refine .fix rfl hpre hmaj (by rw [List.nil_append, hvl, ← hl]; exact hcu) ?_
  have hlam : LBEval defaultFlags lenv (ys.foldr .lambda (.lambda x I'))
      (ys.foldr .lambda (.lambda x I')) := .atom (by cases ys <;> rfl)
  exact .beta (eval_lams_apply hI (ys := ys) (vs := vs) (by omega) (forall₂_values has) hlam)
    (LBEval.self hmaj) h

/-- `eval_fix_lams`: a fixpoint whose body is `k` λs and the major's λ around a body `I` that reads
only the major (so the unfolding leaves it unchanged), applied to `k` arguments and a major. -/
theorem eval_fix_lams {nm : BinderName} {ys : List BinderName} {x : BinderName} {I : LBTerm}
    (hI : closedn 1 I = true) {as vs : List LBTerm} {maj mb r : LBTerm}
    (hl : ys.length = as.length) (has : List.Forall₂ (LBEval defaultFlags lenv) as vs)
    (hmaj : LBEval defaultFlags lenv maj mb)
    (h : LBEval defaultFlags lenv (csubst mb 0 I) r) :
    LBEval defaultFlags lenv
      (mkApps (.fix [⟨nm, ys.foldr .lambda (.lambda x I), ys.length⟩] 0) (as ++ [maj])) r := by
  have hcl : closedn 0 (ys.foldr .lambda (.lambda x I)) = true :=
    closedn_lams ys 0 _ (by
      simpa [closedn] using closedn_mono I 1 (0 + ys.length + 1) hI (by omega))
  exact eval_fix_lams_unf (foldl_csubst_closed hcl 0 _) hI hl has hmaj h

/-! ## `recFix` of a block of one indexed inductive without recursive fields -/

/-- An alternative without induction hypotheses, every field kept, in a member with `k` indices of
a block of one member: `altG` with the minor's reference above the `k` index λs. -/
theorem altF_noih (N k : Nat) (m : RecMember) (fixv : Nat → LBTerm)
    {c : Nat × RecMinor × ConstructorArgMask}
    (hmask : c.2.2 = Array.replicate c.2.1.fields.length .keep) (hih : c.2.1.ihs = []) :
    altF N 1 k [m] c = altG (fun gi B => .bvar (B + 2 + k + (N - 1 - gi))) fixv c := by
  obtain ⟨gi, mi, mask⟩ := c
  dsimp only at hmask hih
  subst hmask
  simp only [altF, altG, filter_keep, List.length_range, altNames, recAltS, hih, List.map_nil,
    List.append_nil]
  congr 1
  rw [← foldl_app_eq_mkApps]
  congr 1
  · congr 1
    omega
  · refine List.map_congr_left fun f hf => ?_
    rw [idxOf?_range (List.mem_range.1 hf)]
    simp only [Nat.zero_add]

/-- `recFix_idx_eq`: `recFix` of a block of one member whose motive binds the indices `xs` and the
major `x`, and whose alternatives keep every field and have no induction hypotheses. -/
theorem recFix_idx_eq (N npars : Nat) (direct : Bool) (m : RecMember) {xs : List Name} {x : Name}
    (hb : m.binders = xs ++ [x])
    (hc : ∀ c ∈ m.minors, c.2.2 = Array.replicate c.2.1.fields.length .keep ∧ c.2.1.ihs = [])
    (fixv : Nat → LBTerm) :
    recFix N npars direct [m] 0 = .fix [⟨fixDefName (mkRecName m.name),
      (xs.map binderNameOf).foldr .lambda (.lambda (binderNameOf x)
        (innerS direct m.indid npars m.minors
          (altG (fun gi B => .bvar (B + 2 + xs.length + (N - 1 - gi))) fixv))), xs.length⟩] 0 := by
  rw [recFix_eq]
  simp only [List.map_cons, List.map_nil, hb, List.length_append, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.add_sub_cancel, List.foldr_append, List.foldr_cons,
    List.foldr_nil, List.foldr_map]
  congr 4
  refine congrArg (LBTerm.lambda _) (innerS_congr fun c hcm => ?_)
  exact altF_noih N xs.length m fixv (hc c hcm).1 (hc c hcm).2

/-- Closed substitutions move under a list of λs. -/
theorem foldl_csubst_lams : ∀ (us : List LBTerm) (ys : List BinderName) (d : Nat) (b : LBTerm),
    us.foldl (fun b u => csubst u d b) (ys.foldr .lambda b) =
      ys.foldr .lambda (us.foldl (fun b u => csubst u (d + ys.length) b) b)
  | [], _, _, _ => rfl
  | u :: us, ys, d, b => by
    simp only [List.foldl_cons]
    rw [csubst_lams, foldl_csubst_lams us ys d]

/-- `substl` into a fixpoint of one function: its body under the fixpoint's binder. -/
theorem substl_fix_one (nm : BinderName) (r : Nat) :
    ∀ (us : List LBTerm) (b : LBTerm), substl us (.fix [⟨nm, b, r⟩] 0) =
      .fix [⟨nm, us.foldl (fun b u => csubst u 1 b) b, r⟩] 0
  | [], _ => rfl
  | u :: us, b => by
    show substl us (csubst u 0 (.fix [⟨nm, b, r⟩] 0)) = _
    rw [show csubst u 0 (.fix [⟨nm, b, r⟩] 0) = .fix [⟨nm, csubst u 1 b, r⟩] 0 from rfl,
      substl_fix_one nm r us]
    rfl

/-- An alternative without induction hypotheses does not read the recursive call. -/
theorem altG_noih {H : Nat → Nat → LBTerm} {f₁ f₂ : Nat → LBTerm}
    {c : Nat × RecMinor × ConstructorArgMask} (hih : c.2.1.ihs = []) :
    altG H f₁ c = altG H f₂ c := by
  obtain ⟨gi, mi, mask⟩ := c
  dsimp only at hih
  simp only [altG, recAltS, hih, List.map_nil]

/-- `substl_recFix_idx`: the minors' closed erasures `ws` substituted into the fixpoint of
`recFix_idx_eq`. -/
theorem substl_recFix_idx {N : Nat} {nm : BinderName} {ys : List BinderName} {x : BinderName}
    {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {ws : List LBTerm} (fixv : Nat → LBTerm)
    (hih : ∀ c ∈ cs, c.2.1.ihs = []) (hgi : ∀ c ∈ cs, c.1 < N) (hwl : ws.length = N)
    (hws : ∀ w ∈ ws, closedn 0 w = true) :
    substl ws.reverse (.fix [⟨nm, ys.foldr .lambda (.lambda x (innerS direct indid npars cs
      (altG (fun gi B => .bvar (B + 2 + ys.length + (N - 1 - gi))) fixv))), ys.length⟩] 0) =
      .fix [⟨nm, ys.foldr .lambda (.lambda x (innerS direct indid npars cs
        (altG (fun gi _ => ws.getD gi .box) fun _ => .box))), ys.length⟩] 0 := by
  have hws' : ∀ u ∈ ws.reverse, closedn 0 u = true := fun u hu => hws u (List.mem_reverse.1 hu)
  have hcs : ∀ c ∈ cs, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length := by
    intro c hc h hh; rw [hih c hc] at hh; cases hh
  rw [substl_fix_one, foldl_csubst_lams]
  have hlam : ∀ (us : List LBTerm) (d : Nat) (b : LBTerm),
      us.foldl (fun b u => csubst u d b) (.lambda x b) =
        .lambda x (us.foldl (fun b u => csubst u (d + 1) b) b) := fun us d b =>
    foldl_csubst_lams us [x] d b
  rw [hlam, foldl_csubst_innerS _ _ _ _ _ (by omega) hcs]
  congr 4
  refine congrArg (LBTerm.lambda _) (innerS_congr fun c hc => ?_)
  rw [altG_noih (f₂ := fun _ => .box) (hih c hc)]
  obtain ⟨gi, mi, mask⟩ := c
  have hgi' := hgi _ hc
  simp only [altG]
  congr 2
  rw [show mi.fields.length + 2 + ys.length + (N - 1 - gi) =
      (1 + ys.length + 1 + mi.fields.length) + (N - 1 - gi) by omega,
    foldl_csubst_bvar _ _ _ hws']
  have hlt : N - 1 - gi < ws.reverse.length := by simp; omega
  simp only [hlt, ↓reduceDIte]
  rw [List.getElem_reverse, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]
  congr 1
  omega

/-- The body of the substituted fixpoint reads only the major. -/
theorem closedn_innerS_noih {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {ws : List LBTerm}
    (hih : ∀ c ∈ cs, c.2.1.ihs = []) (hws : ∀ w ∈ ws, closedn 0 w = true) :
    closedn 1 (innerS direct indid npars cs (altG (fun gi _ => ws.getD gi .box) fun _ => .box)) =
      true := by
  have halt : ∀ c ∈ cs, ∀ j, closedn (j + (altG (fun gi _ => ws.getD gi .box)
      (fun _ => .box) c).1.length) (altG (fun gi _ => ws.getD gi .box) (fun _ => .box) c).2 =
      true := by
    intro c hc j
    obtain ⟨gi, mi, mask⟩ := c
    have h0 := hih _ hc
    dsimp only at h0
    simp only [altG, altNames, recAltS, h0, List.map_nil, List.append_nil, List.length_map,
      List.length_range]
    refine AbsFV.closedn_mkApps.2 ⟨closedn_mono _ 0 _ (SimRec.closedn_getD hws gi) (Nat.zero_le _),
      fun a ha => ?_⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hf
    simp only [closedn, decide_eq_true_eq]
    omega
  unfold innerS
  split
  · rename_i c
    rw [foldl_app_eq_mkApps]
    refine AbsFV.closedn_mkApps.2 ⟨closedn_lams _ 1 _ (halt c (.head _) 1), fun a ha => ?_⟩
    rw [(List.mem_replicate.1 ha).2]
    rfl
  · simp only [closedn, Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    clear * - halt
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, closednB, Bool.and_eq_true]
      exact ⟨halt c (.head _) 1, ih fun c hc => halt c (.tail _ hc)⟩

/-- `eval_recFix_idx`: the substituted fixpoint of a block of one indexed inductive without
recursive fields, applied to index arguments and a major premise, evaluates as its body at the
major's value: the `case` on it, or (`direct`) the alternative applied to `□`. -/
theorem eval_recFix_idx {nm : BinderName} {ys : List BinderName} {x : BinderName}
    {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {ws : List LBTerm}
    (hih : ∀ c ∈ cs, c.2.1.ihs = []) (hws : ∀ w ∈ ws, closedn 0 w = true)
    {as vs : List LBTerm} {maj mb r : LBTerm} (hl : ys.length = as.length)
    (has : List.Forall₂ (LBEval defaultFlags lenv) as vs) (hmaj : LBEval defaultFlags lenv maj mb)
    (h : LBEval defaultFlags lenv
      (innerSD direct indid npars cs (altG (fun gi _ => ws.getD gi .box) fun _ => .box) mb) r) :
    LBEval defaultFlags lenv (mkApps (.fix [⟨nm, ys.foldr .lambda (.lambda x (innerS direct indid
      npars cs (altG (fun gi _ => ws.getD gi .box) fun _ => .box))), ys.length⟩] 0)
      (as ++ [maj])) r := by
  have hcs : ∀ c ∈ cs, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length := by
    intro c hc h hh; rw [hih c hc] at hh; cases hh
  refine eval_fix_lams (closedn_innerS_noih hih hws) hl has hmaj ?_
  rwa [csubst0_innerS _ _ _ _ _ _ (fun c _ => SimRec.closedn_getD hws c) (fun _ => rfl) hcs]

/-! ## `recFix` of a block of one indexed inductive with recursive fields -/

/-- The recursive call of an alternative in a member with `k` indices: the fixpoint (above the
alternative's `B` fields, the `k` index λs and the major's λ) applied to `□` for each index. -/
def fixvIdx (k : Nat) (B : Nat) : LBTerm := mkApps (.bvar (B + 1 + k)) (List.replicate k .box)

/-- An alternative in the simple shape (`SimpleAlt`: every field kept, induction hypotheses
without arguments into the only member, on a field) in a member with `k` indices: `altG` with the
recursive call `fixvIdx k`. -/
theorem altF_simple_idx (N k : Nat) (m : RecMember) (hm : m.binders.length = k + 1)
    {c : Nat × RecMinor × ConstructorArgMask} (hc : SimpleAlt c) :
    altF N 1 k [m] c = altG (fun gi B => .bvar (B + 2 + k + (N - 1 - gi))) (fixvIdx k) c := by
  obtain ⟨gi, mi, mask⟩ := c
  obtain ⟨hmask, hih⟩ := hc
  dsimp only at hmask hih
  subst hmask
  simp only [altF, altG, filter_keep, List.length_range, altNames, recAltS]
  congr 1
  rw [← foldl_app_eq_mkApps]
  congr 1
  · congr 1
    omega
  · congr 1
    · refine List.map_congr_left fun f hf => ?_
      rw [idxOf?_range (List.mem_range.1 hf)]
      simp only [Nat.zero_add]
    · refine List.map_congr_left fun h hh => ?_
      obtain ⟨hb, hmem, hf⟩ := hih h hh
      simp only [hb, hmem, List.length_nil, List.foldr_nil, List.range_zero, List.foldl_nil,
        idxOf?_range hf, Nat.zero_add, List.getElem?_cons_zero, Option.map_some, hm,
        Nat.add_sub_cancel, Option.getD_some, fixvIdx, foldl_app_eq_mkApps,
        Nat.sub_self, Nat.add_zero]

/-- `recFix_simple_idx_eq`: `recFix` of a block of one member whose motive binds the indices `xs`
and the major `x`, with alternatives in the simple shape. -/
theorem recFix_simple_idx_eq (N npars : Nat) (direct : Bool) (m : RecMember) {xs : List Name}
    {x : Name} (hb : m.binders = xs ++ [x]) (hc : ∀ c ∈ m.minors, SimpleAlt c) :
    recFix N npars direct [m] 0 = .fix [⟨fixDefName (mkRecName m.name),
      (xs.map binderNameOf).foldr .lambda (.lambda (binderNameOf x)
        (innerS direct m.indid npars m.minors
          (altG (fun gi B => .bvar (B + 2 + xs.length + (N - 1 - gi))) (fixvIdx xs.length)))),
      xs.length⟩] 0 := by
  rw [recFix_eq]
  simp only [List.map_cons, List.map_nil, hb, List.length_append, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.add_sub_cancel, List.foldr_append, List.foldr_cons,
    List.foldr_nil, List.foldr_map]
  congr 4
  refine congrArg (LBTerm.lambda _) (innerS_congr fun c hcm => ?_)
  exact altF_simple_idx N xs.length m (by rw [hb]; simp) (hc c hcm)

/-- Substitutions above the recursive call leave it unchanged. -/
theorem foldl_csubst_fixvIdx {k B d : Nat} (hd : B + 1 + k < d) :
    ∀ us : List LBTerm, us.foldl (fun b u => csubst u d b) (fixvIdx k B) = fixvIdx k B
  | [] => rfl
  | u :: us => by
    simp only [List.foldl_cons]
    rw [show csubst u d (fixvIdx k B) = fixvIdx k B by
      simp only [fixvIdx, RecLam.csubst_mkApps, csubst_bvar_lt hd, List.map_replicate]; rfl]
    exact foldl_csubst_fixvIdx hd us

/-- `substl_recFix_simple_idx`: the minors' closed erasures `ws` substituted into the fixpoint of
`recFix_simple_idx_eq`. -/
theorem substl_recFix_simple_idx {N : Nat} {nm : BinderName} {ys : List BinderName}
    {x : BinderName} {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {ws : List LBTerm}
    (hs : ∀ c ∈ cs, SimpleAlt c) (hgi : ∀ c ∈ cs, c.1 < N) (hwl : ws.length = N)
    (hws : ∀ w ∈ ws, closedn 0 w = true) :
    substl ws.reverse (.fix [⟨nm, ys.foldr .lambda (.lambda x (innerS direct indid npars cs
      (altG (fun gi B => .bvar (B + 2 + ys.length + (N - 1 - gi))) (fixvIdx ys.length)))),
      ys.length⟩] 0) =
      .fix [⟨nm, ys.foldr .lambda (.lambda x (innerS direct indid npars cs
        (altG (fun gi _ => ws.getD gi .box) (fixvIdx ys.length)))), ys.length⟩] 0 := by
  have hws' : ∀ u ∈ ws.reverse, closedn 0 u = true := fun u hu => hws u (List.mem_reverse.1 hu)
  rw [substl_fix_one, foldl_csubst_lams]
  have hlam : ∀ (us : List LBTerm) (d : Nat) (b : LBTerm),
      us.foldl (fun b u => csubst u d b) (.lambda x b) =
        .lambda x (us.foldl (fun b u => csubst u (d + 1) b) b) := fun us d b =>
    foldl_csubst_lams us [x] d b
  rw [hlam, foldl_csubst_innerS _ _ _ _ _ (by omega)
    (fun c hc h hh => ((hs c hc).2 h hh).2.2)]
  congr 4
  refine congrArg (LBTerm.lambda _) (innerS_congr fun c hc => ?_)
  obtain ⟨gi, mi, mask⟩ := c
  have hgi' := hgi _ hc
  simp only [altG]
  congr 2
  · rw [show mi.fields.length + 2 + ys.length + (N - 1 - gi) =
        (1 + ys.length + 1 + mi.fields.length) + (N - 1 - gi) by omega,
      foldl_csubst_bvar _ _ _ hws']
    have hlt : N - 1 - gi < ws.reverse.length := by simp; omega
    simp only [hlt, ↓reduceDIte]
    rw [List.getElem_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1
    omega
  · exact foldl_csubst_fixvIdx (by omega) _

/-- `innerS` over `altG` is closed at `j ≥ 1` when the heads and the recursive calls are closed
under the alternatives' fields and the induction hypotheses are on fields. -/
theorem closedn_innerS_altG {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {H : Nat → Nat → LBTerm}
    {fixv : Nat → LBTerm} {j : Nat} (hj : 1 ≤ j)
    (hH : ∀ c B, closedn (j + B) (H c B) = true) (hf : ∀ B, closedn (j + B) (fixv B) = true)
    (hcs : ∀ c ∈ cs, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length) :
    closedn j (innerS direct indid npars cs (altG H fixv)) = true := by
  have halt : ∀ c ∈ cs, closedn (j + (altG H fixv c).1.length) (altG H fixv c).2 = true := by
    intro c hc
    obtain ⟨gi, mi, mask⟩ := c
    simp only [altG, altNames, recAltS, List.length_map, List.length_range]
    refine RecLam.closedn_mkApps.2 ⟨hH _ _, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨f, hf', rfl⟩ := List.mem_map.1 ha
      have := List.mem_range.1 hf'
      simp only [closedn, decide_eq_true_eq]
      omega
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 ha
      have := hcs _ hc h hh
      simp only [closedn, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hf _, by omega⟩
  unfold innerS
  split
  · rename_i c
    rw [foldl_app_eq_mkApps]
    refine RecLam.closedn_mkApps.2 ⟨closedn_lams _ j _ (halt c (.head _)), fun a ha => ?_⟩
    rw [(List.mem_replicate.1 ha).2]
    rfl
  · simp only [closedn, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    clear * - halt
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, closednB, Bool.and_eq_true]
      exact ⟨halt c (.head _), ih fun c hc => halt c (.tail _ hc)⟩


/-- The fixpoint of `substl_recFix_simple_idx`, with the minors' erasures `ws` substituted. -/
def recFIXI (nm : BinderName) (ys : List BinderName) (x : BinderName) (direct : Bool)
    (indid : InductiveId) (npars : Nat) (cs : List (Nat × RecMinor × ConstructorArgMask))
    (ws : List LBTerm) : LBTerm :=
  .fix [⟨nm, ys.foldr .lambda (.lambda x (innerS direct indid npars cs
    (altG (fun gi _ => ws.getD gi .box) (fixvIdx ys.length)))), ys.length⟩] 0

theorem closedn_recFIXI {nm : BinderName} {ys : List BinderName} {x : BinderName}
    {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {ws : List LBTerm}
    (hs : ∀ c ∈ cs, SimpleAlt c) (hws : ∀ w ∈ ws, closedn 0 w = true) :
    closedn 0 (recFIXI nm ys x direct indid npars cs ws) = true := by
  simp only [recFIXI, closedn, closednD, List.length_singleton, Nat.zero_add, Bool.and_true]
  refine closedn_lams ys 1 _ ?_
  simp only [closedn]
  refine closedn_innerS_altG (by omega) (fun c B => closedn_mono _ 0 _ (SimRec.closedn_getD hws c)
    (Nat.zero_le _)) (fun B => ?_) (fun c hc h hh => ((hs c hc).2 h hh).2.2)
  simp only [fixvIdx]
  refine RecLam.closedn_mkApps.2 ⟨?_, fun a ha => ?_⟩
  · simp only [closedn, decide_eq_true_eq]; omega
  · rw [(List.mem_replicate.1 ha).2]; rfl

/-- The unfolding of `recFIXI`: the recursive calls become the fixpoint applied to `□` for each
index. -/
theorem unfold_recFIXI {nm : BinderName} {ys : List BinderName} {x : BinderName}
    {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {ws : List LBTerm}
    (hs : ∀ c ∈ cs, SimpleAlt c) (hws : ∀ w ∈ ws, closedn 0 w = true) :
    substl (fixSubst [⟨nm, ys.foldr .lambda (.lambda x (innerS direct indid npars cs
      (altG (fun gi _ => ws.getD gi .box) (fixvIdx ys.length)))), ys.length⟩])
      (ys.foldr .lambda (.lambda x (innerS direct indid npars cs
        (altG (fun gi _ => ws.getD gi .box) (fixvIdx ys.length))))) =
      ys.foldr .lambda (.lambda x (innerS direct indid npars cs
        (altG (fun gi _ => ws.getD gi .box) fun _ =>
          mkApps (recFIXI nm ys x direct indid npars cs ws) (List.replicate ys.length .box)))) := by
  show csubst (recFIXI nm ys x direct indid npars cs ws) 0 _ = _
  rw [csubst_lams]
  simp only [csubst]
  rw [csubst_innerS _ _ _ _ _ _ _ (by omega) (fun c hc h hh => ((hs c hc).2 h hh).2.2)]
  congr 2
  refine innerS_congr fun c hc => ?_
  obtain ⟨gi, mi, mask⟩ := c
  simp only [altG]
  congr 2
  · exact csubst_closedn _ _ 0 _ (SimRec.closedn_getD hws gi) (Nat.zero_le _)
  · simp only [fixvIdx, RecLam.csubst_mkApps, List.map_replicate]
    congr 1
    simp only [csubst]
    split_ifs <;> first | rfl | omega

/-- `eval_recFix_simple_idx`: the substituted fixpoint of a block of one indexed inductive with
alternatives in the simple shape, applied to index arguments and a major premise, evaluates as
its body at the major's value, the recursive calls being the fixpoint applied to `□` for each
index. -/
theorem eval_recFix_simple_idx {nm : BinderName} {ys : List BinderName} {x : BinderName}
    {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {ws : List LBTerm}
    (hs : ∀ c ∈ cs, SimpleAlt c) (hws : ∀ w ∈ ws, closedn 0 w = true)
    {as vs : List LBTerm} {maj mb r : LBTerm} (hl : ys.length = as.length)
    (has : List.Forall₂ (LBEval defaultFlags lenv) as vs) (hmaj : LBEval defaultFlags lenv maj mb)
    (h : LBEval defaultFlags lenv (innerSD direct indid npars cs
      (altG (fun gi _ => ws.getD gi .box) fun _ =>
        mkApps (recFIXI nm ys x direct indid npars cs ws) (List.replicate ys.length .box)) mb) r) :
    LBEval defaultFlags lenv
      (mkApps (recFIXI nm ys x direct indid npars cs ws) (as ++ [maj])) r := by
  have hcs : ∀ c ∈ cs, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length :=
    fun c hc h hh => ((hs c hc).2 h hh).2.2
  have hF := closedn_recFIXI (nm := nm) (ys := ys) (x := x) (direct := direct) (indid := indid)
    (npars := npars) hs hws
  have hfv : ∀ _B : Nat, closedn 0 (mkApps (recFIXI nm ys x direct indid npars cs ws)
      (List.replicate ys.length .box)) = true := fun _ =>
    RecLam.closedn_mkApps.2 ⟨hF, fun a ha => by rw [(List.mem_replicate.1 ha).2]; rfl⟩
  refine eval_fix_lams_unf (unfold_recFIXI hs hws)
    (closedn_innerS_altG (by omega)
      (fun c B => closedn_mono _ 0 _ (SimRec.closedn_getD hws c) (Nat.zero_le _))
      (fun B => closedn_mono _ 0 _ (hfv B) (Nat.zero_le _)) hcs) hl has hmaj ?_
  rwa [csubst0_innerS _ _ _ _ _ _ (fun c _ => SimRec.closedn_getD hws c) hfv hcs]

/-! ## The fixpoint of `RecFixOf` for a block of one indexed inductive -/

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- `rec_minors_idx`: `RecWhred.rec_minors` with indices: the one motive binds the indices and the
major premise. -/
theorem rec_minors_idx {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal}
    {cvs : List ConstructorVal} {motives : List (List Name)} {minors : List RecMinor}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors)) :
    (∃ xs x, motives = [xs ++ [x]] ∧ xs.length = rv.numIndices) ∧ cvs.length = iv.ctors.length ∧
      rv.numMinors = cvs.length ∧
      ∀ (i : Nat) cv, cvs[i]? = some cv → ∃ mi, minors[i]? = some mi ∧
        mi.fields.length = cv.numFields ∧ ∀ h ∈ mi.ihs, h.member = 0 := by
  have hcvs := (RecWhred.recBlock?_single hall hblk).2
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, -, -, -, hns, rfl⟩ :=
    RecWhred.rec_block henv hsub hcr hall hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  have hs0 : s.val = 0 := by have := s.isLt; omega
  obtain ⟨motives', mins', hsh', hmo, hcl⟩ := hIB.recIHs s
  have hinput : (List.ofFn (Cs s)).map (·.numFields) = (List.ofFn fun t => List.ofFn fun c =>
      (ι.ctors t c).nfields + (ι.ctors t c).nrecFields).flatten := by
    rw [RecWhred.ofFn_single hns s, List.flatten_singleton, List.map_ofFn]
    congr 1
    funext c
    exact (hIB.ctor s c).2.2.2.2.2.1
  rw [hinput, hRnp, hRnm, hsh'] at hshape
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hshape)
  refine ⟨?_, by rw [(RecWhred.mapM_get hcvs).1], ?_, ?_⟩
  · rw [RecWhred.ofFn_single hns s] at hmo
    revert hmo
    rcases motives' with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> intro hmo <;> simp at hmo
    refine ⟨a.dropLast, a.getLast (by intro h; rw [h] at hmo; simp at hmo),
      by rw [List.dropLast_append_getLast], ?_⟩
    simp only [List.length_dropLast]
    omega
  · rw [hRmin, List.length_ofFn, RecWhred.ofFn_single hns s]; simp
  · intro i cv hcv
    have hi : i < ι.nctors s := by
      have := (List.getElem?_eq_some_iff.mp hcv).1; simpa using this
    rw [List.getElem?_ofFn] at hcv
    simp only [hi, ↓reduceDIte, Option.some.injEq] at hcv
    subst hcv
    have hcl' := hcl s ⟨i, hi⟩
    simp only [hs0, List.take_zero, List.sum_nil, Nat.zero_add] at hcl'
    obtain ⟨mi, hmi, he⟩ := Option.map_eq_some_iff.1 hcl'
    simp only [Prod.mk.injEq] at he
    refine ⟨mi, hmi, by rw [he.1, (hIB.ctor s ⟨i, hi⟩).2.2.2.2.2.1], fun h hh => ?_⟩
    have := congrArg (fun l => (h.member, h.field, h.binders.length) ∈ l) he.2
    simp only [List.mem_map, eq_iff_iff] at this
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 (this.1 ⟨h, hh, rfl⟩)
    have := congrArg Prod.fst hk
    simp only at this
    have := ((ι.ctors s ⟨i, hi⟩).recursiveTarget k).isLt
    omega

/-- `recFix_shape_idx`: `SimRec.recFix_shape` for a block of one inductive with indices whose
minors have no induction hypotheses: the fixpoint binds one λ
per index before the major, in the shape of `recFix_idx_eq`. -/
theorem recFix_shape_idx {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors minors' : List RecMinor} {us : List Level} {F : LBTerm}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hnoih : ∀ mi ∈ minors, mi.ihs = [])
    (hRF : RecFixOf E B σ rv us minors' F) :
    minors' = minors ∧ minors.length = rv.numMinors ∧ minors.length = iv.ctors.length ∧
    (∀ (i : Nat) cv, cvs[i]? = some cv → ∃ mi, minors[i]? = some mi ∧
        mi.fields.length = cv.numFields) ∧
    (∀ c ∈ SimRec.recCs minors, c.1 < rv.numMinors ∧ c.2.1.ihs = []) ∧
    ∃ (indid : InductiveId) (direct : Bool) (nm : BinderName) (ys : List BinderName)
      (x : BinderName), IndIdOf σ iv.name = some indid ∧
      ys.length = rv.numIndices ∧
      F = .fix [⟨nm, ys.foldr .lambda (.lambda x (innerS direct indid rv.numParams
        (SimRec.recCs minors)
        (altG (fun gi B => .bvar (B + 2 + ys.length + (rv.numMinors - 1 - gi))) fun _ => .box))),
        ys.length⟩] 0 ∧
      (direct = false → ∃ l, casesSortLevel iv us = some l ∧ l.isNeverZero = true) ∧
      (direct = true → iv.ctors.length = 1 → FieldsErasable E B iv.name) ∧
      Subsingleton E B T := by
  obtain ⟨ivs, cvs', motives', members, T', ivT, j, direct, hblk', hshape', hml, hmem, -, hivT,
    hj, hd1, hd2, hss, rfl, -, -⟩ := hRF
  rw [hblk] at hblk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
  rw [hshape] at hshape'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hshape')
  obtain ⟨⟨xs, x, rfl, hxs⟩, hcl, hmc, hmin⟩ := rec_minors_idx henv hsub hcr hall hcT hblk hshape
  rw [hall, List.idxOf?_eq_some_iff] at hj
  obtain ⟨hj1, hj2, -⟩ := hj
  simp only [List.length_singleton, Nat.lt_one_iff] at hj1
  subst hj1
  have hT' : T' = T := hj2.symm
  subst hT'
  have hTiv := (RecWhred.recBlock?_single hall hblk).1
  rw [hTiv] at hivT
  cases hivT
  have hlen : minors.length = iv.ctors.length := by omega
  simp [recMembers, Option.bind_eq_some_iff] at hmem
  obtain ⟨indid, hid, masks, hmasks, rfl⟩ := hmem
  have hcvs := (RecWhred.recBlock?_single hall hblk).2
  have hcs : (List.range (min iv.ctors.length minors.length)).map (fun ci =>
      (ci, (minors.take iv.ctors.length)[ci]?.getD default, masks[ci]?.getD #[])) =
      SimRec.recCs minors := by
    unfold SimRec.recCs
    rw [← hlen, Nat.min_self, List.take_length]
    refine List.map_congr_left fun ci hci => ?_
    have hci' := List.mem_range.1 hci
    simp only [List.getD_eq_getElem?_getD, Prod.mk.injEq, true_and]
    obtain ⟨n, hn⟩ : ∃ n, iv.ctors[ci]? = some n := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hml', hmget⟩ := RecWhred.mapM_get hmasks
    obtain ⟨mk, hmk, hfk⟩ := hmget ci n hn
    obtain ⟨-, hcget⟩ := RecWhred.mapM_get hcvs
    obtain ⟨cv, hcv, hcvd⟩ := hcget ci n hn
    obtain ⟨mi, hmi, hmf, -⟩ := hmin ci cv hcv
    rw [hmk, hmi]
    simp only [Option.getD_some]
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hfk
    unfold ctorFields at hk
    unfold EvalEnv.ctorOf? at hcvd
    split at hcvd
    · rename_i cv' hcv'
      cases hcvd
      rw [hcv'] at hk
      cases hk
      rw [hmf]
    · cases hcvd
  have hrc : ∀ c ∈ SimRec.recCs minors,
      c.2.2 = Array.replicate c.2.1.fields.length .keep ∧ c.2.1.ihs = [] := by
    intro c hc
    unfold SimRec.recCs at hc
    obtain ⟨ci, hci, rfl⟩ := List.mem_map.1 hc
    have hci' := List.mem_range.1 hci
    refine ⟨rfl, hnoih _ ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci', Option.getD_some]
    exact List.getElem_mem _
  refine ⟨rfl, hml, hlen, fun i cv h => (hmin i cv h).imp fun _ h => ⟨h.1, h.2.1⟩,
    fun c hc => ⟨by have := SimRec.recCs_fst hc; omega, (hrc c hc).2⟩,
    indid, direct, fixDefName (mkRecName iv.name), xs.map binderNameOf, binderNameOf x, hid,
    by simpa using hxs, ?_, fun h => hd1 h, fun h h1 => hd2 h iv (.head _) h1,
    hss _ (by rw [hall]; exact .head _)⟩
  rw [recFix_idx_eq rv.numMinors rv.numParams direct _ (xs := xs) (x := x) rfl
    (fun c hc => by rw [← hcs] at hrc; exact hrc c hc) (fun _ => .box)]
  simp only [List.length_map, ← hcs]

/-- `eval_recFixOf_idx`: the fixpoint that `RecFixOf` gives for a recursor of a block of one
indexed inductive without recursive fields, with the minors' closed erasures `ws` substituted
(as `Erases.recFix` substitutes them), applied to the index arguments and the major premise,
evaluates as the `case` on the major's value (or, `direct`, the alternative applied to `□`) with
the minors `ws`. -/
theorem eval_recFixOf_idx {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors minors' : List RecMinor} {us : List Level} {F : LBTerm}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hnoih : ∀ mi ∈ minors, mi.ihs = [])
    (hRF : RecFixOf E B σ rv us minors' F)
    {ws : List LBTerm} (hwl : ws.length = rv.numMinors) (hws : ∀ w ∈ ws, closedn 0 w = true)
    {as vs : List LBTerm} {maj mb r : LBTerm} (hl : as.length = rv.numIndices)
    (has : List.Forall₂ (LBEval defaultFlags lenv) as vs) (hmaj : LBEval defaultFlags lenv maj mb) :
    ∃ indid direct, IndIdOf σ iv.name = some indid ∧
      (direct = false → ∃ l, casesSortLevel iv us = some l ∧ l.isNeverZero = true) ∧
      (direct = true → iv.ctors.length = 1 → FieldsErasable E B iv.name) ∧
      (LBEval defaultFlags lenv (innerSD direct indid rv.numParams (SimRec.recCs minors)
          (altG (fun gi _ => ws.getD gi .box) fun _ => .box) mb) r →
        LBEval defaultFlags lenv (mkApps (substl ws.reverse F) (as ++ [maj])) r) := by
  obtain ⟨-, -, -, -, hcs, indid, direct, nm, ys, x, hid, hys, rfl, hd1, hd2, -⟩ :=
    recFix_shape_idx henv hsub hcr hall hcT hblk hshape hnoih hRF
  refine ⟨indid, direct, hid, hd1, hd2, fun h => ?_⟩
  rw [substl_recFix_idx (fun _ => .box) (fun c hc => (hcs c hc).2)
    (fun c hc => (hcs c hc).1) hwl hws]
  exact eval_recFix_idx (fun c hc => (hcs c hc).2) hws (by omega) has hmaj h

/-- `substl` of closed terms moves past closed arguments. -/
theorem substl_mkApps_closed (us : List LBTerm) :
    ∀ (as : List LBTerm) (f : LBTerm), (∀ a ∈ as, closedn 0 a = true) →
      substl us (mkApps f as) = mkApps (substl us f) as
  | [], _, _ => rfl
  | a :: as, f, h => by
    simp only [mkApps]
    rw [substl_mkApps_closed us as (.app f a) fun b hb => h b (.tail _ hb),
      SimRec.substl_app_closed (h a (.head _))]

/-- `eval_recLets_idx`: the let-bound form of the erasure of a spine of such a recursor
(`Erases.recLet`: the minors' erasures `minsE` let-bound around the fixpoint applied to the
indices' and the major's erasures), with the minors' erasures evaluating to closed values `ws`,
evaluates as the substituted form of `eval_recFixOf_idx`. -/
theorem eval_recLets_idx {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors minors' : List RecMinor} {us : List Level} {F : LBTerm}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hnoih : ∀ mi ∈ minors, mi.ihs = [])
    (hRF : RecFixOf E B σ rv us minors' F)
    {minsE ws : List LBTerm} (hlm : minsE.length = rv.numMinors) (hwl : ws.length = rv.numMinors)
    (hev : ∀ (i : Nat) m w, minsE[i]? = some m → ws[i]? = some w → LBEval defaultFlags lenv m w)
    (hclE : ∀ m ∈ minsE, closedn 0 m = true) (hws : ∀ w ∈ ws, closedn 0 w = true)
    {as vs : List LBTerm} {maj mb r : LBTerm} (hcla : ∀ a ∈ as, closedn 0 a = true)
    (hclm : closedn 0 maj = true) (hl : as.length = rv.numIndices)
    (has : List.Forall₂ (LBEval defaultFlags lenv) as vs) (hmaj : LBEval defaultFlags lenv maj mb) :
    ∃ indid direct, IndIdOf σ iv.name = some indid ∧
      (direct = false → ∃ l, casesSortLevel iv us = some l ∧ l.isNeverZero = true) ∧
      (direct = true → iv.ctors.length = 1 → FieldsErasable E B iv.name) ∧
      (LBEval defaultFlags lenv (innerSD direct indid rv.numParams (SimRec.recCs minors)
          (altG (fun gi _ => ws.getD gi .box) fun _ => .box) mb) r →
        LBEval defaultFlags lenv (recLets 0 (minsE.zip minors')
          (mkApps F ((as ++ [maj]).map (lbLift rv.numMinors 0)))) r) := by
  obtain ⟨indid, direct, hid, hd1, hd2, heval⟩ :=
    eval_recFixOf_idx henv hsub hcr hall hcT hblk hshape hnoih hRF hwl hws hl has hmaj
  refine ⟨indid, direct, hid, hd1, hd2, fun h => ?_⟩
  have hcl' : ∀ a ∈ as ++ [maj], closedn 0 a = true := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hcla a ha
    · rw [List.mem_singleton.1 ha]; exact hclm
  have hlift : (as ++ [maj]).map (lbLift rv.numMinors 0) = as ++ [maj] := by
    conv_rhs => rw [← List.map_id (as ++ [maj])]
    exact List.map_congr_left fun a ha => lbLift_closedn _ _ 0 (hcl' a ha)
  have hclZ : ∀ p ∈ minsE.zip minors', closedn 0 p.1 = true :=
    fun p hp => hclE p.1 (List.of_mem_zip hp).1
  rw [hlift, RecLam.recLets_closed _ 0 _ hclZ]
  have hmn := (RecLam.RecFixOf.closed hRF).1
  refine eval_letChain _ ws _ r (by simp; omega) ?_ hclZ hws ?_
  · intro i p w hp hw
    rw [List.getElem?_zip_eq_some] at hp
    exact hev i p.1 w hp.1 hw
  · rw [substl_mkApps_closed _ _ _ hcl']
    exact heval h

/-- `recFix_shape_simple_idx`: `SimRec.recFix_shape` for a block of one inductive with indices
whose induction hypotheses take no arguments (`recShapeGen`'s premise; any field positions): the
fixpoint of `RecFixOf` binds one λ per index before the major, and its recursive calls apply it to
`□` for each index (`recFix_simple_idx_eq`). -/
theorem recFix_shape_simple_idx {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors minors' : List RecMinor} {us : List Level} {F : LBTerm}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hbin : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hRF : RecFixOf E B σ rv us minors' F) :
    minors' = minors ∧ minors.length = rv.numMinors ∧ minors.length = iv.ctors.length ∧
    (∀ c ∈ SimRec.recCs minors, c.1 < rv.numMinors ∧ SimpleAlt c) ∧
    ∃ (indid : InductiveId) (direct : Bool) (nm : BinderName) (ys : List BinderName)
      (x : BinderName), IndIdOf σ iv.name = some indid ∧ ys.length = rv.numIndices ∧
      F = .fix [⟨nm, ys.foldr .lambda (.lambda x (innerS direct indid rv.numParams
        (SimRec.recCs minors)
        (altG (fun gi B => .bvar (B + 2 + ys.length + (rv.numMinors - 1 - gi)))
          (fixvIdx ys.length)))), ys.length⟩] 0 ∧
      (direct = false → ∃ l, casesSortLevel iv us = some l ∧ l.isNeverZero = true) ∧
      (direct = true → iv.ctors.length = 1 → FieldsErasable E B iv.name) ∧
      Subsingleton E B T := by
  obtain ⟨ivs, cvs', motives', members, T', ivT, j, direct, hblk', hshape', hml, hmem, -, hivT,
    hj, hd1, hd2, hss, rfl, -, -⟩ := hRF
  rw [hblk] at hblk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
  rw [hshape] at hshape'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hshape')
  obtain ⟨⟨xs, x, rfl, hxs⟩, hcl, hmc, hmin⟩ := rec_minors_idx henv hsub hcr hall hcT hblk hshape
  rw [hall, List.idxOf?_eq_some_iff] at hj
  obtain ⟨hj1, hj2, -⟩ := hj
  simp only [List.length_singleton, Nat.lt_one_iff] at hj1
  subst hj1
  have hT' : T' = T := hj2.symm
  subst hT'
  have hTiv := (RecWhred.recBlock?_single hall hblk).1
  rw [hTiv] at hivT
  cases hivT
  have hlen : minors.length = iv.ctors.length := by omega
  simp [recMembers, Option.bind_eq_some_iff] at hmem
  obtain ⟨indid, hid, masks, hmasks, rfl⟩ := hmem
  have hcvs := (RecWhred.recBlock?_single hall hblk).2
  have hcs : (List.range (min iv.ctors.length minors.length)).map (fun ci =>
      (ci, (minors.take iv.ctors.length)[ci]?.getD default, masks[ci]?.getD #[])) =
      SimRec.recCs minors := by
    unfold SimRec.recCs
    rw [← hlen, Nat.min_self, List.take_length]
    refine List.map_congr_left fun ci hci => ?_
    have hci' := List.mem_range.1 hci
    simp only [List.getD_eq_getElem?_getD, Prod.mk.injEq, true_and]
    obtain ⟨n, hn⟩ : ∃ n, iv.ctors[ci]? = some n := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hml', hmget⟩ := RecWhred.mapM_get hmasks
    obtain ⟨mk, hmk, hfk⟩ := hmget ci n hn
    obtain ⟨-, hcget⟩ := RecWhred.mapM_get hcvs
    obtain ⟨cv, hcv, hcvd⟩ := hcget ci n hn
    obtain ⟨mi, hmi, hmf, -⟩ := hmin ci cv hcv
    rw [hmk, hmi]
    simp only [Option.getD_some]
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hfk
    unfold ctorFields at hk
    unfold EvalEnv.ctorOf? at hcvd
    split at hcvd
    · rename_i cv' hcv'
      cases hcvd
      rw [hcv'] at hk
      cases hk
      rw [hmf]
    · cases hcvd
  have hsimple : ∀ c ∈ SimRec.recCs minors, SimpleAlt c := by
    intro c hc
    unfold SimRec.recCs at hc
    obtain ⟨ci, hci, rfl⟩ := List.mem_map.1 hc
    have hci' := List.mem_range.1 hci
    obtain ⟨cv, hcv⟩ : ∃ cv, cvs[ci]? = some cv :=
      ⟨_, List.getElem?_eq_getElem (by rw [hcl]; omega)⟩
    obtain ⟨mi, hmi, -, hmem0⟩ := hmin ci cv hcv
    rw [List.getD_eq_getElem?_getD, hmi, Option.getD_some]
    simp only [SimpleAlt]
    refine ⟨trivial, fun h hh => ⟨?_, hmem0 h hh, ?_⟩⟩
    · exact hbin mi (List.mem_of_getElem? hmi) h hh
    · exact SimRec.recShape_ih_field_lt hshape mi (List.mem_of_getElem? hmi) h hh
  refine ⟨rfl, hml, hlen,
    fun c hc => ⟨by have := SimRec.recCs_fst hc; omega, hsimple c hc⟩,
    indid, direct, fixDefName (mkRecName iv.name), xs.map binderNameOf, binderNameOf x, hid,
    by simpa using hxs, ?_, fun h => hd1 h, fun h h1 => hd2 h iv (.head _) h1,
    hss _ (by rw [hall]; exact .head _)⟩
  rw [recFix_simple_idx_eq rv.numMinors rv.numParams direct _ (xs := xs) (x := x) rfl
    (fun c hc => by rw [← hcs] at hsimple; exact hsimple c hc)]
  simp only [List.length_map, ← hcs]

/-- `eval_recFixOf_simple_idx`: the fixpoint that `RecFixOf` gives for a recursor of a block of
one indexed inductive whose induction hypotheses take no arguments, with the minors' closed
erasures `ws` substituted, applied to the index arguments and the major premise, evaluates as the
`case` on the major's value (or, `direct`, the alternative applied to `□`) with the minors `ws`
and the recursive calls the fixpoint applied to `□` for each index. -/
theorem eval_recFixOf_simple_idx {σ : EvalEnv} (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors minors' : List RecMinor} {us : List Level} {F : LBTerm}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hbin : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hRF : RecFixOf E B σ rv us minors' F)
    {ws : List LBTerm} (hwl : ws.length = rv.numMinors) (hws : ∀ w ∈ ws, closedn 0 w = true)
    {as vs : List LBTerm} {maj mb r : LBTerm} (hl : as.length = rv.numIndices)
    (has : List.Forall₂ (LBEval defaultFlags lenv) as vs) (hmaj : LBEval defaultFlags lenv maj mb) :
    ∃ (indid : InductiveId) (direct : Bool) (nm : BinderName) (ys : List BinderName)
      (x : BinderName), IndIdOf σ iv.name = some indid ∧ ys.length = rv.numIndices ∧
      substl ws.reverse F = recFIXI nm ys x direct indid rv.numParams (SimRec.recCs minors) ws ∧
      (direct = false → ∃ l, casesSortLevel iv us = some l ∧ l.isNeverZero = true) ∧
      (direct = true → iv.ctors.length = 1 → FieldsErasable E B iv.name) ∧
      (LBEval defaultFlags lenv (innerSD direct indid rv.numParams (SimRec.recCs minors)
          (altG (fun gi _ => ws.getD gi .box) fun _ =>
            mkApps (recFIXI nm ys x direct indid rv.numParams (SimRec.recCs minors) ws)
              (List.replicate ys.length .box)) mb) r →
        LBEval defaultFlags lenv (mkApps (substl ws.reverse F) (as ++ [maj])) r) := by
  obtain ⟨-, -, -, hcs, indid, direct, nm, ys, x, hid, hys, rfl, hd1, hd2, -⟩ :=
    recFix_shape_simple_idx henv hsub hcr hall hcT hblk hshape hbin hRF
  have hsub' : substl ws.reverse _ = recFIXI nm ys x direct indid rv.numParams
      (SimRec.recCs minors) ws :=
    substl_recFix_simple_idx (fun c hc => (hcs c hc).2) (fun c hc => (hcs c hc).1) hwl hws
  refine ⟨indid, direct, nm, ys, x, hid, hys, hsub', hd1, hd2, fun h => ?_⟩
  rw [hsub']
  exact eval_recFix_simple_idx (fun c hc => (hcs c hc).2) hws (by omega) has hmaj h

/-- Witness of `eval_fix_lams`'s hypotheses: the fixpoint `fix f. λ i x. x` (one index) applied to
`□ □` evaluates to `□`. -/
example (nm y x : BinderName) :
    LBEval defaultFlags lenv
      (mkApps (.fix [⟨nm, [y].foldr .lambda (.lambda x (.bvar 0)), [y].length⟩] 0)
        ([.box] ++ [.box]))
      .box :=
  eval_fix_lams (I := .bvar 0) rfl rfl (.cons (.atom rfl) .nil) (.atom rfl) (.atom rfl)

/-- Witness of `eval_recFix_simple_idx`'s hypotheses: the fixpoint of a block with one index and
one constructor without fields (`direct`), the minor `□`, applied to `□ □`, evaluates to `□`. -/
example (nm y x : BinderName) (indid : InductiveId) :
    LBEval defaultFlags lenv (mkApps (recFIXI nm [y] x true indid 0
      [(0, { name := .anonymous, fields := [], ihs := [] }, #[])] [.box]) ([.box] ++ [.box]))
      .box :=
  eval_recFix_simple_idx (by simp [SimpleAlt]) (by simp [closedn]) rfl (.cons (.atom rfl) .nil)
    (.atom rfl) (.atom rfl)

end EraseProof.RecIdx
