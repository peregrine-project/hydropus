import EraseProof.Simulation.RecFix
import EraseProof.Core.StepsRecMut

/-!
# The fixpoint of a block recursor: substitution and unfolding

The block forms of the lemmas of `Simulation/RecFix.lean` for the alternatives `altGM` of the
fixpoint `recFix` of a block of `n` members: closed substitutions move through `innerS` to the
heads (the minors) and the recursive calls (`csubst_innerSM`, `foldl_csubst_innerSM`,
`csubst0_innerSM`), and the fields substituted into an alternative's body give the minor applied to
the fields and to the recursive calls into the members (`substl_recAltSM`).
-/

open Lean Erasure

namespace EraseProof

namespace RecFix

open TargetSubst TargetLift RecEval MutFrag

/-- A closed substitution above the fields moves to the head and the recursive calls. -/
theorem csubst_recAltSM {t : LBTerm} (H : LBTerm) (fixv : Nat → LBTerm) (B j : Nat)
    (ihs : List RecIH) (hih : ∀ h ∈ ihs, h.field < B) :
    csubst t (j + B) (recAltSM H B fixv ihs) =
      recAltSM (csubst t (j + B) H) B (fun m => csubst t (j + B) (fixv m)) ihs := by
  unfold recAltSM
  rw [RecLam.csubst_mkApps]
  congr 1
  simp only [List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun f hf => ?_
    have := List.mem_range.1 hf
    simp only [Function.comp_apply, csubst]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · refine List.map_congr_left fun h hh => ?_
    have := hih h hh
    simp only [Function.comp_apply, csubst]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem length_altGM (H : Nat → Nat → LBTerm) (fixv : Nat → Nat → LBTerm)
    (c : Nat × RecMinor × ConstructorArgMask) :
    (altGM H fixv c).1.length = c.2.1.fields.length := by
  obtain ⟨gi, mi, mask⟩ := c
  exact length_altNames mi

/-- A closed substitution at a positive index moves through `innerS` to the alternatives' heads
and recursive calls. -/
theorem csubst_innerSM {t : LBTerm} (direct : Bool) (indid : InductiveId) (npars : Nat)
    (cs : List (Nat × RecMinor × ConstructorArgMask)) (H : Nat → Nat → LBTerm)
    (fixv : Nat → Nat → LBTerm) (d : Nat) (hd : 0 < d)
    (hcs : ∀ c ∈ cs, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length) :
    csubst t d (innerS direct indid npars cs (altGM H fixv)) =
      innerS direct indid npars cs (altGM (fun c B => csubst t (d + B) (H c B))
        (fun B m => csubst t (d + B) (fixv B m))) := by
  unfold innerS
  split
  · rename_i c
    obtain ⟨gi, mi, mask⟩ := c
    simp only [altGM]
    rw [csubst_foldl_app, csubst_foldr_lambda, length_altNames,
      csubst_recAltSM _ _ _ d _ (hcs _ (.head _))]
    congr 1
    simp only [List.map_replicate, csubst]
  · simp only [csubst]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    rw [csubstB_eq, List.map_map]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨gi, mi, mask⟩ := c
    simp only [Function.comp_apply, altGM, length_altNames]
    rw [csubst_recAltSM _ _ _ d _ (hcs _ hc)]

/-- Closed substitutions in turn move through `innerS` at a positive index. -/
theorem foldl_csubst_innerSM (direct : Bool) (indid : InductiveId) (npars : Nat)
    (cs : List (Nat × RecMinor × ConstructorArgMask)) (d : Nat) (hd : 0 < d)
    (hcs : ∀ c ∈ cs, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length) :
    ∀ (us : List LBTerm) (H : Nat → Nat → LBTerm) (fixv : Nat → Nat → LBTerm),
      us.foldl (fun b u => csubst u d b) (innerS direct indid npars cs (altGM H fixv)) =
        innerS direct indid npars cs (altGM
          (fun c B => us.foldl (fun b u => csubst u (d + B) b) (H c B))
          (fun B m => us.foldl (fun b u => csubst u (d + B) b) (fixv B m)))
  | [], H, fixv => rfl
  | u :: us, H, fixv => by
    simp only [List.foldl_cons]
    rw [csubst_innerSM direct indid npars cs H fixv d hd hcs, foldl_csubst_innerSM direct indid
      npars cs d hd hcs us]

/-- The closed substitution of the major premise into `innerS` with closed heads and recursive
calls. -/
theorem csubst0_innerSM {t : LBTerm} (direct : Bool) (indid : InductiveId) (npars : Nat)
    (cs : List (Nat × RecMinor × ConstructorArgMask)) (H : Nat → Nat → LBTerm)
    (fixv : Nat → Nat → LBTerm) (hH : ∀ c B, closedn 0 (H c B) = true)
    (hf : ∀ B m, closedn 0 (fixv B m) = true)
    (hcs : ∀ c ∈ cs, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length) :
    csubst t 0 (innerS direct indid npars cs (altGM H fixv)) =
      innerSD direct indid npars cs (altGM H fixv) t := by
  have halt : ∀ c ∈ cs, csubst t (0 + (altGM H fixv c).1.length) (altGM H fixv c).2 =
      (altGM H fixv c).2 := by
    intro c hc
    obtain ⟨gi, mi, mask⟩ := c
    simp only [altGM, length_altNames]
    rw [csubst_recAltSM _ _ _ 0 _ (hcs _ hc), csubst_closedn t _ 0 _ (hH _ _) (Nat.zero_le _)]
    congr 1
    funext m
    exact csubst_closedn t _ 0 _ (hf _ _) (Nat.zero_le _)
  unfold innerS innerSD
  split
  · rename_i c
    rw [csubst_foldl_app, csubst_foldr_lambda, halt c (.head _)]
    simp only [List.map_replicate, csubst]
  · simp only [csubst, ↓reduceIte]
    congr 1
    rw [csubstB_eq, List.map_map]
    refine List.map_congr_left fun c hc => ?_
    simp only [Function.comp_apply]
    rw [halt c hc]

/-- A closed substitution in turn of every field into an alternative's body (block form). -/
theorem substl_recAltSM {H : LBTerm} {fixv : Nat → LBTerm} (hH : closedn 0 H = true)
    (hf : ∀ m, closedn 0 (fixv m) = true)
    {us : List LBTerm} (hus : ∀ u ∈ us, closedn 0 u = true) (ihs : List RecIH)
    (hih : ∀ h ∈ ihs, h.field < us.length) :
    substl us.reverse (recAltSM H us.length fixv ihs) =
      mkApps H (us ++ ihs.map fun h => .app (fixv h.member) (us.getD h.field .box)) := by
  have hus' : ∀ u ∈ us.reverse, closedn 0 u = true := fun u hu => hus u (List.mem_reverse.1 hu)
  have hbv : ∀ f, f < us.length → substl us.reverse (.bvar (us.length - 1 - f)) = us.getD f .box := by
    intro f hf
    unfold substl
    have := foldl_csubst_bvar us.reverse 0 (us.length - 1 - f) hus'
    rw [Nat.zero_add] at this
    have hlt : us.length - 1 - f < us.reverse.length := by simp; omega
    rw [this, dif_pos hlt, List.getElem_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hf, Option.getD_some]
    congr 1
    try simp only [List.length_reverse]
    omega
  have hcl : ∀ t, closedn 0 t = true → substl us.reverse t = t := fun t ht => by
    unfold substl; exact foldl_csubst_closed ht 0 _
  have happ : ∀ (f : LBTerm) (as : List LBTerm),
      substl us.reverse (mkApps f as) = mkApps (substl us.reverse f) (as.map (substl us.reverse)) := by
    intro f as
    unfold substl
    induction us.reverse generalizing f as with
    | nil => simp
    | cons u l ih =>
      simp only [List.foldl_cons]
      rw [RecLam.csubst_mkApps, ih, List.map_map]
      rfl
  unfold recAltSM
  rw [happ, hcl H hH, List.map_append, List.map_map, List.map_map]
  congr 1
  congr 1
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    simp only [List.length_map, List.length_range] at h1
    rw [hbv i h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  · refine List.map_congr_left fun h hh => ?_
    simp only [Function.comp_apply]
    show substl us.reverse (.app (fixv h.member) _) = _
    have : ∀ (a b : LBTerm), substl us.reverse (.app a b) = .app (substl us.reverse a) (substl us.reverse b) := by
      intro a b
      have := happ a [b]
      simpa [mkApps] using this
    rw [this, hcl _ (hf _), hbv _ (hih h hh)]

/-- The bodies of the fixpoint of a block in the simple shape, for heads `H` and recursive calls
`fixv`: one λ for the major premise around `innerS`. -/
def fixDefsM (direct : Bool) (npars : Nat) (H : Nat → Nat → LBTerm) (fixv : Nat → Nat → LBTerm)
    (members : List RecMember) : List (@FixDef LBTerm) :=
  members.map fun mem => ⟨fixDefName (mkRecName mem.name),
    .lambda (binderNameOf (mem.binders.headD .anonymous))
      (innerS direct mem.indid npars mem.minors (altGM H fixv)), 0⟩

/-- In the simple shape, the fixpoint of a block is `fixDefsM` at the bound variables of the
minors and of the fixpoint's bodies. -/
theorem recFix_simpleM {N npars : Nat} {direct : Bool} {members : List RecMember} {j : Nat}
    (hok : MembersOK N members) :
    recFix N npars direct members j =
      .fix (fixDefsM direct npars (headM N members.length) (callM members.length) members) j := by
  rw [recFix_eq]
  unfold fixDefsM
  congr 1
  refine List.map_congr_left fun mem hmem => ?_
  obtain ⟨hb, hc⟩ := hok mem hmem
  obtain ⟨x, hx⟩ : ∃ x, mem.binders = [x] := match mem.binders, hb with | [x], _ => ⟨x, rfl⟩
  simp only [hx, List.length_singleton, Nat.sub_self, List.foldr_cons, List.foldr_nil,
    List.headD_cons]
  congr 2
  refine innerS_congr fun c hc' => ?_
  exact altF_simpleM N members (fun m hm => (hok m hm).1) (hc c hc').1

theorem csubstD_map (t : LBTerm) (k : Nat) : ∀ ds : List (@FixDef LBTerm),
    csubstD t k ds = ds.map fun d => ⟨d.name, csubst t k d.body, d.principalArgIdx⟩
  | [] => rfl
  | ⟨nm, b, r⟩ :: ds => by rw [csubstD, csubstD_map t k ds]; rfl

/-- `substl` at the top of a fixpoint whose bodies are each one λ substitutes at index `n + 1` in
each body under its λ. -/
theorem substl_fixLam (members : List RecMember) (j : Nat) (nm x : RecMember → BinderName) :
    ∀ (us : List LBTerm) (I : RecMember → LBTerm),
      substl us (.fix (members.map fun mem => ⟨nm mem, .lambda (x mem) (I mem), 0⟩) j) =
        .fix (members.map fun mem => ⟨nm mem, .lambda (x mem)
          (us.foldl (fun b u => csubst u (members.length + 1) b) (I mem)), 0⟩) j
  | [], I => rfl
  | u :: us, I => by
    unfold substl
    rw [List.foldl_cons]
    have h0 : csubst u 0 (.fix (members.map fun mem => ⟨nm mem, .lambda (x mem) (I mem), 0⟩) j) =
        .fix (members.map fun mem => ⟨nm mem, .lambda (x mem)
          (csubst u (members.length + 1) (I mem)), 0⟩) j := by
      simp only [csubst, csubstD_map, List.length_map, Nat.zero_add, List.map_map]
      rfl
    rw [h0]
    exact substl_fixLam members j nm x us (fun mem => csubst u (members.length + 1) (I mem))

/-- The minors' erasures `ws` (closed, one per minor) substituted into the fixpoint of a block in
the simple shape: the heads become the erasures, the recursive calls stay. The block form of
`substl_recFix`. -/
theorem substl_recFixM {N npars : Nat} {direct : Bool} {members : List RecMember} {j : Nat}
    (hok : MembersOK N members) {ws : List LBTerm} (hwl : ws.length = N)
    (hws : ∀ w ∈ ws, closedn 0 w = true) :
    substl ws.reverse (recFix N npars direct members j) =
      .fix (fixDefsM direct npars (fun gi _ => ws.getD gi .box) (callM members.length)
        members) j := by
  have hws' : ∀ u ∈ ws.reverse, closedn 0 u = true := fun u hu => hws u (List.mem_reverse.1 hu)
  rw [recFix_simpleM hok]
  unfold fixDefsM
  rw [substl_fixLam]
  congr 1
  refine List.map_congr_left fun mem hmem => ?_
  obtain ⟨-, hc⟩ := hok mem hmem
  have hcs : ∀ c ∈ mem.minors, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length :=
    fun c hc' h hh => ((hc c hc').1.2 h hh).2.2
  rw [foldl_csubst_innerSM _ _ _ _ _ (by omega) hcs]
  refine congrArg (fun b => (⟨_, .lambda _ b, 0⟩ : @FixDef LBTerm)) (innerS_congr fun c hc' => ?_)
  obtain ⟨gi, mi, mask⟩ := c
  have hgi : gi < N := (hc _ hc').2
  simp only [altGM]
  congr 2
  · unfold headM
    rw [show mi.fields.length + 1 + members.length + (N - 1 - gi) =
        (members.length + 1 + mi.fields.length) + (N - 1 - gi) by omega,
      foldl_csubst_bvar _ _ _ hws']
    have hlt : N - 1 - gi < ws.reverse.length := by simp; omega
    rw [dif_pos hlt, List.getElem_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1
    try simp only [List.length_reverse]
    omega
  · funext m
    unfold callM
    have hn : 0 < members.length := List.length_pos_of_mem hmem
    exact foldl_csubst_bvar_lt (by omega) _

theorem closedn_getDM {ws : List LBTerm} (hws : ∀ w ∈ ws, closedn 0 w = true) (i : Nat) :
    closedn 0 (ws.getD i .box) = true := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => rfl
  | some w => exact hws w (List.mem_of_getElem? h)

/-- `substl` under a λ. -/
theorem substl_lambda (x : BinderName) : ∀ (us : List LBTerm) (b : LBTerm),
    substl us (.lambda x b) = .lambda x (us.foldl (fun b u => csubst u 1 b) b)
  | [], b => rfl
  | u :: us, b => by
    unfold substl
    rw [List.foldl_cons]
    exact substl_lambda x us (csubst u 1 b)

/-- λ□'s `eval_fix` and `eval_beta` on the fixpoint of a block with the minors' erasures
substituted: the body of the member `j` is unfolded at the major's value, the recursive calls into
the member `m` are the fixpoint at `m`. The block form of `eval_recFIX`. -/
theorem eval_recFIXM {lenv : GlobalDeclarations} {N npars : Nat} {direct : Bool}
    {members : List RecMember} (hok : MembersOK N members) {ws : List LBTerm}
    (hws : ∀ w ∈ ws, closedn 0 w = true)
    (hcl : closedn 0 (.fix (fixDefsM direct npars (fun gi _ => ws.getD gi .box)
      (callM members.length) members) 0) = true)
    {j : Nat} {mem : RecMember} (hmem : members[j]? = some mem) {maj' mb r : LBTerm}
    (hmaj : LBEval defaultFlags lenv maj' mb)
    (h : LBEval defaultFlags lenv (innerSD direct mem.indid npars mem.minors
      (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix (fixDefsM direct npars
        (fun gi _ => ws.getD gi .box) (callM members.length) members) m) mb) r) :
    LBEval defaultFlags lenv (.app (.fix (fixDefsM direct npars (fun gi _ => ws.getD gi .box)
      (callM members.length) members) j) maj') r := by
  set defs := fixDefsM direct npars (fun gi _ => ws.getD gi .box) (callM members.length) members
    with hdefs
  have hlen : defs.length = members.length := by simp [hdefs, fixDefsM]
  have hdj : defs[j]? = some ⟨fixDefName (mkRecName mem.name),
      .lambda (binderNameOf (mem.binders.headD .anonymous))
        (innerS direct mem.indid npars mem.minors
          (altGM (fun gi _ => ws.getD gi .box) (callM members.length))), 0⟩ := by
    simp [hdefs, fixDefsM, hmem]
  obtain ⟨-, hc⟩ := hok mem (List.mem_of_getElem? hmem)
  have hcs : ∀ c ∈ mem.minors, ∀ h ∈ c.2.1.ihs, h.field < c.2.1.fields.length :=
    fun c hc' h hh => ((hc c hc').1.2 h hh).2.2
  have hclm : ∀ m, closedn 0 (.fix defs m) = true := fun m => by
    simpa [closedn] using hcl
  have hfs : ∀ u ∈ fixSubst defs, closedn 0 u = true := by
    intro u hu
    unfold fixSubst at hu
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hu
    exact hclm m
  refine .fix (mfix := defs) (idx := j) (argsv := []) (fn := substl (fixSubst defs)
    (.lambda (binderNameOf (mem.binders.headD .anonymous))
      (innerS direct mem.indid npars mem.minors
        (altGM (fun gi _ => ws.getD gi .box) (callM members.length))))) rfl (.atom rfl) hmaj
    (by rw [cunfoldFix, hdj]; rfl) ?_
  rw [mkApps, substl_lambda]
  refine .beta (.atom rfl) (LBEval.self hmaj) ?_
  rw [foldl_csubst_innerSM _ _ _ _ _ (by omega) hcs]
  have hH : ∀ gi B, (fixSubst defs).foldl (fun b u => csubst u (1 + B) b) (ws.getD gi .box) =
      ws.getD gi .box := fun gi B => foldl_csubst_closed (closedn_getDM hws gi) _ _
  have hC : ∀ B m, m < members.length → (fixSubst defs).foldl (fun b u => csubst u (1 + B) b)
      (callM members.length B m) = .fix defs m := by
    intro B m hm
    unfold callM
    rw [show B + 1 + (members.length - 1 - m) = (1 + B) + (members.length - 1 - m) by omega,
      foldl_csubst_bvar _ _ _ hfs]
    have hlt : members.length - 1 - m < (fixSubst defs).length := by
      simp [fixSubst, hlen]; omega
    rw [dif_pos hlt]
    simp only [fixSubst, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
      hlen]
    congr 1
    omega
  rw [show innerS direct mem.indid npars mem.minors (altGM
      (fun c B => (fixSubst defs).foldl (fun b u => csubst u (1 + B) b) (ws.getD c .box))
      (fun B m => (fixSubst defs).foldl (fun b u => csubst u (1 + B) b) (callM members.length B m))) =
      innerS direct mem.indid npars mem.minors
        (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix defs m) from
    innerS_congr fun c hc' => by
      obtain ⟨gi, mi, mask⟩ := c
      simp only [altGM, hH]
      congr 1
      unfold recAltSM
      congr 1
      congr 1
      refine List.map_congr_left fun ih hih => ?_
      show LBTerm.app _ _ = LBTerm.app _ _
      beta_reduce
      rw [hC _ _ ((hc _ hc').1.2 ih hih).2.1]]
  rwa [csubst0_innerSM _ _ _ _ _ _ (fun c _ => closedn_getDM hws c) (fun _ m => hclm m) hcs]

end RecFix

end EraseProof
