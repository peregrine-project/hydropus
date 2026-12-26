import Middle.RouteRR.RcM.Ops

/-!
# The operations of a block, by induction on the emitted block

* `NOk c L`, `POk c P`: the names (labels) stand for different values (blocks) of `c`, of the recorded types.
* `termD_shaped`: the terminators.
* `buildOps_spec`: the operations of a block, appended at its end, have the shapes of the emitted ones, in every
  context that extends the one after the last of them.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)

namespace Middle.RouteRR.RcM

variable {c c' c'' : WfIRContext OpCode} {L L' L'' : Names} {P : Labels}

/-- The names stand for different values, of the recorded types. -/
structure NOk (c : WfIRContext OpCode) (L : Names) : Prop where
  inb : ∀ {s p t}, L.lookup s = some (p, t) → p.InBounds c.raw
  ty : ∀ {s p t}, L.lookup s = some (p, t) → p.getType! c.raw = Tm t
  inj : ∀ {s s' p t t'}, L.lookup s = some (p, t) → L.lookup s' = some (p, t') → s = s'

/-- The labels stand for different blocks, with arguments of the recorded types. -/
structure POk (c : WfIRContext OpCode) (P : Labels) : Prop where
  inb : ∀ {l β ts}, P.lookup l = some (β, ts) → β.InBounds c.raw
  nargs : ∀ {l β ts}, P.lookup l = some (β, ts) → β.getNumArguments! c.raw = ts.length
  argIn : ∀ {l β ts}, P.lookup l = some (β, ts) → ∀ j, j < ts.length →
    (ValuePtr.blockArgument (β.getArgument j)).InBounds c.raw
  argTy : ∀ {l β ts}, P.lookup l = some (β, ts) → ∀ j t, ts[j]? = some t →
    (ValuePtr.blockArgument (β.getArgument j)).getType! c.raw = Tm t
  inj : ∀ {l l' β ts ts'}, P.lookup l = some (β, ts) → P.lookup l' = some (β, ts') → l = l'

theorem NOk.ext (h : NOk c L) (e : Ext c c') : NOk c' L :=
  ⟨fun hl => e.val (h.inb hl), fun hl => (e.ty (h.inb hl)).trans (h.ty hl), h.inj⟩

theorem POk.ext (h : POk c P) (e : Ext c c') : POk c' P :=
  ⟨fun hl => e.blk (h.inb hl), fun hl => (e.nargs (h.inb hl)).trans (h.nargs hl),
    fun hl j hj => e.val (h.argIn hl j hj),
    fun hl j t hj => (e.ty (h.argIn hl j (List.getElem?_eq_some_iff.1 hj).1)).trans (h.argTy hl j t hj), h.inj⟩

theorem NOk.vm_inj (h : NOk c L) : L.vm.Inj := by
  intro s t p hs ht
  simp only [Names.vm, Option.map_eq_some_iff] at hs ht
  obtain ⟨⟨p1, t1⟩, h1, rfl⟩ := hs
  obtain ⟨⟨p2, t2⟩, h2, he⟩ := ht
  simp only at he
  subst he
  exact h.inj h1 h2

theorem NOk.nil : NOk c [] := ⟨by simp, by simp, by simp⟩
theorem POk.nil : POk c [] := ⟨by simp, by simp, by simp, by simp, by simp⟩

/-- Binding a new name to a new value. -/
theorem bind_spec {r : String} {p : ValuePtr} {t : MTy} (h : bind L r p t = some L') (hL : NOk c L)
    (hp : p.InBounds c.raw) (ht : p.getType! c.raw = Tm t) (hnew : ∀ s q u, L.lookup s = some (q, u) → q ≠ p) :
    NOk c L' ∧ L.Le L' ∧ L'.lookup r = some (p, t) ∧
      ∀ s q u, L'.lookup s = some (q, u) → q = p ∨ L.lookup s = some (q, u) := by
  unfold bind at h
  split at h
  · cases h
  · rename_i hr
    cases h
    have hlk : ∀ s, List.lookup s ((r, p, t) :: L) = if s = r then some (p, t) else L.lookup s := by
      intro s
      by_cases hs : s = r
      · simp [List.lookup, hs]
      · simp [List.lookup, hs, beq_eq_false_iff_ne.2 hs]
    refine ⟨⟨fun {s q u} hl => ?_, fun {s q u} hl => ?_, fun {s s' q u u'} hl hl' => ?_⟩, fun s q hl => ?_, ?_,
      fun s q u hl => ?_⟩
    · rw [hlk] at hl
      split at hl
      · cases hl; exact hp
      · exact hL.inb hl
    · rw [hlk] at hl
      split at hl
      · cases hl; exact ht
      · exact hL.ty hl
    · rw [hlk] at hl hl'
      split at hl <;> split at hl'
      · rename_i h1 h2; rw [h1, h2]
      · cases hl; exact absurd rfl (hnew _ _ _ hl')
      · cases hl'; exact absurd rfl (hnew _ _ _ hl)
      · exact hL.inj hl hl'
    · rw [hlk]
      split
      · rename_i he; rw [he, hr] at hl; cases hl
      · exact hl
    · simp [hlk]
    · rw [hlk] at hl
      split at hl
      · cases hl; exact .inl rfl
      · exact .inr hl

/-! ## The terminators -/

theorem blkOf_argTy {l : String} {args : List MArg} {β : BlockPtr} (hP : POk c P)
    (h : blkOf P l (args.map (·.2)) = some β) (j : Nat) (hj : j < args.length) :
    (ValuePtr.blockArgument (β.getArgument j)).getType! c.raw = Tm args[j].2 :=
  hP.argTy (blkOf_lookup h) j _ (by simp [hj])

theorem mapM_blkOf {β : Type} (f : β → String) : ∀ {cs : List β} {βs : List BlockPtr},
    cs.mapM (fun q => blkOf P (f q) []) = some βs → βs.length = cs.length ∧
      ∀ j (h : j < cs.length) (h2 : j < βs.length), P.ptr (f cs[j]) = some βs[j]
  | [], βs, h => by
    obtain rfl : βs = [] := by simpa using h.symm
    exact ⟨rfl, fun j hj => absurd hj (by simp)⟩
  | q :: cs, βs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, hp, qs, hq, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_blkOf f hq
    refine ⟨by simp [h1], fun j hj hj2 => ?_⟩
    cases j with
    | zero => exact blkOf_ptr hp
    | succ j => exact h2 j (by simpa using hj) (by simpa using hj2)

theorem mapM_valOf_get {as : List MArg} {ps : List ValuePtr} (h : as.mapM (valOf L) = some ps) (j : Nat)
    (hj : j < as.length) : ∃ p, valOf L as[j] = some p := by
  induction as generalizing ps j with
  | nil => simp at hj
  | cons a as ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, qs, hq, _⟩ := h
    cases j with
    | zero => exact ⟨p, hp⟩
    | succ j => exact ih hq j (by simpa using hj)

/-- **An operation that `termD` describes has the shape of the emitted terminator.** -/
theorem termD_shaped (hle : L.Le L') (hL : NOk c L') (hP : POk c P) {o : OperationPtr} {t : MTerm} {d : OpD}
    (hd : termD L P t = some d) (h : IsOp c o d []) : TermShaped (vctx := c) L'.vm P.ptr o t := by
  match t, hd with
  | .ret v, hd =>
    simp only [termD] at hd
    split at hd
    · rename_i p hp
      cases hd
      exact ⟨h.type, by simp [h.numRes], h.operandsAre (by simp [valOf_vm hle hp])⟩
    · cases hd
  | .br l args, hd =>
    simp only [termD] at hd
    split at hd
    · rename_i ps β hps hβ
      cases hd
      refine ⟨h.type, by simp [h.numRes], h.operandsAre (mapM_valOf_vm hle hps), β, h.succs, blkOf_ptr hβ,
        fun j hj => ?_⟩
      obtain ⟨p, hp⟩ := mapM_valOf_get hps j hj
      exact ⟨p, valOf_vm hle hp, by rw [blkOf_argTy hP hβ j hj, hL.ty (hle _ _ (valOf_lookup hp))]⟩
    · cases hd
  | .condBr b t [] f [], hd =>
    simp only [termD] at hd
    split at hd
    · rename_i p βt βf hp ht hf
      cases hd
      exact ⟨h.type, by simp [h.numRes], h.operandsAre (by simp [valOf_vm hle hp]), βt, βf, h.succs, blkOf_ptr ht,
        blkOf_ptr hf, by rw [h.props]; rfl⟩
    · cases hd
  | .condBr _ _ (_ :: _) _ _, hd => cases hd
  | .condBr _ _ [] _ (_ :: _), hd => cases hd
  | .switch v (.i w) dl cs, hd =>
    simp only [termD] at hd
    split at hd
    · rename_i p βd βs hp hβd hβs
      split at hd
      · rename_i hk
        cases hd
        obtain ⟨h1, h2⟩ := mapM_blkOf (fun q : Nat × String => q.2) hβs
        refine ⟨h.type, by simp [h.numRes], h.operandsAre (by simp [valOf_vm hle hp]), βd, βs, h.succs,
          blkOf_ptr hβd, h1, h2, by rw [h.props]; rfl, by rw [h.props]; rfl, ?_, fun j hj => ?_⟩
        · rw [h.props]
          simp [LLVMSwitchProperties.caseValues?, switchProps, arr32]
        · exact of_decide_eq_true (List.all_eq_true.1 hk _ (List.getElem_mem hj))
      · cases hd
    · cases hd
  | .switch _ .ptr _ _, hd => cases hd
  | .unreachable, _ => trivial

/-! ## The operations of a block -/

/-- The result of a new operation is bound to its name. -/
theorem bindRes_spec {d : OpD} {o : OperationPtr} {rs : List RegionPtr} (h : bindRes L o d.res = some L')
    (hL : NOk c L) (hi : IsOp c o d rs) (hnew : ∀ s q u, L.lookup s = some (q, u) → q ≠ .opResult (o.getResult 0)) :
    NOk c L' ∧ L.Le L' ∧ ResBound L' o d := by
  unfold bindRes at h
  split at h
  · rename_i r t hd
    have hn : o.getNumResults! c.raw = 1 := by simp [hi.numRes, hd]
    have hty : (ValuePtr.opResult (o.getResult 0)).getType! c.raw = Tm t :=
      resultType_of hn (by simp [hi.resTypes, hd])
    have hin : (ValuePtr.opResult (o.getResult 0)).InBounds c.raw := by
      have := hi.inb
      grind [OperationPtr.getResult_def]
    obtain ⟨h1, h2, h3, _⟩ := bind_spec h hL hin hty hnew
    refine ⟨h1, h2, fun r' t' hr => ?_⟩
    rw [hd] at hr
    cases hr
    exact h3
  · rename_i hd
    cases h
    exact ⟨hL, .refl L, fun r t hr => by rw [hd] at hr; cases hr⟩

/-- The value of a name is not a result of an operation that is not there yet. -/
theorem NOk.ne_result (hL : NOk c L) {o : OperationPtr} (ho : ¬ o.InBounds c.raw) :
    ∀ s q u, L.lookup s = some (q, u) → q ≠ .opResult (o.getResult 0) := by
  rintro s q u hl rfl
  have := hL.inb hl
  apply ho
  grind [OperationPtr.getResult_def]

/-- What the operations of a block are for all later contexts. -/
def OpsLater (c' : WfIRContext OpCode) (L' : Names) (P : Labels) (o0 : OperationPtr) (ops : List MOp)
    (t : MTerm) : Prop :=
  ∀ c'' L'', Ext c' c'' → L'.Le L'' → NOk c'' L'' → POk c'' P → ∀ ty, (∀ op ∈ ops, CallTy ty op) →
    ∀ call, OracleConforms Tm ty call → OpsShaped (vctx := c'') Tm call L''.vm P.ptr o0 ops t

/-- **The operations of a block**, appended at the end of the block `β`. -/
theorem buildOps_spec {β : BlockPtr} {t : MTerm} : ∀ {ops : List MOp} {c : WfIRContext OpCode} {L : Names},
    buildOps β P t ops c L = some (c', L') → β.InBounds c.raw → NOk c L →
      Ext c c' ∧ NOk c' L' ∧ L.Le L' ∧ (∀ β', β' ≠ β → β'.getLastOp! c'.raw = β'.getLastOp! c.raw) ∧
        ∃ o0, (β.getLastOp! c.raw = none → β.getFirstOp! c'.raw = some o0) ∧
          (∀ p, β.getLastOp! c.raw = some p → p.getNextOp! c'.raw = some o0) ∧ OpsLater c' L' P o0 ops t
  | [], c, L, h, hβ, hL => by
    simp only [buildOps] at h
    split at h
    · rename_i d hd
      split at h
      · rename_i c1 o he
        cases h
        have E := emit_spec he
        refine ⟨E.ext, hL.ext E.ext, .refl _, E.other, o, E.first, fun p hp => (E.link p hp).2, ?_⟩
        intro c'' L'' e hle hL'' hP'' ty _ call _
        have hi := E.isOp.ext e
        exact ⟨hi.inb, termD_shaped hle hL'' hP'' hd hi⟩
      · cases h
    · cases h
  | op :: ops, c, L, h, hβ, hL => by
    simp only [buildOps] at h
    split at h
    · rename_i d hd
      split at h
      · rename_i c1 o he
        split at h
        · rename_i L1 hb
          have E := emit_spec he
          obtain ⟨hL1, hle1, hr⟩ := bindRes_spec hb (hL.ext E.ext) E.isOp (hL.ne_result E.fresh)
          obtain ⟨e2, hL2, hle2, hoth, o1, _, hnext, hlater⟩ :=
            buildOps_spec h (E.ext.blk hβ) hL1
          refine ⟨E.ext.trans e2, hL2, hle1.trans hle2, fun β' hn => (hoth β' hn).trans (E.other β' hn), o,
            fun hn => e2.first (E.ext.blk hβ) o (E.first hn),
            fun p hp => (e2.op (E.ext.op (E.link p hp).1).inb).next o (E.link p hp).2, ?_⟩
          intro c'' L'' e hle hL'' hP'' ty hct call hcall
          have hi := E.isOp.ext (e2.trans e)
          refine ⟨hi.inb, opD_shaped hcall ((hle1.trans hle2).trans hle) hd hi ?_ (hct op (List.mem_cons_self ..)), o1,
            ?_, hlater c'' L'' e hle hL'' hP'' ty (fun x hx => hct x (List.mem_cons_of_mem _ hx)) call hcall⟩
          · exact fun r u hru => (hle2.trans hle) _ _ (hr r u hru)
          · rw [← OperationPtr.getNextOp!_eq_getNextOp hi.inb]
            exact (e.op (e2.op E.isOp.inb).inb).next o1 (hnext o E.last)
        · cases h
      · cases h
    · cases h

end Middle.RouteRR.RcM
