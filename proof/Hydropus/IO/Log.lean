import Hydropus.IO.ModelDrive

/-!
# The operations before a failure

`drive` gives its operations only when it returns. A real driver has performed the first ones when a later call fails. `driveL` is the same driver and
gives the operations in both cases.

* `drive_eq_driveL`: `drive` is `driveL`, whose operations are kept only at a return.
* `model_log`: on the model the operations are those of the source, or a prefix of them before the failure.
* `driveL_link`: what the driver gets from the model before a failure, it gets from VeIR.
* **`log_of_trace`**: the two together, `LogRuns`.

**What is not said**: the model can fail where VeIR's interpreter goes on. Of the operations of VeIR after the failure of the model nothing is said: the
operations of the module are then bounded from below only. That the module performs only a prefix of the right operations needs the converse of `Linked`: each
failure of the model is one of a bound, which a larger bound removes, or the module stops at the same call.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.Inline.Big (NumLink tableB)

namespace Hydropus.IO

/-! ## The driver with its operations -/

/-- The operations that were performed, and how the run ended. -/
abbrev Logged (α : Type) := List (Nat × Nat) × Interp α

/-- Calls that perform no operation, and then `f`. If a call does not return, no operation follows. -/
def Logged.after {α β : Type} (x : Interp α) (f : α → Logged β) : Logged β :=
  match x with
  | .ok a => f a
  | .ub e => (List.nil, .ub e)
  | .fail op => (List.nil, .fail op)

/-- The kind and the argument at the tree `t`. -/
def node (call : CallOracle) (ask t : RuntimeValue) (m : MemoryState) : Interp (MemoryState × Nat × Nat) := do
  let (m, kind) ← askNode call ask t 0 m
  let (m, a) ← askNode call ask t 1 m
  .ok (m, kind, a)

/-- The tree after the response `r`. -/
def nextNode (call : CallOracle) (k t : RuntimeValue) (r : Nat) (m : MemoryState) : Interp (MemoryState × RuntimeValue) :=
  if 2 ^ 63 ≤ r then .ub none else do
    let m ← retain call k m
    let (m, next) ← apply call k (box 2) m
    let (m, g) ← apply call next t m
    let (m, g) ← apply call g (box r) m
    apply call g (box 0) m

/-- `driveFrom` with its operations. An operation is performed as soon as `ask` has given its kind and its argument. -/
def driveFromL (call : CallOracle) (k ask : RuntimeValue) : List Nat → RuntimeValue → MemoryState → Logged (MemoryState × Option Nat)
  | rs, t, m => .after (node call ask t m) fun (m, kind, a) => match kind with
    | 0 => (List.nil, do
        let m ← release call t m
        .ok (m, some a))
    | c + 1 => match rs with
      | .nil => (List.cons (c, a) List.nil, do
          let m ← release call t m
          .ok (m, none))
      | r :: rs =>
        let o := Logged.after (nextNode call k t r m) fun (m, t) => driveFromL call k ask rs t m
        ((c, a) :: o.1, o.2)

/-- The closure of `main`, the tree at the start, and `ask`. -/
def startNode (call : CallOracle) (m : MemoryState) : Interp (MemoryState × RuntimeValue × RuntimeValue × RuntimeValue) := do
  let (m, k) ← call1 call E2E.rootSym #[] m
  let m ← retain call k m
  let m ← retain call k m
  let (m, t) ← apply call k (box 0) m
  let (m, ask) ← apply call k (box 1) m
  .ok (m, k, t, ask)

/-- **`drive` with its operations**, also if the run fails. -/
def driveL (call : CallOracle) (rs : List Nat) (m : MemoryState) : Logged (MemoryState × Option Nat) :=
  .after (startNode call m) fun (m, k, t, ask) =>
    let o := driveFromL call k ask rs t m
    (o.1, do
      let (m, res) ← o.2
      let m ← release call ask m
      let m ← release call k m
      .ok (m, res))

/-! ## It is the same driver -/

/-- The operations are kept only at a return. -/
def Logged.only (o : Logged (MemoryState × Option Nat)) : Interp (MemoryState × List (Nat × Nat) × Option Nat) :=
  o.2 >>= fun r => .ok (r.1, o.1, r.2)

theorem interp_assoc {α β γ : Type} (x : Interp α) (f : α → Interp β) (g : β → Interp γ) : (x >>= f) >>= g = x >>= fun a => f a >>= g := by
  cases x <;> rfl

theorem ok_bind {α β : Type} (a : α) (f : α → Interp β) : (.ok a : Interp α) >>= f = f a := rfl

theorem interp_congr {α β : Type} {x : Interp α} {f g : α → Interp β} (h : ∀ a, f a = g a) : x >>= f = x >>= g := by
  rw [funext h]

theorem only_after {α : Type} (x : Interp α) (f : α → Logged (MemoryState × Option Nat)) : (Logged.after x f).only = x >>= fun a => (f a).only := by
  cases x <;> rfl

theorem driveFrom_eq (call : CallOracle) (k ask : RuntimeValue) : ∀ (rs : List Nat) (t : RuntimeValue) (m : MemoryState),
    driveFrom call k ask rs t m = (driveFromL call k ask rs t m).only := by
  intro rs
  induction rs with
  | nil =>
    intro t m
    unfold driveFrom driveFromL node
    rw [only_after, interp_assoc]
    refine interp_congr fun ⟨m, kind⟩ => ?_
    dsimp only
    rw [interp_assoc]
    refine interp_congr fun ⟨m, a⟩ => ?_
    rw [ok_bind]
    cases kind with
    | zero => dsimp only [Logged.only]; generalize release call t m = x; cases x <;> rfl
    | succ c => dsimp only [Logged.only]; generalize release call t m = x; cases x <;> rfl
  | cons r rs ih =>
    intro t m
    unfold driveFrom driveFromL node
    rw [only_after, interp_assoc]
    refine interp_congr fun ⟨m, kind⟩ => ?_
    dsimp only
    rw [interp_assoc]
    refine interp_congr fun ⟨m, a⟩ => ?_
    rw [ok_bind]
    cases kind with
    | zero => dsimp only [Logged.only]; generalize release call t m = x; cases x <;> rfl
    | succ c =>
      have e : ∀ o : Logged (MemoryState × Option Nat), Logged.only ((c, a) :: o.1, o.2) = o.only >>= fun r => .ok (r.1, (c, a) :: r.2.1, r.2.2) := by
        rintro ⟨l, x⟩
        cases x <;> rfl
      show _ = Logged.only ((c, a) :: (Logged.after (nextNode call k t r m) fun x => driveFromL call k ask rs x.2 x.1).1, _)
      rw [e, only_after, interp_assoc]
      unfold nextNode
      dsimp only
      split
      · rfl
      · simp only [interp_assoc, ih]

/-- **`drive` is `driveL`**, without the operations of a run that does not return. -/
theorem drive_eq_driveL (call : CallOracle) (rs : List Nat) (m : MemoryState) : drive call rs m = (driveL call rs m).only := by
  unfold drive driveL startNode
  rw [only_after]
  simp only [interp_assoc, driveFrom_eq]
  simp only [Logged.only, interp_assoc]
  rfl

/-! ## On the model -/

/-- The run gives `ops` and a result with `Q`, or it fails after a prefix of `ops`. -/
def LogOK {α : Type} (y : Logged α) (ops : List (Nat × Nat)) (Q : α → Prop) : Prop :=
  (y.1 = ops ∧ ∃ a, y.2 = .ok a ∧ Q a) ∨ (y.1 <+: ops ∧ ∃ op, y.2 = .fail op)

theorem LogOK.after {α β : Type} {x : Interp α} {f : α → Logged β} {P : α → Prop} {ops : List (Nat × Nat)} {Q : β → Prop} (h : OkOrFail x P)
    (hf : ∀ a, P a → LogOK (f a) ops Q) : LogOK (Logged.after x f) ops Q := by
  rcases h with ⟨op, rfl⟩ | ⟨a, rfl, h⟩
  · exact .inr ⟨List.nil_prefix, op, rfl⟩
  · exact hf a h

theorem LogOK.last {α : Type} {x : Interp α} {ops : List (Nat × Nat)} {Q : α → Prop} (h : OkOrFail x Q) : LogOK (ops, x) ops Q := by
  rcases h with ⟨op, h⟩ | ⟨a, h, hQ⟩
  · exact .inr ⟨List.prefix_refl _, op, h⟩
  · exact .inl ⟨rfl, a, h, hQ⟩

theorem LogOK.cons {α : Type} {y : Logged α} {o : Nat × Nat} {ops : List (Nat × Nat)} {Q : α → Prop} (h : LogOK y ops Q) :
    LogOK (o :: y.1, y.2) (o :: ops) Q := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inl ⟨congrArg _ h, h'⟩
  · exact .inr ⟨(List.prefix_cons_inj _).2 h, h'⟩

theorem LogOK.bind {α β : Type} {y : Logged α} {f : α → Interp β} {ops : List (Nat × Nat)} {P : α → Prop} {Q : β → Prop} (h : LogOK y ops P)
    (hf : ∀ a, P a → OkOrFail (f a) Q) : LogOK (y.1, y.2 >>= f) ops Q := by
  obtain ⟨l, x⟩ := y
  rcases h with ⟨h, a, h', hP⟩ | ⟨h, op, h'⟩
  · dsimp only at h h'
    subst h h'
    exact .last (hf a hP)
  · dsimp only at h h'
    subst h'
    exact .inr ⟨h, op, rfl⟩

section
variable [L : Free.LiveB] {R : RtCtx} [NoKinds R] [Free.Reu.CntR R] {P : IProg} {Cs : List Name} {ar : Name → Nat} {E E' : CallOracle}
  {M : MemoryState → MemoryState → Prop}

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
set_option linter.concreteInstances false

/-- The memory of the module's model is over one in which the driver holds `T`. -/
def StM (M : MemoryState → MemoryState → Prop) (R : RtCtx) (Cs : List Name) (ar : Name → Nat) (m₁ : MemoryState) (T : List (IVal × Nat)) : Prop :=
  ∃ m₂, M m₁ m₂ ∧ St R Cs ar m₂ T

omit [NoKinds R] [Free.Reu.CntR R] in
theorem release_log (I : Ideal R P Cs ar E) (hO : Over M E' E) {m : MemoryState} {T : List (IVal × Nat)} {v : IVal} {a : Nat}
    (h : StM M R Cs ar m ((v, a) :: T)) : OkOrFail (release E' (wd a) m) fun m' => StM M R Cs ar m' T := by
  obtain ⟨m₂, hm, h⟩ := h
  exact okOrFail_mono (release_over hO hm _ (release_ideal I h)) fun m₁ ⟨m₂, h1, h2⟩ => ⟨m₂, h2, h1⟩

theorem node_log (I : Ideal R P Cs ar E) (hO : Over M E' E) {m : MemoryState} {T : List (IVal × Nat)} {o : Obs} {va vt : IVal} {a t c x : Nat}
    (hc : c < 2 ^ 63) (hx : x < 2 ^ 63) (h : StM M R Cs ar m T) (ha : (va, a) ∈ T) (ht : (vt, t) ∈ T) (oa : ValObs P (.app .main (.num 1)) va)
    (ot : ValObs P o vt) (h0 : ValObs P (o.ask 0) (.num c)) (h1 : ValObs P (o.ask 1) (.num x)) :
    OkOrFail (node E' (wd a) (wd t) m) fun r => r.2 = (c, x) ∧ StM M R Cs ar r.1 T := by
  obtain ⟨m₂, hm, h⟩ := h
  unfold node
  refine okOrFail_bind (askNode_over hO hm _ (askNode_ideal I (by omega) hc h ha ht oa ot h0)) ?_
  rintro ⟨m₁, _⟩ ⟨⟨m₂, _⟩, ⟨rfl, h2⟩, rfl, hm⟩
  refine okOrFail_bind (askNode_over hO hm _ (askNode_ideal I (by omega) hx h2 ha ht oa ot h1)) ?_
  rintro ⟨m₁, _⟩ ⟨⟨m₂, _⟩, ⟨rfl, h3⟩, rfl, hm⟩
  exact .inr ⟨_, rfl, rfl, m₂, hm, h3⟩

omit L in
theorem nextNode_over (hO : Over M E' E) {k t : RuntimeValue} {r : Nat} {m₁ m₂ : MemoryState} (hm : M m₁ m₂) :
    OverI M (nextNode E' k t r m₁) (nextNode E k t r m₂) := by
  unfold nextNode
  split
  · exact .ub
  · exact (retain_over hO hm).bind fun _ _ hm => .bind (call1_over hO hm) fun _ _ _ hm => .bind (call1_over hO hm) fun _ _ _ hm =>
      .bind (call1_over hO hm) fun _ _ _ hm => call1_over hO hm

theorem next_log (I : Ideal R P Cs ar E) (hO : Over M E' E) {m : MemoryState} {T : List (IVal × Nat)} {o : Obs} {vk vt vn : IVal} {k t r : Nat}
    (hr : r < 2 ^ 63) (h : StM M R Cs ar m ((vt, t) :: T)) (hk : (vk, k) ∈ T) (om : ValObs P .main vk) (ot : ValObs P o vt)
    (on : ValObs P (o.next r) vn) : OkOrFail (nextNode E' (wd k) (wd t) r m) fun r => ∃ p, r.2 = wd p ∧ StM M R Cs ar r.1 ((vn, p) :: T) := by
  obtain ⟨m₂, hm, h⟩ := h
  have H : OkOrFail (nextNode E (wd k) (wd t) r m₂) fun r => ∃ p, r.2 = wd p ∧ St R Cs ar r.1 ((vn, p) :: T) := by
    have on' := on
    cases on' with
    | app o3 _ _ =>
    have o3' := o3
    cases o3' with
    | app o2 _ _ =>
    have o2' := o2
    cases o2' with
    | app o1 _ _ =>
    unfold nextNode
    rw [ite_eq_right (by omega)]
    refine okOrFail_bind (retain_ideal I h (List.mem_cons_of_mem _ hk)) fun m3 h4 => ?_
    refine okOrFail_bind (applyNum_ideal I (by omega) h4 om o1) ?_
    rintro ⟨m4, _⟩ ⟨p1, rfl, h5⟩
    refine okOrFail_bind (apply_ideal I h5 o1 ot o2) ?_
    rintro ⟨m5, _⟩ ⟨p2, rfl, h6⟩
    refine okOrFail_bind (applyNum_ideal I hr h6 o2 o3) ?_
    rintro ⟨m6, _⟩ ⟨p3, rfl, h7⟩
    exact applyNum_ideal I (by omega) h7 o3 on
  refine okOrFail_mono (nextNode_over hO hm _ H) ?_
  rintro ⟨m₁, _⟩ ⟨⟨m₂, _⟩, ⟨p, rfl, h1⟩, rfl, hm⟩
  exact ⟨p, rfl, m₂, hm, h1⟩

/-- **The loop**: the operations, or a prefix of them before a failure. -/
theorem driveFrom_log (I : Ideal R P Cs ar E) (hO : Over M E' E) {T : List (IVal × Nat)} {vk va : IVal} {k a : Nat} (hk : (vk, k) ∈ T)
    (ha : (va, a) ∈ T) (om : ValObs P .main vk) (oa : ValObs P (.app .main (.num 1)) va) {o : Obs} {rs : List Nat} {ops : List (Nat × Nat)}
    {res : Option Nat} (H : Trace (fun a n => ValObs P a (.num n)) o rs ops res) : SmallTrace rs ops res →
      ∀ {m : MemoryState} {vt : IVal} {t : Nat}, ValObs P o vt → StM M R Cs ar m ((vt, t) :: T) →
        LogOK (driveFromL E' (wd k) (wd a) rs (wd t) m) ops fun r => r.2 = res ∧ StM M R Cs ar r.1 T := by
  induction H with
  | @done o rs n h0 h1 =>
    intro hs m vt t ot h
    unfold driveFromL
    refine .after (node_log I hO (by omega) (hs.2.2 n rfl) h (List.mem_cons_of_mem _ ha) List.mem_cons_self oa ot h0 h1) ?_
    rintro ⟨m1, _⟩ ⟨rfl, h2⟩
    exact .last (okOrFail_bind (release_log I hO h2) fun m2 h3 => .inr ⟨_, rfl, rfl, h3⟩)
  | @wait o c x h0 h1 =>
    intro hs m vt t ot h
    obtain ⟨s1, s2⟩ := hs.2.1 _ List.mem_cons_self
    unfold driveFromL
    refine .after (node_log I hO s1 s2 h (List.mem_cons_of_mem _ ha) List.mem_cons_self oa ot h0 h1) ?_
    rintro ⟨m1, _⟩ ⟨rfl, h2⟩
    exact .last (okOrFail_bind (release_log I hO h2) fun m2 h3 => .inr ⟨_, rfl, rfl, h3⟩)
  | @step o c x r rs ops res h0 h1 H ih =>
    intro hs m vt t ot h
    obtain ⟨s1, s2⟩ := hs.2.1 _ List.mem_cons_self
    have hs' : SmallTrace rs ops res := ⟨fun r h => hs.1 r (List.mem_cons_of_mem _ h), fun o h => hs.2.1 o (List.mem_cons_of_mem _ h), hs.2.2⟩
    obtain ⟨_, h2⟩ := H.head
    obtain ⟨-, vn, -, -, on, -⟩ := h2.ask_parts
    unfold driveFromL
    refine .after (node_log I hO s1 s2 h (List.mem_cons_of_mem _ ha) List.mem_cons_self oa ot h0 h1) ?_
    rintro ⟨m1, _⟩ ⟨rfl, h2⟩
    refine LogOK.cons (.after (next_log I hO (hs.1 _ List.mem_cons_self) h2 hk om ot on) ?_)
    rintro ⟨m2, _⟩ ⟨p, rfl, h3⟩
    exact ih hs' on h3

/-- **The whole run** on a model that is over an `Ideal` one. -/
theorem driveL_log (I : Ideal R P Cs ar E) (hO : Over M E' E) {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat}
    (H : Trace (fun a n => ValObs P a (.num n)) .start rs ops res) (hs : SmallTrace rs ops res) {m₁ m₂ : MemoryState} (hm : M m₁ m₂)
    (h : St R Cs ar m₂ List.nil) : LogOK (driveL E' rs m₁) ops fun r => r.2 = res ∧ StM M R Cs ar r.1 List.nil := by
  obtain ⟨_, h0⟩ := H.head
  obtain ⟨va, vt, -, oa, ot, -⟩ := h0.ask_parts
  have ot' := ot
  cases ot' with
  | @app _ _ vk _ _ _ om _ _ =>
  have hstart : OkOrFail (startNode E m₂) fun r => ∃ k t a, r.2 = (wd k, wd t, wd a) ∧
      St R Cs ar r.1 ((vt, t) :: (va, a) :: (vk, k) :: List.nil) := by
    unfold startNode
    refine okOrFail_bind (main_ideal I h om) ?_
    rintro ⟨m1, _⟩ ⟨k, rfl, h1⟩
    refine okOrFail_bind (retain_ideal I h1 List.mem_cons_self) fun m2 h2 => ?_
    refine okOrFail_bind (retain_ideal I h2 List.mem_cons_self) fun m3 h3 => ?_
    refine okOrFail_bind (applyNum_ideal I (by omega) h3 om ot) ?_
    rintro ⟨m4, _⟩ ⟨t, rfl, h4⟩
    refine okOrFail_bind (applyNum_ideal I (by omega) (h4.perm (List.Perm.swap _ _ _)) om oa) ?_
    rintro ⟨m5, _⟩ ⟨a, rfl, h5⟩
    exact .inr ⟨_, rfl, k, t, a, rfl, h5.perm (List.Perm.swap _ _ _)⟩
  have hover : OverI M (startNode E' m₁) (startNode E m₂) := by
    unfold startNode
    exact .bind (call1_over hO hm) fun _ _ _ hm => (retain_over hO hm).bind fun _ _ hm => (retain_over hO hm).bind fun _ _ hm =>
      .bind (call1_over hO hm) fun _ _ _ hm => .bind (call1_over hO hm) fun _ _ _ hm => .ok hm _
  unfold driveL
  refine .after (hover _ hstart) ?_
  rintro ⟨m₁, _⟩ ⟨⟨m₂, _⟩, ⟨k, t, a, rfl, h1⟩, rfl, hm⟩
  refine .bind (driveFrom_log I hO (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self om oa H hs ot ⟨m₂, hm, h1⟩) ?_
  rintro ⟨m2, _⟩ ⟨rfl, h2⟩
  refine okOrFail_bind (release_log I hO h2) fun m3 h3 => ?_
  exact okOrFail_bind (release_log I hO h3) fun m4 h4 => .inr ⟨_, rfl, rfl, h4⟩
end

/-! ## On the model and in VeIR -/

section
variable {E E' : CallOracle}

theorem after_link {α β : Type} {x x' : Interp α} {f f' : α → Logged β} (hx : ∀ a, x = .ok a → x' = .ok a)
    (hf : ∀ a, x = .ok a → (f a).1 <+: (f' a).1) : (Logged.after x f).1 <+: (Logged.after x' f').1 :=
  match x with
  | .ok a => by rw [hx a rfl]; exact hf a rfl
  | .ub _ => List.nil_prefix
  | .fail _ => List.nil_prefix

theorem node_link (L : Linked E E') {ask t : RuntimeValue} {m : MemoryState} {r : MemoryState × Nat × Nat} (hm : NLA m) (ha : IsPtr ask) (ht : IsPtr t)
    (H : node E ask t m = .ok r) : node E' ask t m = .ok r ∧ NLA r.1 := by
  unfold node at H ⊢
  obtain ⟨⟨m1, k⟩, h1, H⟩ := bind_ok.1 H
  obtain ⟨⟨m2, a⟩, h2, H⟩ := bind_ok.1 H
  obtain ⟨e1, n1⟩ := askNode_link L hm ha ht h1
  obtain ⟨e2, n2⟩ := askNode_link L n1 ha ht h2
  refine ⟨bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, H⟩⟩, ?_⟩
  cases H
  exact n2

theorem nextNode_link (L : Linked E E') {k t : RuntimeValue} {x : Nat} {m : MemoryState} {r : MemoryState × RuntimeValue} (hm : NLA m) (hk : IsPtr k)
    (ht : IsPtr t) (H : nextNode E k t x m = .ok r) : nextNode E' k t x m = .ok r ∧ IsPtr r.2 ∧ NLA r.1 := by
  unfold nextNode at H ⊢
  split at H
  · cases H
  · rename_i hx
    rw [ite_eq_right hx]
    obtain ⟨m3, h3, H⟩ := bind_ok.1 H
    obtain ⟨⟨m4, n⟩, h4, H⟩ := bind_ok.1 H
    obtain ⟨⟨m5, g⟩, h5, H⟩ := bind_ok.1 H
    obtain ⟨⟨m6, g'⟩, h6, H⟩ := bind_ok.1 H
    obtain ⟨e3, n3⟩ := retain_link L hm hk h3
    obtain ⟨e4, p4, n4⟩ := apply_link L n3 hk (isPtr_box 2) h4
    obtain ⟨e5, p5, n5⟩ := apply_link L n4 p4 ht h5
    obtain ⟨e6, p6, n6⟩ := apply_link L n5 p5 (isPtr_box x) h6
    obtain ⟨e7, p7⟩ := apply_link L n6 p6 (isPtr_box 0) H
    exact ⟨bind_ok.2 ⟨_, e3, bind_ok.2 ⟨_, e4, bind_ok.2 ⟨_, e5, bind_ok.2 ⟨_, e6, e7⟩⟩⟩⟩, p7⟩

theorem driveFromL_link (L : Linked E E') {k ask : RuntimeValue} (hk : IsPtr k) (ha : IsPtr ask) : ∀ (rs : List Nat) (t : RuntimeValue) (m : MemoryState),
    NLA m → IsPtr t → (driveFromL E k ask rs t m).1 <+: (driveFromL E' k ask rs t m).1 := by
  intro rs
  induction rs with
  | nil =>
    intro t m hm ht
    unfold driveFromL
    refine after_link (fun r h => (node_link L hm ha ht h).1) ?_
    rintro ⟨m, kind, a⟩ -
    cases kind with
    | zero => exact List.prefix_refl _
    | succ c => exact List.prefix_refl _
  | cons r rs ih =>
    intro t m hm ht
    unfold driveFromL
    refine after_link (fun r h => (node_link L hm ha ht h).1) ?_
    rintro ⟨m, kind, a⟩ h
    have hm := (node_link L hm ha ht h).2
    cases kind with
    | zero => exact List.prefix_refl _
    | succ c =>
      refine (List.prefix_cons_inj _).2 (after_link (fun r h => (nextNode_link L hm hk ht h).1) ?_)
      rintro ⟨m, t⟩ h
      obtain ⟨-, p, n⟩ := nextNode_link L hm hk ht h
      exact ih t m n p

/-- **The operations that the driver gets from the model, it gets from VeIR**, in the same order and before any other. -/
theorem driveL_link (L : Linked E E') (rs : List Nat) (m : MemoryState) (hm : NLA m) : (driveL E rs m).1 <+: (driveL E' rs m).1 := by
  have H : ∀ r, startNode E m = .ok r → startNode E' m = .ok r ∧ IsPtr r.2.1 ∧ IsPtr r.2.2.1 ∧ IsPtr r.2.2.2 ∧ NLA r.1 := by
    intro r H
    unfold startNode at H ⊢
    obtain ⟨⟨m1, k⟩, h1, H⟩ := bind_ok.1 H
    obtain ⟨m2, h2, H⟩ := bind_ok.1 H
    obtain ⟨m3, h3, H⟩ := bind_ok.1 H
    obtain ⟨⟨m4, t⟩, h4, H⟩ := bind_ok.1 H
    obtain ⟨⟨m5, ask⟩, h5, H⟩ := bind_ok.1 H
    obtain ⟨e1, p1, n1⟩ := call1_link L hm (fun r h => L.main _ r hm h) h1
    obtain ⟨e2, n2⟩ := retain_link L n1 p1 h2
    obtain ⟨e3, n3⟩ := retain_link L n2 p1 h3
    obtain ⟨e4, p4, n4⟩ := apply_link L n3 p1 (isPtr_box 0) h4
    obtain ⟨e5, p5, n5⟩ := apply_link L n4 p1 (isPtr_box 1) h5
    cases H
    exact ⟨bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, bind_ok.2 ⟨_, e3, bind_ok.2 ⟨_, e4, bind_ok.2 ⟨_, e5, rfl⟩⟩⟩⟩⟩, p1, p4, p5, n5⟩
  unfold driveL
  refine after_link (fun r h => (H r h).1) ?_
  rintro ⟨m, k, t, ask⟩ h
  obtain ⟨-, p1, p2, p3, n⟩ := H _ h
  exact driveFromL_link L p1 p3 rs t m n p2
end

/-! ## The module -/

/-- **The operations of the driver on the built module `q`**, for every linked side and every start memory (`FromStart`). One of two cases holds:

* the driver performs exactly the operations `ops` on the module, with the result `res` and no object left;
* **the same driver fails on the model**, at every bound. "Failure" is a failure of the model, not of the module. At each bound the operations `ops'` of the
  model before its failure are the first ones of `ops`, and the driver performs them on the module too, before any other.

**In the second case the operations of the module are bounded from below only**: after `ops'` the module may do anything. It may go on with operations that
are not in `ops`, and `ops'` can be empty. That the second case is not the only one for a given program is not stated here. -/
def LogRuns (r : Route) (ds : Array (Decl .impure)) (C : PureVeir.Compiler.Compiled) (q : VBuilt) (rs : List Nat) (ops : List (Nat × Nat))
    (res : Option Nat) : Prop :=
  ∀ (L : NumLink) (μ : MemoryState), Middle.Inline.FromStart (q.M L.rt) μ →
    (∃ m, driveL (interpretSym (q.M L.rt)) rs μ = (ops, .ok (m, res)) ∧ AllFreed μ m ∧ Kept μ m) ∨
    ∀ F fi fuel lv, ∃ op ops', driveL (model r ds C q L F fi fuel lv) rs μ = (ops', .fail op) ∧ ops' <+: ops ∧
      ops' <+: (driveL (interpretSym (q.M L.rt)) rs μ).1

/-- The operations on the model, at every bound. -/
theorem model_log {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {rs : List Nat}
    {ops : List (Nat × Nat)} {res : Option Nat} (hd : r.direct = false)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : Middle.Inline.Checks.gateT r ds C = true) (hs : SmallTrace rs ops res) (hw : E2E.NatW.wcheck (r.dsBig ds) = true)
    (h : Trace (PureNum (r.dsBig ds)) .start rs ops res)
    (L : NumLink) (μ : MemoryState) (hμ : Middle.Inline.FromStart (q.M L.rt) μ) (F fi fuel lv : Nat) :
    LogOK (driveL (model r ds C q L F fi fuel lv) rs μ) ops fun x =>
      x.2 = res ∧ AllFreed μ x.1 ∧ Kept μ x.1 := by
  obtain ⟨M, E, hK, hO, hi, hgl, I⟩ := model_ideal hd hk hq hl hg L μ hμ F fi fuel lv
  let _ : Free.LiveB := ⟨μ.objects.size⟩
  rcases driveL_log I hO (h.mono (fun a n _ hn => pureNum_counted hw hk hn) .start) hs hK.start (St.start hi hgl (Nat.le_refl _)) with
    ⟨h1, a, h2, h3, m₂, h4, h5⟩ | h1
  · exact .inl ⟨h1, a, h2, h3, hK.freed h4 fun i o ho hi hf => h5.dead i o ho hi hf, hK.kept h4⟩
  · exact .inr h1

/-- **The operations before a failure**, from λpure. -/
theorem log_of_trace {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {rs : List Nat}
    {ops : List (Nat × Nat)} {res : Option Nat} (hd : r.direct = false)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : Middle.Inline.Checks.gateT r ds C = true) (hs : SmallTrace rs ops res) (hw : E2E.NatW.wcheck (r.dsBig ds) = true)
    (h : Trace (PureNum (r.dsBig ds)) .start rs ops res) :
    LogRuns r ds C q rs ops res := by
  intro L μ hμ
  have H := model_log hd hk hq hl hg hs hw h L μ hμ
  have hlink := fun F fi fuel lv => model_linked hd hk hq hl hg L F fi fuel lv
  have hnla := (Middle.Inline.Big.start_facts hq hl L hμ).2.2
  by_cases hx : ∃ F fi fuel lv x, (driveL (model r ds C q L F fi fuel lv) rs μ).2 = .ok x
  · obtain ⟨F, fi, fuel, lv, x, hx⟩ := hx
    rcases H F fi fuel lv with ⟨h1, ⟨m, res'⟩, h2, h3, h4⟩ | ⟨-, op, h2⟩
    · dsimp only at h3 h4
      subst h3
      have e : drive (model r ds C q L F fi fuel lv) rs μ = .ok (m, ops, res') := by
        rw [drive_eq_driveL, Logged.only, h2, h1]; rfl
      have e' := drive_link (hlink F fi fuel lv) hnla e
      rw [drive_eq_driveL] at e'
      obtain ⟨⟨m', res''⟩, h5, h6⟩ := bind_ok.1 e'
      cases h6
      exact .inl ⟨_, Prod.ext rfl h5, h4⟩
    · rw [hx] at h2; cases h2
  · refine .inr fun F fi fuel lv => ?_
    rcases H F fi fuel lv with ⟨-, a, h2, -⟩ | ⟨h1, op, h2⟩
    · exact absurd ⟨F, fi, fuel, lv, a, h2⟩ hx
    · exact ⟨op, _, Prod.ext rfl h2, h1, driveL_link (hlink F fi fuel lv) rs _ hnla⟩

end Hydropus.IO
