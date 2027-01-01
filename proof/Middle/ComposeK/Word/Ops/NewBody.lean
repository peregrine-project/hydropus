import Middle.ComposeK.Word.Ops.Sim

/-!
# The value of the new body of a function of the table

`newBody_eval`: the new body on arguments that are words (or numbers) with the numbers `x i` evaluates to the result of the realised
operation on them, in the shape of the result.

Counterpart: none.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS natOpOf)
open LcnfProof.KlSim (fmap spine iidEq iidEq_sound teq teq_sound)
open AsmNat (NatOp NatRes enc)
open Middle (mkApps_snoc')

namespace Middle.Word

open Middle.LBoxNat

variable {L L' : GlobalDeclarations} {Ss : List Shape}

/-! ## Lists by their index -/

theorem list_range {α : Type} (d : α) (as : List α) : as = (List.range as.length).map fun i => as.getD i d := by
  apply List.ext_getElem
  · simp
  · intro i h _; simp [List.getD, h]

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {as : List α} {bs : List β}, as.mapM f = some bs → ∀ {i : Nat} {b : β}, bs[i]? = some b →
    ∃ a, as[i]? = some a ∧ f a = some b
  | [], _, h, i, b, hb => by cases h; simp at hb
  | a :: as, bs, h, i, b, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b₀, h₀, bs', h, rfl⟩ := h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb; exact ⟨a, rfl, h₀⟩
    | succ i => simp only [List.getElem?_cons_succ] at hb ⊢; exact mapM_get h hb

theorem mapM_get' {α β : Type} {f : α → Option β} : ∀ {as : List α} {bs : List β}, as.mapM f = some bs → ∀ {i : Nat} {a : α}, as[i]? = some a →
    ∃ b, bs[i]? = some b ∧ f a = some b
  | [], _, h, i, a, ha => by simp at ha
  | a₀ :: as, bs, h, i, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b₀, h₀, bs', h, rfl⟩ := h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha; exact ⟨b₀, rfl, h₀⟩
    | succ i => simp only [List.getElem?_cons_succ] at ha ⊢; exact mapM_get' h ha

theorem mapM_range {d : Nat → LBTerm} {x : Nat → Nat} : ∀ n, (∀ i < n, decS (d i) = some (x i)) →
    ((List.range n).map d).mapM decS = some ((List.range n).map x)
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.map_append, List.mapM_append, mapM_range n fun i hi => h i (by omega)]
    simp [h n (by omega)]

/-! ## Arguments for the `λ`s -/

/-- `n` anonymous `λ`s. -/
def lamN (r : LBTerm) (n : Nat) : LBTerm := Nat.rec r (fun _ b => .lambda .anon b) n

theorem lamB_lamN (r : LBTerm) : ∀ n, lamB n (lamN r n) = true
  | 0 => rfl
  | n + 1 => by
    show (!isLimbs .anon && lamB n (lamN r n)) = true
    rw [lamB_lamN r n]; rfl

/-- The body of the `λ`s with the arguments `as`. -/
def inst : List LBTerm → LBTerm → LBTerm
  | [], t => t
  | a :: as, t => inst as (csubst a as.length t)

theorem csubst_lamN (a r : LBTerm) : ∀ n k, csubst a k (lamN r n) = lamN (csubst a (k + n) r) n
  | 0, _ => rfl
  | n + 1, k => by
    show LBTerm.lambda .anon (csubst a (k + 1) (lamN r n)) = .lambda .anon (lamN (csubst a (k + (n + 1)) r) n)
    rw [csubst_lamN a r n (k + 1), Nat.add_right_comm, Nat.add_assoc]

theorem papp_lamN : ∀ (as : List LBTerm) (r : LBTerm), papp (lamN r as.length) as = some (inst as r)
  | [], _ => rfl
  | a :: as, r => by
    show papp (csubst a 0 (lamN r as.length)) as = _
    rw [csubst_lamN, Nat.zero_add]
    exact papp_lamN as _

theorem inst_closed : ∀ (as : List LBTerm) {t : LBTerm}, closedn 0 t = true → inst as t = t
  | [], _, _ => rfl
  | a :: as, t, h => by
    show inst as (csubst a as.length t) = t
    rw [csubst_closedn a t 0 _ h (Nat.zero_le _)]
    exact inst_closed as h

theorem inst_bvar : ∀ (as : List LBTerm), (∀ a ∈ as, closedn 0 a = true) → ∀ i < as.length,
    inst as (.bvar (as.length - 1 - i)) = as.getD i .box
  | a :: as, hc, 0, _ => by
    simp only [inst, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, csubst, ↓reduceIte, List.getD_cons_zero]
    exact inst_closed as (hc a List.mem_cons_self)
  | a :: as, hc, i + 1, hi => by
    simp only [List.length_cons] at hi
    have h₁ : ¬ as.length = as.length + 1 - 1 - (i + 1) := by omega
    have h₂ : ¬ as.length < as.length + 1 - 1 - (i + 1) := by omega
    simp only [inst, List.length_cons, csubst, h₁, h₂, ↓reduceIte, List.getD_cons_succ]
    rw [show as.length + 1 - 1 - (i + 1) = as.length - 1 - i by omega]
    exact inst_bvar as (fun x hx => hc x (List.mem_cons_of_mem _ hx)) i (by omega)

theorem inst_app : ∀ (as : List LBTerm) (f a : LBTerm), inst as (.app f a) = .app (inst as f) (inst as a)
  | [], _, _ => rfl
  | _ :: as, _, _ => inst_app as _ _

theorem inst_proj : ∀ (as : List LBTerm) (p : ProjectionInfo) (d : LBTerm), inst as (.proj p d) = .proj p (inst as d)
  | [], _, _ => rfl
  | _ :: as, _, _ => inst_proj as _ _

theorem inst_const : ∀ (as : List LBTerm) (c : Kername), inst as (.const c) = .const c := fun as _ => inst_closed as rfl

theorem inst_mkApps (as : List LBTerm) : ∀ (ts : List LBTerm) (f : LBTerm), inst as (mkApps f ts) = mkApps (inst as f) (ts.map (inst as))
  | [], _ => rfl
  | t :: ts, f => by
    show inst as (mkApps (.app f t) ts) = mkApps (.app (inst as f) (inst as t)) _
    rw [inst_mkApps as ts, inst_app]

theorem inst_num (as : List LBTerm) : ∀ (ps : List ProjectionInfo) (d : LBTerm),
    inst as (ps.foldl (fun d p => .proj p d) d) = ps.foldl (fun d p => .proj p d) (inst as d)
  | [], _ => rfl
  | p :: ps, d => by
    simp only [List.foldl_cons]
    rw [inst_num as ps, inst_proj]

theorem atT_csubst (a e : LBTerm) (j : Nat) : ∀ {t : LBTerm} {k : Nat}, tmK L t = some k → csubst a j (atT e t) = atT (csubst a j e) t
  | .box, _, _ => rfl
  | .prim _, _, _ => rfl
  | .lambda na b, _, hk => by
    simp only [tmK, Option.map_eq_some_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    simp only [atT, decS_fmap hx]
    exact csubst_closedn a _ 0 j (decS_closed hx 0) (Nat.zero_le _)
  | .fvar x, _, hk => by
    simp only [tmK] at hk
    split at hk
    · rename_i hx; simp only [atT, fmap, hx, ↓reduceIte]
    · cases hk
  | .construct _ _ .nil, _, _ => rfl
  | .app f b, k, hk => by
    simp only [tmK] at hk
    split at hk
    · rename_i hf hb
      have h₁ := atT_csubst a e j hf
      have h₂ := atT_csubst a e j hb
      show LBTerm.app (csubst a j (atT e f)) (csubst a j (atT e b)) = .app (atT (csubst a j e) f) (atT (csubst a j e) b)
      rw [h₁, h₂]
    · cases hk
  | .construct _ _ (_ :: _), _, hk | .bvar _, _, hk | .letIn .., _, hk | .const _, _, hk | .case .., _, hk
  | .proj .., _, hk | .fix .., _, hk => by cases hk

theorem inst_atT {t : LBTerm} {k : Nat} (h : tmK L t = some k) : ∀ (as : List LBTerm) (e : LBTerm), inst as (atT e t) = atT (inst as e) t
  | [], _ => rfl
  | a :: as, e => by
    show inst as (csubst a as.length (atT e t)) = _
    rw [atT_csubst a e _ h]
    exact inst_atT h as _

/-! ## The number of a word, and the operation -/

/-- **The projections lead to the number**: if `e` evaluates to the word with the number `d`, they evaluate to `d`. -/
theorem num_eval (hc : ∀ i c, lookupCtor L' i c = lookupCtor L i c) {d : LBTerm} (hd : Ev L' d d) : ∀ (ps : List ProjectionInfo) {t e : LBTerm} {k : Nat},
    pathB L ps t = true → tmK L t = some k → Ev L' e (atT d t) → Ev L' (ps.foldl (fun d p => .proj p d) e) d
  | [], t, e, _, h, _, he => by
    have := teq_sound h
    subst this
    simpa only [atT, fmap, hole_beq, ↓reduceIte, List.foldl_nil] using he
  | p :: ps, t, e, k, h, hk, he => by
    simp only [pathB] at h
    split at h
    · rename_i i as hs
      have e₁ := eq_of_spine hs
      subst e₁
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hi, h₁⟩, h₂⟩ := h
      obtain hi := iidEq_sound hi
      split at h₁
      · rename_i np cd hcd
        simp only [Bool.and_eq_true, beq_iff_eq] at h₁
        obtain ⟨rfl, hl⟩ := h₁
        split at h₂
        · rename_i a ha
          obtain ⟨-, hts⟩ := tmK_apps as hk
          obtain ⟨k', hk'⟩ := hts a (List.mem_of_getElem? ha)
          have hself : Ev L' (atT d a) (atT d a) := (atT_eval hd (by rw [tmK_congr hc]; exact hk')).1
          refine num_eval hc hd ps h₂ hk' ?_
          rw [atT_mkApps, ← hi] at he
          refine .proj rfl he ?_ (by simpa using hl) (by rw [List.getElem?_map, ha]; rfl) hself
          simp only [ctorIsPropParsDecl, hc] at hcd ⊢
          exact hcd
        · cases h₂
      · cases h₁
    · cases h

/-- An operation with some of its arguments. -/
theorem opApps_part {c : Kername} {op : NatOp} (h₁ : lookupConst L c = some ⟨none⟩) (h₂ : natOpOf c = some op) {e d : Nat → LBTerm} :
    ∀ n, n < op.ar → (∀ i < n, Ev L (e i) (d i)) → Ev L (mkApps (.const c) ((List.range n).map e)) (mkApps (.const c) ((List.range n).map d))
  | 0, hn, _ => .axConst h₁ (rNatS_of_op h₂) hn
  | n + 1, hn, h => by
    have ih := opApps_part h₁ h₂ n (by omega) fun i hi => h i (by omega)
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, mkApps_snoc']
    exact (AppV.opP h₁ h₂ (by simpa using hn)).eval ih (h n (by omega))

/-- **The operation on terms that evaluate to numerals.** -/
theorem opApps_eval {c : Kername} {op : NatOp} (h₁ : lookupConst L c = some ⟨none⟩) (h₂ : natOpOf c = some op) {e d : Nat → LBTerm} {x : Nat → Nat} {n : Nat}
    (hn : n = op.ar) (h0 : 0 < n) (h : ∀ i < n, Ev L (e i) (d i)) (hx : ∀ i < n, decS (d i) = some (x i)) :
    Ev L (mkApps (.const c) ((List.range n).map e)) (op.f ((List.range n).map x)).toLB := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ih := opApps_part (e := e) (d := d) h₁ h₂ m (by omega) fun i hi => h i (by omega)
  have hm := mapM_range (m + 1) hx
  rw [show (List.range (m + 1)).map e = (List.range m).map e ++ List.cons (e m) List.nil by rw [List.range_succ, List.map_append]; rfl, mkApps_snoc']
  refine (AppV.op h₁ h₂ (by simpa using hn) ?_).eval ih (h m (by omega))
  rw [← hm, List.range_succ, List.map_append]; rfl

/-! ## The new body -/

/-- What an argument of the kind `k` is, with the number `x`: a word, or a numeral. -/
def ArgV (Ss : List Shape) (k : WK) (a : LBTerm) (x : Nat) : Prop :=
  match k with
  | .word t => ∃ S d, Ss.find? (·.t == t) = some S ∧ a = S.T.at d ∧ decS d = some x
  | .nat => decS a = some x
  | .dec => False

/-- The result `r` in the shape of the kind `k`. -/
def resT (Ss : List Shape) (k : WK) (r : LBTerm) : LBTerm :=
  match k with
  | .word t => match Ss.find? (·.t == t) with
    | some S => S.T.at r
    | none => r
  | .nat => r
  | .dec => r

theorem newBody_lam {E : WEntry} {b' : LBTerm} (h : newBody Ss E = some b') : lamB E.args.length b' = true := by
  unfold newBody at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨cs, -, h⟩ := h
  split at h
  · obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact lamB_lamN r _
  · cases h; exact lamB_lamN _ _
  · cases h; exact lamB_lamN _ _

/-- **The value of the new body.** -/
theorem newBody_eval (hc : ∀ i c, lookupCtor L' i c = lookupCtor L i c) (hS : ShapesOK L Ss) {E : WEntry} {b' : LBTerm} (hb : newBody Ss E = some b')
    (hop : natOpOf (toKername E.op.name) = some E.op) (har : E.op.ar = E.args.length) (h0 : 0 < E.args.length)
    (hax : lookupConst L' (toKername E.op.name) = some ⟨none⟩) {as : List LBTerm} (hl : as.length = E.args.length)
    (hcl : ∀ a ∈ as, closedn 0 a = true) {x : Nat → Nat} (ha : ∀ i k, E.args[i]? = some k → ArgV Ss k (as.getD i .box) (x i)) :
    ∃ m, papp b' as = some m ∧ Ev L' m (resT Ss E.res (E.op.f ((List.range E.args.length).map x)).toLB) := by
  unfold newBody at hb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨cs, hcs, hb⟩ := hb
  obtain ⟨r, hr, rfl⟩ : ∃ r, (match E.res with
      | .word t => (Ss.find? (·.t == t)).map fun S => S.T.at (mkApps (.const (toKername E.op.name)) cs)
      | .nat => some (mkApps (.const (toKername E.op.name)) cs)
      | .dec => some (mkApps (.const (toKername E.op.name)) cs)) = some r ∧ lamN r E.args.length = b' := by
    split at hb
    · rename_i t ht
      obtain ⟨r, hr, hb⟩ := Option.bind_eq_some_iff.mp hb
      exact ⟨r, by simp only [ht]; exact hr, Option.some.inj hb⟩
    · rename_i ht; exact ⟨_, by simp only [ht], Option.some.inj hb⟩
    · rename_i ht; exact ⟨_, by simp only [ht], Option.some.inj hb⟩
  have hlen : cs.length = E.args.length := by simpa using mapM_length hcs
  -- the operands
  have hop' : ∀ i < E.args.length, ∃ d, Ev L' (inst as (cs.getD i .box)) d ∧ decS d = some (x i) := by
    intro i hi
    obtain ⟨c, hci, hf⟩ := mapM_get' hcs (i := i) (a := i) (by simp [hi])
    have hc' : cs.getD i .box = c := by simp [List.getD, hci]
    rw [hc']
    have hv : inst as (.bvar (E.args.length - 1 - i)) = as.getD i .box := by rw [← hl]; exact inst_bvar as hcl i (by omega)
    have hk := List.getElem?_eq_getElem hi
    have hA := ha i _ hk
    simp only [hk] at hf
    generalize E.args[i] = k at hf hA
    cases k with
    | word t =>
      obtain ⟨S, d, hS', e, hd⟩ := hA
      simp only [hS', Option.map_some, Option.some.injEq] at hf
      subst hf
      have hm := List.mem_of_find?_eq_some hS'
      have hs := hS.shape S hm
      refine ⟨d, ?_, hd⟩
      unfold Shape.num
      rw [inst_num, hv, e]
      exact num_eval hc (decS_eval hd) S.path hs.path hs.tm (atT_eval (decS_eval hd) (k := 0) (by rw [tmK_congr hc]; exact hs.tm)).1
    | nat =>
      simp only [Option.some.injEq] at hf
      subst hf
      rw [hv]
      exact ⟨_, decS_eval hA, hA⟩
    | dec => exact hA.elim
  have hch : ∀ i, ∃ d, i < E.args.length → Ev L' (inst as (cs.getD i .box)) d ∧ decS d = some (x i) := fun i => by
    by_cases hi : i < E.args.length
    · obtain ⟨d, hd⟩ := hop' i hi; exact ⟨d, fun _ => hd⟩
    · exact ⟨.box, fun h => absurd h hi⟩
  choose D hD using hch
  have hcall : Ev L' (inst as (mkApps (.const (toKername E.op.name)) cs)) (E.op.f ((List.range E.args.length).map x)).toLB := by
    rw [inst_mkApps, inst_const, list_range .box cs, hlen, List.map_map]
    exact opApps_eval (d := D) hax hop har.symm h0 (fun i hi => (hD i hi).1) (fun i hi => (hD i hi).2)
  refine ⟨inst as r, ?_, ?_⟩
  · have := papp_lamN as r; rw [hl] at this; exact this
  · cases hres : E.res with
    | word t =>
      simp only [hres, Option.map_eq_some_iff] at hr
      obtain ⟨S, hS', rfl⟩ := hr
      have hs := hS.shape S (List.mem_of_find?_eq_some hS')
      simp only [resT, hS']
      rw [Tmpl.at_eq, inst_atT hs.tm]
      exact (atT_eval hcall (k := 0) (by rw [tmK_congr hc]; exact hs.tm)).1
    | nat => simp only [hres, Option.some.injEq] at hr; subst hr; exact hcall
    | dec => simp only [hres, Option.some.injEq] at hr; subst hr; exact hcall

end Middle.Word
