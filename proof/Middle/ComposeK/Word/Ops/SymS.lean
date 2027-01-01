import Middle.ComposeK.Word.Ops.Sym
import Middle.ComposeK.Word.Ops.Eval

/-!
# The evaluator on words that are not known is sound

`symE` gives the value of a term in which variables stand for the arguments (`argV i`) and for numbers (`numV i`). `sigma` puts terms in
their place. **`symR_sound`**: if the term with these terms evaluates to `v`, then `v` is the value that `symE` gives, with these terms;
each argument that `symE` has read is what its kind says; each number is the value of its expression. The statement starts from an
evaluation that exists, so nothing is asked of the arguments: that a word is a word follows from the rule that reads it.

* `SymR`: the rules that `symE` follows, as a relation (`symR_of_symE`).
* `SymCtx`: what is known of the arguments.

Counterpart: none.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS natOpOf)
open LcnfProof.KlSim (fmap fmapL fmapB fmapD fmap_mkApps fmap_csubst fmap_substl fmap_fmap fmap_congr fmapB_eq length_fmapD spine iidEq
  iidEq_sound fv_beq_iff)
open AsmNat (NatOp NatRes enc boolT decT)
open Middle (mkApps_snoc')

namespace Middle.Word

open Middle.LBoxNat

variable {L : GlobalDeclarations} {ks : List AKind}

theorem spine_eq : ∀ t : LBTerm, mkApps (spine t).1 (spine t).2 = t
  | .app f a => by simp only [spine]; rw [mkApps_snoc', spine_eq f]
  | .box | .bvar _ | .fvar _ | .lambda .. | .letIn .. | .const _ | .construct .. | .case .. | .proj .. | .fix .. | .prim _ => rfl

theorem eq_of_spine {t h : LBTerm} {as : List LBTerm} (e : spine t = (h, as)) : t = mkApps h as := by
  rw [← spine_eq t, e]

/-! ## The rules -/

/-- The rules of `symE`. -/
inductive SymR (L : GlobalDeclarations) (ks : List AKind) : LBTerm → St → LBTerm → St → Prop
  | box {s} : SymR L ks .box s .box s
  | fvar {x s} : SymR L ks (.fvar x) s (.fvar x) s
  | lambda {na b s} : SymR L ks (.lambda na b) s (.lambda na b) s
  | fix {ds i s} : SymR L ks (.fix ds i) s (.fix ds i) s
  | prim {p s} : SymR L ks (.prim p) s (.prim p) s
  | delta {c b s v s'} : lookupConst L c = some ⟨some b⟩ → SymR L ks b s v s' → SymR L ks (.const c) s v s'
  | ax {c op s} : lookupConst L c = some ⟨none⟩ → natOpOf c = some op → SymR L ks (.const c) s (.const c) s
  | ctor {i c s} : SymR L ks (.construct i c List.nil) s (.construct i c List.nil) s
  | letIn {na b c s b' s₁ v s'} : SymR L ks b s b' s₁ → SymR L ks (csubst b' 0 c) s₁ v s' → SymR L ks (.letIn na b c) s v s'
  | appBox {f a s s₁ a' s'} : SymR L ks f s .box s₁ → SymR L ks a s₁ a' s' → SymR L ks (.app f a) s .box s'
  | beta {f a s na b s₁ a' s₂ v s'} : SymR L ks f s (.lambda na b) s₁ → SymR L ks a s₁ a' s₂ → SymR L ks (csubst a' 0 b) s₂ v s' →
      SymR L ks (.app f a) s v s'
  | appCtor {f a s i c as s₁ a' s'} : SymR L ks f s (mkApps (.construct i c List.nil) as) s₁ → SymR L ks a s₁ a' s' →
      SymR L ks (.app f a) s (.app (mkApps (.construct i c List.nil) as) a') s'
  | opP {f a s c as s₁ a' s' op} : SymR L ks f s (mkApps (.const c) as) s₁ → SymR L ks a s₁ a' s' → natOpOf c = some op →
      as.length + 1 < op.ar → SymR L ks (.app f a) s (.app (mkApps (.const c) as) a') s'
  | op {f a s c as s₁ a' s₂ op es s₃ e v s'} : SymR L ks f s (mkApps (.const c) as) s₁ → SymR L ks a s₁ a' s₂ → natOpOf c = some op →
      as.length + 1 = op.ar → operands ks s₂ (as ++ List.cons a' List.nil) = some (es, s₃) → SExp.op c es = some e →
      opVal s₃ op e = some (v, s') → SymR L ks (.app f a) s v s'
  | fixP {f a s ds i as s₁ a' s' n fn} : SymR L ks f s (mkApps (.fix ds i) as) s₁ → SymR L ks a s₁ a' s' →
      cunfoldFix ds i = some (n, fn) → as.length < n → SymR L ks (.app f a) s (.app (mkApps (.fix ds i) as) a') s'
  | unfold {f a s ds i as s₁ a' s₂ fn v s'} : SymR L ks f s (mkApps (.fix ds i) as) s₁ → SymR L ks a s₁ a' s₂ →
      cunfoldFix ds i = some (as.length, fn) → SymR L ks (.app (mkApps fn as) a') s₂ v s' → SymR L ks (.app f a) s v s'
  | case {i np d bs s v₀ s₁ c as s₂ cd br v s'} : SymR L ks d s v₀ s₁ →
      opened ks i s₁ v₀ = some (mkApps (.construct i c List.nil) as, s₂) → ctorIsPropParsDecl L i c = some (false, np, cd) →
      bs[c]? = some br → SymR L ks (iotaRed np as br) s₂ v s' → SymR L ks (.case (i, np) d bs) s v s'
  | proj {p d s v₀ s₁ as s₂ cd a v s'} : SymR L ks d s v₀ s₁ →
      opened ks p.indType s₁ v₀ = some (mkApps (.construct p.indType 0 List.nil) as, s₂) →
      ctorIsPropParsDecl L p.indType 0 = some (false, p.paramCount, cd) → as[p.paramCount + p.fieldIdx]? = some a →
      SymR L ks a s₂ v s' → SymR L ks (.proj p d) s v s'

/-- `symE` follows the rules. -/
theorem symR_of_symE : ∀ (fuel : Nat) {t : LBTerm} {s : St} {v : LBTerm} {s' : St}, symE L ks fuel t s = some (v, s') → SymR L ks t s v s'
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, t, s, v, s', h => by
    have ih := @symR_of_symE fuel
    cases t with
    | box => cases h; exact .box
    | bvar => cases h
    | fvar => cases h; exact .fvar
    | lambda => cases h; exact .lambda
    | fix => cases h; exact .fix
    | prim => cases h; exact .prim
    | const c =>
      simp only [symE] at h
      split at h
      · rename_i b hb; exact .delta hb (ih h)
      · rename_i hb
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨op, ho, h⟩ := h
        split at h
        · cases h; exact .ax hb ho
        · cases h
      · cases h
    | construct i c as =>
      cases as with
      | nil =>
        simp only [symE, Option.map_eq_some_iff] at h
        obtain ⟨-, -, h⟩ := h
        cases h; exact .ctor
      | cons => cases h
    | letIn na b c =>
      simp only [symE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨b', s₁⟩, h₁, h₂⟩ := h
      exact .letIn (ih h₁) (ih h₂)
    | app f a =>
      simp only [symE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨f', s₁⟩, h₁, ⟨a', s₂⟩, h₂, h⟩ := h
      have hf := ih h₁
      have ha := ih h₂
      dsimp only at h
      split at h
      · cases h; exact .appBox hf ha
      · split at h
        · exact .beta hf ha (ih h)
        · cases h
      · split at h
        · rename_i i c as hs
          have e := eq_of_spine hs
          subst e
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨_, _, h⟩ := h
          split at h
          · cases h; exact .appCtor hf ha
          · cases h
        · rename_i c as hs
          have e := eq_of_spine hs
          subst e
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨op, ho, h⟩ := h
          split at h
          · split at h
            · rename_i hl; cases h; exact .opP hf ha ho hl
            · split at h
              · rename_i hl
                simp only [Option.bind_eq_some_iff] at h
                obtain ⟨⟨es, s₃⟩, hes, e, he, h⟩ := h
                exact .op hf ha ho hl hes he h
              · cases h
          · cases h
        · rename_i ds i as hs
          have e := eq_of_spine hs
          subst e
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨n, fn⟩, hn, h⟩ := h
          dsimp only at h
          split at h
          · rename_i hl; cases h; exact .fixP hf ha hn hl
          · split at h
            · rename_i hl; subst hl; exact .unfold hf ha hn (ih h)
            · cases h
        · cases h
    | case ip d bs =>
      obtain ⟨i, np⟩ := ip
      simp only [symE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨v₀, s₁⟩, h₁, ⟨v₁, s₂⟩, h₂, h⟩ := h
      split at h
      · rename_i j c as hs
        have e := eq_of_spine hs
        dsimp only at e; subst e
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨pr, np', cd⟩, hd, h⟩ := h
        cases pr with
        | true => cases h
        | false =>
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨br, hb, h⟩ := h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨⟨hi, rfl⟩, -⟩, -⟩ := hc
            obtain rfl := iidEq_sound hi
            exact .case (ih h₁) h₂ hd hb (ih h)
          · cases h
      · cases h
    | proj p d =>
      simp only [symE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨v₀, s₁⟩, h₁, ⟨v₁, s₂⟩, h₂, h⟩ := h
      split at h
      · rename_i j as hs
        have e := eq_of_spine hs
        dsimp only at e; subst e
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨pr, np', cd⟩, hd, h⟩ := h
        cases pr with
        | true => cases h
        | false =>
          dsimp only at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨hi, rfl⟩, -⟩ := hc
            simp only [Option.bind_eq_some_iff] at h
            obtain ⟨a, ha, h⟩ := h
            obtain hi := iidEq_sound hi
            rw [← hi] at h₂
            exact .proj (ih h₁) h₂ hd ha (ih h)
          · cases h
      · cases h

/-! ## The state grows -/

/-- `s'` comes after `s`. -/
def St.Le (s s' : St) : Prop := s.nums <+: s'.nums ∧ ∀ p ∈ s.conds, p ∈ s'.conds

theorem St.Le.refl (s : St) : s.Le s := ⟨List.prefix_refl _, fun _ h => h⟩
theorem St.Le.trans {a b c : St} (h : a.Le b) (h' : b.Le c) : a.Le c := ⟨h.1.trans h'.1, fun p hp => h'.2 p (h.2 p hp)⟩

/-- The numbers and the assumptions are the same. -/
def St.Same (s s' : St) : Prop := s'.nums = s.nums ∧ s'.conds = s.conds

theorem St.Same.le {s s' : St} (h : s.Same s') : s.Le s' := 
  ⟨h.1 ▸ List.prefix_refl _, fun _ hp => h.2 ▸ hp⟩

theorem operand_same {s s' : St} {v : LBTerm} {e : SExp} (h : operand ks s v = some (e, s')) : s.Same s' := by
  unfold operand at h
  split at h
  · split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, _, _, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · split at h <;> cases h
      exact ⟨rfl, rfl⟩
    · cases h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, _, _, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem operands_same : ∀ {vs : List LBTerm} {s s' : St} {es : List SExp}, operands ks s vs = some (es, s') → s.Same s'
  | [], _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | v :: vs, s, s', es, h => by
    simp only [operands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨e, s₁⟩, h₁, ⟨es', s₂⟩, h₂, -, rfl⟩ := h
    have a := operand_same h₁
    have b := operands_same h₂
    exact ⟨b.1.trans a.1, b.2.trans a.2⟩

theorem opened_same {i : InductiveId} {s s' : St} {v v' : LBTerm} (h : opened ks i s v = some (v', s')) : s.Same s' := by
  unfold opened at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; exact ⟨rfl, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem opVal_le {s s' : St} {op : NatOp} {e : SExp} {v : LBTerm} (h : opVal s op e = some (v, s')) : s.Le s' := by
  unfold opVal at h
  split at h
  · cases h; exact .refl _
  · split at h <;> cases h
    · exact ⟨List.prefix_append _ _, fun _ h => h⟩
    · exact ⟨List.prefix_refl _, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact ⟨List.prefix_refl _, fun _ h => List.mem_cons_of_mem _ h⟩

theorem SymR.le {t v : LBTerm} {s s' : St} (h : SymR L ks t s v s') : s.Le s' := by
  induction h with
  | box | fvar | lambda | fix | prim | ax | ctor => exact .refl _
  | delta _ _ ih => exact ih
  | letIn _ _ ih₁ ih₂ | appBox _ _ ih₁ ih₂ | appCtor _ _ ih₁ ih₂ | opP _ _ _ _ ih₁ ih₂ | fixP _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | beta _ _ _ ih₁ ih₂ ih₃ | unfold _ _ _ _ ih₁ ih₂ ih₃ => exact (ih₁.trans ih₂).trans ih₃
  | op _ _ _ _ h₁ _ h₂ ih₁ ih₂ => exact ((ih₁.trans ih₂).trans (operands_same h₁).le).trans (opVal_le h₂)
  | case _ h₁ _ _ _ ih₁ ih₂ | proj _ h₁ _ _ _ ih₁ ih₂ => exact (ih₁.trans (opened_same h₁).le).trans ih₂

/-! ## The terms in place of the variables -/

theorem argIx_argV (i : Nat) : argIx? (argV i) = some i := by simp [argIx?, argV]
theorem numIx_numV (i : Nat) : numIx? (numV i) = some i := by simp [numIx?, numV]
theorem argIx_numV (i : Nat) : argIx? (numV i) = none := by simp [argIx?, numV]

theorem argIx_of_num {x : FVarId} {i : Nat} (h : numIx? x = some i) : argIx? x = none := by
  unfold numIx? at h
  split at h
  · split at h
    · rename_i hp; simp only [beq_iff_eq] at hp; subst hp; simp [argIx?]
    · cases h
  · cases h

/-- `A i` for the argument `i`; for the number `i`, `D i` if it is the number of an argument, else the value of its expression. -/
def sigma (A D : Nat → LBTerm) (X : List Nat) (F : List SExp) (x : FVarId) : LBTerm :=
  match argIx? x with
  | some i => A i
  | none => match numIx? x with
    | some i => if i < X.length then D i else enc (((F[i]?).bind (SExp.eval X)).getD 0)
    | none => .box

/-- The word `t` of a type whose template has no other variable than `hole`. -/
def Tmpl.OnlyHole (T : Tmpl) : Prop := ∀ x, hasFVar x T.tm = true → x = hole

theorem Tmpl.at_fmap {T : Tmpl} (h : T.OnlyHole) (g : FVarId → LBTerm) (t : LBTerm) : fmap g (T.at t) = T.at (fmap g t) := by
  unfold Tmpl.at
  rw [fmap_fmap]
  refine fmap_congr _ fun x hx => ?_
  have := h x hx
  subst this
  have e : (hole == hole) = true := (fv_beq_iff _ _).mpr rfl
  simp only [e, ↓reduceIte]

/-- What an argument is, once it has been read. -/
def Read (ks : List AKind) (A D : Nat → LBTerm) (j : Nat) : Prop :=
  (∀ T, ks[j]? = some (.word T) → A j = T.at (D j)) ∧ (ks[j]? = some .nat → A j = D j)

/-- **What is known of the arguments**: `X` are numbers, `D j` a term with the number `X j`; an argument of a word type that is a full
application of its constructor is a word with the number `D j`; an argument that is a number and can be read is `D j`. -/
structure SymCtx (L : GlobalDeclarations) (ks : List AKind) (A D : Nat → LBTerm) (X : List Nat) (F : List SExp) : Prop where
  len : ks.length = X.length
  cl : ∀ i, closedn 0 (A i) = true
  val : ∀ i, FixedS RNatS L (A i)
  num : ∀ j x, X[j]? = some x → decS (D j) = some x
  args : ∀ j, j < X.length → F[j]? = some (.arg j)
  word : ∀ (j : Nat) (T : Tmpl) (c : Nat) (as : List LBTerm) (np : Nat) (cd : ConstructorBody), ks[j]? = some (.word T) → A j = mkApps (.construct T.ind c List.nil) as →
    ctorIsPropParsDecl L T.ind c = some (false, np, cd) → as.length = np + cd.nargs → A j = T.at (D j)
  nat : ∀ j x, ks[j]? = some .nat → decS (A j) = some x → A j = D j
  tmpl : ∀ (j : Nat) (T : Tmpl), ks[j]? = some (AKind.word T) → T.OnlyHole
  body : ∀ c b, lookupConst L c = some ⟨some b⟩ → ∀ x, hasFVar x b = false

variable {A D : Nat → LBTerm} {X : List Nat} {F : List SExp}

theorem SymCtx.numD (H : SymCtx L ks A D X F) {j : Nat} (hj : j < X.length) : decS (D j) = some X[j] :=
  H.num j _ (List.getElem?_eq_getElem hj)

theorem sigma_arg (i : Nat) : sigma A D X F (argV i) = A i := by simp only [sigma, argIx_argV]

theorem sigma_num (i : Nat) : sigma A D X F (numV i) = if i < X.length then D i else enc (((F[i]?).bind (SExp.eval X)).getD 0) := by
  simp only [sigma, argIx_numV, numIx_numV]

theorem SymCtx.sigma_cl (H : SymCtx L ks A D X F) (x : FVarId) : closedn 0 (sigma A D X F x) = true := by
  unfold sigma
  split
  · exact H.cl _
  · split
    · split
      · rename_i hj; exact decS_closed (H.numD hj) 0
      · exact AsmNat.enc_closed _ _
    · rfl

theorem SymCtx.sigma_val (H : SymCtx L ks A D X F) (x : FVarId) : FixedS RNatS L (sigma A D X F x) := by
  unfold sigma
  split
  · exact H.val _
  · split
    · split
      · rename_i hj; exact ev_fixed (decS_eval (H.numD hj))
      · exact ev_fixed (decS_eval (LcnfProof.PassB.N.decS_enc _))
    · exact fixedS_box

/-- The state is right for the numbers `X`: each number has a value, and each argument that was read is what its kind says. -/
structure StOK (ks : List AKind) (A D : Nat → LBTerm) (X : List Nat) (s : St) : Prop where
  len : X.length ≤ s.nums.length
  nums : ∀ e ∈ s.nums, ∃ m, e.eval X = some m
  forced : ∀ j ∈ s.forced, Read ks A D j

/-- The final numbers and assumptions: the state is a part of them. -/
structure StIn (X : List Nat) (F : List SExp) (s : St) : Prop where
  nums : s.nums <+: F
  conds : ∀ p ∈ s.conds, (p.1.res X).bind resBool? = some p.2

theorem StIn.of_le {s s' : St} (h : StIn X F s') (hl : s.Le s') : StIn X F s := ⟨hl.1.trans h.nums, fun p hp => h.conds p (hl.2 p hp)⟩

theorem StIn.get {s : St} (h : StIn X F s) {i : Nat} {e : SExp} (hi : s.nums[i]? = some e) : F[i]? = some e := by
  obtain ⟨r, hr⟩ := h.nums
  rw [← hr, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi

/-- The number `i` stands for a term with the value of its expression. -/
theorem SymCtx.num_ok (H : SymCtx L ks A D X F) {i : Nat} {e : SExp} {m : Nat} (hi : F[i]? = some e) (hm : e.eval X = some m) :
    decS (sigma A D X F (numV i)) = some m := by
  rw [sigma_num]
  split
  · rename_i hj
    rw [H.args i hj] at hi
    cases hi
    rw [H.numD hj]
    simpa [SExp.eval, SExp.res, List.getElem?_eq_getElem hj, resNat?] using hm
  · rw [hi]
    simp only [Option.bind_some, hm, Option.getD_some]
    exact LcnfProof.PassB.N.decS_enc m

/-! ## Operands and results -/

theorem fvar_num {x : FVarId} {i : Nat} (h : numIx? x = some i) : x = numV i := by
  unfold numIx? at h
  split at h
  · split at h
    · rename_i hp; simp only [beq_iff_eq] at hp; subst hp; cases h; rfl
    · cases h
  · cases h

theorem fvar_arg {x : FVarId} {i : Nat} (h : argIx? x = some i) : x = argV i := by
  unfold argIx? at h
  split at h
  · split at h
    · rename_i hp; simp only [beq_iff_eq] at hp; subst hp; cases h; rfl
    · cases h
  · cases h

theorem operand_sound (H : SymCtx L ks A D X F) {s s' : St} {v : LBTerm} {e : SExp} (h : operand ks s v = some (e, s'))
    (hin : StIn X F s) (hs : StOK ks A D X s) {m : Nat} (hm : decS (fmap (sigma A D X F) v) = some m) :
    e.eval X = some m ∧ StOK ks A D X s' := by
  unfold operand at h
  split at h
  · rename_i x
    split at h
    · rename_i i hi
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e', he, rfl, rfl⟩ := h
      obtain rfl := fvar_num hi
      obtain ⟨m', hm'⟩ := hs.nums _ (List.mem_of_getElem? he)
      have := H.num_ok (hin.get he) hm'
      simp only [fmap] at hm
      rw [hm] at this
      cases this
      exact ⟨hm', hs⟩
    · rename_i i _ hi
      split at h
      · rename_i hk
        cases h
        obtain rfl := fvar_arg hi
        simp only [fmap, sigma_arg] at hm
        have e := H.nat i m hk hm
        have hj : i < X.length := by rw [← H.len]; exact (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨?_, hs.len, hs.nums, fun j hj' => ?_⟩
        · rw [e, H.numD hj] at hm
          simpa [SExp.eval, SExp.res, List.getElem?_eq_getElem hj, resNat?] using hm
        · rcases List.mem_cons.mp hj' with rfl | hj'
          · exact ⟨fun T hT => (by rw [hk] at hT; cases hT), fun _ => e⟩
          · exact hs.forced j hj'
      · cases h
    · cases h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨n, hn, rfl, rfl⟩ := h
    rw [decS_fmap hn, hn] at hm
    cases hm
    exact ⟨rfl, hs⟩

theorem operands_sound (H : SymCtx L ks A D X F) : ∀ {vs : List LBTerm} {s s' : St} {es : List SExp}, operands ks s vs = some (es, s') →
    StIn X F s → StOK ks A D X s → ∀ {ms : List Nat}, (vs.map (fmap (sigma A D X F))).mapM decS = some ms →
      es.mapM (SExp.eval X) = some ms ∧ StOK ks A D X s'
  | [], _, _, _, h, _, hs, ms, hm => by cases h; cases hm; exact ⟨rfl, hs⟩
  | v :: vs, s, s', es, h, hin, hs, ms, hm => by
    simp only [operands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨e, s₁⟩, h₁, ⟨es', s₂⟩, h₂, rfl, rfl⟩ := h
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm ⊢
    obtain ⟨m, hm, ms', hms, rfl⟩ := hm
    obtain ⟨he, hs₁⟩ := operand_sound H h₁ hin hs hm
    have hsame := operand_same h₁
    have hin₁ : StIn X F s₁ := ⟨by rw [hsame.1]; exact hin.nums, by rw [hsame.2]; exact hin.conds⟩
    obtain ⟨hes, hs₂⟩ := operands_sound H h₂ hin₁ hs₁ hms
    exact ⟨⟨m, he, ms', hes, rfl⟩, hs₂⟩

/-- The result of an operation on expressions. -/
theorem op_res {c : Kername} {op : NatOp} (ho : natOpOf c = some op) {es : List SExp} {e : SExp} (h : SExp.op c es = some e) {ms : List Nat}
    (hm : es.mapM (SExp.eval X) = some ms) (hl : ms.length = op.ar) : e.res X = some (op.f ms) := by
  unfold SExp.op at h
  split at h
  · cases h
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨m, hm, _, rfl, rfl⟩ := hm
    unfold SExp.eval at hm
    simp only [SExp.res, hm, Option.bind_some, opRes, ho]
    rw [ite_eq_left hl]
  · cases h
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨m, hm, _, ⟨n, hn, _, rfl, rfl⟩, rfl⟩ := hm
    unfold SExp.eval at hm hn
    simp only [SExp.res, hm, hn, Option.bind_some, opRes, ho]
    rw [ite_eq_left hl]
  · cases h

/-- An expression without arguments has the same result for all arguments. -/
theorem res_nil : ∀ {e : SExp} {r : NatRes}, e.res List.nil = some r → e.res X = some r
  | .arg i, _, h => by simp [SExp.res] at h
  | .lit n, _, h => h
  | .op1 o a, r, h => by
    simp only [SExp.res, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, ⟨y, hy, hx⟩, h⟩ := h
    exact ⟨x, ⟨y, res_nil hy, hx⟩, h⟩
  | .op2 o a b, r, h => by
    simp only [SExp.res, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, ⟨y, hy, hx⟩, x', ⟨y', hy', hx'⟩, h⟩ := h
    exact ⟨x, ⟨y, res_nil hy, hx⟩, x', ⟨y', res_nil hy', hx'⟩, h⟩

theorem toLB_fmap (g : FVarId → LBTerm) (r : NatRes) : fmap g r.toLB = r.toLB := by
  cases r with
  | nat n => exact decS_fmap (LcnfProof.PassB.N.decS_enc n) g
  | bool b => rfl
  | dec b => rfl

theorem opVal_sound {s s' : St} {op : NatOp} {e : SExp} {v : LBTerm} (h : opVal s op e = some (v, s'))
    (hin : StIn X F s') (hs : StOK ks A D X s) {ms : List Nat} (hl : ms.length = op.ar) (he : e.res X = some (op.f ms)) :
    (op.f ms).toLB = fmap (sigma A D X F) v ∧ StOK ks A D X s' := by
  unfold opVal at h
  split at h
  · rename_i r hr
    cases h
    have := res_nil (X := X) hr
    rw [he] at this
    cases this
    exact ⟨(toLB_fmap _ _).symm, hs⟩
  · rcases op.kind_cases hl with ⟨hk, n, hf⟩ | ⟨hk, b', hf⟩ | ⟨hk, b', hf⟩
    · rw [hk] at h
      cases h
      have hev : e.eval X = some n := by unfold SExp.eval; rw [he, hf]; rfl
      have hg : F[s.nums.length]? = some e := hin.get (by simp)
      refine ⟨?_, by have := hs.len; simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun e' he' => ?_, hs.forced⟩
      · have hge : ¬ s.nums.length < X.length := by have := hs.len; omega
        rw [hf]
        simp only [fmap, sigma_num, hge, ↓reduceIte, hg, Option.bind_some, hev, Option.getD_some, NatRes.toLB]
      · rcases List.mem_append.mp he' with he' | he'
        · exact hs.nums e' he'
        · simp only [List.mem_singleton] at he'; subst he'; exact ⟨n, hev⟩
    · cases hb : s.bits with
      | nil => rw [hk, hb] at h; cases h
      | cons b bs =>
      rw [hk, hb] at h
      cases h
      have := hin.conds (e, b) List.mem_cons_self
      rw [he, hf] at this
      simp only [Option.bind_some, resBool?, Option.some.injEq] at this
      subst this
      exact ⟨by rw [hf]; rfl, hs.len, hs.nums, hs.forced⟩
    · cases hb : s.bits with
      | nil => rw [hk, hb] at h; cases h
      | cons b bs =>
      rw [hk, hb] at h
      cases h
      have := hin.conds (e, b) List.mem_cons_self
      rw [he, hf] at this
      simp only [Option.bind_some, resBool?, Option.some.injEq] at this
      subst this
      exact ⟨by rw [hf]; rfl, hs.len, hs.nums, hs.forced⟩

theorem opened_sound (H : SymCtx L ks A D X F) {i : InductiveId} {s s' : St} {v v' : LBTerm} (h : opened ks i s v = some (v', s'))
    (hs : StOK ks A D X s) {c : Nat} {as : List LBTerm} {np : Nat} {cd : ConstructorBody}
    (hv : fmap (sigma A D X F) v = mkApps (.construct i c List.nil) as) (hd : ctorIsPropParsDecl L i c = some (false, np, cd))
    (hl : as.length = np + cd.nargs) : fmap (sigma A D X F) v = fmap (sigma A D X F) v' ∧ StOK ks A D X s' := by
  unfold opened at h
  split at h
  · rename_i x
    split at h
    · rename_i j hj
      split at h
      · rename_i T hT
        split at h
        · rename_i hi
          cases h
          obtain rfl := iidEq_sound hi
          obtain rfl := fvar_arg hj
          simp only [fmap, sigma_arg] at hv
          have e := H.word j T c as np cd hT hv hd hl
          have hlt : j < X.length := by rw [← H.len]; exact (List.getElem?_eq_some_iff.mp hT).1
          refine ⟨?_, hs.len, hs.nums, fun j' hj' => ?_⟩
          · rw [T.at_fmap (H.tmpl j T hT)]
            simp only [fmap, sigma_arg, sigma_num, hlt, ↓reduceIte]
            exact e
          · rcases List.mem_cons.mp hj' with rfl | hj'
            · exact ⟨fun T' hT' => (by rw [hT] at hT'; cases hT'; exact e), fun hT' => (by rw [hT] at hT'; cases hT')⟩
            · exact hs.forced j' hj'
        · cases h
      · cases h
    · cases h
  · cases h; exact ⟨rfl, hs⟩

/-! ## Soundness -/

theorem ctorDecl_prop {i : InductiveId} {c np np' : Nat} {cd : ConstructorBody} (h : ctorIsPropParsDecl L i c = some (false, np, cd)) :
    indIsPropAndPars L i ≠ some (true, np') := by
  intro e
  simp only [ctorIsPropParsDecl, lookupCtor, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨⟨m, o, c'⟩, ⟨⟨m', o'⟩, hl, c'', -, he⟩, hd⟩ := h
  simp only [Prod.mk.injEq] at he hd
  simp only [indIsPropAndPars, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
  rw [he.2.1, hd.1] at e
  exact absurd e.1 (by simp)

theorem cunfoldFix_fmap {g : FVarId → LBTerm} (hg : ∀ x, closedn 0 (g x) = true) {ds : List (@FixDef LBTerm)} {i n : Nat} {fn : LBTerm}
    (h : cunfoldFix ds i = some (n, fn)) : cunfoldFix (fmapD g ds) i = some (n, fmap g fn) := by
  have hget : ∀ (l : List (@FixDef LBTerm)) (j : Nat), (fmapD g l)[j]? = (l[j]?).map fun d => ⟨d.name, fmap g d.body, d.principalArgIdx⟩ := by
    intro l
    induction l with
    | nil => intro j; simp [fmapD]
    | cons d l ih => intro j; obtain ⟨nm, b, r⟩ := d; cases j with
      | zero => rfl
      | succ j => simp only [fmapD, List.getElem?_cons_succ]; exact ih j
  simp only [cunfoldFix, Option.map_eq_some_iff, Prod.mk.injEq] at h ⊢
  obtain ⟨d, hd, rfl, rfl⟩ := h
  refine ⟨⟨d.name, fmap g d.body, d.principalArgIdx⟩, by rw [hget, hd]; rfl, rfl, ?_⟩
  rw [fmap_substl hg]
  congr 1
  simp only [fixSubst, length_fmapD, List.map_map]
  rfl

/-- A term without variables is the same with other terms in place of its variables. -/
theorem fmap_noFVar {t : LBTerm} (h : ∀ x, hasFVar x t = false) (g : FVarId → LBTerm) : fmap g t = t := by
  rw [← LcnfProof.KlSim.fmap_fvar t, fmap_fmap]
  exact fmap_congr t fun x hx => by rw [h x] at hx; cases hx

theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {as : List α} {bs : List β}, as.mapM f = some bs → bs.length = as.length
  | [], _, h => by cases h; rfl
  | a :: as, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, -, bs', h, rfl⟩ := h
    simp [mapM_length h]

/-- **Soundness**: the value of the term with the terms of `sigma` is the value that the rules give, with these terms. -/
theorem symR_sound (H : SymCtx L ks A D X F) {t u : LBTerm} {s s' : St} (h : SymR L ks t s u s') : StIn X F s' → StOK ks A D X s →
    ∀ {v : LBTerm}, Ev L (fmap (sigma A D X F) t) v → v = fmap (sigma A D X F) u ∧ StOK ks A D X s' := by
  have hg := H.sigma_cl
  induction h with
  | box => intro _ hs v hv; exact ⟨fixedS_box _ hv, hs⟩
  | fvar => intro _ hs v hv; exact ⟨H.sigma_val _ _ hv, hs⟩
  | lambda => intro _ hs v hv; exact ⟨fixedS_lambda _ _ _ hv, hs⟩
  | fix => intro _ hs v hv; exact ⟨fixedS_fixT _ _ _ hv, hs⟩
  | prim => intro _ hs v hv; exact ⟨fixedS_prim _ _ hv, hs⟩
  | ctor => intro _ hs v hv; exact ⟨fixedS_ctorSpine List.nil (by simp) _ hv, hs⟩
  | @ax c op s h₁ h₂ =>
    intro _ hs v hv
    simp only [fmap] at hv ⊢
    cases hv with
    | delta h₃ h₄ => rw [h₁] at h₃; cases h₃; cases h₄
    | atom h => simp [lbAtom] at h
    | axConst => exact ⟨rfl, hs⟩
  | @delta c b s v' s' h₁ h₂ ih =>
    intro hin hs v hv
    simp only [fmap] at hv
    cases hv with
    | delta h₃ h₄ h₅ =>
      rw [h₁] at h₃; cases h₃; cases h₄
      rw [← fmap_noFVar (H.body c b h₁) (sigma A D X F)] at h₅
      exact ih hin hs h₅
    | atom h => simp [lbAtom] at h
    | axConst h => rw [h₁] at h; cases h
  | letIn h₁ h₂ ih₁ ih₂ =>
    intro hin hs v hv
    simp only [fmap] at hv
    cases hv with
    | zeta e₁ e₂ =>
      obtain ⟨rfl, hs₁⟩ := ih₁ (hin.of_le h₂.le) hs e₁
      rw [← fmap_csubst hg] at e₂
      exact ih₂ hin hs₁ e₂
    | atom h => simp [lbAtom] at h
  | appBox h₁ h₂ ih₁ ih₂ =>
    intro hin hs v hv
    obtain ⟨f', a', ef, ea, ha⟩ := evalS_app hv
    obtain ⟨rfl, hs₁⟩ := ih₁ (hin.of_le h₂.le) hs ef
    obtain ⟨rfl, hs₂⟩ := ih₂ hin hs₁ ea
    exact ⟨ha.box_inv, hs₂⟩
  | beta h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hin hs v hv
    obtain ⟨f', a', ef, ea, ha⟩ := evalS_app hv
    obtain ⟨rfl, hs₁⟩ := ih₁ (hin.of_le (h₂.le.trans h₃.le)) hs ef
    obtain ⟨rfl, hs₂⟩ := ih₂ (hin.of_le h₃.le) hs₁ ea
    simp only [fmap] at ha
    have e := ha.beta_inv.2
    rw [← fmap_csubst hg] at e
    exact ih₃ hin hs₂ e
  | appCtor h₁ h₂ ih₁ ih₂ =>
    intro hin hs v hv
    obtain ⟨f', a', ef, ea, ha⟩ := evalS_app hv
    obtain ⟨rfl, hs₁⟩ := ih₁ (hin.of_le h₂.le) hs ef
    obtain ⟨rfl, hs₂⟩ := ih₂ hin hs₁ ea
    rw [fmap_mkApps] at ha
    obtain ⟨_, _, _, -, -, rfl⟩ := ha.ctor_inv
    exact ⟨by simp only [fmap, fmap_mkApps, fmapL], hs₂⟩
  | opP h₁ h₂ h₃ h₄ ih₁ ih₂ =>
    intro hin hs v hv
    obtain ⟨f', a', ef, ea, ha⟩ := evalS_app hv
    obtain ⟨rfl, hs₁⟩ := ih₁ (hin.of_le h₂.le) hs ef
    obtain ⟨rfl, hs₂⟩ := ih₂ hin hs₁ ea
    rw [fmap_mkApps] at ha
    obtain ⟨op', -, ho, ⟨-, rfl⟩ | ⟨hl, -⟩⟩ := ha.op_inv
    · exact ⟨by simp only [fmap, fmap_mkApps], hs₂⟩
    · rw [h₃] at ho; cases ho; simp only [List.length_map] at hl; omega
  | @op f a s c as s₁ a₀ s₂ op es s₃ e v' s' h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hin hs v hv
    have hin₃ := hin.of_le (opVal_le h₇)
    have hin₂ := hin₃.of_le (operands_same h₅).le
    obtain ⟨f', a', ef, ea, ha⟩ := evalS_app hv
    obtain ⟨rfl, hs₁⟩ := ih₁ (hin₂.of_le h₂.le) hs ef
    obtain ⟨rfl, hs₂⟩ := ih₂ hin₂ hs₁ ea
    rw [fmap_mkApps] at ha
    obtain ⟨op', -, ho, ⟨hl, -⟩ | ⟨-, ms, hms, rfl⟩⟩ := ha.op_inv
    · rw [h₃] at ho; cases ho; simp only [List.length_map] at hl; omega
    · rw [h₃] at ho; cases ho
      have hms' : ((as ++ List.cons a₀ List.nil).map (fmap (sigma A D X F))).mapM decS = some ms := by
        rw [List.map_append]; exact hms
      obtain ⟨hes, hs₃⟩ := operands_sound H h₅ hin₂ hs₂ hms'
      have hlen : ms.length = op.ar := (mapM_length hms).trans (by simpa using h₄)
      exact opVal_sound h₇ hin hs₃ hlen (op_res h₃ h₆ hes hlen)
  | fixP h₁ h₂ h₃ h₄ ih₁ ih₂ =>
    intro hin hs v hv
    obtain ⟨f', a', ef, ea, ha⟩ := evalS_app hv
    obtain ⟨rfl, hs₁⟩ := ih₁ (hin.of_le h₂.le) hs ef
    obtain ⟨rfl, hs₂⟩ := ih₂ hin hs₁ ea
    rw [fmap_mkApps] at ha
    obtain ⟨n, fn, hn, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩ := ha.fix_inv
    · rw [cunfoldFix_fmap hg h₃] at hn; cases hn; simp only [List.length_map] at h₄; omega
    · exact ⟨by simp only [fmap, fmap_mkApps], hs₂⟩
  | unfold h₁ h₂ h₃ h₄ ih₁ ih₂ ih₃ =>
    intro hin hs v hv
    obtain ⟨f', a', ef, ea, ha⟩ := evalS_app hv
    obtain ⟨rfl, hs₁⟩ := ih₁ (hin.of_le (h₂.le.trans h₄.le)) hs ef
    obtain ⟨rfl, hs₂⟩ := ih₂ (hin.of_le h₄.le) hs₁ ea
    rw [fmap_mkApps] at ha
    obtain ⟨n, fn, hn, ⟨-, e⟩ | ⟨hl, -⟩⟩ := ha.fix_inv
    · rw [cunfoldFix_fmap hg h₃] at hn; cases hn
      refine ih₃ hin hs₂ ?_
      simp only [fmap, fmap_mkApps]; exact e
    · rw [cunfoldFix_fmap hg h₃] at hn; cases hn; simp only [List.length_map] at hl; omega
  | @case i np d bs s v₀ s₁ c as s₂ cd br v' s' h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hin hs v hv
    have hin₂ := hin.of_le h₅.le
    have hin₁ := hin₂.of_le (opened_same h₂).le
    simp only [fmap] at hv
    cases hv with
    | iota _ e₁ e₂ e₃ e₄ e₅ e₆ =>
      obtain ⟨e, hs₁⟩ := ih₁ hin₁ hs e₁
      obtain ⟨e', hs₂⟩ := opened_sound H h₂ hs₁ e.symm e₂ e₄
      rw [e', fmap_mkApps] at e
      obtain ⟨-, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e
      rw [fmapB_eq, List.getElem?_map, h₄] at e₃
      simp only [Option.map_some, Option.some.injEq] at e₃
      subst e₃
      refine ih₂ hin hs₂ ?_
      unfold iotaRed
      rw [fmap_substl hg]
      simp only [List.map_reverse, List.map_drop]
      exact e₆
    | iotaSing _ _ e₂ => exact absurd e₂ (ctorDecl_prop h₃)
    | atom h => simp [lbAtom] at h
  | @proj p d s v₀ s₁ as s₂ cd a v' s' h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hin hs v hv
    have hin₂ := hin.of_le h₅.le
    have hin₁ := hin₂.of_le (opened_same h₂).le
    simp only [fmap] at hv
    cases hv with
    | proj _ e₁ e₂ e₃ e₄ e₅ =>
      obtain ⟨e, hs₁⟩ := ih₁ hin₁ hs e₁
      obtain ⟨e', hs₂⟩ := opened_sound H h₂ hs₁ e.symm e₂ e₃
      rw [e', fmap_mkApps] at e
      obtain ⟨-, -, rfl⟩ := Middle.PG.mkApps_ctor_inj e
      rw [List.getElem?_map, h₄] at e₄
      simp only [Option.map_some, Option.some.injEq] at e₄
      subst e₄
      exact ih₂ hin hs₂ e₅
    | projProp _ _ e₂ => exact absurd e₂ (ctorDecl_prop h₃)
    | atom h => simp [lbAtom] at h

end Middle.Word
