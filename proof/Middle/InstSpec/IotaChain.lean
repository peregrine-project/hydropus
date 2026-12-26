import Middle.InstSpec.Stages

/-!
# Generalised iota on programs: chains of one-step rewrites (Peregrine's `ELboxOptsSimStatic`)

The pass `iotaOpt` rewrites a case several times (`iota_case` moves the case below a let and into
the branches of a case and rewrites it again there), so its output is reached from its input by
a chain of steps of the relation, not by one step. As in Peregrine (`chain t t' := ∃ n, itr Rall n t
t'`, `chain_pres`): a step is `G` in every pair of environments (`R1`, Peregrine's `Rall`), a chain
is `n` steps (`Itr`), chains are padded with reflexive steps to a common length, and an
environment chain (`EnvStep`) of the same length gives one `gstage` per step, so that
`gstages p (iotaProgram p)` (`iotaProgram_gstages`; Peregrine's `lbox_opts_program_pres`).
-/

open Lean EraseProof

namespace Middle.InstSpec

/-! ## Iterated relations -/

/-- `n` steps of `R`. Reference: `itr`. -/
inductive Itr {α : Type} (R : α → α → Prop) : Nat → α → α → Prop
  | zero (x : α) : Itr R 0 x x
  | succ {n : Nat} {x y z : α} : R x y → Itr R n y z → Itr R (n + 1) x z

theorem Itr.snoc {α : Type} {R : α → α → Prop} : ∀ {n : Nat} {x y z : α}, Itr R n x y → R y z →
    Itr R (n + 1) x z
  | _, _, _, _, .zero _, h => .succ h (.zero _)
  | _, _, _, _, .succ h₁ hs, h => .succ h₁ (Itr.snoc hs h)

theorem Itr.app {α : Type} {R : α → α → Prop} : ∀ {n m : Nat} {x y z : α}, Itr R n x y →
    Itr R m y z → Itr R (n + m) x z
  | _, _, _, _, _, .zero _, h => by simpa using h
  | _, _, _, _, _, .succ h₁ hs, h => by
    have := Itr.succ h₁ (Itr.app hs h)
    rwa [show ∀ a b, a + 1 + b = a + b + 1 from fun a b => by omega]

/-- Padding with reflexive steps. Reference: Peregrine's `itr_pad`. -/
theorem Itr.pad {α : Type} {R : α → α → Prop} (hr : ∀ z, R z z) {n : Nat} {x y : α}
    (h : Itr R n x y) : ∀ m, n ≤ m → Itr R m x y := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => exact h
  | succ k ih => exact Itr.snoc ih (hr _)

theorem Itr.map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ a b, R a b → S (f a) (f b)) : ∀ {n : Nat} {x y : α}, Itr R n x y → Itr S n (f x) (f y)
  | _, _, _, .zero _ => .zero _
  | _, _, _, .succ h hs => .succ (hf _ _ h) (Itr.map f hf hs)

theorem Itr.map2 {α β γ : Type} {R : α → α → Prop} {S : β → β → Prop} {T : γ → γ → Prop}
    (f : α → β → γ) (hf : ∀ a a' b b', R a a' → S b b' → T (f a b) (f a' b')) :
    ∀ {n : Nat} {x x' : α} {y y' : β}, Itr R n x x' → Itr S n y y' → Itr T n (f x y) (f x' y')
  | _, _, _, _, _, .zero _, .zero _ => .zero _
  | _, _, _, _, _, .succ h hs, .succ h' hs' => .succ (hf _ _ _ _ h h') (Itr.map2 f hf hs hs')

/-- Two chains of different lengths, both padded to the larger one. -/
theorem Itr.map2' {α β γ : Type} {R : α → α → Prop} {S : β → β → Prop} {T : γ → γ → Prop}
    (hr : ∀ z, R z z) (hs : ∀ z, S z z) (f : α → β → γ)
    (hf : ∀ a a' b b', R a a' → S b b' → T (f a b) (f a' b')) {n m : Nat} {x x' : α} {y y' : β}
    (h₁ : Itr R n x x') (h₂ : Itr S m y y') : Itr T (max n m) (f x y) (f x' y') :=
  Itr.map2 f hf (h₁.pad hr _ (Nat.le_max_left _ _)) (h₂.pad hs _ (Nat.le_max_right _ _))

/-! ## One step in every environment -/

/-- One step: `G` in every pair of environments. Reference: `Rall`. -/
def R1 (t t' : LBTerm) : Prop := ∀ L L' : GlobalDeclarations, G L L' t t'
def R1L (as as' : List LBTerm) : Prop := ∀ L L' : GlobalDeclarations, GL L L' as as'
def R1B (bs bs' : List (List BinderName × LBTerm)) : Prop :=
  ∀ L L' : GlobalDeclarations, GB L L' bs bs'
def R1D (ds ds' : List (@FixDef LBTerm)) : Prop := ∀ L L' : GlobalDeclarations, GD L L' ds ds'

/-- A chain of steps. Reference: `chain`. -/
def Chain (t t' : LBTerm) : Prop := ∃ n, Itr R1 n t t'
def ChainL (as as' : List LBTerm) : Prop := ∃ n, Itr R1L n as as'
def ChainB (bs bs' : List (List BinderName × LBTerm)) : Prop := ∃ n, Itr R1B n bs bs'
def ChainD (ds ds' : List (@FixDef LBTerm)) : Prop := ∃ n, Itr R1D n ds ds'

theorem R1.refl (t : LBTerm) : R1 t t := fun _ _ => G.refl t
theorem R1L.refl (as : List LBTerm) : R1L as as := fun _ _ => GL.refl as
theorem R1B.refl (bs : List (List BinderName × LBTerm)) : R1B bs bs := fun _ _ => GB.refl bs
theorem R1D.refl (ds : List (@FixDef LBTerm)) : R1D ds ds := fun _ _ => GD.refl ds

theorem Chain.refl (t : LBTerm) : Chain t t := ⟨0, .zero _⟩
theorem Chain.trans {t u w : LBTerm} : Chain t u → Chain u w → Chain t w
  | ⟨_, h₁⟩, ⟨_, h₂⟩ => ⟨_, h₁.app h₂⟩
theorem Chain.one {t u : LBTerm} (h : R1 t u) : Chain t u := ⟨1, .succ h (.zero _)⟩

theorem Chain.lambda {na : BinderName} {b b' : LBTerm} : Chain b b' →
    Chain (.lambda na b) (.lambda na b')
  | ⟨_, h⟩ => ⟨_, h.map (LBTerm.lambda na) fun _ _ g L L' => G.s (Gs.lambda (g L L'))⟩

theorem Chain.letIn {na : BinderName} {v v' b b' : LBTerm} : Chain v v' → Chain b b' →
    Chain (.letIn na v b) (.letIn na v' b')
  | ⟨_, h₁⟩, ⟨_, h₂⟩ => ⟨_, Itr.map2' R1.refl R1.refl (LBTerm.letIn na)
      (fun _ _ _ _ g₁ g₂ L L' => G.s (Gs.letIn (g₁ L L') (g₂ L L'))) h₁ h₂⟩

theorem Chain.app {f f' a a' : LBTerm} : Chain f f' → Chain a a' → Chain (.app f a) (.app f' a')
  | ⟨_, h₁⟩, ⟨_, h₂⟩ => ⟨_, Itr.map2' R1.refl R1.refl LBTerm.app
      (fun _ _ _ _ g₁ g₂ L L' => G.s (Gs.app (g₁ L L') (g₂ L L'))) h₁ h₂⟩

theorem Chain.case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
    Chain d d' → ChainB bs bs' → Chain (.case ip d bs) (.case ip d' bs')
  | ⟨_, h₁⟩, ⟨_, h₂⟩ => ⟨_, Itr.map2' R1.refl R1B.refl (LBTerm.case ip)
      (fun _ _ _ _ g₁ g₂ L L' => G.s (Gs.case (g₁ L L') (g₂ L L'))) h₁ h₂⟩

theorem Chain.proj {p : ProjectionInfo} {d d' : LBTerm} : Chain d d' → Chain (.proj p d) (.proj p d')
  | ⟨_, h⟩ => ⟨_, h.map (LBTerm.proj p) fun _ _ g L L' => G.s (Gs.proj (g L L'))⟩

theorem Chain.construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : ChainL as as' →
    Chain (.construct i c as) (.construct i c as')
  | ⟨_, h⟩ => ⟨_, h.map (LBTerm.construct i c) fun _ _ g L L' => G.s (Gs.construct (g L L'))⟩

theorem Chain.fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : ChainD ds ds' →
    Chain (.fix ds i) (.fix ds' i)
  | ⟨_, h⟩ => ⟨_, h.map (fun ds => LBTerm.fix ds i) fun _ _ g L L' => G.s (Gs.fix (g L L'))⟩

theorem ChainL.nil : ChainL [] [] := ⟨0, .zero _⟩
theorem ChainL.cons {a a' : LBTerm} {as as' : List LBTerm} : Chain a a' → ChainL as as' →
    ChainL (a :: as) (a' :: as')
  | ⟨_, h₁⟩, ⟨_, h₂⟩ => ⟨_, Itr.map2' R1.refl R1L.refl List.cons
      (fun _ _ _ _ g₁ g₂ L L' => GL.cons (g₁ L L') (g₂ L L')) h₁ h₂⟩

theorem ChainB.nil : ChainB [] [] := ⟨0, .zero _⟩
theorem ChainB.cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
    Chain b b' → ChainB bs bs' → ChainB ((ns, b) :: bs) ((ns, b') :: bs')
  | ⟨_, h₁⟩, ⟨_, h₂⟩ => ⟨_, Itr.map2' R1.refl R1B.refl (fun b bs => (ns, b) :: bs)
      (fun _ _ _ _ g₁ g₂ L L' => GB.cons (g₁ L L') (g₂ L L')) h₁ h₂⟩

theorem ChainD.nil : ChainD [] [] := ⟨0, .zero _⟩
theorem ChainD.cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
    Chain b b' → ChainD ds ds' → ChainD (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
  | ⟨_, h₁⟩, ⟨_, h₂⟩ => ⟨_, Itr.map2' R1.refl R1D.refl (fun b ds => (⟨nm, b, r⟩ :: ds))
      (fun _ _ _ _ g₁ g₂ L L' => GD.cons (g₁ L L') (g₂ L L')) h₁ h₂⟩

/-! ## The rewrites of the pass are chains -/

theorem iotaConstr_chain (ci : InductiveId × Nat) {ind : InductiveId} (c : Nat) (args : List LBTerm)
    (brs : List (List BinderName × LBTerm)) :
    Chain (.case ci (mkApps (.construct ind c []) args) brs)
      (iotaConstr ci c args brs (.case ci (mkApps (.construct ind c []) args) brs)) := by
  unfold iotaConstr
  split
  · rename_i br hb
    split
    · rename_i hl
      exact .one fun L L' => G.s (Gs.crw (G.refl _) (GB.refl _) (.iotaApp hb (by simpa using hl)))
    · exact .refl _
  · exact .refl _

mutual
/-- Reference: `iota_case_chain`. -/
theorem iotaCase_chain (ci : InductiveId × Nat) : ∀ (d : LBTerm) (brs : List (List BinderName × LBTerm)),
    Chain (.case ci d brs) (iotaCase ci d brs)
  | .construct ind c [], brs => by
    simp only [iotaCase]
    exact iotaConstr_chain ci (ind := ind) c [] brs
  | .app f a, brs => by
    simp only [iotaCase]
    split
    · rename_i i c args hs
      have e := ctorSpine_sound hs
      rw [e]
      exact iotaConstr_chain ci c args brs
    · exact .refl _
  | .letIn z v b, brs => by
    simp only [iotaCase]
    exact (Chain.one fun L L' => G.s (Gs.crw (G.refl _) (GB.refl _) .caseLet)).trans
      (Chain.letIn (.refl v) (iotaCase_chain ci b (liftBrs 1 brs)))
  | .case ci1 d1 brs1, brs => by
    simp only [iotaCase]
    split
    · exact (Chain.one fun L L' => G.s (Gs.crw (G.refl _) (GB.refl _) .caseCase)).trans
        (Chain.case (.refl d1) (iotaCaseB_chain ci brs brs1))
    · exact .refl _
  | .construct _ _ (_ :: _), _ | .box, _ | .bvar _, _ | .fvar _, _ | .lambda .., _ | .const _, _
  | .proj .., _ | .fix .., _ | .prim _, _ => by simp only [iotaCase]; exact .refl _
theorem iotaCaseB_chain (ci : InductiveId × Nat) (brs : List (List BinderName × LBTerm)) :
    ∀ brs1 : List (List BinderName × LBTerm), ChainB (pushCase ci brs brs1) (iotaCaseB ci brs brs1)
  | [] => .nil
  | (ns, e) :: bs1 => .cons (iotaCase_chain ci e (liftBrs ns.length brs)) (iotaCaseB_chain ci brs bs1)
end

mutual
theorem projCase_chain (p : ProjectionInfo) : ∀ d : LBTerm, Chain (.proj p d) (projCase p d)
  | .app f a => by
    simp only [projCase]
    split
    · rename_i i args hs
      split
      · rename_i hlt
        rw [ctorSpine_sound hs]
        exact .one fun L L' => G.s (Gs.crwP (G.refl _) (.projApp hlt))
      · exact .refl _
    · exact .refl _
  | .letIn z v b => by
    simp only [projCase]
    exact (Chain.one fun L L' => G.s (Gs.crwP (G.refl _) .projLet)).trans
      (Chain.letIn (.refl v) (projCase_chain p b))
  | .case ci1 d1 brs1 => by
    simp only [projCase]
    split
    · exact (Chain.one fun L L' => G.s (Gs.crwP (G.refl _) .projCase)).trans
        (Chain.case (.refl d1) (projCaseB_chain p brs1))
    · exact .refl _
  | .construct .. | .box | .bvar _ | .fvar _ | .lambda .. | .const _ | .proj .. | .fix ..
  | .prim _ => by simp only [projCase]; exact .refl _
theorem projCaseB_chain (p : ProjectionInfo) :
    ∀ brs1 : List (List BinderName × LBTerm), ChainB (pushProj p brs1) (projCaseB p brs1)
  | [] => .nil
  | (ns, e) :: bs1 => .cons (projCase_chain p e) (projCaseB_chain p bs1)
end

mutual
/-- Reference: `optimize_chain`. -/
theorem iotaOpt_chain : ∀ t : LBTerm, Chain t (iotaOpt t)
  | .case ci d brs => by
    simp only [iotaOpt]
    exact (Chain.case (iotaOpt_chain d) (iotaOptB_chain brs)).trans
      (iotaCase_chain ci (iotaOpt d) (iotaOptB brs))
  | .proj p d => by
    simp only [iotaOpt]
    exact (Chain.proj (iotaOpt_chain d)).trans (projCase_chain p (iotaOpt d))
  | .lambda na b => by simp only [iotaOpt]; exact .lambda (iotaOpt_chain b)
  | .letIn na v b => by simp only [iotaOpt]; exact .letIn (iotaOpt_chain v) (iotaOpt_chain b)
  | .app f a => by simp only [iotaOpt]; exact .app (iotaOpt_chain f) (iotaOpt_chain a)
  | .construct i c as => by simp only [iotaOpt]; exact .construct (iotaOptL_chain as)
  | .fix ds i => by simp only [iotaOpt]; exact .fix (iotaOptD_chain ds)
  | .box => by simp only [iotaOpt]; exact .refl _
  | .bvar _ => by simp only [iotaOpt]; exact .refl _
  | .fvar _ => by simp only [iotaOpt]; exact .refl _
  | .const _ => by simp only [iotaOpt]; exact .refl _
  | .prim _ => by simp only [iotaOpt]; exact .refl _
theorem iotaOptL_chain : ∀ as : List LBTerm, ChainL as (iotaOptL as)
  | [] => .nil
  | a :: as => .cons (iotaOpt_chain a) (iotaOptL_chain as)
theorem iotaOptB_chain : ∀ bs : List (List BinderName × LBTerm), ChainB bs (iotaOptB bs)
  | [] => .nil
  | (_, b) :: bs => .cons (iotaOpt_chain b) (iotaOptB_chain bs)
theorem iotaOptD_chain : ∀ ds : List (@FixDef LBTerm), ChainD ds (iotaOptD ds)
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (iotaOpt_chain b) (iotaOptD_chain ds)
end

/-! ## Environments -/

/-- One step of a declaration. Reference: `decl_step`. -/
def DeclStep : GlobalDecl → GlobalDecl → Prop
  | .constantDecl ⟨some b⟩, .constantDecl ⟨some b'⟩ => R1 b b'
  | .constantDecl ⟨none⟩, .constantDecl ⟨none⟩ => True
  | .inductiveDecl m, .inductiveDecl m' => m = m'
  | _, _ => False

/-- One step of an environment: the same names, each declaration one step. Reference:
`env_step`. -/
def EnvStep (L L' : GlobalDeclarations) : Prop :=
  List.Forall₂ (fun e e' => e.1 = e'.1 ∧ DeclStep e.2 e'.2) L L'

theorem DeclStep.refl : ∀ d : GlobalDecl, DeclStep d d
  | .constantDecl ⟨some b⟩ => R1.refl b
  | .constantDecl ⟨none⟩ => trivial
  | .inductiveDecl _ => rfl

theorem EnvStep.refl : ∀ L : GlobalDeclarations, EnvStep L L
  | [] => .nil
  | (_, d) :: L => .cons ⟨rfl, DeclStep.refl d⟩ (EnvStep.refl L)

theorem EnvStep.find {L L' : GlobalDeclarations} (h : EnvStep L L') (q : Kername → Bool) :
    (L.find? (fun e => q e.1) = none ∧ L'.find? (fun e => q e.1) = none) ∨
    ∃ e e', L.find? (fun e => q e.1) = some e ∧ L'.find? (fun e => q e.1) = some e' ∧
      e.1 = e'.1 ∧ DeclStep e.2 e'.2 := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons e e' _ _ he _ ih =>
    simp only [List.find?_cons]
    rw [← he.1]
    cases q e.1 with
    | true => exact .inr ⟨e, e', rfl, rfl, he⟩
    | false => exact ih

theorem EnvStep.genv {L L' : GlobalDeclarations} (h : EnvStep L L') : GEnv L L' where
  const := by
    intro c cb b hl hb
    unfold lookupConst at hl
    rcases h.find (· == c) with ⟨h1, _⟩ | ⟨e, e', h1, h2, -, hd⟩
    · rw [h1] at hl; cases hl
    · rw [h1] at hl
      obtain ⟨kn, d⟩ := e
      obtain ⟨kn', d'⟩ := e'
      cases d with
      | inductiveDecl _ => cases hl
      | constantDecl cb₀ =>
        cases hl
        obtain ⟨b₀⟩ := cb
        cases hb
        cases d' with
        | inductiveDecl _ => exact hd.elim
        | constantDecl cb' =>
          obtain ⟨ob'⟩ := cb'
          cases ob' with
          | none => exact hd.elim
          | some b' =>
            refine ⟨⟨some b'⟩, b', ?_, rfl, hd L L'⟩
            unfold lookupConst; rw [h2]
  ind := by
    intro i
    unfold lookupInd
    rcases h.find (· == i.mutualBlockName) with ⟨h1, h2⟩ | ⟨e, e', h1, h2, -, hd⟩
    · rw [h1, h2]
    · rw [h1, h2]
      obtain ⟨kn, d⟩ := e
      obtain ⟨kn', d'⟩ := e'
      cases d with
      | inductiveDecl m =>
        cases d' with
        | inductiveDecl m' => cases hd; rfl
        | constantDecl _ => exact hd.elim
      | constantDecl cb =>
        cases d' with
        | inductiveDecl _ =>
          obtain ⟨ob⟩ := cb
          cases ob <;> exact hd.elim
        | constantDecl _ => rfl

theorem EnvStep.bodiesClosed {L L' : GlobalDeclarations} (h : EnvStep L L') (hcl : BodiesClosed L) :
    BodiesClosed L' := by
  intro kn cb b hl hb
  unfold lookupConst at hl
  rcases h.find (· == kn) with ⟨_, h2⟩ | ⟨e, e', h1, h2, -, hd⟩
  · rw [h2] at hl; cases hl
  · rw [h2] at hl
    obtain ⟨k₀, d⟩ := e
    obtain ⟨k₀', d'⟩ := e'
    cases d' with
    | inductiveDecl _ => cases hl
    | constantDecl cb' =>
      cases hl
      obtain ⟨b'⟩ := cb
      cases hb
      cases d with
      | inductiveDecl _ => exact hd.elim
      | constantDecl cb₀ =>
        obtain ⟨ob⟩ := cb₀
        cases ob with
        | none => exact hd.elim
        | some b₀ =>
          have hl₀ : lookupConst L kn = some ⟨some b₀⟩ := by unfold lookupConst; rw [h1]
          exact G.closedn (hd L L') 0 (hcl _ _ _ hl₀ rfl)

/-- A chain of program steps is a chain of stages. Reference: `chain_pres`. -/
theorem itr_gstages : ∀ {n : Nat} {L L' : GlobalDeclarations} {t t' : LBTerm},
    Itr EnvStep n L L' → Itr R1 n t t' → BodiesClosed L → closedn 0 t = true →
      gstages (L, t) (L', t')
  | _, _, _, _, _, .zero _, .zero _, _, _ => .refl _
  | _, L, _, t, _, .succ (y := L₁) he hes, .succ (y := t₁) ht hts, hcl, hc => by
    have hst : gstage (L, t) (L₁, t₁) :=
      { cl := hcl, cl' := he.bodiesClosed hcl, env := he.genv, closed := hc, rel := ht _ _ }
    exact .step hst (itr_gstages hes hts hst.cl' (G.closedn hst.rel 0 hc))

theorem iotaDecl_itr (d : GlobalDecl) : ∃ n, Itr DeclStep n d (match d with
    | .constantDecl cb => .constantDecl ⟨cb.cst_body.map iotaOpt⟩
    | d => d) := by
  cases d with
  | inductiveDecl m => exact ⟨0, .zero _⟩
  | constantDecl cb =>
    obtain ⟨ob⟩ := cb
    cases ob with
    | none => exact ⟨0, .zero _⟩
    | some b =>
      obtain ⟨n, h⟩ := iotaOpt_chain b
      exact ⟨n, h.map (fun b => GlobalDecl.constantDecl ⟨some b⟩) fun _ _ g => g⟩

theorem iotaEnv_itr : ∀ L : GlobalDeclarations, ∃ n, Itr EnvStep n L (iotaProgram (L, .box)).1
  | [] => ⟨0, .zero _⟩
  | (kn, d) :: L => by
    obtain ⟨n, hd⟩ := iotaDecl_itr d
    obtain ⟨m, hL⟩ := iotaEnv_itr L
    have hd' := hd.map (R := DeclStep) (S := fun e e' : Kername × GlobalDecl => e.1 = e'.1 ∧ DeclStep e.2 e'.2)
      (fun d => (kn, d)) fun _ _ g => ⟨rfl, g⟩
    exact ⟨_, Itr.map2' (fun e => ⟨rfl, DeclStep.refl e.2⟩) EnvStep.refl List.cons
      (fun _ _ _ _ g₁ g₂ => List.Forall₂.cons g₁ g₂) hd' hL⟩

/-! ## First-order results -/

theorem GEnv.foSat {L L' : GlobalDeclarations} (hE : GEnv L L') {w : LBTerm}
    (h : EraseProof.Boundary.FoSat L w) : EraseProof.Boundary.FoSat L' w := by
  induction h with
  | box => exact .box
  | prim => exact .prim
  | construct hl _ ih =>
    refine .construct ?_ ih
    simpa only [EraseProof.Boundary.foArity, hE.ctor] using hl

theorem gstages.foSat {p q : Prog} (h : gstages p q) {w : LBTerm}
    (hw : EraseProof.Boundary.FoSat p.1 w) : EraseProof.Boundary.FoSat q.1 w := by
  induction h with
  | refl => exact hw
  | step hs _ ih => exact ih (hs.env.foSat hw)

/-- **A chain of stages preserves first-order results.** (Peregrine's `spec_rel` is equality on them.) -/
theorem gstages_fo {p q : Prog} (h : gstages p q) {v : LBTerm}
    (hv : LBEval defaultFlags p.1 p.2 v) (hs : EraseProof.Boundary.FoSat p.1 v) :
    LBEval defaultFlags q.1 q.2 v ∧ EraseProof.Boundary.FoSat q.1 v := by
  obtain ⟨v', ev', hch⟩ := gstages_eval h v hv
  rw [hch.eq_of_foSat hs] at ev'
  exact ⟨ev', h.foSat hs⟩

/-- **Generalised iota on programs is a chain of stages.** Reference: `lbox_opts_program_pres`. -/
theorem iotaProgram_gstages {p : Prog} (hcl : BodiesClosed p.1) (hc : closedn 0 p.2 = true) :
    gstages p (iotaProgram p) := by
  obtain ⟨n, hL⟩ := iotaEnv_itr p.1
  obtain ⟨m, ht⟩ := iotaOpt_chain p.2
  exact itr_gstages (hL.pad EnvStep.refl _ (Nat.le_max_left n m))
    (ht.pad R1.refl _ (Nat.le_max_right n m)) hcl hc

end Middle.InstSpec
