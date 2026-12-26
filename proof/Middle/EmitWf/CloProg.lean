import Middle.EmitWf.Clos
import PureVeir.Proof.SimCfg
import PureVeir.Proof.KnotPrim

/-!
# The companions of a compiled program are declarations

At each `pap f` of the code it compiles, `compileProg` records the name `f` (`addClo`); the module then
gets a companion function for `f`, the one that a closure of `f` points to. On code in the emitter's
fragment (`CodeOKB`) the target of every `pap` is a declaration with code (`LetOK2.pap`, `ObjSig`).
`compileProg_cloIn`: when the `pap` targets of the declarations satisfy a predicate `S`, every recorded
name satisfies `S`. At `S := IsDecl` every recorded name is a declaration, from which `Module.lean`
derives `closB`.

Counterpart: none (see `Clos.lean`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Compiler PureVeir.Proof PureVeir.Impure

namespace Middle.EmitWf

/-- `f` is a declaration of `Pg`. -/
def IsDecl (Pg : IProg) (f : Name) : Prop := ∃ d, Pg.decl? f = some d

variable {S : Name → Prop}

theorem runFn_cloIn {ctx : FnCtx} {ms ms' : ModState} {params : List MArg} {g : GenM Unit}
    {bs : List MBlock} (hg : Pres (CloIn S) g) (h : runFn ctx ms params g = .ok (bs, ms'))
    (hq : CloIn S ms) : CloIn S ms' := by
  unfold runFn at h
  have e : ((ReaderT.run g ctx).run { curArgs := params }).run ms = g ctx { curArgs := params } ms := rfl
  rw [e] at h
  rcases hr : g ctx { curArgs := params } ms with err | ⟨⟨u, fs⟩, ms''⟩
  · rw [hr] at h; cases h
  · rw [hr] at h
    have h2 := hg ctx _ ms _ hq hr
    cases h
    exact h2

theorem except_bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem compileDecl_cloIn {P : IProg} {ms ms' : ModState} {d : Decl .impure} {applyN : Bool}
    {fn : MFunc} (hd : ∀ b, d.value = .code b → PapsIn S b)
    (h : PureVeir.Compiler.compileDecl P ms d applyN = .ok (fn, ms')) (hq : CloIn S ms) :
    CloIn S ms' := by
  unfold PureVeir.Compiler.compileDecl at h
  split at h
  · rename_i body hb
    obtain ⟨ps, -, h⟩ := except_bind_ok h
    obtain ⟨r, -, h⟩ := except_bind_ok h
    obtain ⟨⟨blocks, ms''⟩, hrun, h⟩ := except_bind_ok h
    cases h
    refine runFn_cloIn ?_ hrun hq
    pres
    all_goals exact Pres.genCode (hd body hb) _
  · cases h

theorem compileClo_cloIn {P : IProg} {ms ms' : ModState} {f : Name} {fn : MFunc}
    (h : PureVeir.Compiler.compileClo P ms f = .ok (fn, ms')) (hq : CloIn S ms) : CloIn S ms' := by
  unfold PureVeir.Compiler.compileClo at h
  obtain ⟨⟨blocks, ms''⟩, hrun, h⟩ := except_bind_ok h
  cases h
  refine runFn_cloIn ?_ hrun hq
  pres

theorem forIn_list_inv {α β ε : Type} {I : β → Prop} (l : List α) (init : β)
    (f : α → β → Except ε (ForInStep β)) (hf : ∀ a b r, I b → f a b = .ok r → I r.value)
    (h0 : I init) {res : β} (h : forIn l init f = .ok res) : I res := by
  induction l generalizing init with
  | nil => cases h; exact h0
  | cons a l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := except_bind_ok h
    have hI := hf a init r h0 hr
    cases r with
    | done b => cases h; exact hI
    | yield b => exact ih b hI h

theorem forIn_range_inv {β ε : Type} {I : β → Prop} (rg : Std.Legacy.Range) (init : β)
    (f : Nat → β → Except ε (ForInStep β)) (hf : ∀ a b r, I b → f a b = .ok r → I r.value)
    (h0 : I init) {res : β} (h : forIn rg init f = .ok res) : I res := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  exact forIn_list_inv _ _ f hf h0 h

theorem forIn_array_inv {α β ε : Type} {I : β → Prop} (l : Array α) (init : β)
    (f : α → β → Except ε (ForInStep β)) (hf : ∀ a b r, I b → f a b = .ok r → I r.value)
    (h0 : I init) {res : β} (h : forIn l init f = .ok res) : I res := by
  rw [← Array.forIn_toList] at h
  exact forIn_list_inv _ _ f hf h0 h

theorem compileProg_cloIn (P : IProg) (roots : List Name) (applyN realInc : Bool) (C : Compiled)
    (HP : ∀ f d, P.decl? f = some d → ∀ b, d.value = .code b → PapsIn S b)
    (h : compileProg P roots applyN realInc = .ok C) : ∃ ms : ModState, CloIn S ms ∧
      C.clos = ms.clos.toList.map fun f => (mangle (nameStr f) ++ "._clo", f) := by
  unfold compileProg at h
  simp only at h
  obtain ⟨s1, hs1, h⟩ := except_bind_ok h
  have I1 : CloIn S s1.1 := by
    refine forIn_range_inv (I := fun s => CloIn S s.1) _ _ _ ?_ ?_ hs1
    · intro x b r hb hr
      split at hr
      · split at hr
        · cases hr; exact hb
        · split at hr
          · rename_i d hd
            obtain ⟨⟨fn, ms'⟩, hc, hr⟩ := except_bind_ok hr
            cases hr
            exact compileDecl_cloIn (HP _ _ hd) hc hb
          · split at hr
            · obtain ⟨fn, -, hr⟩ := except_bind_ok hr
              cases hr; exact hb
            · split at hr
              · cases hr; exact hb
              · split at hr <;> (obtain ⟨u, hu, -⟩ := except_bind_ok hr; cases hu)
      · cases hr; exact hb
    · intro f hf
      simp at hf
  -- the bound of the worklist is not reached: that is an error
  split at h
  · cases h
  obtain ⟨s2, hs2, h⟩ := except_bind_ok h
  have I2 : CloIn S s2.1 := by
    refine forIn_array_inv (I := fun s => CloIn S s.1) _ _ _ ?_ I1 hs2
    intro x b r hb hr
    obtain ⟨⟨fn, ms'⟩, hc, hr⟩ := except_bind_ok hr
    cases hr
    exact compileClo_cloIn hc hb
  refine ⟨s2.1, I2, ?_⟩
  split at h
  · obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    split at h <;> (cases h; rfl)
  · obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    split at h <;> (cases h; rfl)

/-! ## `pap` targets of code in the fragment -/

theorem papsIn_of_initChain {R : RtCtx} {Γ : Ctx} {x : FVarId} {i : CtorInfo} {keys : List Nat}
    {c k : Code .impure} (h : InitChain R Γ x i keys c k) (hk : PapsIn S k) : PapsIn S c := by
  induction h with
  | nil => exact hk
  | sset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact .sset _ _ _ _ _ _ _ (ih hk)
  | uset _ _ _ _ _ _ _ _ _ _ _ ih => exact .uset _ _ _ _ _ (ih hk)

/-- **Code in the emitter's fragment has declarations as `pap` targets.** -/
theorem papsIn_of_codeOKB {rcOn : Bool} {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)}
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} {c : Code .impure}
    (h : CodeOKB rcOn R Pg sl Δ rt Γ c) : PapsIn (IsDecl Pg) c := by
  induction h with
  | ret => exact .ret _
  | «let» d k hl _ _ _ _ ih =>
    refine .let _ _ ?_ ih
    generalize d.value = v at hl ⊢
    cases hl with
    | base e h0 => cases h0 <;> exact True.intro
    | fvar => exact True.intro
    | pap f args dd ho _ => exact ⟨dd, ho.1⟩
  | cases _ _ _ _ _ ih => exact .cases _ ih
  | jp _ _ _ _ _ _ _ _ ih1 ih2 => exact .jp _ _ ih1 ih2
  | jmp => exact .jmp _ _
  | unreach => exact .unreach _
  | casesU _ _ _ _ _ _ ih => exact .cases _ ih
  | init d c k i args hv _ _ _ _ _ _ _ hch _ ih =>
    exact .let _ _ (by rw [hv]; exact True.intro) (papsIn_of_initChain hch ih)
  | letUproj d k _ _ hv _ _ _ ih => exact .let _ _ (by rw [hv]; exact True.intro) ih
  | letSproj d k _ _ _ _ hv _ _ _ _ ih => exact .let _ _ (by rw [hv]; exact True.intro) ih
  | letLit d k _ _ _ hv _ _ _ _ ih => exact .let _ _ (by rw [hv]; exact True.intro) ih
  | letFapT d k _ _ _ _ _ hv _ _ _ _ _ _ _ ih => exact .let _ _ (by rw [hv]; exact True.intro) ih
  | inc _ _ _ _ _ _ _ _ _ _ ih => exact .inc _ _ _ _ _ _ ih
  | dec _ _ _ _ _ _ _ _ _ _ ih => exact .dec _ _ _ _ _ _ _ ih
  | letSelf d _ _ _ _ hv _ _ => exact .let _ _ (by rw [hv]; exact True.intro) (.ret _)

end Middle.EmitWf
