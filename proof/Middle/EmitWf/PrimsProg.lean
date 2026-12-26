import Middle.EmitWf.Refs
import Middle.EmitWf.CloProg

/-!
# The names of the functions `compileProg` emits

Every function of a compiled module (`applyN = false`) is the function of a referenced name
(`mangle (nameStr f)` for `f` in `refs`: a declaration, a builtin, a realised builtin), the
companion of a recorded name (`mangle (nameStr f) ++ "._clo"` for `f` in `clos`), a runtime entry point
(`rtExterns`, `realExterns`), or one of the emitted symbols `pg_apply_1`, `pg_alloc`, `pg_unsupported`
and `pg_arr_inc` (the function `arrIncFn`): `compileProg_names`. The referenced names are the roots and the `fap`/`pap`
targets of the compiled code (`RefIn`, `CallsIn`).

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF PureVeir.Compiler PureVeir.Proof PureVeir.Impure

namespace Middle.EmitWf

open Middle.EmitWf.R (RefIn CallsIn)

/-- A Boolean check that the `fap` and `pap` targets of code satisfy `p`; `false` on the code
forms that `genCode` refuses. -/
def callsB (p : Name → Bool) : Code .impure → Bool
  | .let d k =>
    (match d.value with
     | .fap f _ _ => p f
     | .pap f _ _ => p f
     | _ => true) && callsB p k
  | .jp d k => callsB p d.value && callsB p k
  | .cases cs => cs.alts.attach.all fun ⟨a, _⟩ => callsB p a.getCode
  | .uset _ _ _ k _ => callsB p k
  | .sset _ _ _ _ _ k _ => callsB p k
  | .inc _ _ _ _ k _ => callsB p k
  | .dec _ _ _ _ _ k _ => callsB p k
  | .return _ => true
  | .jmp _ _ => true
  | .unreach _ => true
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem callsIn_of_callsB {p : Name → Bool} :
    ∀ (c : Code .impure), callsB p c = true → CallsIn (fun f => p f = true) c
  | .let d k, h => by
    rw [callsB, Bool.and_eq_true] at h
    refine .let _ _ ?_ (callsIn_of_callsB k h.2)
    have h1 := h.1
    revert h1
    unfold R.LetCallIn
    cases d.value <;> simp
  | .jp d k, h => by
    rw [callsB, Bool.and_eq_true] at h
    exact .jp _ _ (callsIn_of_callsB d.value h.1) (callsIn_of_callsB k h.2)
  | .cases cs, h => by
    rw [callsB] at h
    refine .cases _ fun j hj => callsIn_of_callsB cs.alts[j].getCode ?_
    have := Array.all_eq_true.mp h j (by simpa using hj)
    simpa using this
  | .uset x i y k hh, h => by
    rw [callsB] at h
    exact .uset _ _ _ _ _ (callsIn_of_callsB k h)
  | .sset x i off y ty k hh, h => by
    rw [callsB] at h
    exact .sset _ _ _ _ _ _ _ (callsIn_of_callsB k h)
  | .inc x n c' p' k hh, h => by
    rw [callsB] at h
    exact .inc _ _ _ _ _ _ (callsIn_of_callsB k h)
  | .dec x n c' p' o k hh, h => by
    rw [callsB] at h
    exact .dec _ _ _ _ _ _ _ (callsIn_of_callsB k h)
  | .return x, _ => .ret _
  | .jmp j args, _ => .jmp _ _
  | .unreach e, _ => .unreach _
  | .fun _ _ hh, _ => by cases hh
  | .oset .., h => by simp [callsB] at h
  | .setTag .., h => by simp [callsB] at h
  | .del .., h => by simp [callsB] at h
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have h1 := Array.sizeOf_getElem cs.alts j hj
       have h2 := Alt.sizeOf_getCode_lt cs.alts[j]
       have h3 := Cases.sizeOf_alts_lt cs
       omega)

/-! ## The names of the emitted functions -/

variable {S T : Name → Prop}

theorem runFn_pres {Q : ModState → Prop} {ctx : FnCtx} {ms ms' : ModState} {params : List MArg}
    {g : GenM Unit} {bs : List MBlock} (hg : Pres Q g) (h : runFn ctx ms params g = .ok (bs, ms'))
    (hq : Q ms) : Q ms' := by
  unfold runFn at h
  have e : ((ReaderT.run g ctx).run { curArgs := params }).run ms = g ctx { curArgs := params } ms := rfl
  rw [e] at h
  rcases hr : g ctx { curArgs := params } ms with err | ⟨⟨u, fs⟩, ms''⟩
  · rw [hr] at h; cases h
  · rw [hr] at h
    have h2 := hg ctx _ ms _ hq hr
    cases h
    exact h2

theorem compileDecl_refIn {P : IProg} {ms ms' : ModState} {d : Decl .impure} {applyN : Bool}
    {fn : MFunc} (hd : ∀ b, d.value = .code b → CallsIn T b)
    (h : PureVeir.Compiler.compileDecl P ms d applyN = .ok (fn, ms')) (hq : RefIn T ms) :
    RefIn T ms' := by
  unfold PureVeir.Compiler.compileDecl at h
  split at h
  · rename_i body hb
    obtain ⟨ps, -, h⟩ := except_bind_ok h
    obtain ⟨r, -, h⟩ := except_bind_ok h
    obtain ⟨⟨blocks, ms''⟩, hrun, h⟩ := except_bind_ok h
    cases h
    refine runFn_pres ?_ hrun hq
    presR
    all_goals exact R.PresR.genCode (hd body hb) _
  · cases h

theorem compileDecl_name {P : IProg} {ms ms' : ModState} {d : Decl .impure} {applyN : Bool}
    {fn : MFunc} (h : PureVeir.Compiler.compileDecl P ms d applyN = .ok (fn, ms')) :
    fn.name = mangle (nameStr d.name) := by
  unfold PureVeir.Compiler.compileDecl at h
  split at h
  · obtain ⟨ps, -, h⟩ := except_bind_ok h
    obtain ⟨r, -, h⟩ := except_bind_ok h
    obtain ⟨⟨blocks, ms''⟩, -, h⟩ := except_bind_ok h
    cases h
    rfl
  · cases h

theorem compileClo_name {P : IProg} {ms ms' : ModState} {f : Name} {fn : MFunc}
    (h : PureVeir.Compiler.compileClo P ms f = .ok (fn, ms')) :
    fn.name = mangle (nameStr f) ++ "._clo" := by
  unfold PureVeir.Compiler.compileClo at h
  obtain ⟨⟨blocks, ms''⟩, -, h⟩ := except_bind_ok h
  cases h
  rfl

theorem compileBuiltin_name {P : IProg} {f : Name} {fn : MFunc}
    (h : compileBuiltin P f = .ok fn) : fn.name = mangle (nameStr f) := by
  unfold compileBuiltin at h
  obtain ⟨⟨blocks, ms''⟩, -, h⟩ := except_bind_ok h
  cases h
  rfl

theorem realFnOf_name (inc : Bool) (name : String) (ar : Nat) (sel : List Nat) (g : String) :
    (realFnOf inc name ar sel g).name = name := by
  unfold realFnOf
  split <;> rfl

theorem applyFn_name {P : IProg} {fn : MFunc} (h : applyFn P = .ok fn) : fn.name = "pg_apply_1" := by
  unfold applyFn at h
  obtain ⟨⟨blocks, ms''⟩, -, h⟩ := except_bind_ok h
  cases h
  rfl

theorem forIn_list_inv_mem {α β ε : Type} {I : β → Prop} (l : List α) (init : β)
    (f : α → β → Except ε (ForInStep β)) (hf : ∀ a ∈ l, ∀ b r, I b → f a b = .ok r → I r.value)
    (h0 : I init) {res : β} (h : forIn l init f = .ok res) : I res := by
  induction l generalizing init with
  | nil => cases h; exact h0
  | cons a l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := except_bind_ok h
    have hI := hf a (List.mem_cons_self) init r h0 hr
    cases r with
    | done b => cases h; exact hI
    | yield b => exact ih b (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) hI h

theorem forIn_array_inv_mem {α β ε : Type} {I : β → Prop} (l : Array α) (init : β)
    (f : α → β → Except ε (ForInStep β)) (hf : ∀ a ∈ l, ∀ b r, I b → f a b = .ok r → I r.value)
    (h0 : I init) {res : β} (h : forIn l init f = .ok res) : I res := by
  rw [← Array.forIn_toList] at h
  exact forIn_list_inv_mem _ _ f (fun a ha => hf a (by simpa using ha)) h0 h

/-- **The names of the functions of a compiled module** (`applyN = false`). -/
theorem compileProg_names {P : IProg} {roots : List Name} {realInc : Bool} {C : Compiled}
    (N : String → Prop)
    (hname : ∀ f d, P.decl? f = some d → d.name = f)
    (HP : ∀ f d, P.decl? f = some d → ∀ b, d.value = .code b → CallsIn T b ∧ PapsIn S b)
    (hroots : ∀ r ∈ roots, T r)
    (hT : ∀ f, T f → N (mangle (nameStr f)))
    (hS : ∀ f, S f → N (mangle (nameStr f) ++ "._clo"))
    (hfix : N "pg_apply_1" ∧ N "pg_alloc" ∧ N "pg_unsupported" ∧ (∀ e ∈ rtExterns, N e.name) ∧
      (∀ e ∈ realExterns, N e.name) ∧ N arrIncFn.name)
    (h : compileProg P roots false realInc = .ok C) : ∀ fn ∈ C.module.funcs, N fn.name := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfix
  unfold compileProg at h
  simp only at h
  obtain ⟨s1, hs1, h⟩ := except_bind_ok h
  have I1 : RefIn T s1.1 ∧ CloIn S s1.1 ∧ ∀ fn ∈ s1.2.2.1, N fn.name := by
    refine forIn_range_inv (I := fun s => RefIn T s.1 ∧ CloIn S s.1 ∧ ∀ fn ∈ s.2.2.1, N fn.name)
      _ _ _ ?_ ?_ hs1
    · intro x b r hb hr
      obtain ⟨hR, hC, hN⟩ := hb
      split at hr
      · rename_i hi
        have hT0 : T b.1.refs[b.2.2.2] := hR _ (Array.getElem_mem hi)
        split at hr
        · cases hr; exact ⟨hR, hC, hN⟩
        · split at hr
          · rename_i d hd
            obtain ⟨⟨fn, ms'⟩, hc, hr⟩ := except_bind_ok hr
            cases hr
            refine ⟨compileDecl_refIn (fun b hb => (HP _ _ hd b hb).1) hc hR,
              compileDecl_cloIn (fun b hb => (HP _ _ hd b hb).2) hc hC, ?_⟩
            intro g hg
            rcases Array.mem_push.mp hg with hg | rfl
            · exact hN g hg
            · rw [compileDecl_name hc, hname _ _ hd]
              exact hT _ hT0
          · split at hr
            · obtain ⟨fn, hfn, hr⟩ := except_bind_ok hr
              cases hr
              refine ⟨hR, hC, ?_⟩
              intro g hg
              rcases Array.mem_push.mp hg with hg | rfl
              · exact hN g hg
              · rw [compileBuiltin_name hfn]
                exact hT _ hT0
            · split at hr
              · cases hr
                refine ⟨hR, hC, ?_⟩
                intro g hg
                rcases Array.mem_push.mp hg with hg | rfl
                · exact hN g hg
                · rw [realFnOf_name]
                  exact hT _ hT0
              · split at hr <;> (obtain ⟨u, hu, -⟩ := except_bind_ok hr; cases hu)
      · cases hr; exact ⟨hR, hC, hN⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro f hf
        exact hroots f (by simpa using hf)
      · intro f hf
        simp at hf
      · intro fn hfn
        simp at hfn
  obtain ⟨-, hC1, hN1⟩ := I1
  -- the bound of the worklist is not reached: that is an error
  split at h
  · cases h
  obtain ⟨s2, hs2, h⟩ := except_bind_ok h
  have I2 : ∀ fn ∈ s2.2.1, N fn.name := by
    refine forIn_array_inv_mem (I := fun s => ∀ fn ∈ s.2.1, N fn.name) _ _ _ ?_ hN1 hs2
    intro f hf b r hb hr
    obtain ⟨⟨fn, ms'⟩, hc, hr⟩ := except_bind_ok hr
    cases hr
    intro g hg
    rcases Array.mem_push.mp hg with hg | rfl
    · exact hb g hg
    · rw [compileClo_name hc]
      exact hS _ (hC1 f hf)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨fa, hfa, h⟩ := except_bind_ok h
  obtain ⟨s3, hs3, h⟩ := except_bind_ok h
  have I3 : ∀ fn ∈ s3, N fn.name := by
    refine forIn_list_inv_mem (I := fun s => ∀ fn ∈ s, N fn.name) _ _ _ ?_ ?_ hs3
    · intro e he b r hb hr
      split at hr
      · cases hr
        intro g hg
        rcases Array.mem_push.mp hg with hg | rfl
        · exact hb g hg
        · exact h4 _ he
      · cases hr; exact hb
    · intro g hg
      simp only [Array.mem_push] at hg
      rcases hg with ((hg | rfl) | rfl) | rfl
      · exact I2 g hg
      · rw [applyFn_name hfa]; exact h1
      · exact h2
      · exact h3
  obtain ⟨s4, hs4, h⟩ := except_bind_ok h
  have I4 : ∀ fn ∈ s4, N fn.name := by
    refine forIn_list_inv_mem (I := fun s => ∀ fn ∈ s, N fn.name) _ _ _ ?_ I3 hs4
    intro e he b r hb hr
    split at hr
    · cases hr
      intro g hg
      rcases Array.mem_push.mp hg with hg | rfl
      · exact hb g hg
      · exact h5 _ he
    · cases hr; exact hb
  split at h
  · cases h
    intro g hg
    simp only [Array.toList_push, List.mem_append, List.mem_singleton, Array.mem_toList_iff] at hg
    rcases hg with hg | rfl
    · exact I4 g hg
    · exact h6
  · cases h
    intro g hg
    exact I4 g (by simpa using hg)

end Middle.EmitWf
