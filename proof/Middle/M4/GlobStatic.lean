import Middle.Glob.Rel
import Middle.M4.GlobP

/-!
# Constants as shared values with builtins: static constants

the lemmas on static constants (`Middle/Glob/Static.lean`) for the programs `progP pr ds`
with builtins `pr` and the selection `kOfP pr ds`. A static constant makes no call, so the
builtins play no part here; the statements change only in the program.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Glob

open Middle.Glob Middle.M4

open LcnfProof.Impure

/-! ## Static code -/

theorem staticLV_mono {K K' : List Name} (hK : ∀ x ∈ K, x ∈ K') :
    ∀ {v : LetValue .impure}, staticLV K v = true → staticLV K' v = true
  | .fap c args _, h => by
    simp only [staticLV, Bool.and_eq_true, List.contains_iff_mem] at h ⊢
    exact ⟨h.1, hK _ h.2⟩
  | .lit _, _ => rfl
  | .erased, _ => rfl
  | .ctor _ _ _, _ => rfl
  | .proj .., h | .const .., h | .oproj .., h | .uproj .., h | .sproj .., h | .pap .., h
  | .fvar .., h | .reset .., h | .reuse .., h | .box .., h | .unbox .., h | .isShared .., h => by
    simp [staticLV] at h

theorem staticC_mono {K K' : List Name} (hK : ∀ x ∈ K, x ∈ K') :
    ∀ (b : Code .impure), staticC K b = true → staticC K' b = true
  | .let d k, h => by
    simp only [staticC, Bool.and_eq_true] at h ⊢
    exact ⟨staticLV_mono hK h.1, staticC_mono hK k h.2⟩
  | .return _, _ => rfl
  | .jp .., h | .jmp .., h | .cases .., h | .unreach .., h | .uset .., h | .sset .., h
  | .fun .., h | .oset .., h | .setTag .., h | .inc .., h | .dec .., h | .del .., h => by
    simp [staticC] at h

/-- The selected constants. -/
def Good (P : IProg) (K : List Name) : Prop :=
  ∀ c ∈ K, c ≠ LcnfProof.PassB.mainName ∧ ∃ d b, P.decl? c = some d ∧ d.params.size = 0 ∧
    d.value = .code b ∧ staticC K b = true ∧ evalsB P c = true

theorem constOK_spec {P : IProg} {K : List Name} {c : Name} (h : constOK P K c = true) :
    c ≠ LcnfProof.PassB.mainName ∧ ∃ d b, P.decl? c = some d ∧ d.params.size = 0 ∧
      d.value = .code b ∧ staticC K b = true ∧ evalsB P c = true := by
  unfold constOK at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hm, -⟩, h⟩ := h
  refine ⟨hm, ?_⟩
  revert h
  split
  · rename_i d hd
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hp, h⟩ := h
    revert h
    split
    · rename_i b hb
      intro h
      simp only [Bool.and_eq_true] at h
      exact ⟨d, b, hd, hp, hb, h.1.1, h.2⟩
    · intro h; cases h
  · intro h; cases h

theorem good_step {P : IProg} {K : List Name} (h : Good P K) (c : Name) :
    Good P (if K.length < maxK && constOK P K c then K ++ [c] else K) := by
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have hsub : ∀ x ∈ K, x ∈ K ++ [c] := fun x hx => List.mem_append_left _ hx
    intro c' hc'
    rcases List.mem_append.mp hc' with hc' | hc'
    · obtain ⟨hm, d, b, h1, h2, h3, h4, h5⟩ := h c' hc'
      exact ⟨hm, d, b, h1, h2, h3, staticC_mono hsub _ h4, h5⟩
    · rw [List.mem_singleton] at hc'
      subst hc'
      obtain ⟨hm, d, b, h1, h2, h3, h4, h5⟩ := constOK_spec hc.2
      exact ⟨hm, d, b, h1, h2, h3, staticC_mono hsub _ h4, h5⟩
  · exact h

theorem selK_good (P : IProg) (names : List Name) : Good P (selK P names) := by
  unfold selK
  suffices H : ∀ (names : List Name) (K : List Name), Good P K →
      Good P (names.foldl (fun K c => if K.length < maxK && constOK P K c then K ++ [c] else K) K) from
    H names [] (fun _ h => by cases h)
  intro names
  induction names with
  | nil => intro K h; exact h
  | cons c names ih => intro K h; exact ih _ (good_step h c)

/-! ## The translated program -/

variable {pr : Prims} {ds : Array (Decl .impure)}

abbrev PS (pr : Prims) (ds : Array (Decl .impure)) : IProg := progP pr ds
abbrev PT (pr : Prims) (ds : Array (Decl .impure)) : IProg :=
  progP pr (ds.map (gDecl (kOfP pr ds) (eOfP pr ds)))

theorem kOf_good (pr : Prims) (ds : Array (Decl .impure)) : Good (PS pr ds) (kOfP pr ds) := selK_good _ _

theorem gDecl_name (K E : List Name) (d : Decl .impure) : (gDecl K E d).name = d.name := by
  unfold gDecl; split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem decl?_glob (f : Name) :
    (PT pr ds).decl? f = ((PS pr ds).decl? f).map (gDecl (kOfP pr ds) (eOfP pr ds)) := by
  simp only [progP, Array.find?_map]
  have e : ((fun x : Decl .impure => x.name == f) ∘ gDecl (kOfP pr ds) (eOfP pr ds)) =
      (fun x => x.name == f) := by
    funext d; simp [Function.comp, gDecl_name]
  rw [e]

theorem decl?_name {f : Name} {d : Decl .impure} (h : (PS pr ds).decl? f = some d) : d.name = f := by
  simp only [progP] at h
  have := Array.find?_some h
  simpa using this

theorem decl?_mem {f : Name} {d : Decl .impure} (h : (PS pr ds).decl? f = some d) : d ∈ ds := by
  simp only [progP] at h
  exact Array.mem_of_find?_eq_some h

theorem gDecl_of_mem {K E : List Name} {d : Decl .impure} (h : d.name ∈ K) : gDecl K E d = d := by
  unfold gDecl; rw [if_pos (List.contains_iff_mem.mpr h)]

theorem gDecl_main {K E : List Name} {d : Decl .impure} (h : d.name ∉ K)
    (hm : d.name = LcnfProof.PassB.mainName) :
    gDecl K E d = { d with value := match d.value with
      | .code b => .code (initCode K (gC K E b))
      | e => e } := by
  unfold gDecl
  rw [if_neg (fun e => h (List.contains_iff_mem.mp e)), if_pos (by rw [hm]; exact beq_self_eq_true _)]
  rfl

theorem gDecl_ext {K E : List Name} {d : Decl .impure} (h : extE K E d.name = true) :
    gDecl K E d = { d with params := gParams K ++ d.params, value := match d.value with
      | .code b => .code (gC K E b)
      | e => e } := by
  unfold extE ext at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  unfold gDecl
  rw [if_neg (by rw [h.2.1]; simp), if_neg (by simpa using h.2.2), if_pos h.1]
  rfl

/-- A declaration outside `E` that is neither a constant nor the entry: translated, no parameters. -/
theorem gDecl_noE {K E : List Name} {d : Decl .impure} (h : ext K d.name = true)
    (hE : E.contains d.name = false) :
    gDecl K E d = { d with value := match d.value with
      | .code b => .code (gC K E b)
      | e => e } := by
  unfold ext at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  unfold gDecl
  rw [if_neg (by rw [h.1]; simp), if_neg (by simpa using h.2), if_neg (by rw [hE]; simp)]
  rfl

theorem extE_of_mem {K E : List Name} {c : Name} (h : c ∈ K) : extE K E c = false := by
  unfold extE ext; rw [List.contains_iff_mem.mpr h]; simp

theorem extE_main (K E : List Name) : extE K E LcnfProof.PassB.mainName = false := by
  simp [extE, ext]

theorem ext_of_mem {K : List Name} {c : Name} (h : c ∈ K) : ext K c = false := by
  unfold ext; rw [List.contains_iff_mem.mpr h]; rfl

theorem ext_main (K : List Name) : ext K LcnfProof.PassB.mainName = false := by
  simp [ext]

theorem gParams_size (K : List Name) : (gParams K).size = K.length := by
  simp [gParams]

theorem arity?_glob (f : Name) :
    (PT pr ds).arity? f = ((PS pr ds).arity? f).map
      (fun a => if extE (kOfP pr ds) (eOfP pr ds) f then (kOfP pr ds).length + a else a) := by
  unfold IProg.arity?
  rw [decl?_glob]
  cases hd : (PS pr ds).decl? f with
  | none =>
    have hx : extE (kOfP pr ds) (eOfP pr ds) f = false := extE_of_decl_none hd
    simp only [Option.map_none]
    show Option.map (fun x => x.1) (pr f) = Option.map _ (Option.map (fun x => x.1) (pr f))
    cases pr f <;> simp [hx]
  | some d =>
    have hn := decl?_name hd
    simp only [Option.map_some]
    cases he : extE (kOfP pr ds) (eOfP pr ds) f with
    | true =>
      rw [← hn] at he
      rw [gDecl_ext he]
      simp [gParams_size, Nat.add_comm]
    | false =>
      simp only [Bool.false_eq_true, if_false, Option.some.injEq]
      unfold gDecl
      split
      · rfl
      · split
        · rfl
        · split
          · rename_i h1 h2 h3
            exfalso
            rw [← hn] at he
            unfold extE ext at he
            simp only [h3, Bool.true_and, Bool.and_eq_false_iff, Bool.not_eq_false',
              bne_eq_false_iff_eq] at he
            rcases he with he | he
            · exact h1 he
            · exact h2 (by rw [he]; exact beq_self_eq_true _)
          · rfl

/-- A constant of `K` has the same declaration in `P'`. -/
theorem decl?_glob_mem {c : Name} (hc : c ∈ kOfP pr ds) : (PT pr ds).decl? c = (PS pr ds).decl? c := by
  rw [decl?_glob]
  cases hd : (PS pr ds).decl? c with
  | none => rfl
  | some d =>
    have hn := decl?_name hd
    simp only [Option.map_some]
    rw [gDecl_of_mem (hn ▸ hc)]

/-! ## Static constants evaluate in `P'` as in `P` -/

theorem static_agree (ds : Array (Decl .impure)) : ∀ n,
    (∀ ρ b, staticC (kOfP pr ds) b = true → evalCode (PS pr ds) n ρ b = evalCode (PT pr ds) n ρ b) ∧
    (∀ ρ v, staticLV (kOfP pr ds) v = true → evalLet (PS pr ds) n ρ v = evalLet (PT pr ds) n ρ v) ∧
    (∀ c ∈ kOfP pr ds, ∀ vs, callDecl (PS pr ds) n c vs = callDecl (PT pr ds) n c vs)
  | 0 => ⟨fun _ _ _ => by simp [evalCode], fun _ _ _ => by simp [evalLet],
      fun _ _ _ => by simp [callDecl]⟩
  | n + 1 => by
    obtain ⟨ihC, ihL, ihD⟩ := static_agree ds n
    refine ⟨fun ρ b hb => ?_, fun ρ v hv => ?_, fun c hc vs => ?_⟩
    · cases b with
      | «let» d k =>
        simp only [staticC, Bool.and_eq_true] at hb
        simp only [evalCode]
        rw [ihL ρ _ hb.1]
        congr 1
        funext a
        exact ihC _ _ hb.2
      | «return» x => simp [evalCode]
      | _ => simp [staticC] at hb
    · cases v with
      | lit l => simp [evalLet]
      | erased => simp [evalLet]
      | ctor i args _ => simp [evalLet]
      | fap f args _ =>
        simp only [staticLV, Bool.and_eq_true, List.contains_iff_mem] at hv
        simp only [evalLet]
        congr 1
        funext vs
        exact ihD f hv.2 vs
      | _ => simp [staticLV] at hv
    · obtain ⟨-, d, b, hd, hp, hb, hs, -⟩ := kOf_good pr ds c hc
      simp only [callDecl]
      rw [decl?_glob_mem hc, hd]
      simp only [hb]
      split
      · exact ihC _ _ hs
      · rfl

/-- Values of an environment are first-order. -/
def FOEnv (ρ : IEnv) : Prop := ∀ x v, ρ.find? x = some v → FOv v

theorem FOEnv.cons {ρ : IEnv} (h : FOEnv ρ) {x : FVarId} {v : IVal} (hv : FOv v) :
    FOEnv ((x, v) :: ρ) := by
  intro y w e
  by_cases hy : x = y
  · subst hy; rw [Middle.Known.find?_cons_eq] at e; cases e; exact hv
  · rw [Middle.Known.find?_cons_ne hy] at e; exact h y w e

theorem argVals_fo {ρ : IEnv} (h : FOEnv ρ) : ∀ {l : List (Arg .impure)} {vs : List IVal},
    l.mapM (argVal ρ) = .ok vs → ∀ v ∈ vs, FOv v
  | [], vs, e => by cases e; intro v hv; cases hv
  | a :: l, vs, e => by
    rw [List.mapM_cons] at e
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp e
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · cases a with
      | fvar x =>
        simp only [argVal] at h1
        cases ex : ρ.find? x with
        | none => rw [ex] at h1; cases h1
        | some u => rw [ex] at h1; cases h1; exact h x _ ex
      | _ => simp only [argVal] at h1; cases h1; exact .erased
    · exact argVals_fo h h3 w hw

theorem litVal_fo (l : LitValue) : FOv (litVal l) := by
  cases l <;> first | exact .num _ | exact .str _

/-- The values of static code are first-order. -/
theorem static_fo (ds : Array (Decl .impure)) : ∀ n,
    (∀ ρ b w, FOEnv ρ → staticC (kOfP pr ds) b = true → evalCode (PS pr ds) n ρ b = .ok w → FOv w) ∧
    (∀ ρ v w, FOEnv ρ → staticLV (kOfP pr ds) v = true → evalLet (PS pr ds) n ρ v = .ok w → FOv w) ∧
    (∀ c ∈ kOfP pr ds, ∀ vs w, callDecl (PS pr ds) n c vs = .ok w → FOv w)
  | 0 => ⟨fun _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ h => by simp [evalLet] at h,
      fun _ _ _ _ h => by simp [callDecl] at h⟩
  | n + 1 => by
    obtain ⟨ihC, ihL, ihD⟩ := static_fo ds n
    refine ⟨fun ρ b w hρ hb h => ?_, fun ρ v w hρ hv h => ?_, fun c hc vs w h => ?_⟩
    · cases b with
      | «let» d k =>
        simp only [staticC, Bool.and_eq_true] at hb
        simp only [evalCode] at h
        obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
        exact ihC _ _ _ (hρ.cons (ihL _ _ _ hρ hb.1 h1)) hb.2 h2
      | «return» x =>
        simp only [evalCode] at h
        cases e : ρ.find? x with
        | none => rw [e] at h; cases h
        | some u => rw [e] at h; cases h; exact hρ x _ e
      | _ => simp [staticC] at hb
    · cases v with
      | lit l => simp only [evalLet] at h; cases h; exact litVal_fo l
      | erased => simp only [evalLet] at h; cases h; exact .erased
      | ctor i args _ =>
        simp only [evalLet] at h
        obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
        revert h2; split
        · intro h2; cases h2; exact .ctor (argVals_fo hρ h1)
        · intro h2; cases h2
      | fap f args _ =>
        simp only [staticLV, Bool.and_eq_true, List.contains_iff_mem] at hv
        simp only [evalLet] at h
        obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
        exact ihD f hv.2 vs w h2
      | _ => simp [staticLV] at hv
    · obtain ⟨-, d, b, hd, hp, hb, hs, -⟩ := kOf_good pr ds c hc
      simp only [callDecl, hd, hb] at h
      split at h
      · rename_i hl
        have hv : vs = [] := by
          rw [hp] at hl; simp only [beq_iff_eq] at hl; exact List.length_eq_zero_iff.mp hl.symm
        subst hv
        have : LcnfProof.Impure.bindParams [] (declParams d) [] = [] := by
          simp [LcnfProof.Impure.bindParams]
        rw [this] at h
        exact ihC _ _ _ (fun _ _ e => by simp [IEnv.find?] at e) hs h
      · cases h

/-! ## The values of the constants -/

theorem gval_spec {c : Name} (hc : c ∈ kOfP pr ds) :
    callDecl (PS pr ds) initFuel c [] = .ok (gval (PS pr ds) c) := by
  obtain ⟨-, -, -, -, -, -, -, he⟩ := kOf_good pr ds c hc
  unfold evalsB at he
  unfold gval
  revert he
  split
  · rename_i v hv; intro _; rw [hv]
  · intro h; cases h

theorem gval_fo {c : Name} (hc : c ∈ kOfP pr ds) : FOv (gval (PS pr ds) c) :=
  (static_fo ds initFuel).2.2 c hc [] _ (gval_spec hc)

theorem gval_eq {c : Name} (hc : c ∈ kOfP pr ds) {n : Nat} {w : IVal}
    (h : callDecl (PS pr ds) n c [] = .ok w) : w = gval (PS pr ds) c := by
  have h1 := callDecl_mono h (Nat.le_max_left n initFuel)
  have h2 := callDecl_mono (gval_spec hc) (Nat.le_max_right n initFuel)
  rw [h1] at h2
  cases h2
  rfl

theorem gval_spec' {c : Name} (hc : c ∈ kOfP pr ds) :
    callDecl (PT pr ds) initFuel c [] = .ok (gval (PS pr ds) c) := by
  rw [← (static_agree ds initFuel).2.2 c hc []]
  exact gval_spec hc

end Middle.M4.Glob
