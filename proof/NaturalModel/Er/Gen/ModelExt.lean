import NaturalModel.Er.Gen.OracleExt
import NaturalModel.Er.Gen.ValueV

/-!
# The model of the eraser in larger declarations

`srcBody_ext`: the declared body of a definition in the model is the same over two lists of declarations that agree on a closed set
with the names of the definition (`SameOn`). `lsim_ext`: so the program of the model for a definition alone is a part of the emitted
declarations of every program that has this definition.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open EraseProof.OracleAgree (mem_of_mapM)
open NaturalModel.Struct3.Anon (an mapLenvA)

section ext

variable {d₁ d₂ : List ConstantInfo} {C R : Name → Prop} (H : SameOn d₁ d₂ C R)
include H

theorem ctorN_ext {c : Name} (hc : C c) : Src.ctorN d₁ c = Src.ctorN d₂ c := by
  unfold Src.ctorN; rw [H.lk hc]

/-- The block of a recursor. -/
theorem recBlock_ext {r : RecursorVal} (hr : ∀ n ∈ r.all, C n) :
    EvalEnv.recBlock? ⟨d₁, fun _ => false, fun _ => none⟩ r = EvalEnv.recBlock? ⟨d₂, fun _ => false, fun _ => none⟩ r ∧
      ∀ ivs cvs, EvalEnv.recBlock? ⟨d₁, fun _ => false, fun _ => none⟩ r = some (ivs, cvs) → ∀ iv ∈ ivs, ∀ c ∈ iv.ctors, C c := by
  have h1 : r.all.mapM (EvalEnv.mk d₁ (fun _ => false) fun _ => none).indOf? =
      r.all.mapM (EvalEnv.mk d₂ (fun _ => false) fun _ => none).indOf? := mapM_congr_mem fun n hn => by
    unfold EvalEnv.indOf?
    rw [show findDecl d₁ n = findDecl d₂ n from H.lk (hr n hn)]
  have h2 : ∀ ivs, r.all.mapM (EvalEnv.mk d₁ (fun _ => false) fun _ => none).indOf? = some ivs → ∀ iv ∈ ivs, ∀ c ∈ iv.ctors, C c := by
    intro ivs h iv hiv
    obtain ⟨n, hn, h⟩ := mem_of_mapM h iv hiv
    unfold EvalEnv.indOf? at h
    split at h
    · rename_i iv' hf
      cases h
      exact H.ctors (hr n hn) hf
    · cases h
  unfold EvalEnv.recBlock?
  rw [← h1]
  cases h : r.all.mapM (EvalEnv.mk d₁ (fun _ => false) fun _ => none).indOf? with
  | none => exact ⟨rfl, nofun⟩
  | some ivs =>
    have h3 := h2 ivs h
    refine ⟨?_, ?_⟩
    · refine congrArg (fun o : Option (List ConstructorVal) => o >>= fun cvs => some (ivs, cvs)) (mapM_congr_mem fun c hc => ?_)
      obtain ⟨iv, hiv, hc⟩ := List.mem_flatMap.1 hc
      unfold EvalEnv.ctorOf?
      rw [show findDecl d₁ c = findDecl d₂ c from H.lk (h3 iv hiv c hc)]
    · intro ivs' cvs' h'
      obtain ⟨_, h0, h'⟩ := Option.bind_eq_some_iff.1 h'
      cases h0
      obtain ⟨cvs, -, h'⟩ := Option.bind_eq_some_iff.1 h'
      cases h'
      exact h3

theorem recMems_ext (minors : List RecMinor) : ∀ (ivs : List InductiveVal) (ms : List (List Name)) (gi : Nat),
    (∀ iv ∈ ivs, ∀ c ∈ iv.ctors, C c) → Src.recMems d₁ minors ivs ms gi = Src.recMems d₂ minors ivs ms gi
  | [], _, _, _ => by simp only [Src.recMems]
  | iv :: ivs, [], _, _ => by simp only [Src.recMems]
  | iv :: ivs, xs :: ms, gi, h => by
    simp only [Src.recMems]
    rw [recMems_ext minors ivs ms _ fun iv' h' => h iv' (List.mem_cons_of_mem _ h')]
    refine congrArg (· :: _) (congrArg _ (List.map_congr_left fun c hc => ?_))
    have hlt : c < iv.ctors.length := by
      have := List.mem_range.1 hc
      rw [List.length_take] at this
      omega
    rw [ctorN_ext H (h iv List.mem_cons_self _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt))]

theorem recFixD_ext {r : RecursorVal} (hr : ∀ n ∈ r.all, C n) : Src.recFixD d₁ r = Src.recFixD d₂ r := by
  obtain ⟨h1, h2⟩ := recBlock_ext H hr
  unfold Src.recFixD
  rw [← h1]
  split
  · rename_i ivs cvs h
    simp only [recMems_ext H _ ivs _ _ (h2 ivs cvs h)]
  · rfl

/-! ## Heads -/

theorem headW_ext {e : Expr} (he : NIn C R e) : headW (Mod.w₀ d₁) e = headW (Mod.w₀ d₂) e ∧
    ∀ r, headW (Mod.w₀ d₁) e = .recr r → ∀ n ∈ r.all, C n := by
  unfold headW
  split
  · rename_i c us
    have hc : C c := he
    dsimp only [Option.bind]
    rw [← casesInfo_ext H hc, ← H.lk hc]
    cases hci : casesInfo? d₁ c with
    | some ci =>
      dsimp only
      have hi : C ci.indName := by
        unfold casesInfo? at hci
        split at hci
        · rename_i T
          have hT := (H.cas hc).1
          split at hci
          · dsimp only at hci
            split at hci
            · split at hci
              · cases hci; exact hT
              · cases hci
            · cases hci
          · cases hci
        · cases hci
      rw [← H.lk hi]
      refine ⟨rfl, fun r h => ?_⟩
      split at h <;> cases h
    | none =>
      dsimp only
      cases hf : findConst d₁ c with
      | none => exact ⟨rfl, nofun⟩
      | some ci =>
        cases ci with
        | ctorInfo cv =>
          dsimp only [WCtx.indOf]
          rw [← H.lk (H.ind hc hf)]
          refine ⟨rfl, fun r h => ?_⟩
          split at h <;> cases h
        | quotInfo q =>
          refine ⟨rfl, fun r h => ?_⟩
          dsimp only at h
          split at h <;> cases h
        | recInfo r =>
          refine ⟨rfl, fun r' h => ?_⟩
          cases h
          exact H.rall hc hf
        | _ => exact ⟨rfl, nofun⟩
  · exact ⟨rfl, nofun⟩

/-! ## The model -/

variable {rec₁ rec₂ : Mod.T}
  (hrec : ∀ chk zs ls k e, LocIn C R ls → NIn C R e → rec₁ chk zs ls k e = rec₂ chk zs ls k e)
include hrec

omit H in
theorem altLam_ext : ∀ (n : Nat) (zs : List (Option FVarId)) (ls : List Local) (k : Nat) (e : Expr), LocIn C R ls → NIn C R e →
    Mod.altLam rec₁ n zs ls k e = Mod.altLam rec₂ n zs ls k e
  | 0, zs, ls, k, e, hl, he => by simp only [Mod.altLam]; exact hrec _ _ _ _ _ hl he
  | n + 1, zs, ls, k, e, hl, he => by
    cases e with
    | lam x A b i => simp only [Mod.altLam]; exact altLam_ext n _ _ _ _ (hl.cons he.1) (NIn.inst (a := .fvar _) trivial he.2)
    | _ => simp only [Mod.altLam]

theorem altEta_ext : ∀ (n : Nat) (zs : List (Option FVarId)) (ls : List Local) (k : Nat) (e : Expr), LocIn C R ls → NIn C R e →
    Mod.altEta d₁ rec₁ n zs ls k e = Mod.altEta d₂ rec₂ n zs ls k e
  | 0, zs, ls, k, e, hl, he => by simp only [Mod.altEta]; exact hrec _ _ _ _ _ hl he
  | n + 1, zs, ls, k, e, hl, he => by
    simp only [Mod.altEta]
    obtain ⟨h1, h2⟩ := inferType_ext H hl oracleFuel .nil e he nofun
    rw [← h1]
    split
    · rename_i T hT
      obtain ⟨h3, h4⟩ := whnf_ext H hl oracleFuel T (h2 T hT)
      rw [← h3]
      split
      · rename_i x A b i hw
        exact altEta_ext n _ _ _ _ (hl.cons (h4 _ hw).1) ⟨he, trivial⟩
      · rfl
    · rfl

theorem alts_ext (zs : List (Option FVarId)) {ls : List Local} (hl : LocIn C R ls) (k : Nat) : ∀ (as : List Expr) (ns : List Nat),
    (∀ a ∈ as, NIn C R a) → Mod.alts d₁ rec₁ zs ls k as ns = Mod.alts d₂ rec₂ zs ls k as ns
  | [], _, _ => by simp only [Mod.alts]
  | a :: as, [], _ => by simp only [Mod.alts]
  | a :: as, n :: ns, h => by
    simp only [Mod.alts]
    have ha := h a List.mem_cons_self
    rw [alts_ext zs hl k as ns fun x hx => h x (List.mem_cons_of_mem _ hx)]
    unfold Mod.alt
    rw [altLam_ext hrec n zs ls k a hl ha, altEta_ext H hrec n zs ls k a hl ha]

omit H in
theorem lets_ext {ls : List Local} (hl : LocIn C R ls) (k : Nat) {b₁ b₂ : List (Option FVarId) → LBTerm} (hb : ∀ zs, b₁ zs = b₂ zs) :
    ∀ (ms : List Expr) (zs : List (Option FVarId)), (∀ a ∈ ms, NIn C R a) →
      Mod.lets rec₁ ls k b₁ zs ms = Mod.lets rec₂ ls k b₂ zs ms
  | [], zs, _ => by simp only [Mod.lets]; exact hb zs
  | m :: ms, zs, h => by
    simp only [Mod.lets]
    rw [lets_ext hl k hb ms _ fun x hx => h x (List.mem_cons_of_mem _ hx), hrec _ _ _ _ _ hl (h m List.mem_cons_self)]

omit H in
theorem map_ext {ls : List Local} (hl : LocIn C R ls) (zs : List (Option FVarId)) (k : Nat) {as : List Expr} (h : ∀ a ∈ as, NIn C R a) :
    as.map (rec₁ true zs ls k) = as.map (rec₂ true zs ls k) :=
  List.map_congr_left fun a ha => hrec _ _ _ _ _ hl (h a ha)

theorem recr_ext {r : RecursorVal} (hr : ∀ n ∈ r.all, C n) (zs : List (Option FVarId)) {ls : List Local} (hl : LocIn C R ls) (k : Nat)
    {as : List Expr} (h : ∀ a ∈ as, NIn C R a) : Mod.recr d₁ rec₁ r zs ls k as = Mod.recr d₂ rec₂ r zs ls k as := by
  unfold Mod.recr
  rw [recFixD_ext H hr]
  split
  · rename_i F m _ hm
    rw [typeLevel_ext H hl oracleFuel (h m (List.mem_of_getLast? hm))]
    refine lets_ext hrec hl k (fun zs' => ?_) _ _ fun a ha => h a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
    rw [map_ext hrec hl zs' k fun a ha => h a (List.mem_of_mem_drop ha)]
  · rfl

theorem head_ext (mem : List Name) {h : HeadW} (hr : ∀ r, h = .recr r → ∀ n ∈ r.all, C n) (zs : List (Option FVarId))
    {ls : List Local} (hl : LocIn C R ls) (k : Nat) {as : List Expr} (has : ∀ a ∈ as, NIn C R a) :
    Mod.head d₁ mem rec₁ h zs ls k as = Mod.head d₂ mem rec₂ h zs ls k as := by
  cases h with
  | ctor cv iv => simp only [Mod.head]; rw [map_ext hrec hl zs k has]
  | cases ci iv =>
    simp only [Mod.head]
    split
    · rename_i m hm
      rw [hrec _ _ _ _ _ hl (has m (List.mem_of_getElem? hm)), alts_ext H hrec zs hl k _ _ fun a ha => has a (List.mem_of_mem_drop ha)]
    · rfl
  | recr r => simp only [Mod.head]; exact recr_ext H hrec (hr r rfl) zs hl k has
  | quotMk =>
    simp only [Mod.head]
    split
    · exact hrec _ _ _ _ _ hl (has _ (.tail _ (.tail _ (.head _))))
    · rfl
  | quotLift =>
    simp only [Mod.head]
    split
    · rw [hrec _ _ _ _ _ hl (has _ (.tail _ (.tail _ (.tail _ (.head _))))),
        hrec _ _ _ _ _ hl (has _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))]
    · rfl
  | cst | slf | bad | other => rfl

theorem eta_ext (zs : List (Option FVarId)) {ls : List Local} (hl : LocIn C R ls) (k : Nat) {e : Expr} (he : NIn C R e) :
    Mod.eta d₁ rec₁ zs ls k e = Mod.eta d₂ rec₂ zs ls k e := by
  unfold Mod.eta
  obtain ⟨h1, h2⟩ := inferType_ext H hl oracleFuel .nil e he nofun
  rw [← h1]
  split
  · rename_i T hT
    obtain ⟨h3, h4⟩ := whnf_ext H hl oracleFuel T (h2 T hT)
    rw [← h3]
    split
    · rename_i x A b i hw
      rw [hrec _ _ _ _ _ (hl.cons (h4 _ hw).1) (show NIn C R (.app e (.fvar (fv k))) from ⟨he, trivial⟩)]
    · rfl
  · rfl

omit H in
theorem app_ext (zs : List (Option FVarId)) {ls : List Local} (hl : LocIn C R ls) (k : Nat) {e : Expr} (he : NIn C R e) :
    Mod.app rec₁ zs ls k e = Mod.app rec₂ zs ls k e := by
  cases e with
  | app f a => simp only [Mod.app]; rw [hrec _ _ _ _ _ hl he.1, hrec _ _ _ _ _ hl he.2]
  | _ => rfl

theorem spineS_ext (mem : List Name) (zs : List (Option FVarId)) {ls : List Local} (hl : LocIn C R ls) (k : Nat) {e : Expr}
    (he : NIn C R e) : Mod.spineS d₁ mem rec₁ zs ls k e = Mod.spineS d₂ mem rec₂ zs ls k e := by
  obtain ⟨h1, h2⟩ := headW_ext H he.spine.1
  unfold Mod.spineS
  rw [← h1]
  split
  · rfl
  · exact app_ext hrec zs hl k he
  · rw [eta_ext H hrec zs hl k he, app_ext hrec zs hl k he, head_ext H hrec mem h2 zs hl k he.spine.2]

theorem node_ext (mem : List Name) (zs : List (Option FVarId)) {ls : List Local} (hl : LocIn C R ls) (k : Nat) {e : Expr}
    (he : NIn C R e) : Mod.node d₁ mem rec₁ zs ls k e = Mod.node d₂ mem rec₂ zs ls k e := by
  cases e with
  | mdata m e => simp only [Mod.node]; exact hrec _ _ _ _ _ hl he
  | lam x A b i =>
    simp only [Mod.node]; rw [hrec _ _ _ _ _ (hl.cons he.1) (NIn.inst (a := .fvar _) trivial he.2)]
  | letE x T v b i =>
    simp only [Mod.node]
    rw [hrec _ _ _ _ _ hl he.2.1, hrec _ _ _ _ _ (hl.letv he.1 he.2.1) (NIn.inst (a := .fvar _) trivial he.2.2)]
  | lit l =>
    cases l with
    | natVal n => simp only [Mod.node]; rw [H.lk (show C ``Nat from he)]
    | strVal s => rfl
  | proj S i e => simp only [Mod.node]; rw [H.lk (H.pr he.1).1, hrec _ _ _ _ _ hl he.2]
  | app f a => simp only [Mod.node]; exact spineS_ext H hrec mem zs hl k he
  | const c us => simp only [Mod.node]; exact spineS_ext H hrec mem zs hl k he
  | _ => rfl

omit hrec in
/-- **The model of the eraser gives the same term in larger declarations.** -/
theorem srcM_ext (mem : List Name) : ∀ (f : Nat) (chk : Bool) (zs : List (Option FVarId)) (ls : List Local) (k : Nat) (e : Expr),
    LocIn C R ls → NIn C R e → srcM d₁ mem f chk zs ls k e = srcM d₂ mem f chk zs ls k e
  | 0, _, _, _, _, _, _, _ => rfl
  | f + 1, chk, zs, ls, k, e, hl, he => by
    show Mod.step d₁ mem (srcM d₁ mem f) chk zs ls k e = Mod.step d₂ mem (srcM d₂ mem f) chk zs ls k e
    unfold Mod.step
    rw [isErasable_ext H hl oracleFuel he, node_ext H (srcM_ext mem f) mem zs hl k he]

end ext

end NaturalModel.E4.Gen
