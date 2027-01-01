import NaturalModel.Er.Gen.AccCtor

/-!
# The alternatives of a match

`lambdaOrIntroToArity` opens the fields of an alternative by the `Π`s of its inferred type. The walks open them by the
abstractions of the alternative (`open_lam`), or add them by `η` if it has none (`open_eta`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree EraseProof.TravFrame EraseProof.Steps
open EraseProof.StepsCasesCase (LamMatch altBody openAlt namesOf)
open NaturalModel.Struct3.Anon (an)

variable {decls : List ConstantInfo} {S : List At} {view : EnvView} {cfg : ErasureConfig} {Sc : Scp}

/-- The tags of `n` fields, outside of a recursive definition. -/
abbrev noTags (n : Nat) : List SlotTag := List.replicate n ⟨.no, none⟩

/-- An alternative with `n` fields, after its fields are opened: the position `w'` with the opened body `e'` and the new
variables `xs`. -/
structure Opened (decls : List ConstantInfo) (S : List At) (view : EnvView) (cfg : ErasureConfig) (Sc : Scp) {α : Type}
    (w : Wit) (N : Nat) (e : Expr) (tc : TravCtx) (st : ErasureState) (K : Expr → List FVarId → EraseT PureM α)
    (res : (α × ErasureState) × PureState) (f : Nat) (as : List At) (n : Nat)
    (w' : Wit) (e' : Expr) (N' : Nat) (tc' : TravCtx) (xs : List FVarId) : Prop where
  next : N ≤ N'
  wok : w'.OK N'
  fv : FVarsIn w'.In e'
  cs : ConstsIn Sc.all e'
  pos : AtPos cfg Sc w' tc'
  run : (K e' xs).runPure st tc' ⟨decls, view⟩ ⟨N'⟩ = .ok res
  zs : w'.zs = xs.reverse.map some ++ w.zs
  names : ∀ x ∈ xs, (tc'.locals.find? (·.fvarId == x)).isSome = true
  loc : ∃ L, tc'.locals = L ++ tc.locals
  len : xs.length = n
  lps : w'.lps = w.lps
  pat : w'.p = w.p
  self : w'.self = w.self
  src : SrcAt decls w' f true e' as
  walk : ∀ lenv tb, walkAlt (wAt decls S lenv w.lps w.p) (walk (wAt decls S lenv w.lps w.p) f) (noTags n) w.L' w.slots w.k
    (ren w.π e) tb = walk (wAt decls S lenv w.lps w.p) f w'.L' w'.slots w'.k (ren w'.π e') tb

theorem find_append_some {L L' : List Local} {x : FVarId} (h : (L'.find? (·.fvarId == x)).isSome = true) :
    ((L ++ L').find? (·.fvarId == x)).isSome = true := by
  rw [List.find?_append]
  cases L.find? (·.fvarId == x) with
  | some _ => rfl
  | none => exact h

variable {α : Type} [Inhabited α]

theorem open_lam : ∀ (n : Nat) {e T : Expr} {w : Wit} {N : Nat} {tc : TravCtx} {st : ErasureState}
    {K : Expr → List FVarId → EraseT PureM α} {res : (α × ErasureState) × PureState} {f : Nat} {as : List At},
    w.OK N → FVarsIn w.In e → ConstsIn Sc.all e → AtPos cfg Sc w tc → LamMatch e T →
    (lambdaOrIntroToArity (m := PureM) e T n K).runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok res →
    Src.altLam (srcOK (sAt decls w.lps w.p) f) n w.L' w.k (ren w.π e) = .ok as →
    ∃ w' e' N' tc' xs, Opened decls S view cfg Sc w N e tc st K res f as n w' e' N' tc' xs ∧
      ∀ rec : Mod.T, Mod.altLam rec n w.zsM w.L' w.k (ren w.π e) = rec true w'.zsM w'.L' w'.k (ren w'.π e')
  | 0, e, T, w, N, tc, st, K, res, f, as, hw, he, hc, hp, _, hr, hs => by
    rw [lambdaOrIntroToArity] at hr
    exact ⟨w, e, N, tc, .nil, ⟨Nat.le_refl _, hw, he, hc, hp, hr, rfl, nofun, ⟨.nil, rfl⟩, rfl, rfl, rfl, rfl, hs, fun _ _ => rfl⟩, fun _ => rfl⟩
  | n + 1, e, T, w, N, tc, st, K, res, f, as, hw, he, hc, hp, hm, hr, hs => by
    cases e with
    | lam x A b bi =>
      rw [lambdaOrIntroToArity, StepsCasesCase.lambdaMonocularOrIntro_eq] at hr
      obtain ⟨y, D, C, bi', hTW, hr₁⟩ := StepsCasesCase.forallMonocular_inv hr
      clear hr
      obtain ⟨B₀, bi₁, rfl, hmb⟩ := hm
      have hTe : Expr.forallE x A B₀ bi₁ = .forallE y D C bi' := by
        rcases hTW with h | h
        · exact h
        · exact (whnf_forallE h).symm
      cases hTe
      obtain ⟨tc₁, hp₁, hl₁, hr⟩ : ∃ tc₁, AtPos cfg Sc (w.push N x A none) tc₁ ∧ tc₁.locals = ⟨fv N, x, A, none⟩ :: tc.locals ∧
          (lambdaOrIntroToArity (m := PureM) (b.instantiate1' (.fvar (fv N))) (C.instantiate1' (.fvar (fv N))) n
            fun e xs => K e (fv N :: xs)).runPure st tc₁ ⟨decls, view⟩ ⟨N + 1⟩ = .ok res := by
        refine ⟨_, ?_, ?_, hr₁⟩
        · exact ⟨hp.cfg, hp.fix, by simp only [Wit.push, hp.locals]; rfl, hp.mem⟩
        · rfl
      have hs' : Src.altLam (srcOK (sAt decls (w.push N x A none).lps (w.push N x A none).p) f) n (w.push N x A none).L'
          (w.push N x A none).k (ren (w.push N x A none).π (b.instantiate1' (.fvar (fv N)))) = .ok as := by
        rw [Wit.ren_open hw he.2]; exact hs
      obtain ⟨w', e', N', tc', xs, h, hmod⟩ := open_lam n (hw.push x he.1 (by nofun)) (Wit.fvarsIn_open he.2) (ConstsIn_inst_fvar hc.2) hp₁
        (LamMatch.inst (fv N) hmb) hr hs'
      obtain ⟨L, hL⟩ := h.loc
      refine ⟨w', e', N', tc', fv N :: xs, ⟨by have := h.next; omega, h.wok, h.fv, h.cs, h.pos, h.run, ?_, ?_,
        ⟨L ++ [⟨fv N, x, A, none⟩], by rw [hL, hl₁]; simp⟩, by simp [h.len], h.lps, h.pat, h.self, h.src, fun lenv tb => ?_⟩, fun rec => ?_⟩
      rotate_right
      · rw [← hmod rec, Wit.ren_open hw he.2, Wit.zsM_push hw]; rfl
      · rw [h.zs]; simp [Wit.push]
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · rw [hL, hl₁]
          exact find_append_some (by rw [List.find?_cons, (fvarId_beq_iff _ _).2 rfl]; rfl)
        · exact h.names z hz
      · have := h.walk lenv tb
        rw [Wit.ren_open hw he.2, Wit.slots_push hw] at this
        exact this
    | _ => cases hs

theorem open_eta (hS : Setting decls S view cfg) : ∀ (n : Nat) {e T : Expr} {w : Wit} {N : Nat} {tc : TravCtx} {st : ErasureState}
    {K : Expr → List FVarId → EraseT PureM α} {res : (α × ErasureState) × PureState} {f : Nat} {as : List At},
    w.OK N → FVarsIn w.In e → ConstsIn Sc.all e → AtPos cfg Sc w tc → e.isLambda = false →
    (∀ U, Pure.inferType ⟨decls⟩ oracleFuel w.L .nil e = .ok U → U = T) →
    (lambdaOrIntroToArity (m := PureM) e T n K).runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok res →
    Src.altEta (sAt decls w.lps w.p) (srcOK (sAt decls w.lps w.p) f) n w.L' w.k (ren w.π e) = .ok as →
    ∃ w' e' N' tc' xs, Opened decls S view cfg Sc w N e tc st K res f as n w' e' N' tc' xs ∧
      ∀ rec : Mod.T, Mod.altEta decls rec n w.zsM w.L' w.k (ren w.π e) = rec true w'.zsM w'.L' w'.k (ren w'.π e')
  | 0, e, T, w, N, tc, st, K, res, f, as, hw, he, hc, hp, _, _, hr, hs => by
    rw [lambdaOrIntroToArity] at hr
    exact ⟨w, e, N, tc, .nil, ⟨Nat.le_refl _, hw, he, hc, hp, hr, rfl, nofun, ⟨.nil, rfl⟩, rfl, rfl, rfl, rfl, hs, fun _ _ => rfl⟩, fun _ => rfl⟩
  | n + 1, e, T, w, N, tc, st, K, res, f, as, hw, he, hc, hp, hl, hT, hr, hs => by
    rw [lambdaOrIntroToArity, StepsCasesCase.lambdaMonocularOrIntro_eq] at hr
    obtain ⟨y, D, C, bi', hTW, hr₁⟩ := StepsCasesCase.forallMonocular_inv hr
    clear hr
    have hoa : ∀ x, openAlt e x = .app e (.fvar x) := by intro x; cases e <;> first | rfl | cases hl
    rw [hoa] at hr₁
    unfold Src.altEta at hs
    split at hs
    case h_2 => cases hs
    rename_i T' hT'
    split at hs
    case h_2 => cases hs
    rename_i x' A' B' bi'' hW'
    dsimp only at hT' hW'
    rw [infer_ren hS hw he] at hT'
    obtain ⟨U, hU, rfl⟩ := map_ok hT'
    obtain rfl := hT U hU
    have hUfv := infer_fv hS hw he hU
    rw [nf_ren hS hw hUfv] at hW'
    obtain ⟨W, hW, hWe⟩ := map_ok hW'
    obtain ⟨A₁, B₁, rfl, rfl, rfl⟩ := ren_forallE_inv hWe
    have hWfv := nf_fv hS hw hUfv hW
    have hyD : y = x' ∧ D = A₁ ∧ C = B₁ := by
      rcases hTW with rfl | hTW
      · have := whnf_forallE hW
        cases this; exact ⟨rfl, rfl, rfl⟩
      · rw [hp.locals] at hTW
        rw [show Pure.whnf ⟨decls⟩ oracleFuel w.L U = _ from hW] at hTW
        cases hTW; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := hyD
    obtain ⟨tc₁, hp₁, hl₁, hr⟩ : ∃ tc₁, AtPos cfg Sc (w.push N y D none) tc₁ ∧ tc₁.locals = ⟨fv N, y, D, none⟩ :: tc.locals ∧
        (lambdaOrIntroToArity (m := PureM) (.app e (.fvar (fv N))) (C.instantiate1' (.fvar (fv N))) n
          fun e xs => K e (fv N :: xs)).runPure st tc₁ ⟨decls, view⟩ ⟨N + 1⟩ = .ok res := by
      refine ⟨_, ?_, ?_, hr₁⟩
      · exact ⟨hp.cfg, hp.fix, by simp only [Wit.push, hp.locals]; rfl, hp.mem⟩
      · rfl
    have hren : ren (w.push N y D none).π (.app e (.fvar (fv N))) = .app (ren w.π e) (.fvar (fv w.k)) := by
      rw [show ∀ π, ren π (.app e (.fvar (fv N))) = .app (ren π e) (ren π (.fvar (fv N))) from fun _ => rfl, Wit.ren_new,
        Wit.ren_push hw he]
    have hs' : Src.altEta (sAt decls (w.push N y D none).lps (w.push N y D none).p)
        (srcOK (sAt decls (w.push N y D none).lps (w.push N y D none).p) f) n (w.push N y D none).L'
        (w.push N y D none).k (ren (w.push N y D none).π (.app e (.fvar (fv N)))) = .ok as := by
      rw [hren]; exact hs
    obtain ⟨w', e', N', tc', xs, h, hmod⟩ := open_eta hS n (hw.push y hWfv.1 (by nofun))
      (show FVarsIn (w.push N y D none).In (.app e (.fvar (fv N))) from ⟨Wit.fvarsIn_push he, Wit.push_In.2 (.inl rfl)⟩)
      (show ConstsIn Sc.all (.app e (.fvar (fv N))) from ⟨hc, trivial⟩) hp₁ rfl
      (fun U' h => by
        obtain ⟨U₁, x₁, A₂, B₂, bi₂, h1, h2, rfl⟩ := inferType_app h
        rw [infer_push hS hw he, hU] at h1
        cases h1
        rw [nf_push hS hw hUfv, hW] at h2
        cases h2; rfl) hr hs'
    obtain ⟨L, hL⟩ := h.loc
    refine ⟨w', e', N', tc', fv N :: xs, ⟨by have := h.next; omega, h.wok, h.fv, h.cs, h.pos, h.run, ?_, ?_,
      ⟨L ++ [⟨fv N, y, D, none⟩], by rw [hL, hl₁]; simp⟩, by simp [h.len], h.lps, h.pat, h.self, h.src, fun lenv tb => ?_⟩, fun rec => ?_⟩
    rotate_right
    · rw [← hmod rec, hren, Wit.zsM_push hw, Mod.altEta, infer_ren hS hw he, hU]
      dsimp only [Except.map]
      rw [nf_ren hS hw hUfv, hW]
      rfl
    · rw [h.zs]; simp [Wit.push]
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · rw [hL, hl₁]
        exact find_append_some (by rw [List.find?_cons, (fvarId_beq_iff _ _).2 rfl]; rfl)
      · exact h.names z hz
    · have := h.walk lenv tb
      rw [hren, Wit.slots_push hw] at this
      refine Eq.trans ?_ this
      have hl' : (ren w.π e).isLambda = false := by cases e <;> first | rfl | cases hl
      have key : ∀ e₁ : Expr, e₁.isLambda = false → walkAlt (wAt decls S lenv w.lps w.p) (walk (wAt decls S lenv w.lps w.p) f)
          (noTags (n + 1)) w.L' w.slots w.k e₁ tb = match Pure.inferType ⟨decls⟩ oracleFuel w.L' .nil e₁ with
            | .ok T => match Pure.whnf ⟨decls⟩ oracleFuel w.L' T with
              | .ok (.forallE x A _ _) => walkAlt (wAt decls S lenv w.lps w.p) (walk (wAt decls S lenv w.lps w.p) f) (noTags n)
                  (⟨fv w.k, x, A, none⟩ :: w.L') (some (fv w.k, ⟨.no, none⟩) :: w.slots) (w.k + 1) (.app e₁ (.fvar (fv w.k))) tb
              | _ => false
            | .error _ => false := by
        intro e₁ h₁
        cases e₁ <;> first | rfl | cases h₁
      rw [key _ hl', infer_ren hS hw he, hU]
      dsimp only [Except.map]
      rw [nf_ren hS hw hUfv, hW]
      rfl

/-! ## The branch -/

theorem closeAt_altBody (zs : List (Option FVarId)) : ∀ (xs : List FVarId) (r : LBTerm),
    closeAt 0 (xs.reverse.map some ++ zs) r = closeAt xs.length zs (altBody xs r)
  | [], _ => rfl
  | x :: xs, r => by
    rw [List.reverse_cons, List.map_append, List.append_assoc]
    exact closeAt_altBody (some x :: zs) xs r

theorem fvs_altBody {y : FVarId} {r : LBTerm} : ∀ {xs : List FVarId}, hasFVar y (altBody xs r) = true →
    hasFVar y r = true ∧ y ∉ xs
  | [], h => ⟨h, List.not_mem_nil⟩
  | x :: xs, h => by
    obtain ⟨h1, h2⟩ := hasFVar_toBvar _ y _ _ h
    obtain ⟨h3, h4⟩ := fvs_altBody h1
    exact ⟨h3, fun h => (List.mem_cons.1 h).elim h2 h4⟩

theorem namesOf_some {ls : List Local} : ∀ {xs : List FVarId}, (∀ x ∈ xs, (ls.find? (·.fvarId == x)).isSome = true) →
    ∃ ns, namesOf ls xs = some ns
  | [], _ => ⟨_, rfl⟩
  | x :: xs, h => by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (h x (.head _))
    obtain ⟨ns, hns⟩ := namesOf_some fun y hy => h y (.tail _ hy)
    refine ⟨binderNameOf l.userName :: ns, ?_⟩
    simp only [namesOf] at hns ⊢
    simp [List.mapM_cons, hl, hns]

/-- What a run gives for an alternative with `n` fields. -/
structure BranchOK (w : Wit) (n : Nat) (br : List BinderName × LBTerm) : Prop where
  names : br.1.length = n
  closed : closedn br.1.length br.2 = true
  fvs : ∀ y, hasFVar y br.2 = true → w.Fr y

theorem visit_alt (hS : Setting decls S view cfg) {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k)
    (hSc : Scoped decls view cfg Sc) {n : Nat} {e : Expr} {w : Wit} {N : Nat} {tc : TravCtx} {st st' : ErasureState} {ps' : PureState}
    {br : List BinderName × LBTerm} (hw : w.OK N) (he : FVarsIn w.In e) (hc : ConstsIn Sc.all e) (hst : StOK decls S view cfg st)
    (hp : AtPos cfg Sc w tc)
    (hr : (visitAlt (m := PureM) g n (Array.replicate n .keep) .nil e).runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok ((br, st'), ps'))
    {f : Nat} {as : List At}
    (hs : Src.alt (sAt decls w.lps w.p) (srcOK (sAt decls w.lps w.p) f) n w.L' w.k (ren w.π e) = .ok as) (hin : InS decls S as) :
    StepOK decls S view cfg Sc st st' N ps'.next ∧ BranchOK w n br ∧ Reg Sc.mem st' as ∧
      (w.self = .nil → ∀ lenv, Later st'.gdecls lenv →
        walkAlt (wAt decls S lenv w.lps w.p) (walk (wAt decls S lenv w.lps w.p) f) (noTags n) w.L' w.slots w.k (ren w.π e)
          (closeAt br.1.length w.zs br.2) = true) ∧
      an (closeAt br.1.length w.scope br.2) = Mod.alt decls (srcM decls w.mem f) n w.zsM w.L' w.k (ren w.π e) := by
  cases g with
  | zero => rw [visitAlt] at hr; cases hr
  | succ j =>
  rw [visitAlt, runPure_read_bind, runPure_read_bind, runPure_bind, inferType_runPure] at hr
  obtain ⟨⟨⟨T, st₁⟩, ps₁⟩, hT, hr⟩ := OracleWhnf.ok_of_bind hr
  obtain ⟨T, hT₀, hx⟩ := map_ok hT
  clear hT
  cases hx
  dsimp only at hr
  have hopen : ∀ K, (lambdaOrIntroToArity (m := PureM) e T n K).runPure st tc ⟨decls, view⟩ ⟨N⟩ = .ok ((br, st'), ps') →
      ∃ w' e' N' tc' xs, Opened decls S view cfg Sc w N e tc st K ((br, st'), ps') f as n w' e' N' tc' xs ∧
        ∀ rec : Mod.T, Mod.alt decls rec n w.zsM w.L' w.k (ren w.π e) = rec true w'.zsM w'.L' w'.k (ren w'.π e') := by
    intro K hr
    unfold Src.alt at hs
    unfold Mod.alt
    have hl' : (ren w.π e).isLambda = e.isLambda := by cases e <;> rfl
    rw [hl'] at hs ⊢
    split at hs
    · rename_i hl
      simp only [hl, ↓reduceIte]
      exact open_lam n hw he hc hp (StepsCasesCase.inferType_lamMatch _ _ _ hT₀) hr hs
    · rename_i hl
      simp only [hl, ↓reduceIte]
      refine open_eta hS n hw he hc hp (by simpa using hl) (fun U hU => ?_) hr hs
      rw [hp.locals] at hT₀
      rw [show Pure.inferType ⟨decls⟩ oracleFuel w.L .nil _ = _ from hT₀] at hU
      cases hU; rfl
  obtain ⟨w', e', N', tc', xs, h, hmod⟩ := hopen _ hr
  have hrun := h.run
  simp only [List.isEmpty_nil, ↓reduceIte] at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨r, st₁⟩, ps₂⟩, hr', hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨ns, hns⟩ := namesOf_some h.names
  rw [filter_keep _ _ (by simp [h.len]), List.toList_toArray, StepsCasesCase.mkAlt_run hns] at hrun
  cases hrun
  have hlen := StepsCasesCase.namesOf_length hns
  have R := ih j (Nat.lt_succ_self _) Sc hSc e' h.cs h.wok h.fv hst h.pos hr' f as h.src hin
  refine ⟨⟨R.inv, R.ext, Nat.le_trans h.next R.next⟩, ⟨hlen.trans h.len, ?_, fun y hy => ?_⟩, R.reg, fun h0 lenv hl => ?_, ?_⟩
  · dsimp only
    rw [hlen]; exact StepsCasesCase.closedn_altBody R.out.closed xs
  · obtain ⟨h1, h2⟩ := fvs_altBody hy
    rcases R.out.fvs y h1 with h3 | h3
    · unfold Wit.In at h3
      rw [h.zs] at h3
      rcases List.mem_append.1 h3 with h3 | h3
      · simp only [List.mem_map, List.mem_reverse, Option.some.injEq, exists_eq_right] at h3
        exact absurd h3 h2
      · exact .inl h3
    · rw [h.self] at h3; exact .inr h3
  · have hacc := R.acc (h.self.trans h0) lenv hl
    rw [h.lps, h.pat, h.zs, closeAt_altBody] at hacc
    rw [h.walk]
    dsimp only
    rw [hlen]; exact hacc
  · have hm := R.mod
    unfold ModAt at hm
    rw [show w'.scope = xs.reverse.map some ++ w.scope by unfold Wit.scope; rw [h.zs, h.self, List.append_assoc], closeAt_altBody,
      show w'.mem = w.mem by unfold Wit.mem; rw [h.self]] at hm
    rw [hmod]
    dsimp only
    rw [hlen]; exact hm

end NaturalModel.E4.Gen
