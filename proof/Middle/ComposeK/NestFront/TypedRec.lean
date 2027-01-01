import Middle.ComposeK.NestFront.Typed
import Middle.ComposeK.NestFront.Table

/-!
# Typing of a recursor in the translated program

For the recursor of an inductive type without indices and without recursive fields (`RecOne`): the minor premises and the major premise of a typed
spine are typed, the major premise evaluates to a constructor of the type of the recursor, and the reduct is typed.
-/

open Lean Erasure EraseProof EraseProof.Machine AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRedS)

namespace Middle.NestFront

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} {lps : List Name} {σ : EvalEnv}
  {u : Bool}

/-- The major premise of a typed saturated recursor has the inductive type of the recursor. -/
theorem satTr_recr_major_ind {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {os : List (List (List Nat))}
    {us : List Level} {bs' : List (Metalean.Expr ζ lps.length 0)} {t T : Metalean.Expr ζ lps.length 0}
    (hl : bs'.length = ι.recrEnd s) (hsat : SatTr E lps (.recr η s os) us bs' t) (ht : E[.nil] ⊢ t : T) :
    ∀ a, bs'[ι.recrEnd s - 1]? = some a → ∃ ls ps is, E[.nil] ⊢ a : .ind η s ls ps is := by
  cases hsat with
  | recrEta _ _ _ _ hlt _ => omega
  | recrSat mo A rest mins hRL hls hmo hw =>
    obtain ⟨⟨_, hF⟩, -⟩ := InstPre.appList_inv ht
    have hmaj := recr_major hF
    intro a ha
    have hlt : ι.recrEnd s - 1 < ι.recrEnd s :=
      Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve.isLt) Nat.one_pos
    rw [List.getElem?_append_left (by simp), List.getElem?_ofFn] at ha
    simp only [hlt, ↓reduceDIte, Option.some.injEq] at ha
    subst ha
    exact ⟨_, _, _, hmaj⟩

/-- **The parts of a typed recursor.** `qs` are the parameters and the motive. -/
theorem Typed.rec_parts (S : Tgt u E B P lps σ) {c T : Name} {us : List Level} {rv : RecursorVal} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} (hc : findDecl σ.decls c = some (.recInfo rv)) (H : RecOne σ c rv T iv cvs motives minors)
    {qs mins : List Lean.Expr} {maj : Lean.Expr} (hq : qs.length = rv.numParams + rv.numMotives) (hm : mins.length = rv.numMinors)
    (h : Typed E B lps (mkAppN (.const c us) (qs ++ mins ++ [maj]).toArray)) :
    (∀ m ∈ mins, Typed E B lps m) ∧ Typed E B lps maj ∧
      ∀ (C : Name) (us' : List Level) (xs : List Lean.Expr) (cv : ConstructorVal), SrcEvalX u σ (SrcConv E B lps) maj (mkAppN (.const C us') xs.toArray) →
        findDecl σ.decls C = some (.ctorInfo cv) → xs.length = cv.numParams + cv.numFields → cv.induct = T := by
  obtain ⟨t, U, ht, hU⟩ := h
  have hshape := H.shape
  have hall := H.all
  have hblk := H.blk
  have hni := H.ni
  obtain ⟨-, -, hnm, hmin⟩ := RecWhred.rec_minors S.env S.sub hc hall H.name hblk hni hshape
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, -, hBT, hBc, hns, rfl⟩ := RecWhred.rec_block S.env S.sub hc hall H.name hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  have hs0 : s.val = 0 := by have := s.isLt; omega
  have hnis : ι.nindices s = 0 := by rw [← hRni, hni]
  have hlenX : (qs ++ mins ++ [maj]).length = ι.recrEnd s := by
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    simp only [List.length_append, List.length_singleton, hq, hm, hRnp, hRnm, hRmin, CasesWhred.fin_sum_eq, hnis]
  obtain ⟨bs', hlb, hargs, hsat⟩ := TrM.special_inv hBc rfl ht
  have hidx : ι.recrEnd s - 1 = (qs ++ mins).length := by
    simp only [List.length_append, List.length_singleton] at hlenX ⊢; omega
  obtain ⟨a, ha⟩ : ∃ a, bs'[ι.recrEnd s - 1]? = some a :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlb, hlenX, hidx]; simp only [List.length_append, List.length_singleton] at hlenX ⊢; omega)⟩
  obtain ⟨ls, pp, is, hA⟩ := satTr_recr_major_ind (by rw [← hlb, hlenX]) hsat hU a ha
  have hma : TrM E B lps .nil List.nil maj a := hargs _ _ _ (by rw [hidx]; exact List.getElem?_concat_length) ha
  refine ⟨fun m hm' => ?_, ⟨a, _, hma, hA⟩, fun C us' xs cv hev hC hx => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm'
    obtain ⟨cv, hcv⟩ : ∃ cv, (List.ofFn (Cs s))[j]? = some cv := ⟨_, List.getElem?_eq_getElem (by rw [← hnm, ← hm]; exact hj)⟩
    obtain ⟨mi, hmi, -⟩ := hmin j cv hcv
    have hjc : j < ι.nctors s := by
      have : (List.ofFn fun t => ι.nctors t).sum = ι.nctors s := by rw [RecWhred.ofFn_single hns s]; simp
      omega
    have hord := RecWhred.orders_identity_at hIB s hns hshape ⟨j, hjc⟩ (fun mi'' h => by simp [H.ihs mi'' (List.mem_of_getElem? h)])
    have hpos : ((Metalean.IndSig.RecrBinder.case (s := s) s ⟨j, hjc⟩).resolve).val = qs.length + j := by
      simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd, CasesWhred.encodeSigma_val,
        Metalean.IndSig.motivesEnd]
      rw [hq, hRnp, hRnm, hs0, List.take_zero, List.sum_nil]
      omega
    obtain ⟨b, hb⟩ : ∃ b, bs'[qs.length + j]? = some b :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlb]; simp only [List.length_append, List.length_singleton]; omega)⟩
    obtain ⟨A, hA⟩ := RecWhred.satTr_recr_case_typed S.wf SrcDefeq.nil_ok hsat hU s ⟨j, hjc⟩ (fun mo hmo => by
      simp only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.bind_some] at hmo
      simp only [Fin.eta, hjc, ↓reduceDIte, Option.some.injEq] at hmo
      rw [← hmo]; exact hord) b (by rw [hpos]; exact hb)
    refine ⟨b, A, hargs _ _ _ ?_ hb, hA⟩
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  · obtain ⟨t', ht', hd⟩ := S.eval hev hma hA
    exact ctor_of_type S hC hx ht' hBT hd.right

/-- **The reduct of a typed recursor at a constructor.** -/
theorem Typed.recIota (S : Tgt u E B P lps σ) {c T : Name} {us : List Level} {rv : RecursorVal} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} (hc : findDecl σ.decls c = some (.recInfo rv)) (H : RecOne σ c rv T iv cvs motives minors)
    {ps ms mins mvs fs : List Lean.Expr} {maj mj mk : Lean.Expr} {k : Nat} {mi : RecMinor} (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hm : mins.length = rv.numMinors) (hlm : mins.length = mvs.length)
    (hev : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalX u σ (SrcConv E B lps) m mv)
    (hmj : SrcEvalX u σ (SrcConv E B lps) maj mj) (hcv : CtorValue σ T mj k fs) (hmi : minors[k]? = some mi) (hmk : mvs[k]? = some mk)
    (h : Typed E B lps (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray)) : Typed E B lps (mkAppN mk fs.toArray) := by
  have hih := H.ihs mi (List.mem_of_getElem? hmi)
  refine h.sound (SrcDefeq.case_recIota (ihvs := List.nil) (rfs := List.nil) S.env S.wf S.sub hc H.all H.name H.blk H.ni H.shape
    (fun mi hmi x hx => by rw [H.ihs mi hmi] at hx; cases hx) hps hms hm hlm (fun i m mv h1 h2 => S.eval (hev i m mv h1 h2))
    (fun i m mv mi _ _ h3 _ => by simp [H.ihs mi (List.mem_of_getElem? h3)]) (S.eval hmj) hcv hmi hmk (by rw [hih]; rfl) rfl
    (fun i f w h1 _ => by simp at h1) (fun he ht => ⟨_, ?_, ht⟩)).1
  rw [List.append_nil] at he
  exact he

end Middle.NestFront
