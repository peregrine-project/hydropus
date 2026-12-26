import EraseProof.Bridge.RecWhred
import EraseProof.Core.RecFixIdx
import EraseProof.Source.Defeq
import EraseProof.Source.ProofSound

/-!
# Subject reduction at a recursor of a `Prop` inductive with indices

* `recIota_whred_idx`: the recursor ι in Metalean, for a single inductive with indices and a
  constructor without induction hypotheses.
* `case_recIota_idx`: subject reduction for this ι, at a major premise that evaluates to a constructor.
* `case_recIota_idx_proof`: subject reduction for a `Prop` inductive with indices whose only
  constructor has no field (`Eq`, `HEq`), at a major premise that evaluates to a neutral proof. It is
  the case of the rule `SrcEvalMA.recProof` in subject reduction (`EraseProof/Machine/SubjRedA.lean`).

Reference: `WHRed.iota` (`ML Syntax/Reduction.lean:60`); Metalean's K-like rule is `WHRed.klike_defeq`.
-/

open Lean Erasure EraseProof EraseProof.SrcDefeq EraseProof.RecWhred EraseProof.SimRec
open Metalean (WHRed WHRedS Head Defeq EnvWF)

namespace EraseProof.RecIdx

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- The recursor ι of a single inductive with indices, at a constructor without induction
hypotheses (`Eq.refl`, `HEq.refl`, `Prod.Lex.left`): the recursor node, applied to parameters,
motives, minors, indices and a constructor value, reduces to the translation of the
constructor's minor applied to the fields in Lean's order. The indices are any arguments: the
Metalean ι does not read them (`WHRed.iota`); `RecWhred.recIota_whred` reads `numIndices = 0` only
for the length of the spine and for its induction hypotheses. -/
theorem recIota_whred_idx {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal}
    {cvs : List ConstructorVal} {motives : List (List Name)} {minors : List RecMinor}
    {mj : Expr} {k : Nat} {mi : RecMinor} {mk : Expr} {us : List Level}
    {ps ms mvs is fs : List Expr} {t : Metalean.Expr ζ lps.length n}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmvs : mvs.length = rv.numMinors) (his : is.length = rv.numIndices)
    (hcv : CtorValue σ T mj k fs) (hmi : minors[k]? = some mi) (hmk : mvs[k]? = some mk)
    (hnoih : mi.ihs = [])
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) (ps ++ ms ++ mvs ++ is ++ [mj]).toArray) t) :
    ∃ (a₁ : Metalean.Expr ζ lps.length n) (fs₀ : List (Metalean.Expr ζ lps.length n)),
      TrM E B lps Γ Δ mk a₁ ∧ List.Forall₂ (TrM E B lps Γ Δ) fs fs₀ ∧
      E ⊢ t ⤳* a₁.appList fs₀ := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, hTs, hBT, hBc, hns, rfl⟩ :=
    rec_block henv hsub hcr hall hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -, -, -, -, hctorB⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  have hs0 : s.val = 0 := by have := s.isLt; omega
  have hsum : (List.ofFn fun t => ι.nctors t).sum = ι.nctors s := by
    rw [ofFn_single hns s]; simp
  have hlen : (ps ++ ms ++ mvs ++ is ++ [mj]).length = ι.recrEnd s := by
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    simp only [List.length_append, List.length_singleton, hps, hms, hmvs, his, hRnp, hRnm, hRmin,
      CasesWhred.fin_sum_eq, hRni]
  obtain ⟨ls, l, mo, A, mins, hA, hmo, hw, rfl, us', hRL, hTL⟩ :=
    CasesWhred.trM_recr_inv hBc hlen he
  have hpre : (ps ++ ms ++ mvs ++ is).length = ι.recrEnd s - 1 := by
    simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
  -- the major: a constructor node
  obtain ⟨a₀, ha₀, htr₀⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
  have hlast : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
      ι.recrEnd s - 1 := rfl
  rw [hlast, ← hpre, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at ha₀
  cases ha₀
  obtain ⟨k', order, ls₂, ps₂, fds, recFds, fsT, C, hk', -, hBC, hmoC, hmaj, hlT, hfsT, hperm⟩ :=
    major_ctor henv hsub hBT hcv htr₀
  obtain rfl := hctorB _ _ _ _ hBC
  have hmok : mo s k' = orders s k' := by
    have := hmo s k'
    simp only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.bind_some] at this
    exact (Option.some.inj this).symm
  -- the minor of the constructor
  obtain ⟨a₁, ha₁, htr₁⟩ := hA (Metalean.IndSig.RecrBinder.case (s := s) s k').resolve
  have hpos₁ : ((Metalean.IndSig.RecrBinder.case (s := s) s k').resolve).val =
      ps.length + ms.length + k := by
    simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd,
      Fin.val_natAdd, CasesWhred.encodeSigma_val, Metalean.IndSig.motivesEnd]
    rw [hps, hms, hRnp, hRnm, hs0, List.take_zero, List.sum_nil, hk']
    omega
  have hkm : k < mvs.length := (List.getElem?_eq_some_iff.mp hmk).1
  rw [hpos₁, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp), List.length_append,
    show ps.length + ms.length + k - (ps.length + ms.length) = k by omega, hmk] at ha₁
  cases ha₁
  -- ι, then β through `wrapCase`
  have hw' := hw s k'
  rw [hmok] at hw'
  have hstep : E ⊢ Metalean.Expr.recr η s ls l
      (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
      (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) mins
      (fun i => A (Metalean.IndSig.RecrBinder.index i).resolve)
      (A (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve) ⤳
      (E.get η).block.iotaRhs η ls l
        (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
        (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) mins s k' fds recFds := by
    rw [hmaj]; exact WHRed.iota
  rw [Metalean.Inductive.iotaRhs] at hstep
  have hiota := Relation.ReflTransGen.head hstep
    (ctorSat_iota hw' hmoC fsT hlT fds recFds hperm _)
  -- the shape of the minor premise (`IndBlock.recIHs`)
  obtain ⟨motives', mins', hsh', -, hcl⟩ := hIB.recIHs s
  have hinput : (List.ofFn (Cs s)).map (·.numFields) = (List.ofFn fun t => List.ofFn fun c =>
      (ι.ctors t c).nfields + (ι.ctors t c).nrecFields).flatten := by
    rw [ofFn_single hns s, List.flatten_singleton, List.map_ofFn]
    congr 1
    funext c
    exact (hIB.ctor s c).2.2.2.2.2.1
  rw [hinput, hRnp, hRnm, hsh'] at hshape
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hshape)
  have hcl' := hcl s k'
  simp only [hs0, List.take_zero, List.sum_nil, Nat.zero_add, hk', hmi, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hcl'
  obtain ⟨-, hcl'⟩ := hcl'
  have hnr : mi.ihs.length = (ι.ctors s k').nrecFields := by
    have := congrArg List.length hcl'
    simpa using this
  have hz : (ι.ctors s k').nrecFields = 0 := by rw [← hnr, hnoih]; rfl
  refine ⟨_, _, htr₁, hfsT, ?_⟩
  have happs : ∀ {m : Nat} (hm : m = 0) (e : Metalean.Expr ζ lps.length n)
      (f : Fin m → Metalean.Expr ζ lps.length n), e.apps f = e := by
    intro m hm e f; subst hm; rfl
  rw [happs hz] at hiota
  exact hiota

/-- The index arguments of a typed image of a recursor spine are typed. -/
theorem satTr_recr_index_typed {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {os : List (List (List Nat))} {us : List Level} {bs' : List (Metalean.Expr ζ lps.length n)}
    {t T : Metalean.Expr ζ lps.length n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hsat : SatTr E lps (.recr η s os) us bs' t) (ht : E[Γ] ⊢ t : T) (i : Fin (ι.nindices s)) :
    ∀ a, bs'[((Metalean.IndSig.RecrBinder.index (s := s) i).resolve).val]? = some a →
      ∃ A, E[Γ] ⊢ a : A := by
  cases hsat with
  | recrEta => intro a ha; exact (InstPre.appList_inv ht).2 a (List.mem_of_getElem? ha)
  | recrSat mo A rest mins hRL hls hmo hw =>
    obtain ⟨⟨_, hF⟩, -⟩ := InstPre.appList_inv ht
    obtain ⟨-, -, -, -, his, -⟩ := Defeq.recr_typed hE hF
    intro a ha
    rw [List.getElem?_append_left (by
      simpa using ((Metalean.IndSig.RecrBinder.index (s := s) i).resolve).isLt),
      List.getElem?_ofFn] at ha
    simp only [Fin.is_lt, ↓reduceDIte, Option.some.injEq] at ha
    subst ha
    exact ⟨_, his i⟩

section
variable {σ : EvalEnv} {lps : List Name}

/-- `case_recIota_idx`: the case of subject reduction for the recursor ι of a block of one
inductive with indices whose minors have no induction hypotheses, at a major that evaluates to a
constructor. -/
theorem case_recIota_idx (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {maj mj : Expr} {k : Nat}
    {mi : RecMinor} {mk : Expr} {us : List Level} {v : Expr}
    {ps ms mins mvs is iws fs : List Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hnoih : ∀ mi ∈ minors, mi.ihs = [])
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hlm : mins.length = mvs.length)
    (his : is.length = rv.numIndices) (hli : is.length = iws.length)
    (ihmin : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → Sound E B lps m mv)
    (ihidx : ∀ (i : Nat) a w, is[i]? = some a → iws[i]? = some w → Sound E B lps a w)
    (ihmaj : Sound E B lps maj mj) (hcv : CtorValue σ T mj k fs) (hmi : minors[k]? = some mi)
    (hmk : mvs[k]? = some mk)
    (ihb : Sound E B lps (mkAppN mk fs.toArray) v) :
    Sound E B lps (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj]).toArray) v := by
  have hminors := rec_minors_idx henv hsub hcr hall hcT hblk hshape
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, -, -, hBc, hns, rfl⟩ :=
    RecWhred.rec_block henv hsub hcr hall hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  intro t T₀ he ht
  have srefl : ∀ x, Sound E B lps x x := fun _ _ _ he ht => ⟨_, he, ht⟩
  have hall' : List.Forall₂ (fun x y => x = y ∨ Sound E B lps x y)
      (ps ++ ms ++ mins ++ is ++ [maj]) (ps ++ ms ++ mvs ++ iws ++ [mj]) := by
    have h1 : List.Forall₂ (fun x y => x = y ∨ Sound E B lps x y) (ps ++ ms) (ps ++ ms) :=
      List.forall₂_same.2 fun x _ => Or.inl rfl
    refine List.rel_append (List.rel_append (List.rel_append h1 ?_) ?_) (.cons (Or.inr ihmaj) .nil)
    · exact CasesWhred.forall₂_of_getElem? hlm fun i m mv h1 h2 => by
        by_cases h : m = mv
        · exact .inl h
        · exact .inr (ihmin i m mv h1 h2)
    · exact CasesWhred.forall₂_of_getElem? hli fun i a w h1 h2 => by
        by_cases h : a = w
        · exact .inl h
        · exact .inr (ihidx i a w h1 h2)
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  have hs0 : s.val = 0 := by have := s.isLt; omega
  have hlenX : (ps ++ ms ++ mins ++ is ++ [maj]).length = ι.recrEnd s := by
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    simp only [List.length_append, List.length_singleton, hps, hms, hmins, his, hRnp, hRnm, hRmin,
      CasesWhred.fin_sum_eq, hRni]
  have hidx : (ps ++ ms ++ mins ++ is).length = ι.recrEnd s - 1 := by
    simp only [List.length_append, List.length_singleton] at hlenX ⊢; omega
  obtain ⟨-, -, hnm, hmin⟩ := hminors
  obtain ⟨t₂, ht₂, hd₂⟩ := special_congr_eq hE hBc rfl he ht
    (fun hsat' i x y a hx hy ha hne => by
      by_cases hi : i < (ps ++ ms).length
      · have hl : ∀ (l l' : List Expr), i < (ps ++ ms ++ l ++ l').length := fun l l' => by
          simp only [List.length_append] at hi ⊢; omega
        rw [List.getElem?_append_left (hl mins is), List.getElem?_append_left (by
          simp only [List.length_append] at hi ⊢; omega), List.getElem?_append_left hi] at hx
        rw [List.getElem?_append_left (hl mvs iws), List.getElem?_append_left (by
          simp only [List.length_append, ← hlm] at hi ⊢; omega), List.getElem?_append_left hi] at hy
        rw [hx] at hy
        exact absurd (Option.some.inj hy) hne
      · by_cases hi₂ : i < (ps ++ ms ++ mins).length
        · obtain ⟨j, rfl⟩ : ∃ j, i = (ps ++ ms).length + j := ⟨i - (ps ++ ms).length, by omega⟩
          have hj : j < mins.length := by simp only [List.length_append] at hi₂ ⊢; omega
          rw [List.getElem?_append_left (by simp only [List.length_append] at hi₂ ⊢; omega),
            List.getElem?_append_left (by simp only [List.length_append] at hi₂ ⊢; omega),
            List.getElem?_append_right (by simp)] at hx
          rw [List.getElem?_append_left (by simp only [List.length_append, ← hlm] at hi₂ ⊢; omega),
            List.getElem?_append_left (by simp only [List.length_append, ← hlm] at hi₂ ⊢; omega),
            List.getElem?_append_right (by simp)] at hy
          simp only [Nat.add_sub_cancel_left] at hx hy
          obtain ⟨cv, hcv'⟩ : ∃ cv, (List.ofFn (Cs s))[j]? = some cv :=
            ⟨_, List.getElem?_eq_getElem (by rw [← hnm, ← hmins]; exact hj)⟩
          obtain ⟨mi', hmi', -, -⟩ := hmin j cv hcv'
          have hjc : j < ι.nctors s := by
            have : (List.ofFn fun t => ι.nctors t).sum = ι.nctors s := by
              rw [RecWhred.ofFn_single hns s]; simp
            omega
          have hord := RecWhred.orders_identity_at hIB s hns hshape ⟨j, hjc⟩
            (fun mi'' h => by
              rw [hmi'] at h; cases h
              rw [hnoih mi' (List.mem_of_getElem? hmi')]; simp)
          refine RecWhred.satTr_recr_case_typed hE nil_ok hsat' ht s ⟨j, hjc⟩
            (fun mo hmo => ?_) a ?_
          · simp only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.bind_some] at hmo
            simp only [Fin.eta, hjc, ↓reduceDIte, Option.some.injEq] at hmo
            rw [← hmo]
            exact hord
          · have hpos : ((Metalean.IndSig.RecrBinder.case (s := s) s ⟨j, hjc⟩).resolve).val =
                (ps ++ ms).length + j := by
              simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd,
                Fin.val_natAdd, CasesWhred.encodeSigma_val, Metalean.IndSig.motivesEnd,
                List.length_append]
              rw [hps, hms, hRnp, hRnm, hs0, List.take_zero, List.sum_nil]
              omega
            rw [hpos]
            exact ha
        · by_cases hi₃ : i < (ps ++ ms ++ mins ++ is).length
          · obtain ⟨j, rfl⟩ : ∃ j, i = (ps ++ ms ++ mins).length + j :=
              ⟨i - (ps ++ ms ++ mins).length, by omega⟩
            have hj : j < ι.nindices s := by
              simp only [List.length_append] at hi₃; omega
            refine satTr_recr_index_typed hE nil_ok hsat' ht ⟨j, hj⟩ a ?_
            have hpos : ((Metalean.IndSig.RecrBinder.index (s := s) ⟨j, hj⟩).resolve).val =
                (ps ++ ms ++ mins).length + j := by
              simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_natAdd,
                List.length_append]
              rw [hps, hms, hmins, hRnp, hRnm, hRmin, ← CasesWhred.fin_sum_eq]
            rw [hpos]
            exact ha
          · have hi' : i = (ps ++ ms ++ mins ++ is).length := by
              have := (List.getElem?_eq_some_iff.mp hx).1
              simp only [List.length_append, List.length_singleton] at this hi₃ ⊢
              omega
            subst hi'
            exact RecWhred.satTr_recr_major_typed hE nil_ok hsat' ht a (by rw [← hidx]; exact ha))
    hall'
  obtain ⟨a₁, fs₀, ha₁, hfs₀, hred⟩ := recIota_whred_idx henv hsub hcr hall hcT hblk hshape hps hms
    (hlm ▸ hmins) (hli ▸ his) hcv hmi hmk (hnoih mi (List.mem_of_getElem? hmi)) ht₂
  have hd₃ := WHRedS.defeq hE nil_ok hred hd₂.right
  obtain ⟨t₄, ht₄, hred₄⟩ := TrM.apps ha₁ hfs₀
  have hd₄ := WHRedS.defeq hE nil_ok hred₄ hd₃.right
  obtain ⟨t', ht', hd'⟩ := ihb ht₄ hd₄.right
  exact ⟨t', ht', dtrans hE (dtrans hE (dtrans hE hd₂ hd₃) hd₄) hd'⟩

end

section
variable {σ : EvalEnv} {lps : List Name}

/-- The major premise of a recursor spine replaced by its value: the spine's translation is
definitionally equal to a translation of the spine at the value (the major is an argument of the
recursor node, typed by `RecWhred.satTr_recr_major_typed`). -/
theorem recr_major_congr (hE : EnvWF E) {c : Name} {ι : Metalean.IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {os : List (List (List Nat))}
    (hBc : B c = some (.recr η s os)) {us : List Level} {pre : List Expr} {maj mv : Expr}
    (hpre : pre.length = ι.recrEnd s - 1) (ih : Sound E B lps maj mv)
    {t T : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil [] (mkAppN (.const c us) (pre ++ [maj]).toArray) t)
    (ht : E[.nil] ⊢ t : T) :
    ∃ t₂, TrM E B lps .nil [] (mkAppN (.const c us) (pre ++ [mv]).toArray) t₂ ∧
      E[.nil] ⊢ t ≡ t₂ : T := by
  have h1 : List.Forall₂ (fun x y => x = y ∨ Sound E B lps x y) pre pre :=
    List.forall₂_same.2 fun x _ => Or.inl rfl
  have h2 : List.Forall₂ (fun x y => x = y ∨ Sound E B lps x y) [maj] [mv] := .cons (.inr ih) .nil
  have hall' := List.rel_append h1 h2
  refine special_congr_eq hE hBc rfl he ht (fun hsat' i x y a hx hy ha hne => ?_) hall'
  by_cases hi : i < pre.length
  · rw [List.getElem?_append_left hi] at hx hy
    rw [hx] at hy
    exact absurd (Option.some.inj hy) hne
  · have hi' : i = pre.length := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      simp only [List.length_append, List.length_singleton] at this
      omega
    subst hi'
    exact RecWhred.satTr_recr_major_typed hE nil_ok hsat' ht a (by rw [← hpre]; exact ha)

/-- `case_recIota_idx_proof`: the case of subject reduction for the recursor ι of a block of one
`Prop` inductive with indices whose only constructor has no field (`Eq`, `HEq`), at a major that
evaluates to an atom spine (a theorem, an axiom, an opaque proof) whose declared statement is the
type of the constructor at some parameters: proof irrelevance at the statement makes the major
the constructor, then `case_recIota_idx`. As `SrcProof.proofSound` for `casesOn`
(`EraseProof/Source/ProofSound.lean`); Metalean's K-like rule is `WHRed.klike_defeq`. -/
theorem case_recIota_idx_proof (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {maj mv : Expr}
    {mk : Expr} {us vs : List Level} {v st : Expr} {l : Level} {cn : Name} {cv : ConstructorVal}
    {ps ms mins mvs is iws qs : List Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hnoih : ∀ mi ∈ minors, mi.ihs = [])
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hlm : mins.length = mvs.length)
    (his : is.length = rv.numIndices) (hli : is.length = iws.length)
    (hl : casesSortLevel iv us = some l) (hz : EvidentZero l = true) (hcn : iv.ctors = [cn])
    (hcv : findDecl σ.decls cn = some (.ctorInfo cv)) (hnf : cv.numFields = 0)
    (hsp : AtomSpine σ mv) (hst : σ.spineType? mv = some st) (hqs : qs.length = cv.numParams)
    (hpi : piInst qs (Pure.instLevels cv.levelParams vs cv.type) = some st)
    (ihmin : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → Sound E B lps m mv)
    (ihidx : ∀ (i : Nat) a w, is[i]? = some a → iws[i]? = some w → Sound E B lps a w)
    (ihmaj : Sound E B lps maj mv) (hmk : mvs[0]? = some mk)
    (ihb : Sound E B lps mk v) :
    Sound E B lps (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj]).toArray) v := by
  have hP : ∀ {x ci}, findDecl σ.decls x = some ci → findDecl P x = some ci := fun h =>
    SrcDefeq.findDecl_sub hsub h
  obtain ⟨-, -, hnm, hmin⟩ := rec_minors_idx henv hsub hcr hall hcT hblk hshape
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, rfl, hBT, hBc, hns, rfl⟩ :=
    RecWhred.rec_block henv hsub hcr hall hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -, hfd, -, -, -⟩ := hb
  intro t T₀ he ht
  have hmemI : ConstantInfo.inductInfo (Is s) ∈ IndBlock.decls Is Cs Rs := by
    simp [IndBlock.decls, List.mem_ofFn]
  have hmemC : ∀ k, ConstantInfo.ctorInfo (Cs s k) ∈ IndBlock.decls Is Cs Rs := fun k => by
    simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
    exact .inl (.inr ⟨_, ⟨s, rfl⟩, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)
  obtain ⟨-, hlpI, -, hInp, hIni, hIctors, -, -⟩ := hIB.ind s
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  have hn1 : ι.nctors s = 1 := by
    have := congrArg List.length (hIctors.symm.trans hcn); simpa using this
  obtain ⟨k0, hk0⟩ : ∃ k0 : Fin (ι.nctors s), k0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hcn0 : (Cs s k0).name = cn := by
    have h := congrArg (fun l => l[0]?) (hIctors.symm.trans hcn)
    simp only [List.getElem?_ofFn, List.getElem?_cons_zero] at h
    obtain ⟨_, h⟩ := by simpa using h
    rw [show k0 = ⟨0, by omega⟩ from Fin.ext hk0]
    exact h
  have hcvs : cv = Cs s k0 := by
    have h1 := hP hcv
    have hfdC : findDecl P (Cs s k0).name = some (.ctorInfo (Cs s k0)) := hfd _ (hmemC k0)
    rw [← hcn0, hfdC] at h1
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at h1
    exact h1.symm
  subst hcvs
  obtain ⟨-, hlpC, hindC, hcidx, hnpC, hnfC, -, -⟩ := hIB.ctor s k0
  have hnf0 : (ι.ctors s k0).nfields = 0 := by omega
  have hnr0 : (ι.ctors s k0).nrecFields = 0 := by omega
  -- the spine at the major's value, and its recursor node
  have hlenX : (ps ++ ms ++ mins ++ is ++ [mv]).length = ι.recrEnd s := by
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    simp only [List.length_append, List.length_singleton, hps, hms, hmins, his, hRnp, hRnm, hRmin,
      CasesWhred.fin_sum_eq, hRni]
  obtain ⟨t₂, ht₂, hd2⟩ := recr_major_congr hE hBc
    (by simp only [List.length_append, List.length_singleton] at hlenX ⊢; omega) ihmaj he ht
  obtain ⟨L, l', mo, A, mins', hA, -, -, rfl, us', hRL, hLs⟩ :=
    CasesWhred.trM_recr_inv hBc hlenX ht₂
  have hR := hd2.right
  obtain ⟨-, hps₀, -, -, his₀, hmaj⟩ := Metalean.Defeq.recr_typed hE hR
  have hind := Metalean.Defeq.indDF hps₀ his₀
  obtain ⟨mv₀, hmv₀, hmvtr⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
  have hlast : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
      (ps ++ ms ++ mins ++ is).length := by
    show ι.recrEnd s - 1 = _
    simp only [List.length_append, List.length_singleton] at hlenX ⊢; omega
  rw [hlast, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hmv₀
  cases hmv₀
  -- the sort of the inductive at the recursor's levels is `Prop`
  have hk : ι.nlevels = (Is s).levelParams.length := by rw [hlpI]; exact hIB.levels.symm
  obtain ⟨hus'len, hus'get⟩ := TrLevels_get hLs
  have hdrop : us.drop (us.length - (Is s).levelParams.length) = us' := by
    rcases hRL with ⟨-, u, rfl, -⟩ | ⟨-, rfl, -⟩
    · simp only [List.length_cons]
      rw [show us'.length + 1 - (Is s).levelParams.length = 1 by omega]
      rfl
    · rw [show us'.length - (Is s).levelParams.length = 0 by omega]
      rfl
  have hdropTr : TrLevels lps (us.drop (us.length - (Is s).levelParams.length))
      (Is s).levelParams.length = some (fun i => L (i.cast hk.symm)) := by
    rw [hdrop]
    exact SrcProof.trLevels_of_get (by omega) fun i => by
      have := hus'get (i.cast hk.symm)
      simpa using this
  have hlevel : TrLevel lps l = some ((E.get η).block.level{L}) := by
    simp only [casesSortLevel, Option.map_eq_some_iff] at hl
    obtain ⟨⟨k₀, u⟩, har, rfl⟩ := hl
    obtain ⟨a, hk', ha, -, hlv⟩ := SrcProof.ind_level henv hE (hfd _ hmemI) hBT har
    rw [hlv, TrLevel_instLevel hdropTr ha]
  rw [SrcProof.evidentZero_tr hz hlevel] at hind
  -- the major's statement: the inductive applied to the parameters `qs`
  obtain ⟨Y, hY, hPY⟩ := SrcProof.spine_type_tr henv hE hsub hsp hst hmvtr hmaj
    (Metalean.IsType.typeEq ⟨_, hind⟩)
  obtain ⟨body, idx, hpeel, hidx, hbody⟩ := hIB.ctorType s k0
  rw [hnf, Nat.add_zero] at hpeel
  rw [hnf] at hbody
  subst hlpC
  obtain ⟨idx', hidx', rfl⟩ := SrcProof.ctor_statement hpeel hidx (hqs.trans hnpC) hbody hpi
  obtain ⟨args', hlenA, hargsA, hsatY⟩ := TrM.special_inv hBT rfl hY
  cases hsatY with
  | indEta _ hlt => exfalso; simp at hlenA; omega
  | @indSat _ _ _ _ Ly ps' is' rest hlsY =>
  have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simp at hlenA; omega)
  subst hrest
  have hpsTr : List.Forall₂ (TrM E B lps .nil []) qs (List.ofFn ps') := by
    refine CasesWhred.forall₂_of_getElem? (by simp; omega) fun j x y h1 h2 => ?_
    have hj : j < qs.length := (List.getElem?_eq_some_iff.mp h1).1
    refine hargsA j x y ?_ ?_
    · rw [List.getElem?_append_left hj]; exact h1
    · rw [List.append_nil, List.getElem?_append_left (by simp; omega)]; exact h2
  obtain ⟨_, hYs⟩ := hPY.right
  have hYs' : E[.nil] ⊢ Metalean.Expr.ind η s _ ps' is' : _ := hYs
  have hps' := (Metalean.Defeq.ind_typed hE hYs').1
  -- the constructor applied to the parameters translates to a proof of the same proposition
  obtain ⟨ι', η', s', k', order, hBcn, hcidx', -, -, -, hBind⟩ :=
    ProgEnv.lookup_ctor henv (hP hcv)
  rw [hindC, hBT] at hBind
  cases hBind
  obtain rfl : k0 = k' := Fin.ext (by omega)
  have hnd : (Cs s k0).levelParams.Nodup := henv.levelParams_nodup (findDecl_eq_some (hP hcv)).1
  have hk2 : ι.nlevels = (Cs s k0).levelParams.length := hIB.levels.symm
  obtain ⟨ls', hus, hls'⟩ := SrcDefeq.trLevels_cast hlsY hk2
  obtain ⟨Tc, tc, hTc₀, htc₀, htcT₀⟩ : ∃ Tc tc : Metalean.Expr ζ (Cs s k0).levelParams.length 0,
      TrM E B (Cs s k0).levelParams .nil [] (Cs s k0).type Tc ∧
      TrM E B (Cs s k0).levelParams .nil []
        (mkAppN (.const cn ((Cs s k0).levelParams.map .param)) ([] : List Expr).toArray) tc ∧
      E[.nil] ⊢ tc : Tc := by
    obtain ⟨_, _, Tc, tc, h1, h2, h3⟩ := henv.lookup hE (hP hcv)
    exact ⟨Tc, tc, h1, by rw [← hcn0]; exact h2, h3⟩
  have hhead : TrM E B lps .nil [] (.const cn (((Cs s k0).levelParams.map .param).map
      (Pure.instLevel (Cs s k0).levelParams vs))) (Metalean.Expr.instL ls' tc) := by
    have h : TrM E B lps .nil [] (Pure.instLevels (Cs s k0).levelParams
        (((Cs s k0).levelParams.map .param).map (Pure.instLevel (Cs s k0).levelParams vs))
        (.const cn ((Cs s k0).levelParams.map .param))) (Metalean.Expr.instL ls' tc) :=
      TrM.instLevels hus htc₀
    simp only [Pure.instLevels] at h
    rwa [params_instLevel hnd (by simp)] at h
  obtain ⟨c', hc'tr, hc'red⟩ := TrM.apps hhead hpsTr
  have htcT' := Metalean.Defeq.instLevel (ℓ := (Cs s k0).levelParams.length) ls' htcT₀
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, E[.nil] ⊢ (Metalean.Expr.instL ls' tc).appList (List.ofFn ps') : T₁ := by
    obtain ⟨as₁, hlen₁, -, hsat₁⟩ := TrM.special_inv hBcn rfl htc₀
    cases hsat₁ with
    | ctorSat ps₀' fs rest₀ fds recFds hls₀ hfs _ _ =>
      have hnp0 : ι.nparams = 0 := by simp at hlen₁; omega
      have hofn : List.ofFn ps' = [] := by simp [hnp0]
      rw [hofn]
      exact ⟨_, htcT'⟩
    | @ctorEta _ _ _ _ _ _ _ ls₀ t₀ hls₀ _ hct =>
      obtain rfl : as₁ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen₁.symm)
      obtain ⟨hk₀, hls₀'⟩ := SrcDefeq.trLevels_params_nodup hnd hls₀
      have hct' := ctorTerm_instL _ _ _ _ _ _ ls' hct
      have hlseq : ls₀{ls'} = Ly := by
        funext i
        show (ls₀ i){ls'} = Ly i
        rw [hls₀' i]
        show ls' (Fin.cast _ i) = Ly i
        rw [hls']
        rfl
      rw [hlseq] at hct'
      exact SrcProof.ctorTerm_apps_typed hct' htcT' hnf0 hnr0 ps' hps'
  have hpi' := hpi
  rw [← SrcProof.instLevels_params_comp] at hpi'
  obtain ⟨_, hreg⟩ := htcT'.regular
  obtain ⟨Y'', hY'', hTY''⟩ := SrcDefeq.piInst_tr hE henv.metaOrderOK qs
    (TrM.instLevels hus hTc₀) htcT' (Metalean.IsType.typeEq ⟨_, hreg⟩) hpsTr hT₁ hpi'
  have hc'T : E[.nil] ⊢ c' : T₁ := (WHRedS.defeq hE SrcDefeq.nil_ok hc'red hT₁).right
  have hYY : E[.nil] ⊢ Y'' ≡ _ typ := SrcProof.trM_typeEq hE hY'' hY hTY''.right hPY.right
  have hc'P := ((hTY''.trans hYY).trans hPY.symm).conv hc'T
  -- proof irrelevance at the major's type
  have hSound : Sound E B lps maj (mkAppN (.const cn (((Cs s k0).levelParams.map .param).map
      (Pure.instLevel (Cs s k0).levelParams vs))) qs.toArray) := by
    intro x X hx hxX
    obtain ⟨y, hy, hxy⟩ := ihmaj hx hxX
    have hymv : E[.nil] ⊢ y ≡ _ : X := DCong.defeq₂ hE (hy.dcong hmvtr (LocCong.refl []))
      SrcDefeq.nil_ok SrcDefeq.nil_ok (DCong.CtxConv.refl SrcDefeq.nil_ok) ⟨_, hmaj⟩ hxy.right
    have hXP := Defeq.uniqTy hE SrcDefeq.nil_ok hymv.right hmaj
    have hirr := Metalean.Defeq.proofIrrel hind hmaj hc'P
    exact ⟨c', hc'tr, hxy.trans (hymv.trans (hXP.symm.conv hirr))⟩
  have hcvv : CtorValue σ (Is s).name (mkAppN (.const cn (((Cs s k0).levelParams.map .param).map
      (Pure.instLevel (Cs s k0).levelParams vs))) qs.toArray) 0 [] :=
    ⟨cn, _, Cs s k0, qs, hcv, hindC, by rw [hcidx, hk0], hqs, by simp [hnf],
      by rw [List.append_nil]⟩
  obtain ⟨mi0, hmi0, -⟩ : ∃ mi, minors[0]? = some mi ∧ True := by
    obtain ⟨cv0, hcv0⟩ : ∃ cv0, (List.ofFn (Cs s))[0]? = some cv0 :=
      ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
    obtain ⟨mi, hmi, -⟩ := hmin 0 cv0 hcv0
    exact ⟨mi, hmi, trivial⟩
  have ihb' : Sound E B lps (mkAppN mk ([] : List Expr).toArray) v := ihb
  exact case_recIota_idx henv hE hsub hcr hall hcT hblk hshape hnoih hps hms hmins hlm his hli
    ihmin ihidx hSound hcvv hmi0 hmk ihb' he ht

end


end EraseProof.RecIdx
