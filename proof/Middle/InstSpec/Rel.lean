import Middle.InstSpec.Spec
import Middle.InstSpec.Iota
import Middle.Peregrine.PEval

/-!
# The relation of partial evaluation and call redirection (Peregrine's `ESpecRel`)

A port of `G`, `Gs`, `Gv` of peregrine-tool `theories/erasure/ESpecRel.v` (`:42`) to `LBTerm`
(the names after `Reference:` are Peregrine's):
`G lenv lenv' t u` holds when `u` is obtained from `t` (a term of `lenv`, `u` of `lenv'`) by

* β with an arbitrary argument (`Gs.beta`, the substitution with lifting `Middle.subst`), ζ with an
  arbitrary bound term (`Gs.zeta`, D5), ι on
  a constructor application with arbitrary arguments (`Gs.iota`), the projection of a constructor
  application (`Gs.projIota`, D4), the unfolding of an applied fixpoint of principal argument `0`
  (`Gs.fixUnfold`, D2);
* the unfolding of a constant of `lenv` (`Gs.unfold`) or the folding of a term into a constant of
  `lenv'` whose body it is related to (`G.fold`);
* the replacement of a closed value by a closed term that evaluates to a related value
  (`G.val`).

`Gv` is the induced relation on values. Lists, branches and fixpoint bodies are mutual relations
(`GL`, `GB`, `GD`, `GvL`; Peregrine's `Forall2`, `brs_rel`, `fix_rel`). Here: the relation,
reflexivity, `mkApps`, closedness (`G.closedn`, Peregrine's `G_closed`) and the closed substitution
of related terms (`G.csubst`, Peregrine's `G_subst` for closed substitutions).
-/

open Lean EraseProof

namespace Middle.InstSpec

/-- The target-side rewrites of generalised iota: a case or a projection rewritten by its
scrutinee (a constructor application, a let, a case), each evaluating to whatever the rewritten
term evaluates to (`crw_eval`). Reference: `crw` (`ELboxOptsSim.v:138`); the projection rules
`projApp`, `projLet`, `projCase` (D4); `crw_iota` (block constructors) has no instance on the route
(D1). -/
inductive CRW : LBTerm → LBTerm → Prop
  | iotaApp {ip : InductiveId × Nat} {ind : InductiveId} {c : Nat} {args : List LBTerm}
      {brs : List (List BinderName × LBTerm)} {br : List BinderName × LBTerm} :
      brs[c]? = some br → args.length = ip.2 + br.1.length →
      CRW (.case ip (mkApps (.construct ind c []) args) brs)
        (bindLets 0 br.1.reverse (args.drop ip.2) br.2)
  | caseLet {ip : InductiveId × Nat} {z : BinderName} {v b : LBTerm}
      {brs : List (List BinderName × LBTerm)} :
      CRW (.case ip (.letIn z v b) brs) (.letIn z v (.case ip b (liftBrs 1 brs)))
  | caseCase {ip ip1 : InductiveId × Nat} {d : LBTerm} {brs1 brs : List (List BinderName × LBTerm)} :
      CRW (.case ip (.case ip1 d brs1) brs) (.case ip1 d (pushCase ip brs brs1))
  | projApp {p : ProjectionInfo} {ind : InductiveId} {args : List LBTerm} :
      p.fieldIdx < (args.drop p.paramCount).length →
      CRW (.proj p (mkApps (.construct ind 0 []) args))
        (bindLets 0 (fieldNames (args.drop p.paramCount).length) (args.drop p.paramCount)
          (.bvar ((args.drop p.paramCount).length - 1 - p.fieldIdx)))
  | projLet {p : ProjectionInfo} {z : BinderName} {v b : LBTerm} :
      CRW (.proj p (.letIn z v b)) (.letIn z v (.proj p b))
  | projCase {p : ProjectionInfo} {ip1 : InductiveId × Nat} {d : LBTerm}
      {brs1 : List (List BinderName × LBTerm)} :
      CRW (.proj p (.case ip1 d brs1)) (.case ip1 d (pushProj p brs1))

mutual
/-- The structural part. Reference: `Gs` (`ESpecRel.v:42`). -/
inductive Gs (lenv lenv' : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : Gs lenv lenv' .box .box
  | bvar (n : Nat) : Gs lenv lenv' (.bvar n) (.bvar n)
  | fvar (x : FVarId) : Gs lenv lenv' (.fvar x) (.fvar x)
  | const (kn : Kername) : Gs lenv lenv' (.const kn) (.const kn)
  | lambda {na : BinderName} {b b' : LBTerm} : G lenv lenv' b b' →
      Gs lenv lenv' (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {v v' b b' : LBTerm} : G lenv lenv' v v' → G lenv lenv' b b' →
      Gs lenv lenv' (.letIn na v b) (.letIn na v' b')
  | app {f f' a a' : LBTerm} : G lenv lenv' f f' → G lenv lenv' a a' →
      Gs lenv lenv' (.app f a) (.app f' a')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {brs brs' : List (List BinderName × LBTerm)} :
      G lenv lenv' d d' → GB lenv lenv' brs brs' → Gs lenv lenv' (.case ip d brs) (.case ip d' brs')
  | proj {p : ProjectionInfo} {u u' : LBTerm} : G lenv lenv' u u' →
      Gs lenv lenv' (.proj p u) (.proj p u')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : GD lenv lenv' ds ds' →
      Gs lenv lenv' (.fix ds i) (.fix ds' i)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : GL lenv lenv' as as' →
      Gs lenv lenv' (.construct i c as) (.construct i c as')
  | prim (p : PrimVal) : Gs lenv lenv' (.prim p) (.prim p)
  /-- Unfolding a source constant. Reference: `Gs_unfold`. -/
  | unfold {c : Kername} {cb : ConstantBody} {b u : LBTerm} : lookupConst lenv c = some cb →
      cb.cst_body = some b → closedn 0 u = true → G lenv lenv' b u → Gs lenv lenv' (.const c) u
  /-- β with an arbitrary argument. Reference: `Gs_beta`. -/
  | beta {f a : LBTerm} {na : BinderName} {b' a' : LBTerm} : G lenv lenv' f (.lambda na b') →
      G lenv lenv' a a' → Gs lenv lenv' (.app f a) (Middle.subst a' 0 b')
  /-- ζ with an arbitrary bound term: the let analogue of `beta` (D5). -/
  | zeta {na : BinderName} {v b v' b' : LBTerm} : G lenv lenv' v v' → G lenv lenv' b b' →
      Gs lenv lenv' (.letIn na v b) (Middle.subst v' 0 b')
  /-- Unfolding an applied fixpoint of principal argument `0` (D2). Reference: `Gs_fix_unfold`. -/
  | fixUnfold {f a : LBTerm} {mfix' : List (@FixDef LBTerm)} {idx : Nat} {fn' a' : LBTerm} :
      G lenv lenv' f (.fix mfix' idx) → closedn 0 (.fix mfix' idx) = true →
      cunfoldFix mfix' idx = some (0, fn') → G lenv lenv' a a' →
      Gs lenv lenv' (.app f a) (.app fn' a')
  /-- ι on a constructor application with arbitrary arguments (D1). Reference: `Gs_iota`. -/
  | iota {ind : InductiveId} {npar : Nat} {d : LBTerm} {brs : List (List BinderName × LBTerm)}
      {i : InductiveId} {c : Nat} {cargs' : List LBTerm} {brs' : List (List BinderName × LBTerm)}
      {br' : List BinderName × LBTerm} : G lenv lenv' d (mkApps (.construct i c []) cargs') →
      GB lenv lenv' brs brs' → brs'[c]? = some br' → (cargs'.drop npar).length = br'.1.length →
      Gs lenv lenv' (.case (ind, npar) d brs) (substArgs (cargs'.drop npar) br'.2)
  /-- The projection of a constructor application (D4). -/
  | projIota {p : ProjectionInfo} {d : LBTerm} {i : InductiveId} {cargs' : List LBTerm}
      {a' : LBTerm} : G lenv lenv' d (mkApps (.construct i 0 []) cargs') →
      cargs'[p.paramCount + p.fieldIdx]? = some a' → Gs lenv lenv' (.proj p d) a'
  /-- Generalised iota: a target-side rewrite of the related case, as a rule of the relation.
  Reference: Peregrine's `Rh_case_tgt` (`ELboxOptsSim.v:373`). -/
  | crw {ip : InductiveId × Nat} {d d' : LBTerm} {brs brs' : List (List BinderName × LBTerm)}
      {u : LBTerm} : G lenv lenv' d d' → GB lenv lenv' brs brs' → CRW (.case ip d' brs') u →
      Gs lenv lenv' (.case ip d brs) u
  /-- Generalised iota on a projection (D4). -/
  | crwP {p : ProjectionInfo} {d d' u : LBTerm} : G lenv lenv' d d' → CRW (.proj p d') u →
      Gs lenv lenv' (.proj p d) u
/-- Reference: `G` (`ESpecRel.v:88`). -/
inductive G (lenv lenv' : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | s {t u : LBTerm} : Gs lenv lenv' t u → G lenv lenv' t u
  /-- Folding into a target constant. Reference: `G_fold`. -/
  | fold {fn : Kername} {cb' : ConstantBody} {b' t : LBTerm} : lookupConst lenv' fn = some cb' →
      cb'.cst_body = some b' → closedn 0 t = true → G lenv lenv' t b' → G lenv lenv' t (.const fn)
  /-- A closed value against a closed term evaluating to a related value. Reference: `G_val`. -/
  | val {va a' va' : LBTerm} : closedn 0 va = true → closedn 0 a' = true →
      LBEval defaultFlags lenv va va → LBEval defaultFlags lenv' a' va' → Gv lenv lenv' va va' →
      G lenv lenv' va a'
/-- The relation on values. Reference: `Gv` (`ESpecRel.v:98`). -/
inductive Gv (lenv lenv' : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : Gv lenv lenv' .box .box
  | lambda {na : BinderName} {b b' : LBTerm} : G lenv lenv' b b' →
      Gv lenv lenv' (.lambda na b) (.lambda na b')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : GD lenv lenv' ds ds' →
      Gv lenv lenv' (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : Gv lenv lenv' (.prim p) (.prim p)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : GvL lenv lenv' as as' →
      Gv lenv lenv' (.construct i c as) (.construct i c as')
  | app {f f' a a' : LBTerm} : Gv lenv lenv' f f' → Gv lenv lenv' a a' →
      Gv lenv lenv' (.app f a) (.app f' a')
/-- `G` on argument lists (`Forall2 G`). -/
inductive GL (lenv lenv' : GlobalDeclarations) : List LBTerm → List LBTerm → Prop
  | nil : GL lenv lenv' [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : G lenv lenv' a a' → GL lenv lenv' as as' →
      GL lenv lenv' (a :: as) (a' :: as')
/-- `G` on case branches (`brs_rel G`). -/
inductive GB (lenv lenv' : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : GB lenv lenv' [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      G lenv lenv' b b' → GB lenv lenv' bs bs' → GB lenv lenv' ((ns, b) :: bs) ((ns, b') :: bs')
/-- `G` on fixpoint bodies (`fix_rel G`). -/
inductive GD (lenv lenv' : GlobalDeclarations) : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : GD lenv lenv' [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      G lenv lenv' b b' → GD lenv lenv' ds ds' → GD lenv lenv' (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
/-- `Gv` on argument lists. -/
inductive GvL (lenv lenv' : GlobalDeclarations) : List LBTerm → List LBTerm → Prop
  | nil : GvL lenv lenv' [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : Gv lenv lenv' a a' → GvL lenv lenv' as as' →
      GvL lenv lenv' (a :: as) (a' :: as')
end

variable {lenv lenv' : GlobalDeclarations}

/-! ## Values, reflexivity, applications -/

mutual
/-- Reference: `Gv_G`. -/
theorem Gv.toG : ∀ {v v' : LBTerm}, Gv lenv lenv' v v' → G lenv lenv' v v'
  | _, _, .box => .s .box
  | _, _, .lambda h => .s (.lambda h)
  | _, _, .fix h => .s (.fix h)
  | _, _, .prim p => .s (.prim p)
  | _, _, .construct h => .s (.construct (GvL.toGL h))
  | _, _, .app hf ha => .s (.app (Gv.toG hf) (Gv.toG ha))
theorem GvL.toGL : ∀ {as as' : List LBTerm}, GvL lenv lenv' as as' → GL lenv lenv' as as'
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (Gv.toG h) (GvL.toGL hs)
end

mutual
/-- Reference: `G_refl`. -/
theorem G.refl : ∀ t : LBTerm, G lenv lenv' t t
  | .box => .s .box
  | .bvar n => .s (.bvar n)
  | .fvar x => .s (.fvar x)
  | .lambda _ b => .s (.lambda (G.refl b))
  | .letIn _ b c => .s (.letIn (G.refl b) (G.refl c))
  | .app f a => .s (.app (G.refl f) (G.refl a))
  | .const kn => .s (.const kn)
  | .construct _ _ as => .s (.construct (GL.refl as))
  | .case _ d bs => .s (.case (G.refl d) (GB.refl bs))
  | .proj _ d => .s (.proj (G.refl d))
  | .fix ds _ => .s (.fix (GD.refl ds))
  | .prim p => .s (.prim p)
theorem GL.refl : ∀ as : List LBTerm, GL lenv lenv' as as
  | [] => .nil
  | a :: as => .cons (G.refl a) (GL.refl as)
theorem GB.refl : ∀ bs : List (List BinderName × LBTerm), GB lenv lenv' bs bs
  | [] => .nil
  | (_, b) :: bs => .cons (G.refl b) (GB.refl bs)
theorem GD.refl : ∀ ds : List (@FixDef LBTerm), GD lenv lenv' ds ds
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (G.refl b) (GD.refl ds)
end

/-- Reference: `G_mkApps`. -/
theorem G.mkApps : ∀ {as as' : List LBTerm}, GL lenv lenv' as as' → ∀ {f f' : LBTerm},
    G lenv lenv' f f' → G lenv lenv' (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | _, _, .nil, _, _, h => h
  | _, _, .cons ha hs, _, _, h => G.mkApps hs (.s (.app h ha))

theorem Gv.mkApps : ∀ {as as' : List LBTerm}, GvL lenv lenv' as as' → ∀ {f f' : LBTerm},
    Gv lenv lenv' f f' → Gv lenv lenv' (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | _, _, .nil, _, _, h => h
  | _, _, .cons ha hs, _, _, h => Gv.mkApps hs (.app h ha)

theorem GL.length : ∀ {as as' : List LBTerm}, GL lenv lenv' as as' → as.length = as'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [GL.length h]

theorem GvL.length : ∀ {as as' : List LBTerm}, GvL lenv lenv' as as' → as.length = as'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [GvL.length h]

theorem GD.length : ∀ {ds ds' : List (@FixDef LBTerm)}, GD lenv lenv' ds ds' →
    ds.length = ds'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [GD.length h]

theorem GL.get : ∀ {as as' : List LBTerm}, GL lenv lenv' as as' → ∀ {i : Nat} {a : LBTerm},
    as[i]? = some a → ∃ a', as'[i]? = some a' ∧ G lenv lenv' a a'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by simpa using GL.get hs (i := i) (by simpa using h)

theorem GL.get' : ∀ {as as' : List LBTerm}, GL lenv lenv' as as' → ∀ {i : Nat} {a' : LBTerm},
    as'[i]? = some a' → ∃ a, as[i]? = some a ∧ G lenv lenv' a a'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by simpa using GL.get' hs (i := i) (by simpa using h)

theorem GvL.get : ∀ {as as' : List LBTerm}, GvL lenv lenv' as as' → ∀ {i : Nat} {a : LBTerm},
    as[i]? = some a → ∃ a', as'[i]? = some a' ∧ Gv lenv lenv' a a'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by simpa using GvL.get hs (i := i) (by simpa using h)

theorem GB.get : ∀ {bs bs' : List (List BinderName × LBTerm)}, GB lenv lenv' bs bs' →
    ∀ {i : Nat} {br : List BinderName × LBTerm}, bs[i]? = some br →
      ∃ b', bs'[i]? = some (br.1, b') ∧ G lenv lenv' br.2 b'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hb _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, hb⟩
  | _, _, .cons _ hs, i + 1, _, h => by simpa using GB.get hs (i := i) (by simpa using h)

theorem GB.get' : ∀ {bs bs' : List (List BinderName × LBTerm)}, GB lenv lenv' bs bs' →
    ∀ {i : Nat} {br' : List BinderName × LBTerm}, bs'[i]? = some br' →
      ∃ b, bs[i]? = some (br'.1, b) ∧ G lenv lenv' b br'.2
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hb _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, hb⟩
  | _, _, .cons _ hs, i + 1, _, h => by simpa using GB.get' hs (i := i) (by simpa using h)

theorem GL.append : ∀ {as as' bs bs' : List LBTerm}, GL lenv lenv' as as' →
    GL lenv lenv' bs bs' → GL lenv lenv' (as ++ bs) (as' ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons ha hs, h => .cons ha (GL.append hs h)

theorem GvL.append : ∀ {as as' bs bs' : List LBTerm}, GvL lenv lenv' as as' →
    GvL lenv lenv' bs bs' → GvL lenv lenv' (as ++ bs) (as' ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons ha hs, h => .cons ha (GvL.append hs h)

theorem GL.drop : ∀ {as as' : List LBTerm}, GL lenv lenv' as as' → ∀ n : Nat,
    GL lenv lenv' (as.drop n) (as'.drop n)
  | _, _, .nil, _ => by simpa using GL.nil
  | _, _, .cons _ _, 0 => by simpa using GL.cons ‹_› ‹_›
  | _, _, .cons _ hs, n + 1 => by simpa using GL.drop hs n

theorem GvL.drop : ∀ {as as' : List LBTerm}, GvL lenv lenv' as as' → ∀ n : Nat,
    GvL lenv lenv' (as.drop n) (as'.drop n)
  | _, _, .nil, _ => by simpa using GvL.nil
  | _, _, .cons _ _, 0 => by simpa using GvL.cons ‹_› ‹_›
  | _, _, .cons _ hs, n + 1 => by simpa using GvL.drop hs n

end Middle.InstSpec
