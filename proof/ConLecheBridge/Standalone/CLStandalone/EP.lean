import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import MetaleanExt.Compat.Typing.TypeEq
import MetaleanExt.Compat.Typing.Inversion
import MetaleanExt.Compat.Frontend.Translate
import MetaleanExt.Compat.Frontend.Rename
import MetaleanExt.Compat.Metatheory.Injectivity
import MetaleanExt.Compat.Metatheory.SubjectReduction
import MetaleanExt.Compat.Metatheory.Unique
import MetaleanExt.Compat.Semantics.Inversion
import Metalean.Syntax.Reduction
import Metalean.Syntax.Structure
import Metalean.Syntax.Structure.Projection
import Metalean.Syntax.Substitution
import Metalean.Typing.Defs
import Metalean.Typing.Env
import Metalean.Typing.InstLevel
import Metalean.Typing.Inversion
import Metalean.Typing.Substitution
import Metalean.Typing.TypeEq
import CLStandalone.Carve.EP

/-!
# Metalean lemmas about constructor and inductive terms

This module declares nothing of its own. It imports `CLStandalone.Carve.EP`, which proves lemmas
about Metalean's syntax, typing and front end (`Metalean.Frontend.ctorTerm`, `indTerm`,
instantiation and weakening of the environment).
-/
