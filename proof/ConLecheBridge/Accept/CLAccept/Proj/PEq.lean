import CLAccept.TransLemmas
import MetaleanExt.Compat.Typing.TypeEq
import MetaleanExt.Compat.Typing.Inversion
import Metalean.Typing.Structure
import MetaleanExt.Compat.Metatheory.SubjectReduction
import CLAccept.Carve.Proj.PEq

/-!
# The translation up to the levels and parameters of projections

This module declares nothing of its own. It imports `CLAccept.Carve.Proj.PEq`: two translations of
one term are related by `PEq` (equal up to the levels and parameters of their projection terms,
`TrX.peq`), and two typed `PEq`-related terms are definitionally equal (`PEq.defeq`).
-/
