import CLAccept.Levels
import CLAccept.TransLemmas
import CLAccept.Carve.LevelInst

/-!
# Level instantiation

`instantiateLevelParams lps₀ us` (con-leche) is Metalean's level instantiation `{ls}` of the
translation, where `ls` translates `us` (`TrX.instL`). Used to install a definition: the checker
reads a constant at levels `us` by instantiating its stored type and value.
-/
