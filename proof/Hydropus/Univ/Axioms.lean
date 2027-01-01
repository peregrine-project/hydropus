import Hydropus.Univ.EndTheorems
import Hydropus.Univ.Compiler
import Hydropus.Univ.RealCode

/-! # The axioms of the theorems with a chain of universes of sets: those of Lean only -/

/-- info: 'SetUniverses.infiniteChain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SetUniverses.infiniteChain_iff

/-- info: 'SetUniverses.eightChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SetUniverses.eightChain

/-- info: 'Hydropus.Univ.compile_correct_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.compile_correct_total

/-- info: 'Hydropus.Univ.compile_correct_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.compile_correct_num

/-- info: 'Hydropus.Univ.compile_correct_compiler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.compile_correct_compiler

/-- info: 'Hydropus.Univ.code_of_runs_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.Univ.code_of_runs_word

/-- info: 'SetUniverses.code_of_runsD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SetUniverses.code_of_runsD

/-- info: 'SetUniverses.code_of_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SetUniverses.code_of_realizes
