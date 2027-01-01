import Middle.Inline.Arr.Runs
import Middle.Inline.Arr.RunsGram

/-! The programs of `RunsGram.lean` in the front `.compiler`: the premises of the theorem, the value and the freed objects. Not here: `str7`
(`toString` of a number makes a table of 128 strings, which VeIR's interpreter runs for minutes) and `str11` (`splitOn`). -/

open PrimGram

prim_ok nest structs words bools funs opts arrB inStruct inList mat toL ofL mkA dataB
prim_ok mapA forA forR popA swapA appA modA revA filA eqA
prim_ok strL strB strA strE strP strM chr str1 str2 str3 str4 str5
prim_ok str6 str8 str9 str10 str13
