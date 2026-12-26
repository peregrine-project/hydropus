; by hand: the result of a comparison is an argument of Nat.add, at an object type and at u8; the value is 7
(impure_program "main"
 (decls
  (decl "id8" ((1 u8)) u8 (ret 1))
  (decl "main" () tobj
   (let 1 tobj (lit_nat 1)
   (let 2 tobj (fap "Nat.beq" ((var 1) (var 1)))
   (let 3 u8 (fap "id8" ((var 2)))
   (let 4 u8 (lit_u8 5)
   (let 5 tobj (fap "Nat.add" ((var 2) (var 3)))
   (let 6 tobj (fap "Nat.add" ((var 5) (var 4)))
   (ret 6)))))))))
 (externs)
 (inductives)
 (expected (num 7)))
