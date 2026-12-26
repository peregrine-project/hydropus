import E2E.AddTwoOne

/-!
# The model functions of `add 2 1` as a literal

`litA` is the list of functions of the emitter's model with closures for `add 2 1` (`fns2`: the
emitted declarations and companions), printed by `repr`. That the emitter yields it is
checked by evaluation at the end of the file.
-/

open Lean PureVeir.Compiler PureVeir.Proof

namespace E2E.RunAdd

/-- `passB.lam.2` -/
def fA0 : MFunc :=
  { name := "passB.lam.2",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[],
                 term := MTerm.ret ("x0", MTy.ptr) }] }

/-- `passB.lam.5` -/
def fA1 : MFunc :=
  { name := "passB.lam.5",
    params := [MTy.ptr, MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr), ("x1", MTy.ptr)],
                 ops := #[MOp.call
                            "v2"
                            (MTy.ptr)
                            "pg_apply_1"
                            ([("x0", MTy.ptr), ("x1", MTy.ptr)]),
                          MOp.const "c3" (MTy.i 64) 16,
                          MOp.call
                            "o4"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c3", MTy.i 64)]),
                          MOp.const
                            "c5"
                            (MTy.i 64)
                            72339069014638592,
                          MOp.store "c5" (MTy.i 64) "o4",
                          MOp.gep "a6" "o4" 8,
                          MOp.store "v2" (MTy.ptr) "a6"],
                 term := MTerm.ret ("o4", MTy.ptr) }] }

/-- `passB.lam.4` -/
def fA2 : MFunc :=
  { name := "passB.lam.4",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[MOp.const "c1" (MTy.i 64) 32,
                          MOp.call
                            "o2"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c1", MTy.i 64)]),
                          MOp.const
                            "c3"
                            (MTy.i 64)
                            17654110539292344320,
                          MOp.store "c3" (MTy.i 64) "o2",
                          MOp.addressof "f4" "passB.lam.5._clo",
                          MOp.gep "a5" "o2" 8,
                          MOp.store "f4" (MTy.ptr) "a5",
                          MOp.const "c6" (MTy.i 16) 2,
                          MOp.gep "a7" "o2" 16,
                          MOp.store "c6" (MTy.i 16) "a7",
                          MOp.const "c8" (MTy.i 16) 1,
                          MOp.gep "a9" "o2" 18,
                          MOp.store "c8" (MTy.i 16) "a9",
                          MOp.gep "a10" "o2" 24,
                          MOp.store "x0" (MTy.ptr) "a10"],
                 term := MTerm.ret ("o2", MTy.ptr) }] }

/-- `passB.lam.3` -/
def fA3 : MFunc :=
  { name := "passB.lam.3",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[MOp.const "c1" (MTy.i 64) 24,
                          MOp.call
                            "o2"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c1", MTy.i 64)]),
                          MOp.const
                            "c3"
                            (MTy.i 64)
                            17654110539292344320,
                          MOp.store "c3" (MTy.i 64) "o2",
                          MOp.addressof "f4" "passB.lam.4._clo",
                          MOp.gep "a5" "o2" 8,
                          MOp.store "f4" (MTy.ptr) "a5",
                          MOp.const "c6" (MTy.i 16) 1,
                          MOp.gep "a7" "o2" 16,
                          MOp.store "c6" (MTy.i 16) "a7",
                          MOp.const "c8" (MTy.i 16) 0,
                          MOp.gep "a9" "o2" 18,
                          MOp.store "c8" (MTy.i 16) "a9"],
                 term := MTerm.ret ("o2", MTy.ptr) }] }

/-- `passB.fix.6` -/
def fA4 : MFunc :=
  { name := "passB.fix.6",
    params := [MTy.ptr, MTy.ptr, MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr),
                          ("x1", MTy.ptr),
                          ("x2", MTy.ptr)],
                 ops := #[MOp.const "c3" (MTy.i 64) 40,
                          MOp.call
                            "o4"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c3", MTy.i 64)]),
                          MOp.const
                            "c5"
                            (MTy.i 64)
                            17654110539292344320,
                          MOp.store "c5" (MTy.i 64) "o4",
                          MOp.addressof "f6" "passB.fix.6._clo",
                          MOp.gep "a7" "o4" 8,
                          MOp.store "f6" (MTy.ptr) "a7",
                          MOp.const "c8" (MTy.i 16) 3,
                          MOp.gep "a9" "o4" 16,
                          MOp.store "c8" (MTy.i 16) "a9",
                          MOp.const "c10" (MTy.i 16) 2,
                          MOp.gep "a11" "o4" 18,
                          MOp.store "c10" (MTy.i 16) "a11",
                          MOp.gep "a12" "o4" 24,
                          MOp.store "x0" (MTy.ptr) "a12",
                          MOp.gep "a13" "o4" 32,
                          MOp.store "x1" (MTy.ptr) "a13",
                          MOp.cast
                            "v15"
                            "ptrtoint"
                            (MTy.ptr)
                            (MTy.i 64)
                            "x2",
                          MOp.const "c16" (MTy.i 64) 1,
                          MOp.binop
                            "v17"
                            "and"
                            (MTy.i 64)
                            "v15"
                            "c16",
                          MOp.icmp
                            "v18"
                            0
                            (MTy.i 64)
                            "v17"
                            "c16"],
                 term := MTerm.condBr "v18" "sc19" List.nil "ob20" List.nil },
               { label := "sc19",
                 args := [],
                 ops := #[MOp.binop
                            "v22"
                            "lshr"
                            (MTy.i 64)
                            "v15"
                            "c16"],
                 term := MTerm.br "tag21" ([("v22", MTy.i 64)]) },
               { label := "ob20",
                 args := [],
                 ops := #[MOp.gep "a23" "x2" 7,
                          MOp.load "v24" (MTy.i 8) "a23",
                          MOp.cast
                            "v25"
                            "zext"
                            (MTy.i 8)
                            (MTy.i 64)
                            "v24"],
                 term := MTerm.br "tag21" ([("v25", MTy.i 64)]) },
               { label := "tag21",
                 args := [("t26", MTy.i 64)],
                 ops := #[],
                 term := MTerm.switch
                           "t26"
                           (MTy.i 64)
                           "dflt29"
                           ([(0, "alt27"), (1, "alt28")]) },
               { label := "alt27",
                 args := [],
                 ops := #[],
                 term := MTerm.br "jp14" ([("x1", MTy.ptr)]) },
               { label := "alt28",
                 args := [],
                 ops := #[MOp.gep "a30" "x2" 8,
                          MOp.load "v31" (MTy.ptr) "a30",
                          MOp.call
                            "v32"
                            (MTy.ptr)
                            "pg_apply_1"
                            ([("x0", MTy.ptr), ("v31", MTy.ptr)]),
                          MOp.call
                            "v33"
                            (MTy.ptr)
                            "pg_apply_1"
                            ([("o4", MTy.ptr), ("v31", MTy.ptr)]),
                          MOp.call
                            "v34"
                            (MTy.ptr)
                            "pg_apply_1"
                            ([("v32", MTy.ptr),
                             ("v33", MTy.ptr)])],
                 term := MTerm.br "jp14" ([("v34", MTy.ptr)]) },
               { label := "dflt29",
                 args := [],
                 ops := #[],
                 term := MTerm.unreachable },
               { label := "jp14",
                 args := [("p35", MTy.ptr)],
                 ops := #[],
                 term := MTerm.ret ("p35", MTy.ptr) }] }

/-- `passB.lam.1` -/
def fA5 : MFunc :=
  { name := "passB.lam.1",
    params := [MTy.ptr, MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr), ("x1", MTy.ptr)],
                 ops := #[MOp.const "c2" (MTy.i 64) 24,
                          MOp.call
                            "o3"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c2", MTy.i 64)]),
                          MOp.const
                            "c4"
                            (MTy.i 64)
                            17654110539292344320,
                          MOp.store "c4" (MTy.i 64) "o3",
                          MOp.addressof "f5" "passB.lam.2._clo",
                          MOp.gep "a6" "o3" 8,
                          MOp.store "f5" (MTy.ptr) "a6",
                          MOp.const "c7" (MTy.i 16) 1,
                          MOp.gep "a8" "o3" 16,
                          MOp.store "c7" (MTy.i 16) "a8",
                          MOp.const "c9" (MTy.i 16) 0,
                          MOp.gep "a10" "o3" 18,
                          MOp.store "c9" (MTy.i 16) "a10",
                          MOp.const "c11" (MTy.i 64) 24,
                          MOp.call
                            "o12"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c11", MTy.i 64)]),
                          MOp.const
                            "c13"
                            (MTy.i 64)
                            17654110539292344320,
                          MOp.store "c13" (MTy.i 64) "o12",
                          MOp.addressof "f14" "passB.lam.3._clo",
                          MOp.gep "a15" "o12" 8,
                          MOp.store "f14" (MTy.ptr) "a15",
                          MOp.const "c16" (MTy.i 16) 1,
                          MOp.gep "a17" "o12" 16,
                          MOp.store "c16" (MTy.i 16) "a17",
                          MOp.const "c18" (MTy.i 16) 0,
                          MOp.gep "a19" "o12" 18,
                          MOp.store "c18" (MTy.i 16) "a19",
                          MOp.const "c20" (MTy.i 64) 40,
                          MOp.call
                            "o21"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c20", MTy.i 64)]),
                          MOp.const
                            "c22"
                            (MTy.i 64)
                            17654110539292344320,
                          MOp.store "c22" (MTy.i 64) "o21",
                          MOp.addressof "f23" "passB.fix.6._clo",
                          MOp.gep "a24" "o21" 8,
                          MOp.store "f23" (MTy.ptr) "a24",
                          MOp.const "c25" (MTy.i 16) 3,
                          MOp.gep "a26" "o21" 16,
                          MOp.store "c25" (MTy.i 16) "a26",
                          MOp.const "c27" (MTy.i 16) 2,
                          MOp.gep "a28" "o21" 18,
                          MOp.store "c27" (MTy.i 16) "a28",
                          MOp.gep "a29" "o21" 24,
                          MOp.store "o12" (MTy.ptr) "a29",
                          MOp.gep "a30" "o21" 32,
                          MOp.store "o3" (MTy.ptr) "a30",
                          MOp.call
                            "v31"
                            (MTy.ptr)
                            "pg_apply_1"
                            ([("o21", MTy.ptr), ("x0", MTy.ptr)]),
                          MOp.call
                            "v32"
                            (MTy.ptr)
                            "pg_apply_1"
                            ([("v31", MTy.ptr), ("x1", MTy.ptr)])],
                 term := MTerm.ret ("v32", MTy.ptr) }] }

/-- `passB.lam.0` -/
def fA6 : MFunc :=
  { name := "passB.lam.0",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[MOp.const "c1" (MTy.i 64) 32,
                          MOp.call
                            "o2"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c1", MTy.i 64)]),
                          MOp.const
                            "c3"
                            (MTy.i 64)
                            17654110539292344320,
                          MOp.store "c3" (MTy.i 64) "o2",
                          MOp.addressof "f4" "passB.lam.1._clo",
                          MOp.gep "a5" "o2" 8,
                          MOp.store "f4" (MTy.ptr) "a5",
                          MOp.const "c6" (MTy.i 16) 2,
                          MOp.gep "a7" "o2" 16,
                          MOp.store "c6" (MTy.i 16) "a7",
                          MOp.const "c8" (MTy.i 16) 1,
                          MOp.gep "a9" "o2" 18,
                          MOp.store "c8" (MTy.i 16) "a9",
                          MOp.gep "a10" "o2" 24,
                          MOp.store "x0" (MTy.ptr) "a10"],
                 term := MTerm.ret ("o2", MTy.ptr) }] }

/-- `passB.c.0.add` -/
def fA7 : MFunc :=
  { name := "passB.c.0.add",
    params := [],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [],
                 ops := #[MOp.const "c0" (MTy.i 64) 24,
                          MOp.call
                            "o1"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c0", MTy.i 64)]),
                          MOp.const
                            "c2"
                            (MTy.i 64)
                            17654110539292344320,
                          MOp.store "c2" (MTy.i 64) "o1",
                          MOp.addressof "f3" "passB.lam.0._clo",
                          MOp.gep "a4" "o1" 8,
                          MOp.store "f3" (MTy.ptr) "a4",
                          MOp.const "c5" (MTy.i 16) 1,
                          MOp.gep "a6" "o1" 16,
                          MOp.store "c5" (MTy.i 16) "a6",
                          MOp.const "c7" (MTy.i 16) 0,
                          MOp.gep "a8" "o1" 18,
                          MOp.store "c7" (MTy.i 16) "a8"],
                 term := MTerm.ret ("o1", MTy.ptr) }] }

/-- `passB.main` -/
def fA8 : MFunc :=
  { name := "passB.main",
    params := [],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [],
                 ops := #[MOp.call
                            "v0"
                            (MTy.ptr)
                            "passB.c.0.add"
                            ([]),
                          MOp.const "c1" (MTy.i 64) 1,
                          MOp.cast
                            "v2"
                            "inttoptr"
                            (MTy.i 64)
                            (MTy.ptr)
                            "c1",
                          MOp.const "c3" (MTy.i 64) 16,
                          MOp.call
                            "o4"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c3", MTy.i 64)]),
                          MOp.const
                            "c5"
                            (MTy.i 64)
                            72339069014638592,
                          MOp.store "c5" (MTy.i 64) "o4",
                          MOp.gep "a6" "o4" 8,
                          MOp.store "v2" (MTy.ptr) "a6",
                          MOp.const "c7" (MTy.i 64) 16,
                          MOp.call
                            "o8"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c7", MTy.i 64)]),
                          MOp.const
                            "c9"
                            (MTy.i 64)
                            72339069014638592,
                          MOp.store "c9" (MTy.i 64) "o8",
                          MOp.gep "a10" "o8" 8,
                          MOp.store "o4" (MTy.ptr) "a10",
                          MOp.call
                            "v11"
                            (MTy.ptr)
                            "pg_apply_1"
                            ([("v0", MTy.ptr), ("o8", MTy.ptr)]),
                          MOp.const "c12" (MTy.i 64) 1,
                          MOp.cast
                            "v13"
                            "inttoptr"
                            (MTy.i 64)
                            (MTy.ptr)
                            "c12",
                          MOp.const "c14" (MTy.i 64) 16,
                          MOp.call
                            "o15"
                            (MTy.ptr)
                            "pg_alloc"
                            ([("c14", MTy.i 64)]),
                          MOp.const
                            "c16"
                            (MTy.i 64)
                            72339069014638592,
                          MOp.store "c16" (MTy.i 64) "o15",
                          MOp.gep "a17" "o15" 8,
                          MOp.store "v13" (MTy.ptr) "a17",
                          MOp.call
                            "v18"
                            (MTy.ptr)
                            "pg_apply_1"
                            ([("v11", MTy.ptr),
                             ("o15", MTy.ptr)])],
                 term := MTerm.ret ("v18", MTy.ptr) }] }

/-- `passB.lam.0._clo` -/
def fA9 : MFunc :=
  { name := "passB.lam.0._clo",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[MOp.load "v1" (MTy.ptr) "x0",
                          MOp.call
                            "v2"
                            (MTy.ptr)
                            "passB.lam.0"
                            ([("v1", MTy.ptr)])],
                 term := MTerm.ret ("v2", MTy.ptr) }] }

/-- `passB.lam.1._clo` -/
def fA10 : MFunc :=
  { name := "passB.lam.1._clo",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[MOp.load "v1" (MTy.ptr) "x0",
                          MOp.gep "a2" "x0" 8,
                          MOp.load "v3" (MTy.ptr) "a2",
                          MOp.call
                            "v4"
                            (MTy.ptr)
                            "passB.lam.1"
                            ([("v1", MTy.ptr), ("v3", MTy.ptr)])],
                 term := MTerm.ret ("v4", MTy.ptr) }] }

/-- `passB.lam.2._clo` -/
def fA11 : MFunc :=
  { name := "passB.lam.2._clo",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[MOp.load "v1" (MTy.ptr) "x0",
                          MOp.call
                            "v2"
                            (MTy.ptr)
                            "passB.lam.2"
                            ([("v1", MTy.ptr)])],
                 term := MTerm.ret ("v2", MTy.ptr) }] }

/-- `passB.lam.3._clo` -/
def fA12 : MFunc :=
  { name := "passB.lam.3._clo",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[MOp.load "v1" (MTy.ptr) "x0",
                          MOp.call
                            "v2"
                            (MTy.ptr)
                            "passB.lam.3"
                            ([("v1", MTy.ptr)])],
                 term := MTerm.ret ("v2", MTy.ptr) }] }

/-- `passB.fix.6._clo` -/
def fA13 : MFunc :=
  { name := "passB.fix.6._clo",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[MOp.load "v1" (MTy.ptr) "x0",
                          MOp.gep "a2" "x0" 8,
                          MOp.load "v3" (MTy.ptr) "a2",
                          MOp.gep "a4" "x0" 16,
                          MOp.load "v5" (MTy.ptr) "a4",
                          MOp.call
                            "v6"
                            (MTy.ptr)
                            "passB.fix.6"
                            ([("v1", MTy.ptr),
                             ("v3", MTy.ptr),
                             ("v5", MTy.ptr)])],
                 term := MTerm.ret ("v6", MTy.ptr) }] }

/-- `passB.lam.4._clo` -/
def fA14 : MFunc :=
  { name := "passB.lam.4._clo",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[MOp.load "v1" (MTy.ptr) "x0",
                          MOp.call
                            "v2"
                            (MTy.ptr)
                            "passB.lam.4"
                            ([("v1", MTy.ptr)])],
                 term := MTerm.ret ("v2", MTy.ptr) }] }

/-- `passB.lam.5._clo` -/
def fA15 : MFunc :=
  { name := "passB.lam.5._clo",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[MOp.load "v1" (MTy.ptr) "x0",
                          MOp.gep "a2" "x0" 8,
                          MOp.load "v3" (MTy.ptr) "a2",
                          MOp.call
                            "v4"
                            (MTy.ptr)
                            "passB.lam.5"
                            ([("v1", MTy.ptr), ("v3", MTy.ptr)])],
                 term := MTerm.ret ("v4", MTy.ptr) }] }

def litA : List MFunc :=
  [fA0, fA1, fA2, fA3, fA4, fA5, fA6, fA7, fA8, fA9, fA10, fA11, fA12, fA13, fA14, fA15]


/-- info: true -/
#guard_msgs in
#eval match emitCompile E2E.AddTwoOne.dsA with
  | .ok q => decide (q.fns = litA)
  | .error _ => false

end E2E.RunAdd
