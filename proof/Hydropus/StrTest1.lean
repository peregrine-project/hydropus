import Hydropus.StrRun

/-! Strings in the class: comparisons, and a match with literals as patterns. -/

namespace Hydropus.StrTest

def eq : Nat := if "ab" = "ab" then 1 else 0

def codeOf (s : String) : Nat := match s with
  | "" => 1
  | "ab" => 2
  | _ => 3

def matched : Nat := codeOf "ab" + codeOf "世"

run_cmd StrRun.strAccepts [``eq, ``matched]

end Hydropus.StrTest
