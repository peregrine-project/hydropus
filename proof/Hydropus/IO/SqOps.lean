import Hydropus.IO.ReturnsIterData
import Hydropus.IO.TwoBuilt2

/-! # The class of `sqPair`: the environment, from that of `addTwo`, and the last four operations of the table -/

namespace Hydropus.IO.Instance

#class_lits sqE := sqPair
#env_shared sqE 10 := twoE 7
#env_built sqE 10 0
#class_ops sq

end Hydropus.IO.Instance
