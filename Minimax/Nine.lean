module

public import Minimax.System
import Minimax.Certificate

set_option maxHeartbeats 0 in
public theorem Minimax.noNine (D : Minimax.Diagram 9 7) : False :=
  cycleTree 9 7 D (include_str "nine.tree")
