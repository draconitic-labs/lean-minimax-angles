module

public import Minimax.System
import Minimax.Certificate

set_option maxHeartbeats 0 in
public theorem Minimax.noEleven (D : Minimax.Diagram 11 8) : False :=
  cycleTree 11 8 D (include_str "eleven.tree")
