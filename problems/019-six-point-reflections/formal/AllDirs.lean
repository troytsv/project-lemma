import Dirs

namespace ChartDirs

set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem all_checked : entries.all check = true := by decide +kernel
theorem direction_count : dirs.length = 112 := by decide +kernel
#print axioms all_checked

end ChartDirs
