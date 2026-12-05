import SszProofs.ARM64.ssz_decode_value.PathJ7
import SszProofs.ARM64.ssz_decode_value.PathB8

/-!
Group (b), closed: `path_b : PathBN stB` with no hypothesis. `JDelim` (label 35, 5860) is proved by
`jdelim` (PathJ7); the rest of group (b) is `path_b_delim` (PathB8).
-/

namespace Ssz.ARM64.ssz_decode_value

set_option maxHeartbeats 4000000

/-- **Group (b)**, `ByteList` and `BitList` parts (labels 31 to 36), no open hypothesis. -/
theorem path_b : PathBN stB :=
  path_b_delim fun e m a he adm j288 => jdelim he adm baseLe j288 (stB_ge70 m a)

end Ssz.ARM64.ssz_decode_value
