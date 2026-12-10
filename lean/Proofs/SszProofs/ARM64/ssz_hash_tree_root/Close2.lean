import SszProofs.ARM64.ssz_hash_tree_root.Close1

/-!
`ssz_hash_tree_root`: `Good` of its own event lists: the head, the size check branch,
the setup, the part between the calls and the two ends before LEAVE.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

abbrev GoodH (e : Env) (m : Bytes) (a : Args) (L : List Event) : Prop :=
  Good e (readable m a) (writable m a) spec.callees 6688 L

theorem good_pev1 (A : Adm e m a) (o : Nat) : GoodH e m a [pev e.base o (S0 e.state)] := by
  apply good_of_own
  intro ev hev
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
  subst hev
  exact ok_pev A

theorem good_pev2 (A : Adm e m a) (o o' : Nat) :
    GoodH e m a [pev e.base o (S0 e.state), pev e.base o' (S0 e.state)] := by
  apply good_of_own
  intro ev hev
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl <;> exact ok_pev A

theorem good_head (he : entry m a) (A : Adm e m a) : GoodH e m a (headTr e.base e.state) := by
  have df := dfacts he
  apply good_of_own
  intro ev hev
  simp only [headTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_desc he A (k := 8) (by omega)
  · exact ok_pev A
  · exact ok_desc he A (k := 40) (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_size he A
  · exact ok_node he A (k := 64) (by omega)
  · exact ok_pev A

theorem good_set (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    GoodH e m a (setTr e.base e.state) := by
  have df := dfacts he
  apply good_of_own
  intro ev hev
  simp only [setTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_pev A
  · exact ok_desc he A (k := 8) (by omega)
  · exact ok_pev A
  · exact ok_cA he A big (k := 0) (by omega)
  · exact ok_desc he A (k := 24) (by omega)
  · exact ok_pev A
  · exact ok_cA he A big (k := 8) (by omega)
  · exact ok_cA he A big (k := 16) (by omega)
  · exact ok_cA he A big (k := 24) (by omega)
  · exact ok_pev A
  · exact ok_cA he A big (k := 32) (by omega)
  · exact ok_pev A
  · exact ok_hA he A big (k := 0) (by omega)
  · exact ok_pev A
  · exact ok_hA he A big (k := 8) (by omega)
  · exact ok_pev A
  · exact ok_hA he A big (k := 16) (by omega)
  · exact ok_pev A
  · exact ok_cA he A big (k := 40) (by omega)
  · exact ok_frame A (c := 96) (by omega)
  · exact ok_frame A (c := 104) (by omega)
  · exact ok_node he A (k := 24) (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_frame A (c := 112) (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A

theorem good_mid (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    GoodH e m a (midTr e.base e.state) := by
  apply good_of_own
  intro ev hev
  simp only [midTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_pev A
  · exact ok_size he A
  · exact ok_pev A
  · exact ok_wA he A big
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A

end

end Ssz.ARM64.ssz_hash_tree_root
