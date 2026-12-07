import SszProofs.ARM64.ssz_encode_value.PubRefused
import SszProofs.ARM64.ssz_encode_value.PubCont2
import SszProofs.ARM64.ssz_encode_value.PubVar
import SszProofs.ARM64.ssz_encode_value.ContOffset
import SszProofs.ARM64.ssz_encode_value.VarRefusal

/-! The two offset checks and the post-call status check have fixed refusal traces. -/
namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (pev)
open Ssz.Layout (HoldsU64)
open Ssz.Reference (fieldVariable nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem offset_refusalW {t : State} {evs : List Event} {o : Nat} {r : BitVec 5} {jump : BitVec 64}
    (he : entry m a) (A : Adm e m a) (site : OffsetSite o r jump) (h : AtW e m a t evs)
    (pc : t.pc = e.base + BitVec.ofNat 64 o) {C : BitVec 64}
    (cur : t.mem.read64 (Kc a + 0#64) = C)
    (big : (C - t.readReg64 (.gpr r)) >>> 32 ≠ 0#64) :
    ∃ u, RefusedW e m a u (evs ++ offsetRefusalTrace e.base (T0 e).sp (Kc a) o) := by
  obtain ⟨u, sg, ctx, finish, _, _, regs⟩ :=
    offset_refusal (ret := ret e) site h.ctx pc h.x21 (curS he A) cur big
  refine ⟨u, h.ext sg ctx (fun j hj => regs j ?_ ?_ ?_), finish⟩
  all_goals rcases hj with rfl | rfl | rfl <;> decide

theorem child_refusalW {u : State} {evs : List Event} {o : Nat} {rel : BitVec 64}
    (h : AtW e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o) (plain : Plain o)
    (inst : instrAt o = some (.cbz .W64 true (.gpr 0#5) rel))
    (target : BitVec.ofNat 64 o + rel = BitVec.ofNat 64 4572)
    (status : u.readReg64 (.gpr 0#5) = 31#64) :
    ∃ f, RefusedW e m a f (evs ++ [pev e.base o (T0 e).sp]) := by
  obtain ⟨f, branch, ctx, jump⟩ :=
    step_cbnz_taken (ret := ret e) h.ctx pc plain inst target (by rw [status]; decide)
  exact ⟨f, h.ext branch ctx (fun j _ => jump.regs j), jump.pc⟩

theorem p2_offset_refusalW {v k : Nat} {u : State} {evs : List Event}
    (he : entry m a) (A : Adm e m a) (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (inv : P2W e m a v k u evs) (hk : k < (fsl m a).length)
    (hv : fieldVariable ((fsl m a)[k]'hk) = true) (big : 2 ^ 32 ≤ (vB m a v k).size) :
    ∃ f, RefusedW e m a f (evs ++ fieldOffsetTrace e m a k ++ offsetRefusalTrace e.base (T0 e).sp (Kc a) 4216) := by
  obtain ⟨u2, H⟩ := p2_head_x he A hb inv hk rfl
  have pc : u2.pc = e.base + BitVec.ofNat 64 4216 := by rw [H.pc, if_pos hv]
  have cur : u2.mem.read64 (Kc a + 0#64) = BitVec.ofNat 64 (out m a + (vB m a v k).size) := by
    rw [H.mem]; exact rd_cur inv.cur
  have size_le := vB_le (k := k) he hb
  have fit : (vB m a v k).size < 2 ^ 64 := by have := out_fits he; omega
  have delta : BitVec.ofNat 64 (out m a + (vB m a v k).size) - u2.readReg64 (.gpr 27#5) =
      BitVec.ofNat 64 (vB m a v k).size := by
    rw [H.regs _ (by decide) (by decide), inv.x27, ← ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  exact offset_refusalW he A containerOffsetSite H.at_ pc cur (by rw [delta]; exact shr32_overflow big fit)

theorem var_activeW {E c v k : Nat} {u : State} {evs : List Event}
    (hc64 : c < 2 ^ 64) (inv : VInvW e m a E c v k u evs) (hk : k < c) :
    ∃ t, AtW e m a t (evs ++ elementTestTrace e) ∧
      t.pc = e.base + BitVec.ofNat 64 4476 ∧ t.mem = u.mem ∧
      (∀ j, t.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, t1⟩ := var_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x24, toNat_ofNat_lt hc64, toNat_ofNat_lt (by omega), if_neg (by omega)] at t1
  exact ⟨u1, inv.at_.ext s1 c1 (fun j _ => t1.regs j), t1.pc, t1.mem, t1.regs⟩

theorem var_offset_refusalW {E c v k : Nat} {u : State} {evs : List Event}
    (he : entry m a) (A : Adm e m a) (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hc64 : c < 2 ^ 64)
    (inv : VInvW e m a E c v k u evs) (hk : k < c) (big : 2 ^ 32 ≤ (nB m a E c v k).size) :
    ∃ f, RefusedW e m a f (evs ++ elementTestTrace e ++ offsetRefusalTrace e.base (T0 e).sp (Kc a) 4476) := by
  obtain ⟨t, at1, pc, mem, regs⟩ := var_activeW hc64 inv hk
  have size_le := nB_le he hb hs (Nat.le_of_lt hk)
  have fit : (nB m a E c v k).size < 2 ^ 64 := by have := out_fits he; omega
  have cur : t.mem.read64 (Kc a + 0#64) = BitVec.ofNat 64 (out m a + (nB m a E c v k).size) := by
    rw [mem]; exact rd_cur inv.cur
  have delta : BitVec.ofNat 64 (out m a + (nB m a E c v k).size) - t.readReg64 (.gpr 28#5) =
      BitVec.ofNat 64 (nB m a E c v k).size := by
    rw [regs, inv.x28, ← ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  exact offset_refusalW he A elementOffsetSite at1 pc cur (by rw [delta]; exact shr32_overflow big fit)

end
end Ssz.ARM64.ssz_encode_value
