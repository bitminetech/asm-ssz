import SszProofs.ARM64.ssz_decode_value.PathE7
import SszProofs.ARM64.ssz_decode_value.KeepEDefs

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags RegOut FlagOut JumpOut)
open Ssz.Layout (u64At partRefBytes)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Reference (DState DecChild decStep decFinish decPart decElems nodeRec partRefWrite)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem pe55_keeping (pb : PartBase) (hB : ∀ m a, 2 ^ 72 ≤ stB m a) (he : entry m a) (A : Adm e m a)
    (j288 : J288K stB e m a) : PE55K stB e m a := by
  intro u evs r b stp core hl pc pe hdec
  have hB := hB m a
  have hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (stp.store (partRefWrite r stp.next b 0))) := by rw [pe.walk, hdec]
  obtain ⟨stf, hf, hsub⟩ := pe_fin (s := slotRef m a) (stp.store (partRefWrite r stp.next b 0))
  have hwv : wv m a = .ok stf := by rw [wv_eq, hstep, hf]
  have hmem : partRefWrite r stp.next b 0 ∈ stf.writes :=
    hsub _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hsz : (partRefWrite r stp.next b 0).2.size = 16 := pe_pr_size _ _
  have hr : writes m a = true → r + 16 ≤ 2 ^ 64 ∧ ∀ j, j < 16 → valueRegion m a (BitVec.ofNat 64 (r + j)) := by
    intro hw
    obtain ⟨h1, h2⟩ := pe_stores he hw hwv hmem
    rw [hsz] at h1 h2
    exact ⟨by have := h1 (r + 15) (by show r ≤ r + 15; omega) (by show r + 15 < r + 16; omega); omega,
      fun j hj => h2 j hj⟩
  have hlt : writes m a = true → ∀ q y, lastStore stp.writes q = some y → q < 2 ^ 64 := by
    intro hw q y hl
    obtain ⟨w, hw', h1, h2⟩ := Ssz.Proofs.Reference.DecodeRequests.lastStore_mem stp.writes q y hl
    exact (pe_stores he hw hwv (hsub w (List.mem_append_left _ hw'))).1 q h1 h2
  have nlt : stp.next < 2 ^ 64 := part_next_lt he pe.part
  -- 7932: X28 = next
  obtain ⟨u1, s1, c1, r1, g1⟩ := pe_curN he A core pe.cur pc (by decide) i7932 rfl (by decide)
  have core1 := core.reg s1 c1 g1 r1
  have pe1 := pe.keep (fun j hj => r1.other _ (pe_free hj (by decide))) r1.mem
  -- 6688..6704: the `PartRef`
  obtain ⟨v, evs', core', hl', pcv, regs, bytes, keep⟩ := pe_partref he A peCode6688 (by decide) core1 r1.pc
    pe1.regs.x22 pe1.regs.x23 r1.val (fun t _ => rfl) (fun hw => pe_base pb he hw pe.part) nlt (by decide) hr
  have keepPart : KeepsUnstored m a v (stp.store (partRefWrite r stp.next b (0))) :=
    pe1.kept.snoc (fun hw => by rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]; exact (hr hw).1)
      (fun p outside => keep p (fun hw j hj => outside hw j (by rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]; exact hj)))
  -- 7956: to 8300
  obtain ⟨u2, s2, c2, j2⟩ := step_b (ret := ret e) (d := 8300) core'.ctx pcv (by decide) i7956 (by decide)
  have core2 := core'.jump s2 c2 (good_pev1 A 7956) j2
  refine j288 u2 _ _ core2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j2.pc
    hstep ((pe_cur_store he A hsz pe1.cur hr hlt bytes keep).mem_eq j2.mem) (keepPart.mem_eq j2.mem)

end
end Ssz.ARM64.ssz_decode_value
