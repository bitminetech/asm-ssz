import SszProofs.ARM64.ssz_verify_merkle_proof.StepMem
import SszProofs.ARM64.Bridge
import SszReference.Reference.HashPair

/-!
The call of `crypto_sha256` at offset 4748 of `ssz_verify_merkle_proof`: the
relocated BL and the traced callee through asm-crypto's checked theorem
(`sha_seg_keep`). The input is the 88-byte `ByteList` at `frameOf S + 96`
(64 bytes at `frameOf S + 120`), the digest goes to the node at
`frameOf S + 184`, and the callee uses the 416 bytes below the frame record.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Crypto.Baseline

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

/-- Entry facts about the stack and the `crypto_sha256` image. -/
structure Frame (sha : BitVec 64) (s : State) : Prop where
  spAligned : s.sp.toNat % 16 = 0
  room : 640 ≤ s.sp.toNat
  stackPerm : ∀ p, InStack s.sp p → s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true
  imageApart : ∀ p, InStack s.sp p → ¬Within sha 896 p
  imageValid : sha.toNat + 896 ≤ 2 ^ 64

/-! ## Stack addresses as numbers -/

theorem within_iff_nat {a p : BitVec 64} {n : Nat} (fits : a.toNat + n ≤ 2 ^ 64) :
    Within a n p ↔ a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n := by
  have h := Bridge.within_nat_iff fits p
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h

theorem frame_toNat {S : BitVec 64} (room : 640 ≤ S.toNat) : (frameOf S).toNat = S.toNat - 224 := by
  have : S + (0 - BitVec.ofNat 64 224) = S - BitVec.ofNat 64 224 := by simp [BitVec.sub_eq_add_neg]
  rw [frameOf, this, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp

theorem frame_off_toNat {S : BitVec 64} (room : 640 ≤ S.toNat) (k : Nat) (hk : k ≤ 224) :
    (frameOf S + BitVec.ofNat 64 k).toNat = S.toNat - 224 + k := by
  have hS := S.isLt
  rw [BitVec.toNat_add, frame_toNat room, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem below_toNat {S : BitVec 64} (room : 640 ≤ S.toNat) :
    (frameOf S - 416#64).toNat = S.toNat - 640 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, frame_toNat room]; simp; omega), frame_toNat room]
  simp; omega

theorem inStack_iff {S p : BitVec 64} (room : 640 ≤ S.toNat) :
    InStack S p ↔ S.toNat - 640 ≤ p.toNat ∧ p.toNat < S.toNat := by
  have e : S + (0 - BitVec.ofNat 64 640) = frameOf S - 416#64 := by bv_omega
  unfold InStack
  rw [e, within_iff_nat (by rw [below_toNat room]; have := S.isLt; omega), below_toNat room]
  omega

theorem frame_aligned {S : BitVec 64} (al : S.toNat % 16 = 0) (room : 640 ≤ S.toNat) :
    (frameOf S).toNat % 16 = 0 := by
  rw [frame_toNat room]; omega

/-! ## The call -/

/-- The checked footprint of the call at 3500. -/
def callFoot (sha fp : BitVec 64) : List DataAccess :=
  [⟨false, fp + BitVec.ofNat 64 96, 24⟩, ⟨false, fp + BitVec.ofNat 64 96 + 24#64, 64⟩, ⟨false, sha, 896⟩,
   ⟨false, fp - 416#64, 416⟩, ⟨true, fp - 416#64, 416⟩, ⟨true, fp + BitVec.ofNat 64 184, 32⟩]

/-- The event of the BL at 3500. -/
def callEv (base sha S : BitVec 64) : Event :=
  ⟨base + BitVec.ofNat 64 4748, frameOf S - 416#64, callFoot sha (frameOf S), some sha⟩

/-- The 88-byte message at the call: header 88, 24, 64 and the 64 bytes at `fp + 120`. -/
def callMsg (mem : Arm64.Memory) (fp : BitVec 64) : Crypto.Reference.ByteList :=
  ⟨88, 24, memBytes mem (fp + BitVec.ofNat 64 120) 64⟩

/-- The digest of `crypto_sha256` as bytes is `Sha256.hash` of the message bytes. -/
theorem digest_bytes (mem : Arm64.Memory) (a : BitVec 64) (msg : Crypto.Reference.ByteList)
    (size : msg.bytes.size = 64)
    (digest : memoryBytes32 mem a = (Crypto.Reference.sha256 msg).2.map UInt8.toBitVec) :
    memBytes mem a 32 = EthLib.Cryptography.Hash.Sha256.hash msg.bytes := by
  have dig : (Crypto.Reference.sha256 msg).2 = EthLib.Cryptography.Hash.Sha256.hash32 msg.bytes := by
    simp only [Crypto.Reference.sha256, Crypto.Reference.digest, size]
    rw [if_neg (by norm_num)]
  rw [dig] at digest
  rw [← Ssz.Reference.packBytes_hash32]
  apply ByteArray.ext
  simp only [memBytes, EthLib.Base.packBytes]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [List.size_toArray, List.length_map, List.length_range] at h1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    have e := congrArg (fun v : Vector (BitVec 8) 32 => v[i]'h1) digest
    simp only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at e
    apply UInt8.toBitVec_inj.mp
    exact e

theorem step_call {t : State} (F : Frame sha s) (c : Ctx base sha s W t)
    (pc : t.pc = base + BitVec.ofNat 64 4748)
    (x0 : t.readReg64 (x 0) = frameOf s.sp + BitVec.ofNat 64 96)
    (x1 : t.readReg64 (x 1) = frameOf s.sp + BitVec.ofNat 64 184)
    (h0 : t.mem.read64 (frameOf s.sp + BitVec.ofNat 64 96) = 88#64)
    (h8 : t.mem.read64 (frameOf s.sp + BitVec.ofNat 64 96 + 8#64) = 24#64)
    (h16 : t.mem.read64 (frameOf s.sp + BitVec.ofNat 64 96 + 16#64) = 64#64) :
    ∃ u evs, Seg base sha ret t u (callEv base sha s.sp :: evs) ∧ evs.length = 6264 ∧
      (∀ ev ∈ evs, (ev.pc - sha).toNat < 896) ∧ Ctx base sha s W u ∧
      u.pc = base + BitVec.ofNat 64 4752 ∧
      (∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 30#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧
      memBytes u.mem (frameOf s.sp + BitVec.ofNat 64 184) 32 =
        EthLib.Cryptography.Hash.Sha256.hash (memBytes t.mem (frameOf s.sp + BitVec.ofNat 64 120) 64) ∧
      (∀ p, ¬Within (frameOf s.sp - 416#64) 416 p → ¬Within (frameOf s.sp + BitVec.ofNat 64 184) 32 p →
        u.mem.read8 p = t.mem.read8 p) := by
  have room := F.room
  have hS := s.sp.isLt
  have fpN := frame_toNat room
  have o96 := frame_off_toNat room 96 (by omega)
  have o184 := frame_off_toNat room 184 (by omega)
  have lowN := below_toNat room
  -- the BL
  have reach := c.linked.reach ⟨4748, "crypto_sha256"⟩ (by decide)
  let t1 := (program base sha).evalInst (.bl (sha - t.pc)) t
  have fetched : (program base sha).fetchMem t.mem t.pc = some (.bl (sha - t.pc)) := by
    rw [pc]
    exact loaded_fetch_of_fetch c.linked.library (fetch_call base sha 4748 (by decide) (by decide) call_site reach)
  have e1 : t1 = (t.writeReg64 (.gpr 30#5) (t.pc + 4#64)).setPC (t.pc + (sha - t.pc)) := exec_bl _ _ _
  have mem1 : t1.mem = t.mem := by rw [e1, setPC_mem, mem_writeReg64]
  have sp1 : t1.sp = frameOf s.sp := by rw [e1, setPC_sp, sp_writeReg64_gpr, c.sp]
  have pc1 : t1.pc = sha := by rw [e1, setPC_pc]; bv_omega
  have st1 : t1.status = .Running := by rw [e1, setPC_status, status_writeReg64, c.running]
  have regs1 : ∀ j : BitVec 5, j ≠ 30#5 → t1.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j h; rw [e1, setPC_read, read_write_ne _ _ _ _ (by decide) h]
  have x30_1 : t1.readReg64 (.gpr 30#5) = base + BitVec.ofNat 64 4752 := by
    rw [e1, setPC_read, read_write_eq _ _ _ (by decide), pc, pc_next]
  have x0_1 : t1.readReg64 .x0 = frameOf s.sp + BitVec.ofNat 64 96 := by
    rw [show (Reg.x0 : Reg) = .gpr 0#5 from rfl, regs1 _ (by decide)]; exact x0
  have x1_1 : t1.readReg64 .x1 = frameOf s.sp + BitVec.ofNat 64 184 := by
    rw [show (Reg.x1 : Reg) = .gpr 1#5 from rfl, regs1 _ (by decide)]; exact x1
  have stk : entryStack t1 = frameOf s.sp - 416#64 := by rw [entryStack, sp1]
  have hsha : t.pc + (sha - t.pc) = sha := by bv_omega
  have ev : mkEvent sha (.bl (sha - t.pc)) t = callEv base sha s.sp := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, hsha, if_true, shaFootprint, inputPayload, entryStack,
      callEv, callFoot]
    have x0' : t.readReg64 .x0 = frameOf s.sp + BitVec.ofNat 64 96 := x0
    have x1' : t.readReg64 .x1 = frameOf s.sp + BitVec.ofNat 64 184 := x1
    rw [x0', x1', h8, h16, c.sp, pc]
    rfl
  -- the message and the caller entry
  let msg := callMsg t.mem (frameOf s.sp)
  have msize : msg.bytes.size = 64 := memBytes_size _ _ _
  have stackOf : ∀ p, (⟨frameOf s.sp - 416#64, 416⟩ : Region).Contains p → InStack s.sp p := by
    intro p h
    unfold Region.Contains at h; simp only at h
    rw [inStack_iff room]; rw [lowN] at h; omega
  have inputOf : ∀ p, (⟨frameOf s.sp + BitVec.ofNat 64 96, 88⟩ : Region).Contains p → InStack s.sp p := by
    intro p h
    unfold Region.Contains at h; simp only at h
    rw [inStack_iff room]; rw [o96] at h; omega
  have outOf : ∀ p, (⟨frameOf s.sp + BitVec.ofNat 64 184, 32⟩ : Region).Contains p → InStack s.sp p := by
    intro p h
    unfold Region.Contains at h; simp only at h
    rw [inStack_iff room]; rw [o184] at h; omega
  have imageOf : ∀ p, (⟨sha, 896⟩ : Region).Contains p → Within sha 896 p := by
    intro p h
    unfold Region.Contains at h; simp only at h
    rw [within_iff_nat F.imageValid]; exact h
  have rd : ∀ p, InStack s.sp p → t1.mem.canRead p 1 = true := fun p h => by
    rw [mem1]; exact (c.keep p).1 (F.stackPerm p h).1
  have wr : ∀ p, InStack s.sp p → t1.mem.canWrite p 1 = true := fun p h => by
    rw [mem1, (c.keep p).2]; exact (F.stackPerm p h).2
  have entry : CallerEntry sha t1 msg 88 := by
    refine ⟨?_, show (88 : Nat) < 2 ^ 64 by norm_num, show (88 : Nat) ≤ 88 from le_rfl, by decide,
      by rw [msize]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, F.imageValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, pc1, st1, by rw [mem1]; exact c.linked.crypto⟩
    · unfold Crypto.Reference.ByteList.WellFormed
      exact ⟨by show 24 ≤ 24; omega, by show 24 % 8 = 0; omega, by show 24 ≤ 88; omega,
        by show msg.bytes.size ≤ 88 - 24; omega⟩
    · rw [x0_1, o96]; have := frame_aligned F.spAligned room; omega
    · rw [x1_1, o184]; have := frame_aligned F.spAligned room; omega
    · rw [sp1]; exact frame_aligned F.spAligned room
    · rw [sp1, fpN]; omega
    all_goals simp only [callerInput, callerOutput, callerStack, x0_1, x1_1, stk]
    · unfold Region.Valid; simp only; rw [o96]; omega
    · unfold Region.Valid; simp only; rw [o184]; omega
    · unfold Region.Valid; simp only; rw [lowN]; omega
    · intro p ⟨h1, h2⟩
      unfold Region.Contains at h1 h2; simp only at h1 h2; rw [o96] at h2; rw [o184] at h1; omega
    · intro p ⟨h1, h2⟩
      unfold Region.Contains at h1 h2; simp only at h1 h2; rw [lowN] at h2; rw [o184] at h1; omega
    · intro p ⟨h1, h2⟩
      exact F.imageApart p (outOf p h1) (imageOf p h2)
    · intro p ⟨h1, h2⟩
      unfold Region.Contains at h1 h2; simp only at h1 h2; rw [o96] at h2; rw [lowN] at h1; omega
    · intro p ⟨h1, h2⟩
      exact F.imageApart p (stackOf p h1) (imageOf p h2)
    · intro p h; exact rd p (inputOf p h)
    · intro p h; exact rd p (stackOf p h)
    · intro p h; exact wr p (stackOf p h)
    · intro p h; exact wr p (outOf p h)
    · rw [mem1, h0]; try rfl
    · rw [mem1, h8]; try rfl
    · rw [mem1, h16, msize]; try rfl
    · intro i
      have hi : i.val < 64 := lt_of_lt_of_eq i.isLt msize
      rw [mem1]
      show t.mem.read8 (frameOf s.sp + BitVec.ofNat 64 96 + BitVec.ofNat 64 (24 + i.val)) =
        ((memBytes t.mem (frameOf s.sp + BitVec.ofNat 64 120) 64).get! i.val).toBitVec
      rw [memBytes_get _ _ _ _ hi, add_lit, add_lit, show 96 + (24 + i.val) = 120 + i.val by omega]
  -- the callee
  obtain ⟨u, evs, seg2, len, inside, ret2, keep2⟩ :=
    sha_seg_keep entry (by rw [mem1]; exact c.linked)
  have seg12 : Seg base sha ret t u (callEv base sha s.sp :: evs) := by
    have h := Seg.call (ret := ret) c.running fetched rfl seg2
    rw [ev] at h
    exact h
  rw [msize, shaSteps_64] at len
  have cells : ∀ p, ¬Within (frameOf s.sp - 416#64) 416 p → ¬Within (frameOf s.sp + BitVec.ofNat 64 184) 32 p →
      u.mem.cells p = t.mem.cells p := by
    intro p n1 n2
    rw [← mem1]
    apply ret2.frame p
    · rw [stk]; exact Nat.le_of_not_lt n1
    · rw [x1_1]; exact Nat.le_of_not_lt n2
  have outside : ∀ p, ¬Within (frameOf s.sp - 416#64) 416 p → ¬Within (frameOf s.sp + BitVec.ofNat 64 184) 32 p →
      u.mem.read8 p = t.mem.read8 p := fun p n1 n2 => read8_of_cell p (cells p n1 n2)
  have notIn : ∀ p, Within (frameOf s.sp - 416#64) 416 p ∨ Within (frameOf s.sp + BitVec.ofNat 64 184) 32 p →
      InStack s.sp p ∧ ¬Within (frameOf s.sp) 96 p := by
    intro p h
    rw [inStack_iff room, within_iff_nat (by rw [fpN]; omega), fpN]
    rcases h with h | h
    · rw [within_iff_nat (by rw [lowN]; omega), lowN] at h; omega
    · rw [within_iff_nat (by rw [o184]; omega), o184] at h; omega
  refine ⟨u, evs, seg12, len, inside, ?_, by rw [ret2.pc]; exact x30_1, ?_, ?_, outside⟩
  · apply c.mem (by rw [ret2.running, c.running]) (by rw [ret2.sp, sp1, c.sp])
    · rw [show (x 18) = .gpr 18#5 from rfl, ret2.saved 18#5 (by decide), regs1 _ (by decide)]
    · exact ret2.linked
    · rw [← mem1]; exact keep2
    · intro p hp
      by_cases h : Within (frameOf s.sp - 416#64) 416 p ∨ Within (frameOf s.sp + BitVec.ofNat 64 184) 32 p
      · exact absurd hp (notIn p h).2
      · exact outside p (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))
    · intro p h1 _
      by_cases h : Within (frameOf s.sp - 416#64) 416 p ∨ Within (frameOf s.sp + BitVec.ofNat 64 184) 32 p
      · exact absurd (notIn p h).1 h1
      · exact outside p (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))
  · intro j h18 h30
    rw [ret2.saved j h18, regs1 j h30]
  · have d := digest_bytes u.mem _ msg msize ret2.digest
    rw [x1_1] at d
    exact d

end Ssz.ARM64.ssz_verify_merkle_proof
