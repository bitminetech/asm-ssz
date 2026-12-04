import SszProofs.RISCV64.ssz_verify_merkle_proof.BodyPre

/-! One whole level of the loop of `ssz_verify_merkle_proof`: from the loop head at
level `i` to the loop head at level `i + 1`, through the checked `crypto_sha256`
call. The running node becomes `Reference.verifyStep` of the node and branch node `i`. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within rootAt gindexAt branchCount branchOffset)
open Ssz.RISCV64 (localAt shaBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.RISCV64.Copy32 (regKeep regSet pcN)

/-- The public state of the loop's `crypto_sha256` entry. -/
def ShaCond (base : Addr) (S : Nat) (c : CPU) : Prop :=
  CallerEntry (shaBase base) c (shaMsg c S) 88 ∧ c.pc = shaBase base ∧
    c.reg 1 = base + BitVec.ofNat 64 0x1bf4 ∧ c.reg 2 = fr S 0 ∧ c.reg 10 = fr S 0 ∧ c.reg 11 = fr S 88

open Classical in
/-- The access trace of one loop call of `crypto_sha256`: the same for every such
entry, since it depends only on public registers and the payload address. -/
noncomputable def shaT (base : Addr) (S : Nat) : List Access :=
  if h : ∃ c, ShaCond base S c then accessTrace (callCode 64) (Classical.choose h) else []

theorem shaT_eq {base : Addr} {S : Nat} {c : CPU} (h : ShaCond base S c) :
    accessTrace (callCode 64) c = shaT base S := by
  have ex : ∃ c, ShaCond base S c := ⟨c, h⟩
  unfold shaT
  rw [dif_pos ex]
  have hc := Classical.choose_spec ex
  generalize Classical.choose ex = d at hc ⊢
  obtain ⟨e1, p1, r1, r2, r10, r11⟩ := h
  obtain ⟨e2, q1, s1, s2, s10, s11⟩ := hc
  have sz1 : (shaMsg c S).bytes.size = 64 := msg_size _ _
  have sz2 : (shaMsg d S).bytes.size = 64 := msg_size _ _
  have pub := caller_public_trace (shaBase base) c d _ _ 88 88 e1 e2 ⟨⟨?_, ?_⟩, by rw [sz1, sz2], ?_⟩
  · rwa [sz1, sz2] at pub
  · rw [p1, q1]
  · intro r hr
    simp only [publicRegs, entryPublicRegs, Bool.or_eq_true, beq_iff_eq, List.contains_cons,
      List.contains_nil, Bool.or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simp [CPU.reg]
    · rw [r1, s1]
    · rw [r2, s2]
    · rw [r10, s10]
    · rw [r11, s11]
  · unfold inputPayload
    rw [e1.offsetValue, e2.offsetValue, r10, s10]
    rfl

/-- The digest that asm-crypto's call result places at `out` is SHA-256 of the message. -/
theorem root_of_digest (mem : Memory) (m' : Bytes) (hm : ∀ p, mem.read8 p = m' p) (out : Nat)
    (msg : ByteArray) (hsize : msg.size < 2 ^ 61)
    (dig : Crypto.ARM64.Imported.memoryBytes32 mem (BitVec.ofNat 64 out) =
      (Crypto.Reference.digest msg).map UInt8.toBitVec) :
    rootAt m' out = EthLib.Cryptography.Hash.Sha256.hash msg := by
  have d : Crypto.Reference.digest msg = EthLib.Cryptography.Hash.Sha256.hash32 msg := by
    unfold Crypto.Reference.digest; rw [if_neg (by omega)]
  rw [d] at dig
  rw [← Ssz.Reference.packBytes_hash32]
  unfold rootAt Ssz.Layout.bytesAt EthLib.Base.packBytes
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [List.size_toArray, List.length_map, List.length_range] at h1
    have := congrArg (fun v : Vector (BitVec 8) 32 => v[i]'h1) dig
    simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at this
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Ssz.Layout.byteAt]
    rw [Vector.getElem_toArray]
    apply UInt8.toBitVec_inj.mp
    rw [← this]
    show m' (BitVec.ofNat 64 (out + i)) = _
    rw [← hm]
    show mem.read8 (BitVec.ofNat 64 (out + i)) = _
    rw [BitVec.ofNat_add]

def postAcc (base : Addr) : List Access :=
  [.fetch (base + BitVec.ofNat 64 0x1bf4) 4, .fetch (base + BitVec.ofNat 64 0x1bf8) 2,
   .fetch (base + BitVec.ofNat 64 0x1bfa) 2]

noncomputable def bodyAcc (base : Addr) (S : Nat) (s1 : Addr) (b : Bool) : List Access :=
  preBodyAcc base S s1 b ++ shaT base S ++ postAcc base

def bodySteps (b : Bool) : Nat := preBodySteps b + callSteps 64 + 3

theorem hashStep_bit (g i : Nat) (node sib : ByteArray) :
    hashStep g i node sib = EthLib.Cryptography.Hash.Sha256.hash
      ((if bitOf g i then sib else node) ++ (if bitOf g i then node else sib)) := by
  unfold hashStep bitOf
  by_cases h : (g >>> i) % 2 = 0
  · simp [h]
  · have h1 : (g >>> i) % 2 = 1 := by omega
    simp [h1]

set_option maxHeartbeats 8000000 in
/-- One level: the loop head at level `i` reaches the loop head at level `i + 1`. -/
theorem body {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {i : Nat} {c : CPU}
    (h : Head e m a i c) (auth : Auth e.cpu.mem c.mem) (hi : i < branchCount m a.branch)
    (hn : branchCount m a.branch = Nat.log2 (gindexAt m a.gindex)) :
    ∃ c', Seg e.base e.cpu.mem c 0 c' 0
        (bodyAcc e.base (e.cpu.reg 2).toNat (BitVec.ofNat 64 (nodeAt m a i)) (bitOf (gindexAt m a.gindex) i))
        (bodySteps (bitOf (gindexAt m a.gindex) i)) ["crypto_sha256"] ∧ Head e m a (i + 1) c' := by
  have F := facts ent adm
  have placed := adm.placed
  have sp := span
  have big : 704 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  have b224 : 224 ≤ (e.cpu.reg 2).toNat := by omega
  have spN := (e.cpu.reg 2).isLt
  have nF := nodeAt_fit F hi
  obtain ⟨cc, gpre, pc, c1, c2, c10, c11, cx, mid, hL, hR⟩ := bodyPre ent adm h auth hi hn
  have entryC := call_entry ent adm mid.auth pc c1 c2 c10 c11 mid.hdr0 mid.hdr1 mid.hdr2 mid.out
  have trace := shaT_eq ⟨entryC, pc, c1, c2, c10, c11⟩
  obtain ⟨u, path, perms, result, frame⟩ := Ssz.RISCV64.Seg.sha_path _ cc _ _ entryC
  have size : (shaMsg cc (e.cpu.reg 2).toNat).bytes.size = 64 := msg_size _ _
  rw [size] at path perms
  have gsha := Ssz.RISCV64.Seg.Seg.sha 0 gpre.auth path perms
    (by rw [pc, BitVec.sub_self]; decide +kernel) adm.placed.window (call_has_return 64)
  rw [call_instruction_count, trace] at gsha
  -- registers after the call
  have saved : ∀ k (hk : k < 8), (savedRegisters u)[k] = (savedRegisters cc)[k] := by
    intro k hk; rw [result.restored]
  have u9 : u.reg 9 = cc.reg 9 := by simpa [savedRegisters] using saved 1 (by decide)
  have u8 : u.reg 8 = cc.reg 8 := by simpa [savedRegisters] using saved 0 (by decide)
  have u18 : u.reg 18 = cc.reg 18 := by simpa [savedRegisters] using saved 2 (by decide)
  have u19 : u.reg 19 = cc.reg 19 := by simpa [savedRegisters] using saved 3 (by decide)
  have u20 : u.reg 20 = cc.reg 20 := by simpa [savedRegisters] using saved 4 (by decide)
  have u21 : u.reg 21 = cc.reg 21 := by simpa [savedRegisters] using saved 5 (by decide)
  have u22 : u.reg 22 = cc.reg 22 := by simpa [savedRegisters] using saved 6 (by decide)
  have u27 : u.reg 27 = cc.reg 27 := result.untouched 27 (by decide)
  have u2 : u.reg 2 = fr (e.cpu.reg 2).toNat 0 := result.sp.trans c2
  -- memory after the call
  have keep : ∀ p, ¬(callerStack cc).Contains p → ¬(callerOutput cc).Contains p → u.mem.read8 p = cc.mem.read8 p :=
    fun p h1 h2 => read8_same p (frame p h1 h2)
  have keepFr : ∀ p, (e.cpu.reg 2).toNat - 224 ≤ p.toNat → p.toNat < (e.cpu.reg 2).toNat - 224 + 88 ∨
      (e.cpu.reg 2).toNat - 224 + 120 ≤ p.toNat → u.mem.read8 p = cc.mem.read8 p := by
    intro p h1 h2
    apply keep
    · unfold callerStack Crypto.Baseline.Region.Contains entryStack
      simp only; rw [c2]; unfold fr; bv_omega
    · unfold callerOutput Crypto.Baseline.Region.Contains
      simp only; rw [c11]; unfold fr; bv_omega
  have keepOut : ∀ p, ¬Machine.stack bound e p → u.mem.read8 p = cc.mem.read8 p := by
    intro p hp
    unfold Machine.stack bound at hp
    apply keep
    · unfold callerStack Crypto.Baseline.Region.Contains entryStack
      simp only; rw [c2]; unfold fr; bv_omega
    · unfold callerOutput Crypto.Baseline.Region.Contains
      simp only; rw [c11]; unfold fr; bv_omega
  have hdr : ∀ k, k ≤ 16 → u.mem.read64 (fr (e.cpu.reg 2).toNat k) = cc.mem.read64 (fr (e.cpu.reg 2).toNat k) := by
    intro k hk
    apply Ssz.RISCV64.Bytes.read64_eq
    intro j hj
    apply keepFr <;> (unfold fr; bv_omega)
  have slotsU : Slots e u := by
    intro k hk
    rw [Ssz.RISCV64.Bytes.read64_eq cc.mem u.mem _ (fun j hj => keepFr _ ?_ ?_)]
    · exact mid.slots k hk
    · unfold slot; bv_omega
    · unfold slot; bv_omega
  have nodeU : rootAt (fun p => u.mem.read8 p) ((e.cpu.reg 2).toNat - 224 + 88) = nodeVal m a (i + 1) := by
    have dig := result.digest
    rw [c11] at dig
    rw [root_of_digest u.mem (fun p => u.mem.read8 p) (fun _ => rfl) _ (msgOf (fun p => cc.mem.read8 p) (e.cpu.reg 2).toNat)
      (by rw [msg_size]; decide) dig]
    rw [nodeVal_succ, hashStep_bit]
    unfold msgOf
    rw [hL, hR]
    cases bitOf (gindexAt m a.gindex) i <;> rfl
  -- addi s1, s1, 32; addi s6, s6, 1; j 3b
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.addi (N := 0x1bf4) (k := 4) 0 placed gsha.auth
    (result.pc.trans c1) (by omega) (by decide) Listed.at_124
  obtain ⟨t2, g2, p2, r2, m2⟩ := Ssz.RISCV64.Ops.addi (N := 0x1bf8) (k := 2) 0 placed g1.auth
    (pcN p1 (by decide)) (by omega) (by decide) Listed.at_128
  obtain ⟨t3, g3, p3, r3, m3⟩ := Ops2.jump (N := 0x1bfa) (k := 2) (M := 0x1b4e) 0 placed g2.auth
    (pcN p2 (by decide)) (by omega) (by decide) Listed.at_12a (by decide)
  have kk : ∀ x, x ≠ 9 → x ≠ 22 → t3.reg x = u.reg x := by
    intro x h9 h22; rw [r3, regKeep r2 x h22, regKeep r1 x h9]
  have cxs : ∀ x : Reg, x = 8 ∨ x = 9 ∨ x = 18 ∨ x = 19 ∨ x = 20 ∨ x = 21 ∨ x = 22 ∨ x = 27 → cc.reg x = c.reg x := by
    intro x hx
    apply cx <;> rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨t3, (gpre.trans gsha |>.trans g1 |>.trans g2 |>.trans g3).cast (by simp [bodyAcc, postAcc])
    (by unfold bodySteps callSteps; omega) rfl, ⟨p3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [kk 2 (by decide) (by decide), u2]
  · rw [r3, regKeep r2 9 (by decide), regSet (by decide) r1, u9, cxs 9 (by simp), h.s1]
    unfold nodeAt
    rw [show (0x20 : Addr) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
    congr 1
  · rw [kk 18 (by decide) (by decide), u18, cxs 18 (by simp), h.s2]
  · rw [kk 19 (by decide) (by decide), u19, cxs 19 (by simp), h.s3]
  · rw [kk 20 (by decide) (by decide), u20, cxs 20 (by simp), h.s4]
  · rw [kk 21 (by decide) (by decide), u21, cxs 21 (by simp), h.s5]
  · rw [r3, regSet (by decide) r2, regKeep r1 22 (by decide), u22, cxs 22 (by simp), h.s6]
    rw [show (0x1 : Addr) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  · rw [kk 8 (by decide) (by decide), u8, cxs 8 (by simp), h.r8]
  · rw [kk 27 (by decide) (by decide), u27, cxs 27 (by simp), h.r27]
  · intro k hk; rw [m3, m2, m1]; exact slotsU k hk
  · rw [m3, m2, m1, hdr 0 (by omega)]; exact mid.hdr0
  · rw [m3, m2, m1, hdr 8 (by omega)]; exact mid.hdr1
  · rw [m3, m2, m1, hdr 16 (by omega)]; exact mid.hdr2
  · rw [m3, m2, m1]; exact nodeU
  · intro p hp; rw [m3, m2, m1, keepOut p hp]; exact mid.out p hp

end Ssz.RISCV64.ssz_verify_merkle_proof
