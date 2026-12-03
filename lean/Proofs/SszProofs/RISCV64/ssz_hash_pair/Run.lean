import SszProofs.RISCV64.ssz_hash_pair.CallEntry

/-! The whole call of `ssz_hash_pair`: `pre`, the checked `crypto_sha256` call
through asm-crypto's `caller_result`, then `li a0, 0` and LEAVE. -/

namespace Ssz.RISCV64.ssz_hash_pair

open Crypto.RISCV64
open Ssz.Contract.HashPair
open Ssz.Layout (Within Apart Fits u64At rootAt)
open Ssz.RISCV64 (shaBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (InTop slot savedReg leaveAcc)
open Ssz.RISCV64.Copy32 (regKeep regSet pcN)

def postAcc (base sp : Addr) : List Access :=
  [.fetch (base + BitVec.ofNat 64 0x107c) 2] ++ leaveAcc base 0x107e sp

/-- All accesses of one call, given the state at the `crypto_sha256` entry. -/
def runAcc (e : Env) (m : Bytes) (a : Args) (c : CPU) : List Access :=
  preAcc e.base (e.cpu.reg 2) a.ctx a.left a.right (sha m a) ++
    accessTrace (callCode 64) c ++ postAcc e.base (e.cpu.reg 2)

/-- The modeled instruction count of one call. -/
def steps : Nat := 34 + callSteps 64 + 14

theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]

theorem post {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {u : CPU}
    (auth : Auth e.cpu.mem u.mem) (pc : u.pc = e.base + BitVec.ofNat 64 0x107c)
    (r2 : u.reg 2 = e.cpu.reg 2 + -(BitVec.ofNat 64 96))
    (slots : ∀ k, k < 11 → u.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)) :
    ∃ f, Done e.base u f (postAcc e.base (e.cpu.reg 2)) 14 [] ∧ f.reg 10 = 0 ∧ f.pc = e.cpu.reg 1 ∧
      f.reg 2 = e.cpu.reg 2 ∧ (∀ k, k < 11 → f.reg (savedReg k) = e.cpu.reg (savedReg k)) ∧
      (∀ x, x ≠ 2 → x ≠ 10 → (∀ k, k < 11 → x ≠ savedReg k) → f.reg x = u.reg x) ∧ f.mem = u.mem := by
  have F := facts ent adm
  have placed := adm.placed
  have sp := span
  have hS : 96 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  obtain ⟨t, g, pt, rt, mt⟩ := Ssz.RISCV64.Ops.addi (N := 0x107c) (k := 2) 0 placed auth pc (by omega)
    (by decide) ssz_hash_pair.Listed.at_6c
  have ux : ∀ x, x ≠ 10 → t.reg x = u.reg x := fun x h => regKeep rt x h
  obtain ⟨f, gf, pf, r2f, rkf, rxf, mf⟩ := Ssz.RISCV64.FrameMacros.leave (N := 0x107e) (F := 96) (e.cpu.reg 2)
    placed g.auth (pcN pt (by decide)) (by omega) (by decide) (by decide) (by decide) hS F.spA
    (by rw [ux 2 (by decide), r2])
    (by
      intro k hk
      match k, hk with
      | 0, _ => exact ssz_hash_pair.Listed.at_6e
      | 1, _ => exact ssz_hash_pair.Listed.at_70
      | 2, _ => exact ssz_hash_pair.Listed.at_72
      | 3, _ => exact ssz_hash_pair.Listed.at_74
      | 4, _ => exact ssz_hash_pair.Listed.at_76
      | 5, _ => exact ssz_hash_pair.Listed.at_78
      | 6, _ => exact ssz_hash_pair.Listed.at_7a
      | 7, _ => exact ssz_hash_pair.Listed.at_7c
      | 8, _ => exact ssz_hash_pair.Listed.at_7e
      | 9, _ => exact ssz_hash_pair.Listed.at_80
      | 10, _ => exact ssz_hash_pair.Listed.at_82)
    (by rw [ssz_hash_pair.Listed.at_84]; rfl) ssz_hash_pair.Listed.at_86
    (fun j h0 h1 => (adm.stackPerm _ (stack_sub e h0 (by omega) (by have := F.spLo; omega))).1)
  have sl : ∀ k, k < 11 → t.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k) := by
    intro k hk; rw [mt]; exact slots k hk
  refine ⟨f, (g.done gf).cast rfl rfl rfl, ?_, ?_, r2f, ?_, ?_, by rw [mf, mt]⟩
  · rw [rxf 10 (by decide) (fun k hk => by
        match k, hk with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => decide),
      regSet (by decide) rt]; rfl
  · rw [pf, sl 0 (by decide)]
    exact aligned_return _ adm.raEven
  · intro k hk; rw [rkf k hk, sl k hk]
  · intro x h2 h10 hs; rw [rxf x h2 hs, ux x h10]

/-- The whole call. -/
theorem run {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    ∃ c f, Done e.base e.cpu f (runAcc e m a c) steps ["crypto_sha256"] ∧
      CallerEntry (shaBase e.base) c (shaMessage m a) 88 ∧
      c.pc = shaBase e.base ∧ c.reg 1 = e.base + BitVec.ofNat 64 0x107c ∧
      c.reg 2 = e.cpu.reg 2 + -(BitVec.ofNat 64 96) ∧ c.reg 10 = BitVec.ofNat 64 (sha m a) ∧
      c.reg 11 = BitVec.ofNat 64 a.out ∧
      f.reg 10 = 0 ∧ f.pc = e.cpu.reg 1 ∧ f.reg 2 = e.cpu.reg 2 ∧
      (∀ r ∈ Machine.calleeSaved, f.reg r = e.cpu.reg r) ∧
      (∀ p, ¬Machine.stack bound e p → ¬Within a.out 32 p → ¬Within (sha m a + 24) 64 p →
        f.mem.read8 p = m p) ∧
      rootAt (fun p => f.mem.read8 p) a.out = Ssz.Reference.hashPair (rootAt m a.left) (rootAt m a.right) := by
  have F := facts ent adm
  obtain ⟨c, gpre, pc, r1, r2, r10, r11, saved, slots, memOut, msgL, msgR⟩ := pre ent adm
  have entryC := call_entry ent adm gpre.auth pc r1 r2 r10 r11 memOut msgL msgR
  obtain ⟨u, path, perms, result, frame⟩ := Ssz.RISCV64.Seg.sha_path _ c _ _ entryC
  have size : (shaMessage m a).bytes.size = 64 := msg_size m a
  rw [size] at path perms
  have gsha := Ssz.RISCV64.Seg.Seg.sha 0 gpre.auth path perms
    (by rw [pc, BitVec.sub_self]; decide +kernel) adm.placed.window (call_has_return 64)
  rw [call_instruction_count] at gsha
  have spN : (c.reg 2).toNat = (e.cpu.reg 2).toNat - 96 := by
    have := F.spLo; rw [r2]; bv_omega
  -- the frame survives the call
  have keep : ∀ p, ¬(callerStack c).Contains p → ¬(callerOutput c).Contains p → u.mem.read8 p = c.mem.read8 p :=
    fun p h1 h2 => read8_same p (frame p h1 h2)
  have outN : (BitVec.ofNat 64 a.out).toNat = a.out := toNat_ofNat_of (by have := F.oF; omega)
  have stO := F.stO
  unfold StackOut at stO
  have slotsU : ∀ k, k < 11 → u.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k) := by
    intro k hk
    rw [Ssz.RISCV64.Bytes.read64_eq c.mem u.mem _ (fun i hi => keep _ ?_ ?_), slots k hk]
    · unfold callerStack Crypto.Baseline.Region.Contains entryStack
      simp only
      rw [r2]
      have := F.spLo
      unfold slot; bv_omega
    · unfold callerOutput Crypto.Baseline.Region.Contains
      simp only
      rw [r11, outN]
      have := F.spLo
      unfold slot; bv_omega
  obtain ⟨f, gpost, f10, fpc, f2, fsaved, fx, fmem⟩ := post ent adm gsha.auth (result.pc.trans r1)
    (result.sp.trans r2) slotsU
  refine ⟨c, f, ((gpre.trans gsha).done gpost).cast rfl rfl rfl, entryC, pc, r1, r2, r10, r11, f10, fpc, f2,
    ?_, ?_, ?_⟩
  · intro r hr
    have notS : ∀ k, k < 11 → (8 : Reg) ≠ savedReg k := by decide
    have notS' : ∀ k, k < 11 → (27 : Reg) ≠ savedReg k := by decide
    simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fx 8 (by decide) (by decide) notS]
      have h8 : u.reg 8 = c.reg 8 := by
        have := congrArg (fun v : Vector Addr 8 => v[0]) result.restored
        simpa [savedRegisters] using this
      rw [h8]
      exact saved 8 (by simp [Machine.calleeSaved])
    · exact fsaved 1 (by decide)
    · exact fsaved 2 (by decide)
    · exact fsaved 3 (by decide)
    · exact fsaved 4 (by decide)
    · exact fsaved 5 (by decide)
    · exact fsaved 6 (by decide)
    · exact fsaved 7 (by decide)
    · exact fsaved 8 (by decide)
    · exact fsaved 9 (by decide)
    · exact fsaved 10 (by decide)
    · rw [fx 27 (by decide) (by decide) notS', result.untouched 27 (by decide)]
      exact saved 27 (by simp [Machine.calleeSaved])
  · intro p hs ho hw
    rw [fmem, keep p ?_ ?_]
    · exact memOut p (fun ht => hs (stack_of_top ht)) hw
    · intro hc
      unfold callerStack Crypto.Baseline.Region.Contains entryStack at hc
      simp only at hc
      rw [r2] at hc
      apply hs
      have := F.spLo
      unfold Machine.stack bound; bv_omega
    · intro hc
      unfold callerOutput Crypto.Baseline.Region.Contains at hc
      simp only [r11, outN] at hc
      exact ho ⟨hc.1, hc.2⟩
  · have dig := result.digest
    rw [r11] at dig
    rw [← fmem] at dig
    rw [root_of_digest f.mem (fun p => f.mem.read8 p) (fun _ => rfl) a.out (msgBytes m a)
      (by rw [msg_size]; decide) dig]
    rfl

end Ssz.RISCV64.ssz_hash_pair
