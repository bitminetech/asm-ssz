import SszProofs.X86_64.ssz_subtree_root.Loop6

/-! The hash calls of the closing loop of `ssz_subtree_root`: a hash call from a `CSt`
(`close_hash`), the call through 0x1a9 (`argcall`), and the two branches of a closing turn
from the bit test (`bit_set` from 0x17e, `bit_clear` from 0x1b6), each to 0x1d7. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

/-- One closing turn on the reference side: the new `pending` and `h`. -/
def closeStep (F : Frontier) (k j : Nat) (p : Bool) (hc : ByteArray) : Bool × ByteArray :=
  if k.testBit j then (if p then (true, hashPair (F j) hc) else (true, hashPair (F j) (EthLib.Serialization.Ssz.zeroSubtree j)))
  else if p then (true, hashPair hc (EthLib.Serialization.Ssz.zeroSubtree j)) else (false, hc)

theorem closeRun_step (F : Frontier) (k d j : Nat) (p : Bool) (hc : ByteArray) (hj : j < d) :
    closeRun F k d j p hc = closeRun F k d (j + 1) (closeStep F k j p hc).1 (closeStep F k j p hc).2 := by
  rw [closeRun, if_pos hj]
  unfold closeStep
  cases k.testBit j <;> cases p <;> rfl

/-- The steps of one closing turn (at most). -/
abbrev closeTurn : Nat := 21 + hpSteps

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- A hash call of the closing loop from a `CSt`. -/
theorem close_hash (jc : Nat) (d : Val) (ok : listed st jc [call d] = true)
    (tgt0 : BitVec.ofNat 64 (st.offset + jc) + BitVec.ofNat 64 5 + d = BitVec.ofNat 64 hash_pair.offset)
    (ir : Instr) (okr : listed st (jc + 5) [ir] = true) (irr : Crypto.X86_64.isReturn ir = false) (hjc : jc + 5 < 0x244)
    {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link jc) (left right : Nat) (hl : Node m a left) (hr : Node m a right)
    (rdi : u.regs.get .rdi = nv a.ctx) (rsi : u.regs.get .rsi = nv left)
    (rdx : u.regs.get .rdx = nv right) (rcx : u.regs.get .rcx = nv (hN m a)) :
    ∃ tr f k, k ≤ 1 + hpSteps ∧ SPiece e m a N u f tr k ∧
      CSt e m a f j F (hashPair (rootAt u.mem.read left) (rootAt u.mem.read right)) p ∧ f.rip = pcAt e.link (jc + 5) := by
  obtain ⟨tr, f, k, hk, P, cf, ripf, gf, hf, keepf, slotf⟩ :=
    h.hash_call jc d ok tgt0 ir okr irr hjc u s.l.core pc left right hl hr rdi rsi rdx rcx
  exact ⟨tr, f, 1 + k, by omega, P, ⟨⟨cf, by rw [gf .rbp (by simp [calleeSaved])]; exact s.l.rbp,
    h.fr_keep s.l.fr keepf, hf, h.wz_keep s.l.wz keepf⟩, by rw [slotf 0x28 (by omega)]; exact s.p28⟩, ripf⟩

/-- From 0x1a9: the argument pair and the call at 0x1af, `jmp` to 0x1d7. -/
theorem argcall {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link 0x1a9) (left right : Nat) (hl : Node m a left) (hr : Node m a right)
    (rsi : u.regs.get .rsi = nv left) (rdx : u.regs.get .rdx = nv right) :
    ∃ tr f k, k ≤ 4 + hpSteps ∧ SPiece e m a N u f tr k ∧
      CSt e m a f j F (hashPair (rootAt u.mem.read left) (rootAt u.mem.read right)) p ∧ f.rip = pcAt e.link 0x1d7 := by
  have c := s.l.core
  obtain ⟨tr1, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x1a9 _ l_argP u pc
    (argP_straight u c.live e.link (h.text_core c)) argP_plain (by rw [argP_access u c.live]; exact safeAcc_nil _ _)
    (fun x hx => by rw [argP_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, fl1, rdi1, rcx1, oth1⟩ := argP_facts u c.live
  generalize hs1 : runBlock [movR .rdi .rbx, movR .rcx .r15] u = s1 at p1 l1 rip1 mem1 fl1 rdi1 rcx1 oth1
  have m1 : CSt e m a s1 j F hc p := h.cst_transfer s l1 (by rw [fl1]; exact c.df)
    (fun g hg => oth1 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)
      (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)) mem1
  obtain ⟨tr2, f, k2, hk2, p2, cf, ripf⟩ := h.close_hash 0x1af _ l_callP (by decide) _ l_jmpP2 rfl (by decide) m1
    (by rw [rip1, pc, pcOf_next]) left right hl hr (by rw [rdi1, c.rbx])
    (by rw [oth1 .rsi (by decide) (by decide), rsi]) (by rw [oth1 .rdx (by decide) (by decide), rdx])
    (by rw [rcx1, c.r15])
  rw [mem1] at cf
  have p3 := jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x1b4 2 0x1d7 _ l_jmpP2 (t_jmpP2 e.link) (by decide)
    h.adm.valid f ripf cf.l.core.live (h.text_core cf.l.core) (by rw [cf.l.core.rsp]; exact h.dsp)
  exact ⟨_, _, _, by simp only [List.length_cons, List.length_nil]; omega, (p1.append p2).append p3, h.cst_transfer cf cf.l.core.live cf.l.core.df
    (fun _ _ => rfl) rfl, rfl⟩

end Setup

end Ssz.X86_64.ssz_subtree_root
