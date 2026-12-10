import SszProofs.X86_64.ssz_build_proof.Head
import SszProofs.X86_64.ssz_level_leaf.Final
import SszProofs.X86_64.ssz_hash_pair.Post

/-! The status labels of `ssz_build_proof` and label 99 (LEAVE 144 at 1291, `ret` at 1308).

`At e j u`: a state at offset `j` with RSP at `SP`, the text loaded and the saved registers
in place. `movE_piece` runs one `mov $c, %eax`, `jmp_piece` one `jmp`, `post` LEAVE. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- A state at offset `j` of the frame. -/
structure At (e : Env) (j : Nat) (g : Cpu) : Prop where
  live : g.ms = none
  text : TextLoaded e.link g.mem
  df : g.flags.df = false
  rip : g.rip = pcAt e.link j
  rsp : g.regs.get .rsp = SP e
  saved : Saved e g.mem

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem slot_addr (c : Nat) (hc : c ≤ 48) :
    SP e + 0x98 + BitVec.ofNat 64 c = nv ((e.cpu.regs.get .rsp).toNat - 48 + c) := by
  have room := h.room
  unfold SP
  rw [show (0x98 : Val) = BitVec.ofNat 64 152 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem rsp_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by have := h.room; omega


/-- One `mov $c, %eax` at `j`. -/
theorem movE_piece {j : Nat} {c : Val} (l : listed bp j [⟨.mov .d (.reg .rax) (.imm c), 5⟩] = true)
    {u : Cpu} (hu : At e j u) :
    ∃ tr g, BPiece e m a u g tr 1 ∧ At e (j + 5) g ∧ g.regs.get .rax = (c &&& Size.d.mask &&& Size.d.mask) ∧
      g.mem = u.mem := by
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member j _ l u hu.rip hu.live hu.text
    rfl rfl (by simp [accessOf_movImmD, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  rw [movImmD_step u hu.live c 5] at p
  refine ⟨_, _, p, ⟨hu.live, hu.text, hu.df, by show u.rip + _ = _; rw [hu.rip, pcOf_next], ?_, hu.saved⟩, ?_, rfl⟩
  · show (u.regs.set .rax _).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp
  · show (u.regs.set .rax _).get .rax = _; rw [Regs.get_set_same]

/-- One `jmp` at `j` to `t`. -/
theorem jmp_piece {j t len : Nat} {d : Val} (l : listed bp j [⟨.jmp (.rel d), len⟩] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 len + d = pcAt e.link t) (ht : t < 1309)
    {u : Cpu} (hu : At e j u) :
    ∃ tr g, BPiece e m a u g tr 1 ∧ At e t g ∧ g.regs = u.regs ∧ g.mem = u.mem ∧ g.flags = u.flags := by
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member j _ l u hu.rip hu.live hu.text
    rfl rfl (by simp [accessOf_jmp, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  have cn : canonical (u.rip + BitVec.ofNat 64 len + d) = true := by
    rw [hu.rip, tgt]; exact pcOf_canonical bp member e.link h.adm.valid t (by rw [size_eq]; exact ht)
  rw [jmp_step u hu.live d len cn] at p
  exact ⟨_, _, p, ⟨hu.live, hu.text, hu.df, by show u.rip + _ + _ = _; rw [hu.rip, tgt], hu.rsp, hu.saved⟩,
    rfl, rfl, rfl⟩

/-- From label 99 to the `ret`: 7 instructions; RAX kept. -/
theorem post {f : Cpu} (hf : At e 1291 f) :
    ∃ tr W, BPiece e m a f W tr 7 ∧ W.ms = none ∧ W.rip = pcAt e.link 1308 ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = f.regs.get .rax ∧ W.mem = f.mem := by
  have room := h.room
  have dsp := h.dsp
  obtain ⟨lw, pw, rw', w15, w14, w13, w12, wbp, wbx, gw, mw⟩ := leave_final f hf.live 0x98 7
  have sl (k : Nat) (hk : k ≤ 5) : slot f 0x98 k = (M1 e).readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) := by
    unfold slot
    rw [hf.rsp, h.slot_addr (8 * k) (by omega)]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    exact hf.saved _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  obtain ⟨s15, s14, s13, s12, sbp, sbx⟩ := ssz_hash_pair.pushMem_slot e.cpu.mem (e.cpu.regs.get .rsp) e.cpu h.rsp_ge
  have rsps := leave_rsp f hf.live 0x98 7
  rw [hf.rsp] at rsps
  have safe : SafeAcc e (Allowed e m a) (accessList (observe f (leaveCode 0x98 7))) := by
    rw [leave_access f hf.live, hf.rsp]
    intro acc hacc j hj
    left
    have st' (c : Nat) (hc : c ≤ 40) (hj : j < 8) : stack e (SP e + 0x98 + BitVec.ofNat 64 c + BitVec.ofNat 64 j) := by
      rw [h.slot_addr c (by omega), ← BitVec.ofNat_add]
      apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · have := st' 0 (by omega) hj; simpa using this
    · exact st' 8 (by omega) hj
    · exact st' 16 (by omega) hj
    · exact st' 24 (by omega) hj
    · exact st' 32 (by omega) hj
    · exact st' 40 (by omega) hj
  have dep : ∀ x ∈ observe f (leaveCode 0x98 7), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 5792 := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    have d (c : Nat) (hc : c ≤ 48) : (e.cpu.regs.get .rsp + 8 - (SP e + 0x98 + BitVec.ofNat 64 c)).toNat ≤ 5792 := by
      rw [h.slot_addr c hc]
      exact h.depth_le _ (48 - c) (by omega) (by rw [h.rsp_sub (48 - c) (by omega)]; exact congrArg nv (by omega))
    rcases this with c | c | c | c | c | c | c <;> rw [c]
    · exact dsp
    · have := d 0 (by omega); simpa using this
    · exact d 8 (by omega)
    · exact d 16 (by omega)
    · exact d 24 (by omega)
    · exact d 32 (by omega)
    · exact d 40 (by omega)
  obtain ⟨tr2, p2⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1291 (leaveCode 0x98 7)
    l_leave f hf.rip (leave_straight f hf.live _ _ _ hf.text) (leave_plain _ _) safe dep
  refine ⟨_, _, p2, lw, by rw [pw, hf.rip, pcOf_next], by rw [ssz_level_leaf.leave_df f hf.live, hf.df], ?_, ?_,
    gw .rax (by simp), mw⟩
  · rw [rw', hf.rsp]; unfold SP
    rw [show (0x98 : Val) = BitVec.ofNat 64 152 from rfl, ← BitVec.ofNat_add,
      show (48 : Val) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt (by omega)]; omega
  · intro g hg
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wbx, sl 5 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 5 = (e.cpu.regs.get .rsp).toNat - 8 by omega]; exact sbx
    · rw [wbp, sl 4 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 4 = (e.cpu.regs.get .rsp).toNat - 16 by omega]; exact sbp
    · rw [w12, sl 3 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 3 = (e.cpu.regs.get .rsp).toNat - 24 by omega]; exact s12
    · rw [w13, sl 2 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 2 = (e.cpu.regs.get .rsp).toNat - 32 by omega]; exact s13
    · rw [w14, sl 1 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 1 = (e.cpu.regs.get .rsp).toNat - 40 by omega]; exact s14
    · rw [w15, sl 0 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 0 = (e.cpu.regs.get .rsp).toNat - 48 by omega]; exact s15

theorem return_read {M : Mem} (sv : Saved e M) :
    M.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  have room := h.room
  have r : e.cpu.regs.get .rsp = BitVec.ofNat 64 (e.cpu.regs.get .rsp).toNat := by simp
  rw [r]
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  have v : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat + j)).toNat = (e.cpu.regs.get .rsp).toNat + j :=
    toNat_ofNat_lt (by omega)
  rw [sv _ (by omega) (by omega), M1, pushMem_outside _ _ _ h.rsp_ge _ (by omega)]

/-- A refusal label `mov $c, %eax; jmp 99f` at `j`, `t = j + 5` the `jmp`. -/
theorem refuse {j : Nat} {c d : Val} (l1 : listed bp j [⟨.mov .d (.reg .rax) (.imm c), 5⟩] = true)
    (l2 : listed bp (j + 5) [⟨.jmp (.rel d), 2⟩] = true)
    (tgt : pcAt e.link (j + 5) + BitVec.ofNat 64 2 + d = pcAt e.link 1291)
    {u : Cpu} (hu : At e j u) :
    ∃ tr g, BPiece e m a u g tr 2 ∧ At e 1291 g ∧ g.regs.get .rax = (c &&& Size.d.mask &&& Size.d.mask) ∧
      g.mem = u.mem := by
  obtain ⟨t1, g1, p1, a1, r1, m1⟩ := h.movE_piece l1 hu
  obtain ⟨t2, g2, p2, a2, r2, m2, _⟩ := h.jmp_piece l2 tgt (by omega) a1
  exact ⟨_, _, p1.append p2, a2, by rw [r2]; exact r1, by rw [m2, m1]⟩

end Setup

end Ssz.X86_64.ssz_build_proof
