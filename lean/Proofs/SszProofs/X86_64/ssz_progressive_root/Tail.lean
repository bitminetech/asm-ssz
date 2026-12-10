import SszProofs.X86_64.ssz_progressive_root.Loop3

/-! The second loop entered (0x71), the end (0xc6 to the `ret`), and the whole run up to the `ret`
(`to_ret`). -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

theorem rootAt_zeroNode {M : Bytes} {x : Nat} (h : ∀ i, i < 32 → M (addr (x + i)) = 0#8) : rootAt M x = zeroNode := by
  unfold rootAt bytesAt zeroNode
  congr 1
  rw [← List.toArray_replicate]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  intro b hb
  simp only [List.mem_map, List.mem_range] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  show (⟨M (addr (x + i))⟩ : UInt8) = 0
  rw [h i hi]; rfl

/-- The output of a run to the `ret`: the state `W` before it. -/
def ToRet (e : Env) (m : Bytes) (a : Args) (W : Cpu) : Prop :=
  W.ms = none ∧ W.rip = pcAt e.link 0xd6 ∧ W.flags.df = false ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
    (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ W.regs.get .rax = 0 ∧ Saved e W.mem ∧
    (∀ p, ¬stack e p → ¬writable m a p → W.mem.read p = m p) ∧ result m a Status.OK W.mem.read

/-- The accesses of the block that stores the range into the frame. -/
def slotAcc (e : Env) : List DataAccess := [⟨true, SP e + 0, 8⟩, ⟨true, SP e + 8, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- From a state at 0xc6 with the spine in `out`: label 90 to the `ret`. -/
theorem finish {f : Cpu} (c : Core e m a f) (rip : f.rip = pcAt e.link 0xc6)
    (out : rootAt f.mem.read a.out = spineWith (leafF m a) (cnt m a) (lo0 m a) (d0 m a)) :
    ∃ tr W, AP e m a N f W tr 8 (postAcc e) ∧ ToRet e m a W := by
  obtain ⟨tr, W, p, l, r, d, sp, sv, ax, mm⟩ := h.post (f := f) ⟨c.live, h.text_core c, c.df, rip, c.rsp, c.saved⟩
  refine ⟨tr, W, p, l, r, d, sp, sv, ax, by rw [mm]; exact c.saved, by rw [mm]; exact c.keep, ?_⟩
  rw [mm]; exact h.result_of_core c out

/-- The first loop's result into the second loop (0x71): lo and depth to the frame. -/
theorem slot71 {f : Cpu} (b : Base e m a f) (rip : f.rip = pcAt e.link 0x71) {lo d : Nat}
    (hax : f.regs.get .rax = nv lo) (hcx : f.regs.get .rcx = nv d) :
    ∃ tr x, AP e m a N f x tr 2 (slotAcc e) ∧ LS e m a x 0x7a lo d zeroNode ∧
      ∀ i, i < 80 → x.mem.read (addr (a.level + i)) = f.mem.read (addr (a.level + i)) := by
  have r := h.room; have := h.big
  have c := h.core_of_base b
  have t0 := h.text_core c
  have lv := b.live
  obtain ⟨tr1, p1⟩ := block_ap (e := e) (m := m) (a := a) (N := N) 0x71 slotB l_slot f rip
    (slot_straight f lv e.link t0 (fun dd hdd => by
      rw [b.rsp]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hdd
      rcases hdd with rfl | rfl
      · exact h.sp_text 0 (by decide)
      · exact h.sp_text 8 (by decide)))
    slot_plain (by
      rw [slot_access f lv, b.rsp]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      left
      rcases hacc with rfl | rfl <;> simp only at hj ⊢
      · exact h.sp_stack 0 (by decide) j hj
      · exact h.sp_stack 8 (by decide) j hj)
    (fun x hx => by rw [slot_rsp f lv x hx, b.rsp]; exact h.dsp)
  have p1 := p1.congr (A' := slotAcc e) (by rw [slot_access f lv, b.rsp] <;> rfl)
  obtain ⟨l1, rip1, mem1, fl1, oth1⟩ := slot_facts f lv
  generalize hs1 : runBlock slotB f = s1 at p1 l1 rip1 mem1 fl1 oth1
  have Mu : s1.mem = (f.mem.writeSize .q (fs e 0) (nv lo)).writeSize .q (fs e 8) (nv d) := by
    rw [mem1]
    show (f.mem.writeSize .q (f.regs.get .rsp + 0) (f.regs.get .rax)).writeSize .q (f.regs.get .rsp + 8) (f.regs.get .rcx) = _
    rw [b.rsp, show SP e + 0 = fs e 0 from sp_add (e := e) 0, show SP e + 8 = fs e 8 from sp_add (e := e) 8, hax, hcx]
  have core1 : Core e m a s1 := (h.core_store (h.core_store c 0 (Or.inl rfl) (nv lo)) 8 (Or.inr rfl) (nv d)).congr' l1
    (by rw [fl1]; exact c.df) (fun q _ => by show s1.regs.get q = f.regs.get q; exact oth1 q) Mu
  have lvk : ∀ i, i < 80 → s1.mem.read (addr (a.level + i)) = f.mem.read (addr (a.level + i)) := fun i hi => by
    have wl := h.within_lvl i hi
    have ns := h.level_not_stack _ wl
    rw [Mu, h.store_fs_off _ 8 (by omega) _ _ ns, h.store_fs_off _ 0 (by omega) _ _ ns]
  refine ⟨tr1, s1, p1, ⟨core1, by rw [rip1, rip]; exact pcOf_next pr e.link 0x71 9, ?_, ?_, ?_⟩, lvk⟩
  · rw [Mu, h.slot_other _ 0 8 (by omega) (by omega) (by omega)]; exact load_store _ _ _
  · rw [Mu]; exact load_store _ _ _
  · apply rootAt_zeroNode
    intro i hi
    have hw : Within a.out 32 (addr (a.out + i)) := by
      have of := h.outFits
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    have ns := h.out_not_stack _ hw
    show s1.mem.read _ = 0#8
    rw [Mu, h.store_fs_off _ 8 (by omega) _ _ ns, h.store_fs_off _ 0 (by omega) _ _ ns]
    exact b.mem.zero i hi

end Setup

end Ssz.X86_64.ssz_progressive_root
