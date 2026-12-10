import SszProofs.X86_64.ssz_progressive_root.Loop1

/-! The step up of the second loop (0xaf to 0xc4, and the `jmp` back to 0x7a). -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of the step up: the new depth, and the read and write of the range start. -/
def upAcc (e : Env) : List DataAccess := [⟨true, SP e + 8, 8⟩, ⟨false, SP e, 8⟩, ⟨true, SP e, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem up {w : Cpu} {lo d : Nat} {acc : ByteArray} (c : LS e m a w 0xaf lo d acc) (hrcx : w.regs.get .rcx = nv d)
    (hd2 : 2 ≤ d) (hd : d ≤ 64) (hlo : 2 ^ (d - 2) ≤ lo) (hlo64 : lo < 2 ^ 64) :
    ∃ tr x, AP e m a N w x tr 6 (upAcc e) ∧ LS e m a x 0x7a (lo - 2 ^ (d - 2)) (d - 2) acc ∧
      ∀ i, i < 80 → x.mem.read (addr (a.level + i)) = w.mem.read (addr (a.level + i)) := by
  have r := h.room; have := h.big
  have t0 := h.text_core c.core
  have lv := c.core.live
  have p2d : 2 ^ (d - 2) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨tr1, p1⟩ := block_ap (e := e) (m := m) (a := a) (N := N) 0xaf upB l_up w c.rip
    (up_straight w lv e.link t0 (fun dd hdd => by
      rw [c.core.rsp]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hdd
      rcases hdd with rfl | rfl
      · exact h.sp_text 0 (by decide)
      · exact h.sp_text 8 (by decide)))
    up_plain (by
      rw [up_access w lv, c.core.rsp]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      left
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · exact h.sp_stack 8 (by decide) j hj
      · exact h.sp0_stack j hj
      · exact h.sp0_stack j hj)
    (fun x hx => by rw [up_rsp w lv x hx, c.core.rsp]; exact h.dsp)
  have p1 := p1.congr (A' := upAcc e) (by rw [up_access w lv, c.core.rsp] <;> rfl)
  obtain ⟨l1, rip1, mem1, df1, rcx1, rdx1, oth1⟩ := up_facts w lv
  generalize hs1 : runBlock upB w = s1 at p1 l1 rip1 mem1 df1 rcx1 rdx1 oth1
  have nd2 : w.regs.get .rcx - 2 = nv (d - 2) := by
    rw [hrcx, show (2 : Val) = nv 2 from rfl]; exact nv_sub_nv 2 d hd2 (by omega)
  have shl' : (1#64 <<< ((w.regs.get .rcx - 2).toNat % 64) : Val) = nv (2 ^ (d - 2)) := by
    rw [nd2, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact shl_one (d - 2) (by omega)
  have Mu : s1.mem = (w.mem.writeSize .q (fs e 8) (nv (d - 2))).writeSize .q (fs e 0) (nv (lo - 2 ^ (d - 2))) := by
    rw [mem1]
    show (w.mem.writeSize .q (w.regs.get .rsp + 8) (w.regs.get .rcx - 2)).writeSize .q (w.regs.get .rsp)
      (((w.mem.writeSize .q (w.regs.get .rsp + 8) (w.regs.get .rcx - 2)).readSize .q (w.regs.get .rsp)) -
        1#64 <<< ((w.regs.get .rcx - 2).toNat % 64)) = _
    rw [c.core.rsp, show SP e + 8 = fs e 8 from sp_add (e := e) 8, sp_fs0, shl', nd2,
      h.slot_other w.mem 0 8 (by omega) (by omega) (by omega), c.lo, nv_sub_nv _ _ hlo hlo64]
  have rsp1 : s1.regs.get .rsp = SP e := by rw [oth1 .rsp (by decide) (by decide), c.core.rsp]
  have core1 : Core e m a s1 := (h.core_store (h.core_store c.core 8 (Or.inr rfl) (nv (d - 2))) 0 (Or.inl rfl)
      (nv (lo - 2 ^ (d - 2)))).congr' l1 (by rw [df1]; exact c.core.df)
    (fun q hq => by
      show s1.regs.get q = w.regs.get q
      rw [oth1 q (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide)])
    Mu
  have pc1 : s1.rip = pcAt e.link 0xc4 := by rw [rip1, c.rip]; exact pcOf_next pr e.link 0xaf 21
  have t1 : TextLoaded e.link s1.mem := h.text_core core1
  have p2 := jmp_ap (e := e) (m := m) (a := a) (N := N) 0xc4 0x7a 0xffffffffffffffb4 l_jmp2 (t_jmp2 e.link)
    (by decide) h.adm.valid s1 pc1 l1 t1 (by rw [rsp1]; exact h.dsp)
  have lvk : ∀ i, i < 80 → s1.mem.read (addr (a.level + i)) = w.mem.read (addr (a.level + i)) := fun i hi => by
    have wl := h.within_lvl i hi
    have ns := h.level_not_stack _ wl
    rw [Mu, h.store_fs_off _ 0 (by omega) _ _ ns, h.store_fs_off _ 8 (by omega) _ _ ns]
  refine ⟨_, _, (p1.append p2).congr (by simp only [List.append_nil]), ⟨core1.congr' l1 core1.df (fun q _ => rfl) rfl, rfl, ?_, ?_, ?_⟩, lvk⟩
  · show s1.mem.readSize .q (fs e 0) = _
    rw [Mu]; exact load_store _ _ _
  · show s1.mem.readSize .q (fs e 8) = _
    rw [Mu, h.slot_other _ 8 0 (by omega) (by omega) (by omega)]; exact load_store _ _ _
  · show rootAt s1.mem.read a.out = _
    rw [← c.out]
    apply rootAt_same
    intro i hi
    have hw : Within a.out 32 (addr (a.out + i)) := by
      have of := h.outFits
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    have ns := h.out_not_stack _ hw
    show s1.mem.read _ = w.mem.read _
    rw [Mu, h.store_fs_off _ 0 (by omega) _ _ ns, h.store_fs_off _ 8 (by omega) _ _ ns]

end Setup

end Ssz.X86_64.ssz_progressive_root
