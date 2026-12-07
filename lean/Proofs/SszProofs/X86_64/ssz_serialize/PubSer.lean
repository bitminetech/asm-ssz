import SszProofs.X86_64.ssz_serialize.Equal
import SszProofs.X86_64.ssz_serialize_size.PubPair

/-! The local parts of `ssz_serialize` after the measuring call with their instructions and
access lists, for the two-run proof of the public trace: any piece of the right length from the
state has the listed instructions (`instrs_of`), whichever branch it takes. -/
namespace Ssz.X86_64.ssz_serialize
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference SerTop
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD)
open Ssz.X86_64.ssz_hash_tree_root (movE jmpI)

theorem hdr_call_plain : ∀ i ∈ hdrB ++ argB, isCall i = false := by
  intro i hi
  simp only [List.mem_append] at hi
  rcases hi with hi | hi
  · exact (hdr_plain i hi).2
  · exact (arg_plain i hi).2

theorem mid_call_plain : ∀ i ∈ midB ++ [jaI], isCall i = false := by
  intro i hi
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact (mid_plain i hi).2
  · rfl

theorem mid_ja_access (f : Cpu) (live : f.ms = none) :
    accessList (observe f (midB ++ [jaI])) = [⟨false, f.regs.get .rsp + 0x20, 8⟩, ⟨false, f.regs.get .r15 + 0, 8⟩] := by
  rw [observe_append, accessList_append, mid_access f live]
  simp [observe, accessList, jaI, accessOf_jcc]

theorem zj_access (s : Cpu) : accessList (observe s [zeroD, jmpI]) = [] := SerTop.zj_access s

namespace Setup'
variable {e : Env} {m : Bytes} {a : SerTop.Args} {R : Address → Prop} (h : SerTop.Setup serialize e m a R)
include h

/-- Any piece of four instructions from the state after the measuring call is `midB` and `ja`. -/
theorem mid_x {f : Cpu} {n : Nat} (hf : M2 serialize e m a 0xc4 n f) {tr : List (Val × Instr)} {g : Cpu}
    (P : SPiece e m a R f g tr 4) : tr.map Prod.snd = midB ++ [jaI] := by
  obtain ⟨T1, R1, E1⟩ := SerTop.rebuild serialize serCode.member e.link 0xc4 midB l_mid f hf.rip
    (mid_straight f hf.live e.link hf.text)
  obtain ⟨l1, rip1, mem1, r131, cf1, zf1, df1, g1⟩ := mid_facts f hf.live
  generalize hs1 : runBlock midB f = s1 at R1 l1 rip1 mem1 r131 cf1 zf1 df1 g1
  have pc1 : s1.rip = pcOf serialize e.link 0xd0 := by rw [rip1, hf.rip, pcOf_next]
  have t1 : TextLoaded e.link s1.mem := by rw [mem1]; exact hf.text
  have R2 := one_run serialize serCode.member e.link 0xd0 jaI l_ja s1 pc1 l1 t1
  obtain rfl := SerTop.instrs_of P (R1.append R2) (by
    simp only [List.length_append, List.length_singleton]
    rw [← List.length_map (f := Prod.snd) (as := T1), E1]; rfl)
  simp only [List.map_append, E1, List.map_cons, List.map_nil]

/-- Any piece of nine instructions from the state before the header block is `hdrB` and `argB`. -/
theorem hdr_x (hb : SerTop.Big m a) {g : Cpu} {n : Nat} (hfit : n + 24 ≤ a.outN)
    (hg : M2 serialize e m a 0xd2 n g) {tr : List (Val × Instr)} {w : Cpu} (P : SPiece e m a R g w tr 9) :
    tr.map Prod.snd = hdrB ++ argB := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have oF := h.outFit
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 104) := rfl
  have cN : curN e = (e.cpu.regs.get .rsp).toNat - 104 + 32 := by unfold curN; omega
  have a8 : g.regs.get .r15 + 8 = nv (a.out + 8) := by rw [hg.r15, ofNat_add_lit]
  have a16 : g.regs.get .r15 + 0x10 = nv (a.out + 16) := by rw [hg.r15, ofNat_add_lit]
  have aw : g.regs.get .rbx + 0x10 = nv (a.scratch + 112) := by rw [hg.rbx, ofNat_add_lit]
  have ac : g.regs.get .rsp + 0x20 = nv (curN e) := by rw [hg.rsp, spv, ofNat_add_lit, cN]
  have outW (x : Nat) (lo : a.out ≤ x) (hi : x < a.out + a.outN) : SerTop.W m a (nv x) := by
    left; unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  have t8 : TextApart e.link (g.regs.get .r15 + 8) := by
    rw [a8]; exact h.textApart_writable _ (by omega) (fun k hk => outW _ (by omega) (by omega))
  have t16 : TextApart e.link (g.regs.get .r15 + 0x10) := by
    rw [a16]; exact h.textApart_writable _ (by omega) (fun k hk => outW _ (by omega) (by omega))
  have tw : TextApart e.link (g.regs.get .rbx + 0x10) := by
    rw [aw]; exact h.textApart_writable _ (by omega) (fun k hk => h.scr_w _ (by omega) (by omega))
  have tc : TextApart e.link (g.regs.get .rsp + 0x20) := by
    rw [ac]; exact h.textApart_stack _ (by unfold curN; omega) (by unfold curN; omega)
  obtain ⟨T1, R1, E1⟩ := SerTop.rebuild serialize serCode.member e.link 0xd2 hdrB l_hdr g hg.rip
    (hdr_straight g hg.live e.link hg.text t8 t16 tw tc)
  obtain ⟨l1, rip1, mem1, fl1, g1⟩ := hdr_facts g hg.live
  generalize hs1 : runBlock hdrB g = s1 at R1 l1 rip1 mem1 fl1 g1
  have text1 : TextLoaded e.link s1.mem := by
    rw [mem1]; unfold hdrM
    rw [textLoaded_store tc, textLoaded_store tw, textLoaded_store t16, textLoaded_store t8]
    exact hg.text
  have pc1 : s1.rip = pcOf serialize e.link 0xef := by rw [rip1, hg.rip, pcOf_next]
  obtain ⟨T2, R2, E2⟩ := SerTop.rebuild serialize serCode.member e.link 0xef argB l_arg2 s1 pc1
    (arg_straight s1 l1 e.link text1)
  obtain rfl := SerTop.instrs_of P (R1.append R2) (by
    rw [List.length_append, ← List.length_map (f := Prod.snd) (as := T1), ← List.length_map (f := Prod.snd) (as := T2),
      E1, E2]; rfl)
  simp only [List.map_append, E1, E2]

/-- The header block's access list. -/
theorem hdr_arg_access {g : Cpu} (live : g.ms = none) :
    accessList (observe g (hdrB ++ argB)) = [⟨true, g.regs.get .r15 + 8, 8⟩, ⟨true, g.regs.get .r15 + 0x10, 8⟩,
      ⟨true, g.regs.get .rbx + 0x10, 8⟩, ⟨true, g.regs.get .rsp + 0x20, 8⟩] := by
  rw [observe_append, accessList_append, hdr_access g live, arg_access, List.append_nil]

/-- Label 80 at 262 from a frame state: its instruction. -/
theorem err_at_x {u : Cpu} (live : u.ms = none) (text : TextLoaded e.link u.mem)
    (rip : u.rip = pcOf serialize e.link 262) {tr : List (Val × Instr)} {g : Cpu}
    (P : SPiece e m a R u g tr 1) : tr.map Prod.snd = [movE] := by
  obtain rfl := SerTop.instrs_of P (one_run serialize serCode.member e.link 262 movE serCode.l_err u rip live text) rfl
  rfl

/-- `xor %eax, %eax; jmp 90f` after the writing call: its instructions. -/
theorem fin2_x {f : Cpu} (live : f.ms = none) (text : TextLoaded e.link f.mem)
    (rip : f.rip = pcOf serialize e.link 0x102) {tr : List (Val × Instr)} {g : Cpu}
    (P : SPiece e m a R f g tr 2) : tr.map Prod.snd = [zeroD, jmpI] := by
  have R1 := one_run serialize serCode.member e.link 0x102 zeroD l_zero f rip live text
  have st := zeroEax_step f live 2
  rw [show X86.step zeroD f = _ from st] at R1
  generalize hz : ({f with regs := f.regs.set .rax 0, rip := f.rip + BitVec.ofNat 64 2, flags := Flags.logic .d 0 (f.oracle.bits f.oracle.cursor) f.flags, oracle := f.oracle.draw.2} : Cpu) = z at R1
  have zl : z.ms = none := by rw [← hz]; exact live
  have zp : z.rip = pcOf serialize e.link 0x104 := by rw [← hz]; show f.rip + _ = _; rw [rip, pcOf_next]
  have zm : z.mem = f.mem := by rw [← hz]
  have R2 := one_run serialize serCode.member e.link 0x104 jmpI l_jmp z zp zl (by rw [zm]; exact text)
  obtain rfl := SerTop.instrs_of P (R1.append R2) rfl
  rfl

end Setup'

end Ssz.X86_64.ssz_serialize
