import SszProofs.X86_64.ssz_decode_value.DecodePubWriteSteps
import SszProofs.X86_64.ssz_decode_value.PathB2

/-! The actual writing branch of WRITE_PARTREF, with its public observations. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Crypto.ARM64.Imported (DataAccess)

def partRefWriterCode (src count : GPR) : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .rbx, disp := 0x10#64}) (.imm 0), 5⟩,
    ⟨.jcc .e 13, 2⟩, ⟨.mov .q (.reg .rdx) (.reg src), 3⟩,
    ⟨.bin .sub .q (.reg .rdx) (.reg .r15), 3⟩,
    ⟨.mov .q (.mem {base := some .r14, disp := 0}) (.reg .rdx), 3⟩,
    ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg count), 4⟩]

def partRefWriterAccess (a : Args) (r : Nat) : List DataAccess :=
  [⟨false, nv a.ctx + 0x10#64, 8⟩, ⟨true, nv r + 0#64, 8⟩, ⟨true, nv r + 8#64, 8⟩]

set_option maxHeartbeats 2500000 in
theorem partRefWriterObserved {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {s : DState} {J r b count : Nat} {src countReg : GPR}
    (C : Core e m a u) (cur : CurAt e m a u s) (pc : u.rip = pcOf dv e.link J)
    (wr : writes m a = true) (countOff : countReg ≠ .rdx)
    (dst : u.regs.get .r14 = nv r) (base : u.regs.get .r15 = nv b)
    (srcReg : u.regs.get src = nv s.next) (nreg : u.regs.get countReg = nv count)
    (baseFit : b ≤ s.next) (srcFit : s.next < 2 ^ 64) (countFit : count < 2 ^ 64)
    {fin : DState} (hfin : walk m a = .ok fin) (hmem : partRefWrite r s.next b count ∈ fin.writes)
    (storePrefix : ∃ ws, fin.writes = (s.store (partRefWrite r s.next b count)).writes ++ ws)
    (i₁ : listed dv J [⟨.bin .cmp .q (.mem {base := some .rbx, disp := 0x10#64}) (.imm 0), 5⟩] = true)
    (i₂ : listed dv (J + 5) [⟨.jcc .e 13, 2⟩] = true)
    (i₃ : listed dv (J + 7) [⟨.mov .q (.reg .rdx) (.reg src), 3⟩] = true)
    (i₄ : listed dv (J + 10) [⟨.bin .sub .q (.reg .rdx) (.reg .r15), 3⟩] = true)
    (i₅ : listed dv (J + 13) [⟨.mov .q (.mem {base := some .r14, disp := 0}) (.reg .rdx), 3⟩] = true)
    (i₆ : listed dv (J + 16) [⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg countReg), 4⟩] = true) :
    ∃ tr v, DPiece e m a u v tr 6 ∧ Core e m a v ∧ v.rip = pcOf dv e.link (J + 20) ∧
      CurAt e m a v (s.store (partRefWrite r s.next b count)) ∧
      (∀ g, g ≠ .rdx → v.regs.get g = u.regs.get g) ∧
      (∀ q, stack e q → v.mem.read q = u.mem.read q) ∧
      tr.map Prod.snd = partRefWriterCode src countReg ∧
      accessList (observe u (tr.map Prod.snd)) = partRefWriterAccess a r := by
  have mode : ctxWrite m a.ctx ≠ 0 := by intro z; simp [writes, z] at wr
  obtain ⟨t₁, v₁, p₁, c₁, q₁, m₁, g₁, x₁, a₁⟩ := mode_write_fall h C cur pc mode (d := 13) i₁ i₂
  have pc₁ : v₁.rip = pcOf dv e.link (J + 7) := by simpa only [Nat.add_assoc] using q₁
  obtain ⟨t₂, v₂, p₂, c₂, q₂, m₂, g₂, x₂, a₂⟩ := mov_piece3 h c₁ i₃ pc₁ (by decide)
  have pc₂ : v₂.rip = pcOf dv e.link (J + 10) := by simpa only [Nat.add_assoc] using q₂
  obtain ⟨t₃, v₃, p₃, c₃, q₃, m₃, g₃, x₃, a₃⟩ := sub_piece3 h c₂ i₄ pc₂ (by decide)
  have pc₃ : v₃.rip = pcOf dv e.link (J + 13) := by simpa only [Nat.add_assoc] using q₃
  have regs (g : GPR) (hg : g ≠ .rdx) : v₃.regs.get g = u.regs.get g := by
    rw [g₃, Regs.get_set_ne _ _ _ _ hg.symm, g₂, Regs.get_set_ne _ _ _ _ hg.symm, g₁]
  have diff : v₃.regs.get .rdx = nv (s.next - b) := by
    rw [g₃, Regs.get_set_same, g₂, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide), g₁, srcReg, base,
      nv_sub baseFit srcFit]
  have mem := m₃.trans (m₂.trans m₁)
  obtain ⟨t₄, v₄, p₄, c₄, cur₄, q₄, x₄, a₄, g₄, stack₄⟩ :=
    h.pr2_piece c₃ (CurAt.same cur mem) i₅ (by rw [show J + 13 + 3 = J + 16 by omega]; exact i₆) pc₃
      ((regs _ (by decide)).trans dst) diff ((regs _ countOff).trans nreg) baseFit srcFit countFit wr hfin hmem storePrefix
  have p₁₂ := p₁.append p₂
  have p₁₃ := p₁₂.append p₃
  refine ⟨_, v₄, p₁₃.append p₄, c₄, ?_, cur₄, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_assoc] using q₄
  · intro g hg
    exact (g₄ g).trans (regs g hg)
  · intro p hp
    exact (stack₄ p hp).trans (congrArg (fun mem : Mem => mem.read p) mem)
  · simp [partRefWriterCode, List.map_append, x₁, x₂, x₃, x₄]
  · have a₁₂ := piece_access_append p₁ p₂ a₁ a₂
    have a₁₃ := piece_access_append p₁₂ p₃ a₁₂ a₃
    simpa only [List.append_nil, List.nil_append, List.cons_append, partRefWriterAccess] using
      piece_access_append p₁₃ p₄ a₁₃ a₄

end Ssz.X86_64.ssz_decode_value.DecodePub
