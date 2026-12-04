import SszProofs.X86_64.ssz_value_level.Paths

/-! The whole run of `ssz_value_level` from an admissible entry. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem runTop :
    ∃ Mf, Fin e.link e.cpu (trTop (u64At m) a.ctx a.node a.slot a.level (e.cpu.regs.get .rsp)).1
      (trTop (u64At m) a.ctx a.node a.slot a.level (e.cpu.regs.get .rsp)).2 Mf ∧ Keep e a Mf ∧
      (NoWrap m a → PackedFits m a →
        HoldsLevel Mf.read a.level (valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a))) := by
  obtain ⟨u, R, k, tt, r8, r9, r10, r11, rdx, rsi, rdi, rcx, rsp⟩ := h.pro
  have st : At1 (e := e) (m := m) (a := a) u R := ⟨tt, r8, r9, r10, r11, rdx, rsi, rdi, rcx, rsp⟩
  by_cases hF : F m a = 0
  · obtain ⟨Mf, fin, kf, lf⟩ := h.top_place st hF
    exact ⟨Mf, k.fin fin, kf, lf⟩
  · obtain ⟨Mf, fin, kf, lf⟩ := h.top_nested st hF
    exact ⟨Mf, k.fin fin, kf, lf⟩

end Setup

end Ssz.X86_64.ssz_value_level
