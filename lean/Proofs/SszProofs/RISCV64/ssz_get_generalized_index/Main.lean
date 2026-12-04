import SszProofs.RISCV64.ssz_get_generalized_index.Mask

/-! The `equal` theorem of the RISC-V `ssz_get_generalized_index` (in `Equal.lean`)
and its public-trace theorem. -/

namespace Ssz.RISCV64.ssz_get_generalized_index

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.GetGeneralizedIndex
open Ssz.RISCV64.GG
open Ssz.RISCV64.Machine (Env)

theorem link_mask {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    Link (pubOf e.base (mask m a) a) (e.cpu.reg 2) e :=
  link_of adm (mask m a)
    (fun q hq => agree_mask e.base ent q ((readQ_eq e.base ent (agree_mask e.base ent) q).mp hq))
    (fun q hq => (readQ_facts ent e.base q ((readQ_eq e.base ent (agree_mask e.base ent) q).mp hq)).2)
    (fun q hq => (readQ_facts ent e.base q ((readQ_eq e.base ent (agree_mask e.base ent) q).mp hq)).1)
    ent.2.2.1.1 ent.2.2.1.2

/-- Section 8, confidentiality: two runs from entries with the same public state and the
same readable bytes have the same reads, writes, calls and step count. -/
theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  have hm : mask m₁ a = mask m₂ a := mask_same ent₁ (fun p hp => agree p hp (fun h => h))
  have hg := good_transfer e₁.base ent₁ (agree_mask e₁.base ent₁)
  obtain ⟨A, n, -, -, -, H⟩ := whole (pubOf e₁.base (mask m₁ a) a) (e₁.cpu.reg 2) hg
  have lk₂ : Link (pubOf e₁.base (mask m₁ a) a) (e₁.cpu.reg 2) e₂ := by
    rw [hb, hm, hsp]; exact link_mask ent₂ adm₂
  obtain ⟨out₁, evs₁, run₁, acc₁, len₁, calls₁, -⟩ := H e₁ (link_mask ent₁ adm₁)
  obtain ⟨out₂, evs₂, run₂, acc₂, len₂, calls₂, -⟩ := H e₂ lk₂
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₁ run₁
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₂ run₂
  have hacc : Machine.accesses evs₁ = Machine.accesses evs₂ := by
    show evs₁.flatMap (·.1) = evs₂.flatMap (·.1)
    rw [acc₁, acc₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Ssz.RISCV64.Footprint.dataBytes_congr hacc hsp hb
  · exact Ssz.RISCV64.Footprint.dataBytes_congr hacc hsp hb
  · show Machine.calls e₁.base evs₁ = Machine.calls e₂.base evs₂
    rw [calls₁, calls₂]
  · show evs₁.length = evs₂.length
    rw [len₁, len₂]

/-- `equal` against the old machine (`Machine.Admissible`, return address outside the
image), from the general one. -/
theorem equal_machine0 :
    spec.Equal .riscv64 stepBound
      (MachineL.machine0 Image.ssz_get_generalized_index args stackB readable writable) :=
  MachineL.equal_restrict equal

theorem public_trace_machine0 :
    spec.PublicTrace (MachineL.machine0 Image.ssz_get_generalized_index args stackB readable writable) :=
  MachineL.publicTrace_restrict public_trace

end Ssz.RISCV64.ssz_get_generalized_index
