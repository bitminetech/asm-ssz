import SszProofs.RISCV64.ssz_deserialize.PubFinish
import SszProofs.RISCV64.ssz_deserialize.Main

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64.Machine (Env)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem tracePair {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}
    (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : TracePair base e₁ e₂ := by
  by_cases hp : P.nScr ≤ P.scr
  · by_cases hz : P.nSsz = 0
    · exact traceVariable g₁ g₂ hp agree hz
    · by_cases hgo : FixGo P
      · exact traceFixed g₁ g₂ hp agree hz hgo
      · exact tracePairWrongLength g₁ g₂ hp hz hgo
  · exact tracePairSmall g₁ g₂ (by omega)

/-- The native deserializer has equal reads, writes, calls and step counts on public inputs. -/
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨hb, _, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  have hread : ∀ p, readable m₁ a p → m₁ p = m₂ p := fun p hp => agree p hp (fun h => h)
  have g₁ : Good e₁.base e₁ m₁ a (pubOf e₁ m₁ a) := ⟨rfl, ent₁, adm₁, rfl⟩
  have g₂ : Good e₁.base e₂ m₂ a (pubOf e₁ m₁ a) := ⟨hb.symm, ent₂, adm₂, pub_same ent₁ hsp hread⟩
  obtain ⟨t₁, t₂, A, n, cs, ⟨tr₁, run₁, ac₁, len₁, call₁⟩, ⟨tr₂, run₂, ac₂, len₂, call₂⟩⟩ :=
    tracePair g₁ g₂ hread
  rw [hb] at run₂
  obtain ⟨_, rfl⟩ := Machine.exec_unique ex₁ run₁
  obtain ⟨_, rfl⟩ := Machine.exec_unique ex₂ run₂
  have hacc : Machine.accesses tr₁ = Machine.accesses tr₂ := by
    change tr₁.flatMap Prod.fst = tr₂.flatMap Prod.fst
    rw [ac₁, ac₂]
  refine ⟨Footprint.dataBytes_congr hacc hsp hb, Footprint.dataBytes_congr hacc hsp hb, ?_, ?_⟩
  · show Machine.calls e₁.base tr₁ = Machine.calls e₂.base tr₂
    rw [← hb, call₁, call₂]
  · show tr₁.length = tr₂.length
    rw [len₁, len₂]

end Ssz.RISCV64.ssz_deserialize
