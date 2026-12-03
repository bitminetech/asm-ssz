import SszProofs.RISCV64.ssz_hash_pair.Equal

/-! The `equal` theorem of the RISC-V `ssz_hash_pair` and its public-trace theorem. -/

namespace Ssz.RISCV64.ssz_hash_pair

open Crypto.RISCV64
open Ssz.Contract.HashPair
open Ssz.Layout (Within u64At rootAt)
open Ssz.RISCV64 (shaBase)
open Ssz.RISCV64.Machine (Env)

/-- Section 8, all groups: from every admissible entry that meets the contract's entry
conditions, the modeled call terminates, and every run returns `SSZ_OK` with
`out = SHA-256(left || right)` (EthLib), writes only `out` and the 64 input bytes of
the `sha` ByteList, reads only readable or writable bytes, changes nothing else
outside its stack region, calls only `crypto_sha256`, stays in 576 stack bytes and
`steps` instructions, and returns under the LP64D ABI. -/
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨c, f, ⟨evs, hrun, hacc, hlen, hcalls⟩, entryC, -, -, r2, r10, r11, f10, fpc, f2, fsaved, fmem, froot⟩ :=
    run ent adm
  refine ⟨?_, ?_⟩
  · obtain ⟨fin, ex, -⟩ := MachineL.exec_of_runCall adm hrun
    exact ⟨fin, _, ex⟩
  · intro fin r ex
    obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
    subst hr
    have fp := footprint ent adm entryC r2 r10 r11
    rw [← hacc] at fp
    refine ⟨⟨?_, Footprint.writes_of fp, Footprint.reads_of fp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact ⟨by show (f.reg 10).toNat = _; rw [f10]; rfl, froot⟩
    · intro p hw hs
      exact fmem p hs (fun h => hw (.inl h)) (fun h => hw (.inr h))
    · intro _ p hp; exact hp.elim
    · intro cn hc
      change cn ∈ Machine.calls e.base evs at hc
      rw [hcalls] at hc
      exact hc
    · exact Machine.stackUse_le _ _ _
    · show evs.length ≤ steps; rw [hlen]
    · show fin.cpu.pc = _ ∧ _
      rw [hf]
      exact ⟨fpc, f2, fsaved⟩

theorem u64At_agree {m₁ m₂ : Bytes} {x : Nat}
    (h : ∀ i, i < 8 → m₁ (BitVec.ofNat 64 (x + i)) = m₂ (BitVec.ofNat 64 (x + i))) : u64At m₁ x = u64At m₂ x := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [u64At, Ssz.Layout.readLE, Ssz.Layout.byteAt, Ssz.Layout.addr, Nat.add_assoc] at *
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Section 8, confidentiality: two runs from entries with the same public state and the
same readable bytes have the same reads, writes, calls and step count. -/
theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨c₁, g₁, ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, entry₁, pc₁, ra₁, sp₁, a0₁, a1₁, -⟩ := run ent₁ adm₁
  obtain ⟨c₂, g₂, ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, entry₂, pc₂, ra₂, sp₂, a0₂, a1₂, -⟩ := run ent₂ adm₂
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₁ run₁
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₂ run₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  have F := facts ent₁ adm₁
  have hsha : sha m₁ a = sha m₂ a := by
    unfold sha Ssz.Layout.ctxSha
    apply u64At_agree
    intro i hi
    apply agree _ (.inl ⟨?_, ?_⟩) (fun h => h) <;>
      rw [toNat_ofNat_of (by have := F.ctxF; omega)] <;> omega
  have trace : accessTrace (callCode 64) c₁ = accessTrace (callCode 64) c₂ := by
    have size₁ : (shaMessage m₁ a).bytes.size = 64 := msg_size m₁ a
    have size₂ : (shaMessage m₂ a).bytes.size = 64 := msg_size m₂ a
    rw [hb] at entry₁
    have pub := caller_public_trace (shaBase e₂.base) c₁ c₂ _ _ 88 88 entry₁ entry₂ ⟨⟨?_, ?_⟩, by rw [size₁, size₂], ?_⟩
    · rwa [size₁, size₂] at pub
    · rw [pc₁, pc₂, hb]
    · intro r hr
      simp only [publicRegs, entryPublicRegs, Bool.or_eq_true, beq_iff_eq, List.contains_cons,
        List.contains_nil, Bool.or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · simp [CPU.reg]
      · rw [ra₁, ra₂, hb]
      · rw [sp₁, sp₂, hsp]
      · rw [a0₁, a0₂, hsha]
      · rw [a1₁, a1₂]
    · unfold inputPayload
      have o₁ := entry₁.offsetValue
      have o₂ := entry₂.offsetValue
      rw [o₁, o₂, a0₁, a0₂, hsha]; rfl
  have hacc : Machine.accesses evs₁ = Machine.accesses evs₂ := by
    show evs₁.flatMap (·.1) = evs₂.flatMap (·.1)
    rw [acc₁, acc₂]
    unfold runAcc
    rw [hb, hsp, hsha, trace]
  have hstack : ∀ p, Machine.stack bound e₁ p ↔ Machine.stack bound e₂ p := by
    intro p; unfold Machine.stack; rw [hsp]
  have himage : ∀ p, Machine.image e₁ p ↔ Machine.image e₂ p := by
    intro p; unfold Machine.image; rw [hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Machine.dataBytes bound e₁ _ evs₁ = Machine.dataBytes bound e₂ _ evs₂
    exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.dataBytes bound e₁ _ evs₁ = Machine.dataBytes bound e₂ _ evs₂
    exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.calls e₁.base evs₁ = Machine.calls e₂.base evs₂
    rw [calls₁, calls₂]
  · show evs₁.length = evs₂.length
    rw [len₁, len₂]

/-- `equal` against the old machine (`Machine.Admissible`, return address outside the
image), from the general one. -/
theorem equal_machine0 :
    spec.Equal .riscv64 stepBound (MachineL.machine0 Image.ssz_hash_pair args bound readable writable) :=
  MachineL.equal_restrict equal

theorem public_trace_machine0 :
    spec.PublicTrace (MachineL.machine0 Image.ssz_hash_pair args bound readable writable) :=
  MachineL.publicTrace_restrict public_trace

end Ssz.RISCV64.ssz_hash_pair
