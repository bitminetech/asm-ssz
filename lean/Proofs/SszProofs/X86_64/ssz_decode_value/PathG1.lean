import SszProofs.X86_64.ssz_decode_value.Steps

/-! Helpers of group (g), label 288, and of every exit by label 289.

- `readLE_congr`, `u64At_congr'`: a word read from two memories that agree on its bytes.
- `Setup.tail1997`: label 289 (`xor %eax, %eax`, `jmp 2122`): 2 steps to `Exit`, RAX = 0,
  memory kept.
- `Setup.out_keep`: `Out` of an accepted exit that stored nothing since the label (the walk
  ends at `fin` with the cursor of `st`, and in write mode `fin = st`).
- `u64Bytes_get`, `setWidth_shift`: the bytes of an 8-byte store are `u64Bytes`.
- `Setup.region_288`: in write mode, for a value not in place, the 8 bytes at `slot.p` are in
  the value region (`DecodeRequests.size_store_region`, folded). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Crypto.ARM64.Imported (DataAccess)

theorem readLE_congr {M M' : Bytes} : ∀ (n x : Nat), (∀ j < n, M (addr (x + j)) = M' (addr (x + j))) →
    readLE M x n = readLE M' x n
  | 0, _, _ => rfl
  | n + 1, x, h => by
    simp only [readLE, byteAt]
    have h0 : M (addr x) = M' (addr x) := by simpa using h 0 (by omega)
    have ih := readLE_congr (M := M) (M' := M') n (x + 1) (fun j hj => by
      have := h (j + 1) (by omega); rw [show x + (j + 1) = x + 1 + j by omega] at this; exact this)
    rw [h0, ih]

theorem u64At_congr' {M M' : Bytes} (x : Nat) (h : ∀ j < 8, M (addr (x + j)) = M' (addr (x + j))) :
    u64At M x = u64At M' x := readLE_congr 8 x h

theorem u64Bytes_get (v k : Nat) (hk : k < 8) :
    ((u64Bytes v)[k]!).toBitVec = BitVec.ofNat 8 (v / 256 ^ k) := by
  interval_cases k <;> rfl

theorem setWidth_shift (v k : Nat) (hv : v < 2 ^ 64) :
    ((nv v) >>> (8 * k)).setWidth 8 = BitVec.ofNat 8 (v / 256 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hv, show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul]]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ e.bound := by
  have := h.big; rw [h.depth_sp]; omega

/-- Label 289: RAX := 0, then to label 299. -/
theorem tail1997 {v : Cpu} (live : v.ms = none) (text : TextLoaded e.link v.mem) (df : v.flags.df = false)
    (rsp : v.regs.get .rsp = SP e) (sv : Saved e v.mem) (pc : v.rip = pcOf dv e.link 2024) :
    ∃ tr t, DPiece e m a v t tr 2 ∧ Exit e t ∧ t.regs.get .rax = 0 ∧ t.mem = v.mem := by
  have ds := h.dsp
  have st1 := zeroEax_step v live 2
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2024 i2024 i2024_l v pc
    live text rfl rfl (by
      rw [show accessOf i2024 v = _ from accessOf_binRegReg v 2 .xor .d .rax .rax]; exact safeAcc_nil _ _)
    (by rw [rsp]; exact ds)
  generalize hs1 : X86.step i2024 v = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have r1 : s1.rip = pcOf dv e.link 2026 := by rw [st1]; show v.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = v.mem := by rw [st1]
  have sp1 : s1.regs.get .rsp = SP e := by rw [st1]; simp [Regs.get_set_ne, rsp]
  have a1 : s1.regs.get .rax = 0 := by rw [st1]; simp
  have pj := jmp_piece (e := e) (m := m) (a := a) 2026 0x79#64 2 i2026_l 2149 (by decide)
    (by rw [offset_eq]; rfl) s1 r1 l1 (by rw [m1]; exact text) (by rw [sp1]; exact ds) h.adm.valid
  have P := p1.append pj
  refine ⟨_, _, P, ⟨l1, by rw [m1]; exact text, ?_, rfl, sp1, by rw [m1]; exact sv⟩, a1, m1⟩
  rw [P.run.df]; exact df

/-- `Out` of an accepted exit that made no store since a state `u` with `CurAt u st`. -/
theorem out_keep {u t : Cpu} {st fin : DState} (cur : CurAt e m a u st) (hwk : walk m a = .ok fin)
    (hpos : fin.pos = st.pos) (hnext : fin.next = st.next) (hst : writes m a = true → fin = st)
    (hm : t.mem = u.mem) (hrax : t.regs.get .rax = 0) : Out e m a t := by
  refine ⟨?_, ?_, ?_⟩
  · unfold resultW; rw [hwk]
    refine ⟨by rw [hrax]; rfl, ?_, ?_, ?_⟩
    · rw [hm, cur.pos, hpos]
    · have bounds := Ssz.Proofs.Reference.DecodeEntry3.walk_bounds_entry m a h.entry fin (walk_ok_eq hwk)
      rw [hm, cur.next_eq (hnext ▸ bounds.2), hnext]
    · intro hw; rw [hst hw, hm]; exact cur.stores hw
  · intro p nw ns
    rw [hm]
    exact cur.keep p ns (fun c => nw (Or.inl c))
      (fun hw hin => nw (Or.inr ⟨hw, fin, hwk, by rw [hst hw]; exact hin⟩))
  · intro hne; rw [hrax] at hne; exact absurd rfl hne

-- The elaborator reduces the slot form test of `valueRegion` here: more heartbeats.
set_option maxHeartbeats 1000000 in
/-- The 8 bytes of the size store of label 288 are in the value region. -/
theorem region_288 (hw : writes m a = true) (hpl : (slotRef m a).form ≠ formPlace) (k : Nat) (hk : k < 8) :
    InRegion m a (addr ((slotRef m a).p + k)) :=
  (inRegion_iff m a _).mpr (Ssz.Proofs.Reference.DecodeRequests.size_store_region m a h.entry hw hpl k hk)

end Setup

end Ssz.X86_64.ssz_decode_value
