import SszProofs.X86_64.ssz_decode_value.PathG1

/-! Group (g), the size store of label 288 (offsets 1982 to 1996) in write mode for a nested
value, and its `Out`.

- `Setup.store288`: from 1982 (RAX free, R13 = cursor, `slot.p` in the local 0x30, the cursor
  word `next` = `st.next`): 4 steps to 1997 with the 8 bytes `st.next − slot.p` at `slot.p`.
- `Setup.out_288`: `Out` of the exit after that store. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The bytes of the 8-byte store at `p` of the value `v`. -/
theorem store_bytes {M : Mem} {p v : Nat} (hp : p + 8 ≤ 2 ^ 64) (hv : v < 2 ^ 64) :
    HoldsStores (M.writeSize .q (nv p) (nv v)).read [(p, u64Bytes v)] := by
  intro x y hl
  rw [Ssz.Proofs.Reference.DecodeStores.lastStore_single, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size] at hl
  by_cases hin : p ≤ x ∧ x < p + 8
  · rw [if_pos hin] at hl
    simp only [Option.some.injEq] at hl
    subst hl
    have ex : addr x = nv p + BitVec.ofNat 64 (x - p) := by
      unfold addr; rw [← BitVec.ofNat_add, Nat.add_sub_cancel' hin.1]
    have hb : (M.writeSize .q (nv p) (nv v)).read (addr x) = BitVec.ofNat 8 (v / 256 ^ (x - p)) := by
      rw [ex]
      simp only [Mem.writeSize, Size.bytes]
      rw [writeN_read_inside _ _ _ 8 (x - p) (by omega) (Nat.le_refl _), setWidth_shift v _ hv]
    unfold byteAt
    rw [hb]
    apply UInt8.toBitVec_inj.mp
    rw [u64Bytes_get _ _ (by omega)]
  · rw [if_neg hin] at hl
    cases hl

set_option maxHeartbeats 1000000 in
/-- `Out` of the exit after the size store of label 288 (write mode, nested value). -/
theorem out_288 {u t : Cpu} {st : DState} (cur : CurAt e m a u st) (hw : writes m a = true)
    (hpl : (slotRef m a).form ≠ formPlace) (hp8 : (slotRef m a).p + 8 ≤ st.next) (hn : st.next < 2 ^ 64)
    (hwk : walk m a = .ok (st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p))))
    (hm : t.mem = u.mem.writeSize .q (nv (slotRef m a).p) (nv (st.next - (slotRef m a).p)))
    (hrax : t.regs.get .rax = 0) : Out e m a t := by
  have cf := h.cursor_fits
  generalize hP : (slotRef m a).p = p at hp8 hwk hm
  have hreg : ∀ k, k < 8 → InRegion m a (addr (p + k)) := by
    intro k hk; rw [← hP]; exact h.region_288 hw hpl k hk
  have hp64 : p + 8 ≤ 2 ^ 64 := by omega
  have hout : ∀ q : Address, (q.toNat < p ∨ p + 8 ≤ q.toNat) → t.mem.read q = u.mem.read q := by
    intro q hq; rw [hm]; exact store_nat_outside u.mem p hp64 _ q hq
  have inside : ∀ q : Address, p ≤ q.toNat → q.toNat < p + 8 → InRegion m a q := by
    intro q h1 h2
    have := hreg (q.toNat - p) (by omega)
    rwa [show p + (q.toNat - p) = q.toNat by omega, addr_toNat] at this
  have curOut : ∀ q : Address, Within a.cursor 16 q → q.toNat < p ∨ p + 8 ≤ q.toNat := by
    intro q hq
    by_contra c
    obtain ⟨c1, _, _, _⟩ := region_apart' h.entry hw q (inside q (by omega) (by omega))
    exact c1 hq
  have curByte : ∀ d j, d + j < 16 → Within a.cursor 16 (addr (a.cursor + d + j)) := by
    intro d j hdj
    unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega
  have hsize : (u64Bytes (st.next - p)).size = 8 := Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size _
  have inNew : ∀ q : Address, InStores [(p, u64Bytes (st.next - p))] q ↔ p ≤ q.toNat ∧ q.toNat < p + 8 := by
    intro q
    constructor
    · rintro ⟨w, hwm, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
      subst hwm; rw [hsize] at h2; exact ⟨h1, h2⟩
    · intro hq; exact ⟨_, List.mem_cons_self, hq.1, by rw [hsize]; exact hq.2⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold resultW; rw [hwk]
    refine ⟨by rw [hrax]; rfl, ?_, ?_, ?_⟩
    · show u64At t.mem.read a.cursor = st.pos
      rw [u64At_congr' (M' := u.mem.read) a.cursor (fun j hj => hout _ (curOut _ (by
        have := curByte 0 j (by omega); rwa [Nat.add_zero] at this)))]
      exact cur.pos
    · show u64At t.mem.read (a.cursor + 8) = st.next
      rw [u64At_congr' (M' := u.mem.read) (a.cursor + 8) (fun j hj => hout _ (curOut _ (curByte 8 j (by omega))))]
      exact cur.next_eq hn
    · intro _
      show HoldsStores t.mem.read (st.writes ++ [(p, u64Bytes (st.next - p))])
      rw [hm]
      apply holds_append' (cur.stores hw)
      · intro x y hl; exact (cur.inR hw x y hl).1
      · intro q hq
        apply store_nat_outside u.mem p hp64 _ q
        by_contra c
        exact hq ((inNew q).mpr (by omega))
      · exact h.store_bytes hp64 (by omega)
  · intro q nw ns
    have nc : ¬Within a.cursor 16 q := fun c => nw (Or.inl c)
    have nst : writes m a = true → ¬InStores (st.store (p, u64Bytes (st.next - p))).writes q :=
      fun hw' hin => nw (Or.inr ⟨hw', _, hwk, hin⟩)
    have nNew : q.toNat < p ∨ p + 8 ≤ q.toNat := by
      by_contra c
      apply nst hw
      obtain ⟨w, hwm, h1, h2⟩ := (inNew q).mpr (by omega)
      exact ⟨w, List.mem_append_right _ hwm, h1, h2⟩
    rw [hout q nNew]
    apply cur.keep q ns nc
    intro hw' hin
    obtain ⟨w, hwm, h1, h2⟩ := hin
    exact nst hw' ⟨w, List.mem_append_left _ hwm, h1, h2⟩
  · intro hne; rw [hrax] at hne; exact absurd rfl hne

end Setup

end Ssz.X86_64.ssz_decode_value
