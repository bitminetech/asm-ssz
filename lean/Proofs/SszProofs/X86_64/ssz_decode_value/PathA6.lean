import SszProofs.X86_64.ssz_decode_value.PathA5

/-! Group (a) on x86-64, part 6: facts for the copy of the leaf (offsets 223 to 245).

- `pa_bget`: a byte of `bytesAt`.
- `Setup.pa_dest`: in write mode, the bytes of a store of the accepted walk are below 2^64,
  writable and in the value region.
- `pa_copyInv`: `rep movsb` onto writable bytes keeps `PaInv`.
- `Setup.pa_core_inv`: `Core` after a change of writable bytes only.
- `Setup.pa_cur_pos`: `CurAt` after `cursor.pos := n`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Crypto.ARM64.Imported (DataAccess)

theorem pa_bget (m : Bytes) (a n j : Nat) (hj : j < n) : (bytesAt m a n)[j]! = byteAt m (a + j) := by
  rw [getElem!_pos _ j (by rw [bytesAt_size]; exact hj), Ssz.Proofs.Reference.MerkleBase.bytesAt_getElem]

theorem pa_copyInv {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {M0 : Mem} :
    ∀ (r : Nat) (M : Mem) (S T : Nat), PaInv m a M0 M → T + r ≤ 2 ^ 64 → (∀ k < r, writableW m a (nv (T + k))) →
      PaInv m a M0 (paCopyMem M (nv S) (nv T) r) := by
  intro r
  induction r with
  | zero => intro M S T inv _ _; exact inv
  | succ r ih =>
    intro M S T inv hT wr
    show PaInv m a M0 (paCopyMem (M.writeSize .b (nv T) (M.readSize .b (nv S))) (nv S + 1#64) (nv T + 1#64) r)
    rw [show nv S + 1#64 = nv (S + 1) by rw [nv_add]; rfl, show nv T + 1#64 = nv (T + 1) by rw [nv_add]; rfl]
    exact ih _ (S + 1) (T + 1) (h.pa_inv_byte inv (T := T) (by omega) (by simpa using wr 0 (by omega)) _) (by omega)
      (fun k hk => by rw [show T + 1 + k = T + (k + 1) by omega]; exact wr _ (by omega))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- In write mode, the bytes of a store of the accepted walk. -/
theorem pa_dest {st : DState} (hw : writes m a = true) (hwk : walk m a = .ok st) {w : Nat × ByteArray}
    (hwm : w ∈ st.writes) (k : Nat) (hk : k < w.2.size) :
    w.1 + k < 2 ^ 64 ∧ writableW m a (nv (w.1 + k)) ∧ InRegion m a (nv (w.1 + k)) := by
  obtain ⟨hx64, _⟩ := Ssz.Proofs.Reference.DecodeRequests.stores_nat m a h.entry hw st (walk_ok_eq hwk) w hwm
    (w.1 + k) (by omega) (by omega)
  have hin : InStores st.writes (nv (w.1 + k)) := ⟨w, hwm, by
    unfold Within; rw [toNat_ofNat_lt hx64]; omega⟩
  exact ⟨hx64, Or.inr ⟨hw, st, hwk, hin⟩, stores_region h.entry hw hwk _ hin⟩

/-- `Core` after a change of writable bytes only. -/
theorem pa_core_inv {u v : Cpu} (hc : Core e m a u) (inv : PaInv m a u.mem v.mem) (live : v.ms = none)
    (df : v.flags.df = false) (rsp : v.regs.get .rsp = u.regs.get .rsp) (r13 : v.regs.get .r13 = u.regs.get .r13)
    (rbx : v.regs.get .rbx = u.regs.get .rbx) (r12 : v.regs.get .r12 = u.regs.get .r12) : Core e m a v := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  refine h.core_keep hc live df rsp r13 rbx r12 (h.pa_text hc.fr.text inv) ?_ ?_
  · intro c hc'
    apply load_congr
    intro k hk
    apply inv
    intro hw
    apply h.writable_not_stack hw
    rw [show nv (rE e - 168 + c) + BitVec.ofNat 64 k = nv (rE e - 168 + c + k) by rw [← BitVec.ofNat_add]]
    exact h.stack_nat _ (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
      (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
  · intro q lo hi'
    apply inv
    intro hw
    apply h.writable_not_stack hw
    have : q = nv q.toNat := by simp
    rw [this]; exact h.stack_nat _ (by omega) hi'

/-- `CurAt` after `cursor.pos := n` (no stores yet). -/
theorem pa_cur_pos {u v : Cpu} (cur : CurAt e m a u (st0 m a)) {n : Nat} (hn : n < 2 ^ 64)
    (hm : v.mem = u.mem.writeSize .q (nv (a.cursor + 0)) (nv n)) : CurAt e m a v { st0 m a with pos := n } := by
  have cf := h.cursor_fits
  have out : ∀ q : Address, (q.toNat < a.cursor ∨ a.cursor + 8 ≤ q.toNat) → v.mem.read q = u.mem.read q := by
    intro q hq; rw [hm]; exact store_nat_outside _ _ (by omega) _ _ (by omega)
  refine ⟨?_, ?_, fun hw p x hp => ?_, fun q ns nc hs => ?_,
    Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_nil m a _ _⟩
  · show u64At v.mem.read a.cursor = n
    apply pa_u64_of_read hn
    rw [hm]; exact load_store _ _ _
  · show u64At v.mem.read (a.cursor + 8) = next m a % 2 ^ 64
    rw [u64At_congr' (M' := u.mem.read) (a.cursor + 8) (fun j hj => out _ (by
      unfold addr; rw [toNat_ofNat_lt (by omega)]; omega))]
    exact cur.next
  · simp [st0, Ssz.Proofs.Reference.DecodeWalk.lastStore] at hp
  · have nc' : q.toNat < a.cursor ∨ a.cursor + 16 ≤ q.toNat := by unfold Within at nc; omega
    rw [out q (by omega)]
    exact cur.keep q ns nc hs

end Setup

end Ssz.X86_64.ssz_decode_value
