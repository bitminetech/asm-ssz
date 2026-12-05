import SszProofs.X86_64.ssz_decode_value.PathE4

/-! Group (e) on x86-64: `WRITE_PARTREF` (a `PartRef` of 16 bytes at `r`).

- `Setup.store2`: two 8-byte stores at `r` and `r + 8` in write mode (the 16 bytes writable and in
  the value region): the facts of the label survive, and `CurAt` of the walk state with the
  store `(r, u64Bytes x ++ u64Bytes y)`.
- `Setup.wpr_w`, `Setup.wpr_m`: the five instructions from `cmpq $0, 0x10(%rbx)` (at `J`) to `J + 20`.
-/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Crypto.ARM64.Imported (DataAccess)

theorem wr_size (x y : Nat) : (u64Bytes x ++ u64Bytes y).size = 16 := by
  rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size,
    Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
theorem store2 (rs : RegionOffStack e m a) {s s' : Cpu} {st : DState} (co : Core e m a s) (cur : CurAt e m a s st)
    (hw : writes m a = true) {r x y : Nat} (hr : r + 16 ≤ 2 ^ 64) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (wr : ∀ k, k < 16 → writableW m a (nv (r + k))) (inR : ∀ k, k < 16 → InRegion m a (addr (r + k)))
    (hm : s'.mem = (s.mem.writeSize .q (nv r) (nv x)).writeSize .q (nv (r + 8)) (nv y))
    (live : s'.ms = none) (df : s'.flags.df = false) (rsp : s'.regs.get .rsp = s.regs.get .rsp)
    (r13 : s'.regs.get .r13 = s.regs.get .r13) (rbx : s'.regs.get .rbx = s.regs.get .rbx)
    (r12 : s'.regs.get .r12 = s.regs.get .r12) :
    Core e m a s' ∧ CurAt e m a s' (st.store (r, u64Bytes x ++ u64Bytes y)) ∧
      (∀ c, c + 8 ≤ 176 → lw e s' c = lw e s c) := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have ns : ∀ k, k < 16 → ¬stack e (nv (r + k)) := fun k hk => h.writable_not_stack (wr k hk)
  have nc : ∀ k, k < 16 → ¬code e.link (nv (r + k)) := fun k hk => h.adm.dataApart _ (wr k hk)
  have tA : ∀ A, A + 8 ≤ r + 16 → r ≤ A → TextApart e.link (nv A) := by
    intro A hA1 hA2
    apply textApart_nat _ _ (by omega)
    intro q lo hi c
    have := nc (q.toNat - r) (by omega)
    rw [show r + (q.toNat - r) = q.toNat by omega, show nv q.toNat = q by simp] at this
    exact this c
  have t1 : TextLoaded e.link (s.mem.writeSize .q (nv r) (nv x)) :=
    (textLoaded_store (tA r (by omega) (by omega))).mpr co.fr.text
  have t2 : TextLoaded e.link s'.mem := by
    rw [hm]; exact (textLoaded_store (tA (r + 8) (by omega) (by omega))).mpr t1
  have out : ∀ q : Address, (q.toNat < r ∨ r + 16 ≤ q.toNat) → s'.mem.read q = s.mem.read q := by
    intro q hq
    rw [hm, store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
  have stk : ∀ q : Address, stack e q → q.toNat < r ∨ r + 16 ≤ q.toNat := by
    intro q hq
    by_contra c0
    have := ns (q.toNat - r) (by omega)
    rw [show r + (q.toNat - r) = q.toNat by omega, show nv q.toNat = q by simp] at this
    exact this hq
  have curOut : ∀ q : Address, Within a.cursor 16 q → q.toNat < r ∨ r + 16 ≤ q.toNat := by
    intro q hq
    by_contra c0
    have := inR (q.toNat - r) (by omega)
    rw [show r + (q.toNat - r) = q.toNat by omega, addr_toNat] at this
    exact (region_apart' h.entry hw q this).1 hq
  have core : Core e m a s' := by
    refine h.core_keep co live df (by rw [rsp]) (by rw [r13]) (by rw [rbx]) (by rw [r12]) t2 ?_ ?_
    · intro c hc'
      apply load_congr
      intro k hk
      apply out
      apply stk
      have : nv (rE e - 168 + c) + BitVec.ofNat 64 k = nv (rE e - 168 + c + k) := by rw [← BitVec.ofNat_add]
      rw [this]
      exact h.stack_nat _ (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
        (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
    · intro q lo hi
      apply out; apply stk
      have : q = nv q.toNat := by simp
      rw [this]; exact h.stack_nat _ (by omega) hi
  refine ⟨core, ⟨?_, ?_, fun hw' => ?_, fun q nsq ncq hin => ?_, ?_⟩, fun c hc => ?_⟩
  · show u64At s'.mem.read a.cursor = st.pos
    rw [u64At_congr' (M' := s.mem.read) a.cursor (fun j hj => out _ (curOut _ (by
      unfold Within addr; rw [toNat_ofNat_lt (by have := h.cursor_fits; omega)]; omega)))]
    exact cur.pos
  · show u64At s'.mem.read (a.cursor + 8) = st.next % 2 ^ 64
    rw [u64At_congr' (M' := s.mem.read) (a.cursor + 8) (fun j hj => out _ (curOut _ (by
      unfold Within addr; rw [toNat_ofNat_lt (by have := h.cursor_fits; omega)]; omega)))]
    exact cur.next
  · have e1 : (st.store (r, u64Bytes x ++ u64Bytes y)).writes = st.writes ++ [(r, u64Bytes x ++ u64Bytes y)] := rfl
    show HoldsStores s'.mem.read (st.store (r, u64Bytes x ++ u64Bytes y)).writes
    rw [e1, hm]
    exact h.store16_holds hr hx hy (cur.stores hw) (fun x y hl => (cur.inR hw x y hl).1)
  · show s'.mem.read q = m q
    have hq : q.toNat < r ∨ r + 16 ≤ q.toNat := by
      by_contra c0
      apply hin hw
      refine ⟨(r, u64Bytes x ++ u64Bytes y), List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
      · show r ≤ q.toNat; omega
      · show q.toNat < r + (u64Bytes x ++ u64Bytes y).size; rw [wr_size]; omega
    rw [out q hq]
    exact cur.keep q nsq ncq (fun hw2 hin2 => hin hw2 (by
      obtain ⟨w, hwm, h1, h2⟩ := hin2
      exact ⟨w, List.mem_append_left _ hwm, h1, h2⟩))
  · apply Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_store cur.inR (r, u64Bytes x ++ u64Bytes y)
    intro _ k hk
    rw [wr_size] at hk
    exact ⟨by omega, (inRegion_iff m a _).mp (inR k hk)⟩
  · show s'.mem.readSize .q _ = s.mem.readSize .q _
    apply load_congr
    intro k hk
    apply out
    apply stk
    have : nv (rE e - 168 + c) + BitVec.ofNat 64 k = nv (rE e - 168 + c + k) := by rw [← BitVec.ofNat_add]
    rw [this]
    exact h.stack_nat _ (by omega) (by omega)

end Setup

end Ssz.X86_64.ssz_decode_value
