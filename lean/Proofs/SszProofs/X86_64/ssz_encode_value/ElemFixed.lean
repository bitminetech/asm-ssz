import SszProofs.X86_64.ssz_encode_value.NodeJ

/-! Label 60, composite elements in place (offsets 0x2ad to 0x2ef): the loop that calls
`ssz_encode_value` on element `k` at `A + k × mem_size`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep)
open Crypto.ARM64.Imported (DataAccess)

/-- The step bound: 128 × (2 × levels × length + 1). -/
def SBF (len L : Nat) : Nat := 128 * (2 * L * len + 1)
def stepB (m : Bytes) (a : Args) : Nat := SBF (encodedLength m a) (lv m a)

abbrev cw (m : Bytes) (a : Args) : EncChild := encWalk (D m a) m (fuelW m a)

theorem df_dec (sz : Size) (a : Val) (f : Flags) : (Flags.dec sz a f).df = f.df := by
  simp only [Flags.dec, Flags.fromResult]

/-- The head of the loop at offset 0x2ad after `k` elements. -/
structure LoopE (e : Env) (m : Bytes) (a : Args) (u : Cpu) (ee c A k : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 727
  rbp : u.regs.get .rbp = nv ((D m a).nodeAddr ee)
  cnt : u64At u.mem.read (R e - 136 + 40) = c - k
  ptr : u64At u.mem.read (R e - 136 + 48) = A + k * (nodeRec (D m a) ee).memSize
  out : Out m a u.mem (elemPre (D m a) (cw m a) ee A k .empty)
  hk : k ≤ c

def pB : List (Nat × Instr) :=
  [(739, i739), (744, i744), (748, i748), (753, i753), (762, i762), (765, i765), (768, i768), (771, i771)]
def pC : List (Nat × Instr) := [(788, i788), (792, i792), (797, i797)]

theorem l_pB : pathListed pB = true := by decide +kernel
theorem l_pC : pathListed pC = true := by decide +kernel
theorem l_e727 : pathListed [(727, i727)] = true := by decide +kernel
theorem l_e733 : listed ev 733 [i733] = true := by decide +kernel
theorem l_e802 : listed ev 802 [i802] = true := by decide +kernel

end Ssz.X86_64.ssz_encode_value

namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A store to the frame keeps the bytes so far. -/
theorem out_frame {M : Mem} {o : ByteArray} (ho : Out m a M o) (hlen : o.size ≤ encodedLength m a) (d : Nat)
    (hd : d + 8 ≤ 144) (v : Val) : Out m a (M.writeSize .q (nv (R e - 136 + d)) v) o := by
  have r := h.rR
  have cf := h.cursor_frame
  have cuf := h.cursorFits
  refine ⟨by rw [ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _]; exact ho.1, fun hw i => ?_⟩
  have room := h.outRoom
  have hi := i.isLt
  have fr := h.writable_not_frame (h.out_writable hw i.val (by omega))
  rw [nv_toNat (by omega)] at fr
  show byteAt _ _ = _
  unfold byteAt
  rw [store_nat_outside _ _ (by omega) _ _ (by rw [nv_toNat (by omega)]; omega)]
  exact ho.2 hw i

theorem memOK_storeX {M : Mem} (ok : MemOK e m a M) (X : Nat) (h1 : R e - 136 ≤ X) (h2 : X + 8 ≤ R e - 136 + 88)
    (v : Val) : MemOK e m a (M.writeSize .q (nv X) v) := by
  have := h.memOK_store ok (X - (R e - 136)) (by omega) v
  rwa [show R e - 136 + (X - (R e - 136)) = X by omega] at this

theorem safe_frameX (w : Bool) (X n : Nat) (h1 : R e - 136 ≤ X) (h2 : X + n ≤ R e + 8) :
    SafeAcc e m a [⟨w, nv X, n⟩] := by
  have := h.safe_frame w (X - (R e - 136)) n (by omega)
  rwa [show R e - 136 + (X - (R e - 136)) = X by omega] at this

theorem out_frameX {M : Mem} {o : ByteArray} (ho : Out m a M o) (hlen : o.size ≤ encodedLength m a) (X : Nat)
    (h1 : R e - 136 ≤ X) (h2 : X + 8 ≤ R e + 8) (v : Val) : Out m a (M.writeSize .q (nv X) v) o := by
  have := h.out_frame ho hlen (X - (R e - 136)) (by omega) v
  rwa [show R e - 136 + (X - (R e - 136)) = X by omega] at this

theorem elemPre_succ (ee A k : Nat) :
    elemPre (D m a) (cw m a) ee A (k + 1) .empty =
      cw m a ee (elemSlot (D m a) ee A k) (elemPre (D m a) (cw m a) ee A k .empty) := by
  unfold elemPre
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, elemStep]

end Setup

end Ssz.X86_64.ssz_encode_value
