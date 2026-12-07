import SszProofs.X86_64.ssz_decode_value.PathB3
import SszProofs.X86_64.ssz_deserialize_size.PubBase

/-! The native byte copy visits the source and destination in address order. -/
namespace Ssz.X86_64.ssz_decode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add)
open Ssz.X86_64.ssz_level_leaf (copyAcc copy_run movsbI)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Recover the exact instructions and accesses of a checked decoder copy piece. -/
theorem Setup.copy_observe {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {j n S T : Nat}
    {u f : Cpu} {tr : List (Val × Instr)}
    (listedCopy : listed dv j [movsbI] = true)
    (p : DPiece e m a u f tr (n + 1))
    (live : u.ms = none) (pc : u.rip = pcOf dv e.link j) (df : u.flags.df = false)
    (si : u.regs.get .rsi = nv S) (di : u.regs.get .rdi = nv T) (cx : u.regs.get .rcx = nv n)
    (fit : n < 2 ^ 64) (text : TextLoaded e.link u.mem)
    (wr : ∀ k < n, writableW m a (nv (T + k))) :
    tr.map Prod.snd = List.replicate (n + 1) movsbI ∧
      accessList (observe u (tr.map Prod.snd)) = copyAcc (nv S) (nv T) n := by
  have outside : ∀ k < n, ∀ q : Val, (q - e.link.base).toNat < textSize →
      q ≠ u.regs.get .rdi + BitVec.ofNat 64 k := by
    intro k hk q textByte eq
    rw [di] at eq
    change q = BitVec.ofNat 64 T + BitVec.ofNat 64 k at eq
    rw [← BitVec.ofNat_add] at eq
    apply (h.adm.dataApart _ (wr k hk))
    left
    change (BitVec.ofNat 64 (T + k) - e.link.base).toNat < textSize
    rw [← eq]
    exact textByte
  obtain ⟨copy, _, run, len, instr, acc, -⟩ :=
    copy_run dv member e.link j listedCopy n u live pc df cx fit text outside
  obtain rfl := DeSer.piece_trace_eq p run len.symm
  refine ⟨List.eq_replicate_iff.mpr ⟨by simp [len], ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hi
    exact instr entry hentry
  · rw [si, di] at acc
    exact acc

end Ssz.X86_64.ssz_decode_value
