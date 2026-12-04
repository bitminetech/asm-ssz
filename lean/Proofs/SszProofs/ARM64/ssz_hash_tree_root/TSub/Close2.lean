import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Close1

/-!
Pieces of one turn of the closing loop of `ssz_subtree_root`: the head (6220 to 6228,
`close_head`), the increment (6320, 6324, `close_inc`) and the hash call at 6280 with
its moves and branch (6272 to 6284, `close_hash`).
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep RegOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- A state of the closing loop at a given word, with `j`, `pending` and `h`. -/
structure COut (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (s1 t : State) (o j : Nat) (pend : Bool)
    (hc : ByteArray) (Fr : Frontier) : Prop where
  ctx : Ctx e.base e.sha s1 FL (Wall e m a) t
  pc : t.pc = e.base + BitVec.ofNat 64 o
  x26 : t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j
  pw : t.mem.read64 (S0 e.state + 104#64) = if pend then 1#64 else 0#64
  inv : Inv e m a t Fr
  h : rootAt (fun p => t.mem.read8 p) (hN m a) = hc

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem cout_same {s1 t u : State} {o o' j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier}
    (he : SubtreeRoot.entry m a) (C : COut e m a s1 t o j pend hc Fr) (c : Ctx e.base e.sha s1 FL (Wall e m a) u)
    (pc : u.pc = e.base + BitVec.ofNat 64 o') (mem : u.mem = t.mem)
    (x26 : u.readReg64 (.gpr 26#5) = t.readReg64 (.gpr 26#5)) : COut e m a s1 u o' j pend hc Fr :=
  ⟨c, pc, x26.trans C.x26, by rw [mem]; exact C.pw,
    inv_of_same he C.inv (fun p _ => by rw [mem]) (by have w := C.inv.walk; rw [← mem] at w; exact w)
      (fun h => by have w := C.inv.lwz h; rw [← mem] at w; exact w), by rw [← C.h, mem]⟩

def closeHeadTr (base S : BitVec 64) : List Event := [pev base 6220 S, pev base 6224 S, pev base 6228 S]
def closeIncTr (base S : BitVec 64) : List Event := [pev base 6320 S, pev base 6324 S]

theorem close_head (he : SubtreeRoot.entry m a) {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1)
    (so : SOut e m a s1) {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier}
    (C : CSt e m a s1 t j pend hc Fr) (hj : j < dp m a) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u (closeHeadTr e.base (S0 e.state)) ∧
      COut e m a s1 u 6232 j pend hc Fr ∧
      u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (mm m a) >>> j := by
  have hs1 : s1.sp = S0 e.state := c1.sp
  have hd := dp_le he
  have R := regs_of so C.ctx
  have C0 : COut e m a s1 t 6220 j pend hc Fr := ⟨C.ctx, C.pc, C.x26, C.pw, C.inv, C.h⟩
  obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i6220
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i6224
    (by rw [r1.pstate, C.x26, R.x22, cs_ofNat (by omega) (by omega)]; simpa using hj)
  obtain ⟨u, s3, c3, r3⟩ := step_lsrv (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i6228 (by decide)
    (by decide)
  refine ⟨u, ?_, cout_same he C0 c3 r3.pc (by rw [r3.mem, j2.mem, r1.mem])
    (by rw [r3.other _ (by decide), j2.regs, r1.regs]), ?_⟩
  · have h := s1'.trans (s2.trans s3)
    rw [hs1] at h
    simpa only [closeHeadTr, List.cons_append, List.nil_append] using h
  · rw [r3.val, j2.regs, j2.regs, r1.regs, r1.regs, R.x25, C.x26, shr_ofNat (by omega)]

theorem close_inc (he : SubtreeRoot.entry m a) {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 6320 j pend hc Fr) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u (closeIncTr e.base (S0 e.state)) ∧
      CSt e m a s1 u (j + 1) pend hc Fr := by
  have hs1 : s1.sp = S0 e.state := c1.sp
  obtain ⟨u1, s1', c1', r1⟩ := step_addi (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i6320 (by decide)
    (by decide)
  obtain ⟨u, s2, c2, j2⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 6220) c1' r1.pc (by decide) i6324
    (by decide)
  have mu : u.mem = t.mem := by rw [j2.mem, r1.mem]
  refine ⟨u, ?_, ⟨c2, j2.pc, by rw [j2.regs, r1.val, C.x26, add_imm (k := 1) _ (by decide)], by rw [mu]; exact C.pw,
    inv_of_same he C.inv (fun p _ => by rw [mu]) (by have w := C.inv.walk; rw [← mu] at w; exact w)
      (fun h => by have w := C.inv.lwz h; rw [← mu] at w; exact w), by rw [← C.h, mu]⟩⟩
  have h := s1'.trans s2
  rw [hs1] at h
  simpa only [closeIncTr, List.cons_append, List.nil_append] using h

end

end Ssz.ARM64.ssz_subtree_root.T
