import SszProofs.ARM64.ssz_verify_merkle_proof.Ends
import SszProofs.ARM64.ssz_verify_merkle_proof.Climb
import SszProofs.ARM64.ssz_verify_merkle_proof.Bits

/-!
The machine view of one call of `ssz_verify_merkle_proof` from the entry
state `s`: the argument registers, the three values the assembly reads before
the loop (the index `g`, the branch `offset` and `count`), the leaf and the
branch nodes as bytes, the machine entry conditions `MEntry`, the loop
invariant `LoopInv`, and the asm-ssz events of every path in closed form.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

/-! ## Values at entry -/

abbrev argL (s : State) : BitVec 64 := s.readReg64 (x 0)
abbrev argB (s : State) : BitVec 64 := s.readReg64 (x 1)
abbrev argG (s : State) : BitVec 64 := s.readReg64 (x 2)
abbrev argR (s : State) : BitVec 64 := s.readReg64 (x 3)
abbrev argV (s : State) : BitVec 64 := s.readReg64 (x 4)

/-- The generalized index. -/
def gOf (s : State) : BitVec 64 := s.mem.read64 (argG s + 0#64)
/-- The branch `offset` field. -/
def offOf (s : State) : BitVec 64 := s.mem.read64 (argB s + 8#64)
/-- The branch `count` field. -/
def cntOf (s : State) : BitVec 64 := s.mem.read64 (argB s + 16#64)

/-- The address of branch node `k`. -/
def nodeAddr (s : State) (k : Nat) : BitVec 64 := argB s + offOf s + BitVec.ofNat 64 (32 * k)

def leafOf (s : State) : ByteArray := memBytes s.mem (argL s) 32
def rootOf (s : State) : ByteArray := memBytes s.mem (argR s) 32
def branchOf (s : State) : List ByteArray :=
  (List.range (cntOf s).toNat).map fun j => memBytes s.mem (nodeAddr s j) 32

/-- The node after `k` levels. -/
def nodeOf (s : State) (k : Nat) : ByteArray := climbN (gOf s).toNat (leafOf s) (branchOf s) k

/-! ## Machine entry -/

structure MEntry (base sha : BitVec 64) (s : State) : Prop where
  frame : Frame sha s
  linked : Linked base sha s.mem
  running : s.status = .Running
  pc : s.pc = base + BitVec.ofNat 64 7968
  gRead : ∀ i, i < 8 → s.mem.canRead (argG s + 0#64 + BitVec.ofNat 64 i) 1 = true
  gOut : ∀ p, Within (argG s + 0#64) 8 p → ¬InStack s.sp p
  offRead : ∀ i, i < 8 → s.mem.canRead (argB s + 8#64 + BitVec.ofNat 64 i) 1 = true
  cntRead : ∀ i, i < 8 → s.mem.canRead (argB s + 16#64 + BitVec.ofNat 64 i) 1 = true
  hdrOut : ∀ p, Within (argB s) 24 p → ¬InStack s.sp p
  leafRead : ∀ k, k < 32 → s.mem.canRead (argL s + BitVec.ofNat 64 k) 1 = true
  leafOut : ∀ p, Within (argL s) 32 p → ¬InStack s.sp p
  rootRead : ∀ k, k < 32 → s.mem.canRead (argR s + BitVec.ofNat 64 k) 1 = true
  rootOut : ∀ p, Within (argR s) 32 p → ¬InStack s.sp p
  nodesRead : ∀ k, k < (cntOf s).toNat → ∀ i, i < 32 →
    s.mem.canRead (nodeAddr s k + BitVec.ofNat 64 i) 1 = true
  nodesOut : ∀ k, k < (cntOf s).toNat → ∀ p, Within (nodeAddr s k) 32 p → ¬InStack s.sp p
  validWrite : s.mem.canWrite (argV s + 0#64) 8 = true
  validOut : ∀ p, Within (argV s + 0#64) 8 p → ¬InStack s.sp p

/-! ## Loop invariant at offset 8100 -/

abbrev fpOf (s : State) : BitVec 64 := frameOf s.sp

structure LoopInv (base sha : BitVec 64) (s : State) (k : Nat) (t : State) : Prop where
  ctx : Ctx base sha s (fun _ => False) t
  pc : t.pc = base + BitVec.ofNat 64 8100
  x19 : t.readReg64 (x 19) = nodeAddr s k
  x20 : t.readReg64 (x 20) = cntOf s
  x21 : t.readReg64 (x 21) = gOf s
  x22 : t.readReg64 (x 22) = argR s
  x23 : t.readReg64 (x 23) = argV s
  x24 : t.readReg64 (x 24) = BitVec.ofNat 64 k
  h0 : t.mem.read64 (fpOf s + BitVec.ofNat 64 96) = 88#64
  h8 : t.mem.read64 (fpOf s + BitVec.ofNat 64 96 + 8#64) = 24#64
  h16 : t.mem.read64 (fpOf s + BitVec.ofNat 64 96 + 16#64) = 64#64
  node : memBytes t.mem (fpOf s + BitVec.ofNat 64 184) 32 = nodeOf s k

/-! ## Events in closed form -/

/-- ENTER, the load of the index and its CBZ. -/
def preTrace (base S G : BitVec 64) : List Event :=
  enterTrace base 7968 S 224 ++ [oneEv base 7996 S false (G + 0#64), plainEv base 8000 S]

/-- CLZ, the depth and its CBZ. -/
def depthTrace (base S : BitVec 64) : List Event :=
  [plainEv base 8004 S, plainEv base 8008 S, plainEv base 8012 S, plainEv base 8016 S]

/-- The load of `count`, its comparison with the depth and the B.NE. -/
def countTrace (base S B : BitVec 64) : List Event :=
  [oneEv base 8020 S false (B + 16#64), plainEv base 8024 S, plainEv base 8028 S]

/-- The setup of the loop. -/
def setupTrace (base S L B : BitVec 64) : List Event :=
  [oneEv base 8032 S false (B + 8#64), plainEv base 8036 S, plainEv base 8040 S, plainEv base 8044 S,
   plainEv base 8048 S] ++
  copyTrace base 8052 (frameOf S) L (frameOf S + BitVec.ofNat 64 184) ++
  [plainEv base 8068 S, plainEv base 8072 S, oneEv base 8076 S true (frameOf S + BitVec.ofNat 64 96 + 0#64),
   plainEv base 8080 S, oneEv base 8084 S true (frameOf S + BitVec.ofNat 64 96 + 8#64),
   plainEv base 8088 S, oneEv base 8092 S true (frameOf S + BitVec.ofNat 64 96 + 16#64), plainEv base 8096 S]

/-- Level `k` up to the BL: loop head, addresses, the bit test and the two copies. -/
def iterPre (base S A : BitVec 64) (bit : Bool) : List Event :=
  [plainEv base 8100 S, plainEv base 8104 S, plainEv base 8108 S, plainEv base 8112 S, plainEv base 8116 S,
   plainEv base 8120 S, plainEv base 8124 S] ++
  (if bit then
    copyTrace base 8128 (frameOf S) A (frameOf S + BitVec.ofNat 64 120) ++
    copyTrace base 8144 (frameOf S) (frameOf S + BitVec.ofNat 64 184) (frameOf S + BitVec.ofNat 64 152) ++
    [plainEv base 8160 S]
  else
    copyTrace base 8164 (frameOf S) (frameOf S + BitVec.ofNat 64 184) (frameOf S + BitVec.ofNat 64 120) ++
    copyTrace base 8180 (frameOf S) A (frameOf S + BitVec.ofNat 64 152)) ++
  [plainEv base 8196 S, plainEv base 8200 S]

/-- Level `k` after `crypto_sha256` returns. -/
def iterPost (base S : BitVec 64) : List Event := [plainEv base 8208 S, plainEv base 8212 S, plainEv base 8216 S]

/-- The asm-ssz events of level `k`. -/
def iterTrace (base sha S A : BitVec 64) (bit : Bool) : List Event :=
  iterPre base S A bit ++ [callEv base sha S] ++ iterPost base S

/-- The asm-ssz events of levels `k` to `k + m - 1`. -/
def loopTrace (base sha S B off g : BitVec 64) : Nat → Nat → List Event
  | _, 0 => []
  | k, m + 1 => iterTrace base sha S (B + off + BitVec.ofNat 64 (32 * k)) (g.toNat.testBit k) ++
      loopTrace base sha S B off g (k + 1) m

/-- The loop exit, the comparison, the store of `valid`, and LEAVE. -/
def finalTrace (base S R V : BitVec 64) : List Event :=
  [plainEv base 8100 S, plainEv base 8104 S,
   pairEv base 8220 S false (frameOf S + 184#64), pairEv base 8224 S false (R + 0#64),
   plainEv base 8228 S, plainEv base 8232 S, plainEv base 8236 S,
   pairEv base 8240 S false (frameOf S + 200#64), pairEv base 8244 S false (R + 16#64),
   plainEv base 8248 S, plainEv base 8252 S, plainEv base 8256 S, plainEv base 8260 S, plainEv base 8264 S,
   plainEv base 8268 S, oneEv base 8272 S true (V + 0#64), plainEv base 8276 S, plainEv base 8280 S] ++
  leaveTrace base 8304 (frameOf S) 224

end Ssz.ARM64.ssz_verify_merkle_proof
