import SszProofs.ARM64.ssz_encode_value.PubW

/-!
The leaf path with its exact events (`leaf_x`): ENTER, the prologue, the dispatch of a
fixed-size basic value in place, the copy of its `ssz_size` bytes (104 to 152) and label 90.
The events depend on the placement, SP, the arguments, the slot's `p`, the node's
`ssz_size`, `cursor.out` and `ctx.write` only. `leaf_two`: two runs of the path.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeNode kindContainer kindVector formPlace)
open Ssz.Reference (nodeRec)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The events of the leaf path, after ENTER. -/
def leafTr (base sp : BitVec 64) (a : Args) (src O : BitVec 64) (n : Nat) (wr : BitVec 64) : List Event :=
  proTr base sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot) (BitVec.ofNat 64 a.cursor) ++
    ([pev base 4944 sp, aev base 4968 sp false (BitVec.ofNat 64 a.node + 24#64),
      pev base 4972 sp, pev base 4976 sp, pev base 4980 sp] ++
    ([pev base 4984 sp, pev base 4988 sp] ++
    ([pev base 4992 sp, pev base 4996 sp] ++ copyTr base 5000 sp (Kc a) (Xc a) src O n wr ++ [pev base 5040 sp])))

section
variable {e : Env} {m : Bytes} {a : Args}

theorem leaf_x (he : EntryK m a) (A : Adm e m a) (hf : (slotRef m a).form = formPlace)
    (hs : (nd m a).sszSize ≠ 0) (hc : (nd m a).kind ≠ kindContainer) (hv : (nd m a).kind ≠ kindVector) :
    ∃ u, DoneW e m a u (leafTr e.base (T0 e).sp a (BitVec.ofNat 64 (slotRef m a).p) (Oc m a) (nd m a).sszSize
      (wrc m a)) := by
  obtain ⟨u0, h0, pc0, mem0, x22, _, x9, x24⟩ := pro_at he.entry A
  obtain ⟨n_lt_k, n_lt_s, _, _⟩ := nd_lt he.entry
  obtain ⟨ok24, v24, f24⟩ := nfld he.entry A 24 (by omega)
  have v24' : (T0 e).mem.read64 (BitVec.ofNat 64 a.node + 24#64) = BitVec.ofNat 64 (nd m a).sszSize := by
    rw [v24]; show _ = BitVec.ofNat 64 (nodeRec (D m a) (nodeIndex m a)).sszSize; rw [(node_of he.entry).2.2]; rfl
  have hz : (T0 e).mem.read64 (BitVec.ofNat 64 a.node + 24#64) ≠ 0#64 := by
    rw [v24']; exact lt64 _ n_lt_s 0 hs (by decide)
  obtain ⟨u1, s1, c1, mem1, x10, r1, pc1⟩ := place_sized (ret := ret e) h0.ctx pc0 rfl
    (by rw [x9, hf]; rfl) h0.x20 ok24 hz
  have n9 : u0.readReg64 (.gpr 24#5) ≠ 9#64 := by rw [x24]; exact lt64 _ n_lt_k 9 hc (by decide)
  rw [if_neg n9] at pc1
  obtain ⟨u2, s2, c2, t2⟩ := at96 (ret := ret e) c1 pc1
  have n7 : u1.readReg64 (.gpr 24#5) ≠ 7#64 := by
    rw [r1 _ (by decide), x24]; exact lt64 _ n_lt_k 7 hv (by decide)
  have pc2 : u2.pc = e.base + BitVec.ofNat 64 4992 := by have := t2.pc; rw [if_neg n7] at this; exact this
  have m2 : u2.mem = M1 e m a := by rw [t2.mem, mem1, mem0]
  have r2 : ∀ j : BitVec 5, j ≠ 10#5 → u2.readReg64 (.gpr j) = u0.readReg64 (.gpr j) := fun j hj => by
    rw [t2.regs, r1 _ hj]
  have cs := curS he.entry A
  have cur := cs.cur c2
  obtain ⟨ps, fs⟩ := place_span he.entry hf hs
  have hmem := leaf_mem (D m a) he.1.1.1.2.2.2.2.2.2.2.2.1 _ _ (node_some he.entry) hs hc hv
  rw [hmem] at ps fs
  have hk : (nd m a).sszSize ≤ encodedLength m a := by rw [len_eq he, wb_leaf hf hs hc hv, Ssz.Layout.bytesAt_size]
  have so := srcOk he.entry A (x := (slotRef m a).p) (k := (nd m a).sszSize) (by omega) fs hk
  have x22' : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p := by rw [r2 _ (by decide), x22]
  have x10' : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize := by rw [t2.regs, x10, v24']
  have hO : u2.mem.read64 (Kc a + 0#64) = Oc m a := by rw [m2]; exact out_M1 he.entry A
  have hwr : u2.mem.read64 (Xc a + 16#64) = wrc m a := by rw [m2]; exact wr_M1 he.entry A
  obtain ⟨rK, wK, WK, rX, XK⟩ := cur
  have nt : (BitVec.ofNat 64 (nd m a).sszSize).toNat = (nd m a).sszSize := toNat_ofNat_lt n_lt_s
  obtain ⟨u3, s3, c3, pc3, _, _, _, _⟩ := bytes_out (ret := ret e) c2 pc2 rfl rfl rfl rfl rfl rfl
    (by rw [r2 _ (by decide), h0.x21]) (by rw [r2 _ (by decide), h0.x19]) hO hwr rK wK WK rX XK
    (by rw [x22', x10', nt]; exact fun hw => (so hw).1) (by rw [x22', x10', nt]; exact fun hw => (so hw).2)
  simp only [x22', x10', nt] at s3
  exact ⟨u3, h0.seg.trans (s1.trans (s2.trans s3)), c3, pc3⟩

end

/-- Two runs of the leaf path. -/
theorem leaf_two {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : Run2 e₁ e₂ m₁ m₂ a)
    (hf : (slotRef m₁ a).form = formPlace) (hs : (nd m₁ a).sszSize ≠ 0) (hc : (nd m₁ a).kind ≠ kindContainer)
    (hv : (nd m₁ a).kind ≠ kindVector) : DoneW2 e₁ e₂ m₁ m₂ a := by
  obtain ⟨u₁, d₁⟩ := leaf_x P.he₁ P.A₁ hf hs hc hv
  obtain ⟨u₂, d₂⟩ := leaf_x P.k₂ P.A₂ (by rw [P.slot]; exact hf) (by rw [P.nd]; exact hs) (by rw [P.nd]; exact hc)
    (by rw [P.nd]; exact hv)
  rw [P.slot, P.nd, P.oc, P.wrc, P.hb, P.hT] at d₂
  exact ⟨u₁, u₂, _, d₁, d₂⟩

end Ssz.ARM64.ssz_encode_value
