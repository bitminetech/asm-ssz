import SszProofs.RISCV64.ssz_serialize.Setup2

/-! The second call's `StackSetup` (from the first one's), its words, the callee's
footprint at both calls (`foot1`, `foot2`) and the callee's levels. -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.EncodeTop (StackSetup topCall_of encodeTop_call write_apart)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The length of the walk's bytes of the caller's value (the encoding length when the
reference accepts). -/
def lenTop (m : Bytes) (a : Args) : Nat :=
  (Ssz.Reference.encodeWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
    (Ssz.Reference.topSlot (descriptorAt m a.type) a.value)).size

/-- The nesting levels of the root type. -/
def lvTop (m : Bytes) (a : Args) : Nat :=
  Ssz.Proofs.Reference.CallSite.Measure.levelsOf (descriptorAt m a.type) (descriptorAt m a.type).root

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
include g W

/-- The callee's levels at a call memory that agrees with the entry on the descriptor. -/
theorem lv_of {mc : Bytes} (hd : AgreeOn (descriptorBytes m a.type) m mc) :
    ssz_encode_value.levels mc (calleeA m a P) = lvTop m a ∧ lvTop m a ≤ 12 := by
  have hv := g.ent.1.1
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree hv hd
  refine ⟨?_, ?_⟩
  · unfold ssz_encode_value.levels lvTop
    show Ssz.Proofs.Reference.CallSite.Measure.levelsOf (descriptorAt mc a.type)
      ((descriptorAt mc a.type).nodeIndex ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root)) = _
    rw [Ssz.Proofs.Reference.Frame.nodeIndex_same hS, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr,
      ssz_encode_value.levelsOf_same hS]
  · obtain ⟨info, hi, hl⟩ := hv.2.2.2.2.2.2.2.2.2.1
    unfold lvTop Ssz.Proofs.Reference.CallSite.Measure.levelsOf
    rw [hi]; exact hl

theorem zero_eq : ctxZero (mcOf base e a P) (a.scratch + scrCtx) = (zv base).toNat := by
  unfold ctxZero scrCtx; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact w_zero W

theorem big_of (hp : P.nScr ≤ P.scr) : ¬scratchSize m a.scratch < (rootNode m a.type).scratch := by
  have V := pubv g
  have hv := g.ent.1.1
  have : (rootNode m a.type).scratch = nScr m a := by
    have hr := hv.2.2.2.2.2.2.2.1
    unfold rootNode; simp only [Descriptor.node?, if_pos hr, Option.getD_some]; rfl
  rw [this]; unfold scratchSize; have := V.2.2.2.2.1; have := V.2.2.2.2.2.1; unfold scr at *; omega

/-- The first call's footprint. -/
theorem foot1 (hp : P.nScr ≤ P.scr) : ∃ bytes ok, CalleeFacts m a P (mcOf base e a P) bytes ok ∧
    CalleeFoot base m a P (mcOf base e a P) := by
  obtain ⟨bytes, ok, CF⟩ := callee g W hp
  refine ⟨bytes, ok, CF, CF.entry, fun p hp => ?_, fun p hp => Or.inl (CF.writes p hp)⟩
  rcases CF.reads p hp with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rw [zero_eq g W] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

end

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
  (hp : P.nScr ≤ P.scr) {c0 : CPU} {len : Nat}
  (K1 : ∀ p, ¬Within (slN P + 32) 8 p → ¬Deep P p → c0.mem.read8 p = mcOf base e a P p) (h24 : 24 ≤ outSize m a)
include g W hp K1 h24

theorem mc2_u64 (x : Nat) : u64At (mc2 c0 a P len) x = ((writes c0.mem (W2N a P len)).read64 (ofN x)).toNat := by
  apply Ssz.RISCV64.ContractBridge.u64At_read64
  intro p; unfold mc2; rw [W2_eq]

theorem w2_cur : u64At (mc2 c0 a P len) (slN P + 32) = a.serialized + 24 := by
  have F := facts g.ent g.adm
  have sl := slN_eq g W
  have big := spBig W
  rw [mc2_u64 g W hp K1 h24, show ofN (slN P + 32) = P.sp - ofN 112 by
    rw [sl]; generalize P.sp = sp at *; bv_omega]
  unfold W2N
  rw [show ∀ x0 x1 x2 x3 : Addr × Addr, [x0, x1, x2, x3] = [x0, x1, x2] ++ x3 :: [] from fun _ _ _ _ => rfl,
    Ssz.RISCV64.Mem.writes_read64_at _ _ [] _ _ (by simp), toNat_of (by have := F.oF; omega)]

theorem w2_write : ctxWrite (mc2 c0 a P len) (a.scratch + scrCtx) = 1 := by
  have big := spBig W
  have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
  unfold ctxWrite scrCtx
  rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega, mc2_u64 g W hp K1 h24]
  unfold W2N
  rw [show ∀ x0 x1 x2 x3 : Addr × Addr, [x0, x1, x2, x3] = [x0, x1] ++ x2 :: [x3] from fun _ _ _ _ => rfl,
    Ssz.RISCV64.Mem.writes_read64_at]
  · rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ap_sk big (by omega) (by omega) (nsj W (j1 := 112) (by omega))

/-- The second call's setup. -/
theorem setup2 : StackSetup m (mc2 c0 a P len) a.type a.value a.scratch a.serialized (outSize m a) (slN P) (slN P + 32) := by
  have S1 := setup g W hp
  have hv := g.ent.1.1
  have dAg : AgreeOn (descriptorBytes m a.type) m (mc2 c0 a P len) := fun p hd => mc2_desc g W hp K1 h24 p hd
  have vAg : AgreeOn (valueBytes m a.type a.value) m (mc2 c0 a P len) := fun p hd => mc2_val g W hp K1 h24 p hd
  have hS1 := Ssz.Proofs.Reference.Frame.descSame_of_agree hv S1.desc
  have hS2 := Ssz.Proofs.Reference.Frame.descSame_of_agree hv dAg
  have sc : ∀ j, j + 8 ≤ 144 → (j + 8 ≤ 112 ∨ 120 ≤ j) →
      u64At (mc2 c0 a P len) (a.scratch + j) = u64At (mcOf base e a P) (a.scratch + j) :=
    fun j h1 h2 => mc2_scr g W hp K1 h24 h1 h2
  have hz : ctxZero (mc2 c0 a P len) (a.scratch + scrCtx) = ctxZero (mcOf base e a P) (a.scratch + scrCtx) := by
    unfold ctxZero scrCtx; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact sc 136 (by omega) (by omega)
  have hsha : ctxSha (mc2 c0 a P len) (a.scratch + scrCtx) = ctxSha (mcOf base e a P) (a.scratch + scrCtx) := by
    unfold ctxSha scrCtx; rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega]; exact sc 128 (by omega) (by omega)
  obtain ⟨c8, cF, cn, cf, csha, -, -⟩ := S1.ctx
  have csha' := csha
  rw [S1.sha] at csha'
  obtain ⟨s1, s2, s3, s4, s5⟩ := csha'
  unfold scrSha at s1 s2 s3 s4 s5
  have hs1 := S1.slot
  unfold slotAt slotP slotB slotForm at hs1
  have t0 := mc2_slot g W hp K1 h24 (len := len) (j := 0) (by omega)
  have t8 := mc2_slot g W hp K1 h24 (len := len) (j := 8) (by omega)
  have t16 := mc2_slot g W hp K1 h24 (len := len) (j := 16) (by omega)
  rw [Nat.add_zero] at t0
  refine ⟨dAg, vAg, ⟨c8, cF, ?_, ?_, ?_, ?_, Or.inr (w2_write g W hp K1 h24)⟩, by rw [hsha]; exact S1.sha, ?_,
    S1.sl8, S1.slFits, S1.c8, S1.cFits, S1.cSl, S1.cDesc, S1.cScratch, by rw [hz]; exact S1.cZero, S1.cValue,
    S1.slOut, S1.cOut, by rw [hz]; exact S1.zeroOut⟩
  · show u64At _ (a.scratch + scrCtx) = a.type + (descriptorAt (mc2 c0 a P len) a.type).nodesOffset
    rw [hS2.nodesOffset, ← hS1.nodesOffset]
    unfold scrCtx; rw [sc 96 (by omega) (by omega)]; exact cn
  · show u64At _ (a.scratch + scrCtx + 8) = a.type + (descriptorAt (mc2 c0 a P len) a.type).fieldsOffset
    rw [hS2.fieldsOffset, ← hS1.fieldsOffset]
    unfold scrCtx; rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, sc 104 (by omega) (by omega)]
    have := cf; unfold ctxFields scrCtx at this; rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega] at this
    exact this
  · rw [hsha, S1.sha]; unfold scrSha
    refine ⟨s1, s2, ?_, ?_, ?_⟩
    · rw [sc 8 (by omega) (by omega)]; exact s3
    · rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega, sc 16 (by omega) (by omega)]
      rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega] at s4; exact s4
    · rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega, sc 24 (by omega) (by omega)]
      rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega] at s5; exact s5
  · rw [hz, zero_eq g W]
    exact zt_holds g (fun p hi => mc2_img g W hp K1 h24 p hi)
  · unfold slotAt slotP slotB slotForm
    rw [t0, t8, t16]; exact hs1

/-- The second call's footprint and result. -/
theorem foot2 {bytes : ByteArray}
    (hb : Ssz.Reference.encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = .ok bytes)
    (hwalk : Ssz.Reference.encodeWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = bytes)
    (fits : 24 + bytes.size ≤ outSize m a) :
    CalleeFoot base m a P (mc2 c0 a P len) ∧
      (∀ p, Ssz.Contract.EncodeValue.writable (mc2 c0 a P len) (calleeA m a P) p →
        Within (slN P + 32) 8 p ∨ Within (a.serialized + 24) bytes.size p) ∧
      Ssz.Contract.EncodeValue.encodedLength (mc2 c0 a P len) (calleeA m a P) = bytes.size ∧
      ∀ st m'', Ssz.Contract.EncodeValue.result (mc2 c0 a P len) (calleeA m a P) st m'' →
        st = Status.OK ∧ HoldsU64 m'' (slN P + 32) (a.serialized + 24 + bytes.size) ∧
          HoldsBytes m'' (a.serialized + 24) bytes := by
  have hv := g.ent.1.1
  have F := facts g.ent g.adm
  obtain ⟨-, -, -, -, -, hSS, hSI, -⟩ := g.ent
  have S2 := setup2 g W hp K1 h24 (len := len)
  have big := big_of g W hp
  have T := topCall_of hv g.ent.1.2 F.sA big S2
  have hwa := write_apart hv F.sA big S2 (o := a.serialized + 24) (len := bytes.size) (by omega) (by omega)
    hSI.1 hSS hSI.2
  have hc : HoldsU64 (mc2 c0 a P len) (slN P + 32) (a.serialized + 24) :=
    ⟨by have := F.oF; omega, w2_cur g W hp K1 h24⟩
  obtain ⟨e1, e2, e3, e4⟩ := encodeTop_call T (ok := true) hb hwalk hc (by have := F.oF; omega) (fun _ => rfl)
    (fun _ => hwa)
  have hz : ctxZero (mc2 c0 a P len) (a.scratch + scrCtx) = (zv base).toNat := by
    have sc := mc2_scr g W hp K1 h24 (len := len) (j := 136) (by omega) (by omega)
    unfold ctxZero scrCtx; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, sc]; exact w_zero W
  refine ⟨⟨e1, fun p hp => ?_, fun p hp => ?_⟩, fun p hp => ?_, encLen_top T hwalk, fun st m'' h => ?_⟩
  · rcases e3 p hp with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · rw [hz] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rcases e4 p hp with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr (within_sub g W (by omega) (by omega) h)
  · rcases e4 p hp with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · obtain ⟨r1, r2, r3⟩ := (e2 st m'' h).1 rfl
    exact ⟨r1, r2, r3 (w2_write g W hp K1 h24)⟩

end

end Ssz.RISCV64.ssz_serialize
