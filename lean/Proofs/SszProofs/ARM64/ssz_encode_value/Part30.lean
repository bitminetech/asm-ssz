import SszProofs.ARM64.ssz_encode_value.PLeaf
import SszProofs.Reference.CallSiteEncodeChildReads2
import SszProofs.Reference.EncodeWalkLink

/-!
Label 30 of one call: a value of a variable-size type whose `PartRef` is at `r`, its
offset from `b` (`PartAt`). `part_done`: label 30 and its kind tests; a `ByteList` is
copied as it is (to label 90); a container goes on at label 40, a `BitList` at 280 and
a vector or list at label 60, each given as a hypothesis (`J40`, `JBits`, `J60`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At bytesAt TypeNode kindContainer kindVector kindByteList kindBitList formPlace
  partOffset partCount)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (InSpan PartAt encBody partBody Body)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The walk's child: the walk at `fuelC`. -/
abbrev cw (m : Bytes) (a : Args) : Ssz.Reference.EncChild :=
  Ssz.Reference.encWalk (D m a) m (Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a))

/-- Label 40 onwards, for a container at `v`. -/
def J40 (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ (v : Nat) (u : State) (evs : List Event), At e m a u evs → u.pc = e.base + BitVec.ofNat 64 5308 →
    u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v → encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v →
    u.mem = M1 e m a → evs.length ≤ 40 → ∃ u' evs', Done e m a u' evs'

/-- Label 60 onwards, for `c` elements of node `E` from `v`. -/
def J60 (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ (E c v : Nat) (u : State) (evs : List Event), At e m a u evs → u.pc = e.base + BitVec.ofNat 64 5568 →
    u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E) → u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c →
    u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v →
    encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v → c < 2 ^ 64 →
    u.mem = M1 e m a → evs.length ≤ 40 → ∃ u' evs', Done e m a u' evs'

/-- 280 onwards, for a `BitList` part. -/
def JBits (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ (r b : Nat) (u : State) (evs : List Event), At e m a u evs → u.pc = e.base + BitVec.ofNat 64 5168 →
    u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (partCount m r) →
    u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (b + partOffset m r) →
    PartAt (slotRef m a) (nd m a) r b → (nd m a).kind = kindBitList → u.mem = M1 e m a →
    evs.length ≤ 40 → ∃ u' evs', Done e m a u' evs'

section
variable {e : Env} {m : Bytes} {a : Args}

theorem span_rdv {x n : Nat} (h : InSpan (Ssz.Layout.descriptorAt m a.desc) m (nodeIndex m a) (slotRef m a) x n) :
    x + n ≤ 2 ^ 64 ∧ ∀ q, Ssz.Layout.Within x n q → RdV m a q :=
  ⟨h.1, fun q hq => Or.inr (Or.inr (h.2 q hq))⟩

theorem allValid (he : entry m a) : Ssz.Proofs.Reference.MerkleSeq.AllValid (D m a) := he.1.1.2.2.2.2.2.2.2.2.1
theorem slotValid (he : entry m a) : SlotValid (D m a) m (nodeIndex m a) (slotRef m a) := he.2.2.2.2.1

theorem partRef_rdv (he : entry m a) {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) :
    r + 16 ≤ 2 ^ 64 ∧ ∀ q, Ssz.Layout.Within r 16 q → RdV m a q := by
  rcases hrb with ⟨hf, hk, rfl, rfl⟩ | ⟨hf, hs, rfl, rfl⟩
  · exact span_rdv (Ssz.Proofs.Reference.CallSite.EncodeChild.ref_top (allValid he) (slotValid he) hf hk)
  · exact span_rdv (Ssz.Proofs.Reference.CallSite.EncodeChild.ref_place (slotValid he) hf hs)

theorem wb_part {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) :
    wb m a = Ssz.Reference.encPart (D m a) m (cw m a) (nd m a) r b ByteArray.empty := by
  rcases hrb with ⟨hf, hk, rfl, rfl⟩ | ⟨hf, hs, rfl, rfl⟩
  · exact Ssz.Proofs.Reference.EncodeWalk.step_top_part _ _ _ _ _ _ hf hk
  · exact Ssz.Proofs.Reference.EncodeWalk.step_place_part _ _ _ _ _ _ hf hs

theorem body_part {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) :
    encBody (D m a) m (nodeIndex m a) (slotRef m a) = partBody m (nd m a) r b := by
  unfold encBody
  rcases hrb with ⟨hf, hk, rfl, rfl⟩ | ⟨hf, hs, rfl, rfl⟩
  · rw [if_pos hf, if_neg hk]
  · rw [if_neg (by rw [hf]; exact fun h => h rfl), if_pos hs]

theorem wb_bytes {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (hk : (nd m a).kind = kindByteList) :
    wb m a = bytesAt m (b + partOffset m r) (partCount m r) := by
  rw [wb_part hrb]
  unfold Ssz.Reference.encPart
  rw [if_neg (by rw [hk]; decide), if_pos hk]
  exact Ssz.Proofs.Reference.EncodeComposes.empty_append _

/-- The nodes table of the `Ctx`. -/
theorem nodes_T0 (he : entry m a) (A : Adm e m a) :
    RdOk (T0 e) (WS e m a) (Xc a + 0#64) ∧
      (T0 e).mem.read64 (Xc a + 0#64) = BitVec.ofNat 64 ((D m a).base + (D m a).nodesOffset) ∧
      ∀ p, Within (Xc a + 0#64) 8 p → readable m a p ∨ writable m a p := by
  have hf := ctx_fits he
  have r : ∀ q, Ssz.Layout.Within (a.ctx + 0) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  obtain ⟨o, v, f⟩ := rd3 he A (x := a.ctx + 0) (by omega) r
  rw [Nat.add_zero] at o v f
  rw [show Xc a + 0#64 = BitVec.ofNat 64 a.ctx from BitVec.add_zero _]
  refine ⟨o, ?_, f⟩
  rw [v]
  have h2 : Ssz.Layout.ctxNodes m a.ctx = a.desc + (Ssz.Layout.descriptorAt m a.desc).nodesOffset := he.1.2.2.2.1
  unfold Ssz.Layout.ctxNodes at h2
  rw [h2]; rfl

theorem naddr (j : Nat) :
    BitVec.ofNat 64 ((D m a).base + (D m a).nodesOffset) + BitVec.ofNat 64 j * 72#64 =
      BitVec.ofNat 64 ((D m a).nodeAddr j) := by
  unfold Ssz.Layout.Descriptor.nodeAddr
  rw [show (72#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  unfold Ssz.Layout.nodeStride; omega

theorem CopyPost.mem_eq {t t' u : State} {K O wr src n : BitVec 64} (hm : t.mem = t'.mem)
    (h : CopyPost t u K O wr src n) : CopyPost t' u K O wr src n := by
  obtain ⟨p1, p2, p3⟩ := h
  exact ⟨p1, fun hw j hj => by rw [p2 hw j hj, hm], fun p a b => by rw [p3 p a b, hm]⟩

/-- Label 30 and its kind tests. -/
theorem part_done (he : EntryK m a) (A : Adm e m a) (j40 : J40 e m a) (jb : JBits e m a) (j60 : J60 e m a)
    {r b : Nat} {u : State} {evs : List Event} (h : At e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 5072)
    (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r) (x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b)
    (x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind)
    (hrb : PartAt (slotRef m a) (nd m a) r b) (hm : u.mem = M1 e m a) (hlen : evs.length ≤ 15) :
    ∃ u' evs', Done e m a u' evs' := by
  obtain ⟨rf, rr⟩ := partRef_rdv he.entry hrb
  have p0 : BitVec.ofNat 64 r + 0#64 = BitVec.ofNat 64 r := BitVec.add_zero _
  have p8 : BitVec.ofNat 64 r + 8#64 = BitVec.ofNat 64 (r + 8) := ofNat_add _ _
  obtain ⟨okO, vO, fO⟩ := rd3 he.entry A (x := r) (by omega) fun q hq => rr q (by unfold Ssz.Layout.Within at hq ⊢; omega)
  obtain ⟨okC, vC, fC⟩ := rd3 he.entry A (x := r + 8) (by omega) fun q hq => rr q (by unfold Ssz.Layout.Within at hq ⊢; omega)
  rw [← p0] at okO vO fO; rw [← p8] at okC vC fC
  obtain ⟨u1, s1, c1, m1, x27, x26, r1, pc1⟩ := label30 (ret := ret e) h.ctx pc rfl rfl rfl x22 okO okC
  rw [vO, x23, ofNat_add] at x27
  rw [vC] at x26
  have n_lt_k := (nd_lt he.entry).1
  have l := low0' he A
  have g1 : GoodE e m a [aev e.base 5072 (T0 e).sp false (BitVec.ofNat 64 r + 0#64), pev e.base 5076 (T0 e).sp,
      aev e.base 5080 (T0 e).sp false (BitVec.ofNat 64 r + 8#64), pev e.base 5084 (T0 e).sp, pev e.base 5088 (T0 e).sp] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_rd l fO, ok_pev l, ok_rd l fC, ok_pev l, ok_pev l⟩
  have h1 := h.ext s1 c1 g1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
  have k1 : u1.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by rw [r1 _ (by decide) (by decide) (by decide), x24]
  have hB := body_part (m := m) hrb
  by_cases hc : (nd m a).kind = kindContainer
  · rw [if_pos (by rw [x24, hc]; rfl)] at pc1
    obtain ⟨u2, s2, c2, pc2, mm2, x22', r2⟩ := at204 (ret := ret e) c1 pc1 rfl
    have g2 : GoodE e m a [pev e.base 5092 (T0 e).sp, pev e.base 5096 (T0 e).sp] := by
      apply good_of_own
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨ok_pev l, ok_pev l⟩
    have h2 := h1.ext s2 c2 g2 (fun j hj => r2 j (by rcases hj with rfl | rfl | rfl <;> decide))
    refine j40 _ u2 _ h2 pc2 (by rw [x22', x27]) ?_ (by rw [mm2, m1, hm]) (by simp; omega)
    rw [hB]; unfold partBody; rw [if_pos hc]; rfl
  have n9 : u.readReg64 (.gpr 24#5) ≠ 9#64 := by rw [x24]; exact lt64 _ n_lt_k 9 hc (by decide)
  rw [if_neg n9] at pc1
  obtain ⟨u2, s2, c2, t2⟩ := at212 (ret := ret e) c1 pc1
  have g2 : GoodE e m a [pev e.base 5100 (T0 e).sp, pev e.base 5104 (T0 e).sp] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_pev l, ok_pev l⟩
  have h2 := h1.ext s2 c2 g2 (fun j _ => t2.regs j)
  have cnt_lt : partCount m r < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  by_cases h4 : (nd m a).kind = kindByteList
  · have pc2 : u2.pc = e.base + BitVec.ofNat 64 5108 := by
      have := t2.pc; rwa [if_pos (by rw [k1, h4]; rfl)] at this
    obtain ⟨sf, sr⟩ := span_rdv (Ssz.Proofs.Reference.CallSite.EncodeChild.part_byteList (allValid he.entry) (slotValid he.entry)
      hrb h4)
    have hk : partCount m r ≤ encodedLength m a := by rw [len_eq he, wb_bytes hrb h4, Ssz.Layout.bytesAt_size]
    have so := srcOk he.entry A (x := b + partOffset m r) (k := partCount m r) sf sr hk
    have m2 : u2.mem = M1 e m a := by rw [t2.mem, m1, hm]
    have x27' : u2.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (b + partOffset m r) := by rw [t2.regs, x27]; rfl
    have x26' : u2.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (partCount m r) := by rw [t2.regs, x26]; rfl
    have nt : (BitVec.ofNat 64 (partCount m r)).toNat = partCount m r := toNat_ofNat_lt cnt_lt
    obtain ⟨u3, s3, c3, pc3, post, _⟩ := bytelist_out (ret := ret e) (O := Oc m a) (wr := wrc m a) c2 pc2 rfl rfl rfl rfl rfl rfl
      (by rw [t2.regs, r1 _ (by decide) (by decide) (by decide), h.x21])
      (by rw [t2.regs, r1 _ (by decide) (by decide) (by decide), h.x19])
      (by rw [m2]; exact out_M1 he.entry A) (by rw [m2]; exact wr_M1 he.entry A) ((curS he.entry A).cur c2)
      (by rw [x27', x26', nt]; exact so)
    rw [x27', x26', nt] at s3
    rw [x27', x26'] at post
    have g3 : GoodE e m a ([pev e.base 5108 (T0 e).sp, pev e.base 5112 (T0 e).sp] ++
        copyTr e.base 5116 (T0 e).sp (Kc a) (Xc a) (BitVec.ofNat 64 (b + partOffset m r)) (Oc m a) (partCount m r)
          (wrc m a) ++ [pev e.base 5156 (T0 e).sp]) := by
      apply good_of_own
      intro ev hev
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, or_assoc] at hev
      rcases hev with rfl | rfl | hev | rfl
      all_goals first
        | exact ok_pev l
        | exact copyTr_ok l (cur_w he.entry) (ctxw_fp he.entry) (copy_fp he.entry sf sr hk) ev hev
    have hl := steps_ge he.entry
    have h3 := copyTr_length e.base 5116 (T0 e).sp (Kc a) (Xc a) (BitVec.ofNat 64 (b + partOffset m r)) (Oc m a)
      (partCount m r) (wrc m a)
    refine ⟨u3, _, done_copy he A h ((s1.trans s2).trans s3) c3 pc3 (g1.append (g2.append g3)) ?_
      (post.mem_eq (by rw [m2, hm])) (wb_bytes hrb h4) sf sr⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at h3 ⊢
    split at h3 <;> omega
  · have pc2 : u2.pc = e.base + BitVec.ofNat 64 5160 := by
      have := t2.pc; rwa [if_neg (by rw [k1]; exact lt64 _ n_lt_k 4 h4 (by decide))] at this
    obtain ⟨u3, s3, c3, t3⟩ := at272 (ret := ret e) c2 pc2
    have g3 : GoodE e m a [pev e.base 5160 (T0 e).sp, pev e.base 5164 (T0 e).sp] := by
      apply good_of_own
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨ok_pev l, ok_pev l⟩
    have h3 := h2.ext s3 c3 g3 (fun j _ => t3.regs j)
    have k2 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by rw [t2.regs, k1]
    have x27' : u3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (b + partOffset m r) := by rw [t3.regs, t2.regs, x27]; rfl
    have x26' : u3.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (partCount m r) := by rw [t3.regs, t2.regs, x26]; rfl
    by_cases h6 : (nd m a).kind = kindBitList
    · have pc3 : u3.pc = e.base + BitVec.ofNat 64 5168 := by
        have := t3.pc; rwa [if_pos (by rw [k2, h6]; rfl)] at this
      exact jb r b u3 _ h3 pc3 x26' x27' hrb h6 (by rw [t3.mem, t2.mem, m1, hm]) (by simp; omega)
    · have pc3 : u3.pc = e.base + BitVec.ofNat 64 5288 := by
        have := t3.pc; rwa [if_neg (by rw [k2]; exact lt64 _ n_lt_k 6 h6 (by decide))] at this
      obtain ⟨okE, vE, fE⟩ := nfld he.entry A 16 (by omega)
      obtain ⟨okD, vD, fD⟩ := nodes_T0 he.entry A
      have r3 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 26#5 → j ≠ 27#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
        fun j a1 a2 a3 => by rw [t3.regs, t2.regs, r1 j a1 a2 a3]
      obtain ⟨u4, s4, c4, pc4, mm4, x25, r4⟩ := label33 (ret := ret e) c3 pc3 rfl rfl rfl rfl
        (by rw [r3 _ (by decide) (by decide) (by decide), h.x20])
        (by rw [r3 _ (by decide) (by decide) (by decide), h.x19]) okE okD
      have g4 : GoodE e m a [aev e.base 5288 (T0 e).sp false (BitVec.ofNat 64 a.node + 16#64),
          aev e.base 5292 (T0 e).sp false (Xc a + 0#64), pev e.base 5296 (T0 e).sp, pev e.base 5300 (T0 e).sp,
          pev e.base 5304 (T0 e).sp] := by
        apply good_of_own
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨ok_rd l fE, ok_rd l fD, ok_pev l, ok_pev l, ok_pev l⟩
      have h4' := h3.ext s4 c4 g4 (fun j hj => r4 j (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide))
      have el : u64At m (a.node + 16) = (nd m a).element := by
        rw [show nd m a = Ssz.Layout.nodeAt m a.node from (node_of he.entry).2.2]; rfl
      rw [vD, vE, el, naddr] at x25
      refine j60 (nd m a).element (partCount m r) (b + partOffset m r) u4 _ h4' pc4 x25
        (by rw [r4 _ (by decide) (by decide) (by decide) (by decide), x26'])
        (by rw [r4 _ (by decide) (by decide) (by decide) (by decide), x27']) ?_ cnt_lt
        (by rw [mm4, t3.mem, t2.mem, m1, hm]) (by simp; omega)
      rw [hB]; unfold partBody; rw [if_neg hc, if_neg h4, if_neg h6]

end

end Ssz.ARM64.ssz_encode_value
