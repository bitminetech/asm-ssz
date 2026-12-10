import SszProofs.RISCV64.ssz_encode_value.CallEnd

/-! One recursive call from a state at its `jal`: `LocalCallL.call` with the callee's
`EqualAt` from the induction hypothesis (bound `B − 144`), and what the caller needs after
it. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg)
open Ssz.Proofs.Reference.Frame
open Ssz.Contract.L0 (slotSpan)
open Ssz.Proofs.Reference.CallSite.EncodeChild (CallFacts ChildOk ParentCall fuelC child_slot)
open Ssz.Proofs.Reference.CallSite.EncodeCall (childArgs)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The induction hypothesis of `EncAll`: every entry with fewer levels. -/
def IHyp (C : Call) : Prop :=
  ∀ B' mc ca, entry mc ca → levels mc ca < levels C.m C.a → frameBytes * levels mc ca ≤ B' → B' ≤ bound →
    EncAt B' mc ca

theorem off_ne (base : Addr) {o : Nat} (ho : o < 2 ^ 64) (hne : o ≠ 0x1010) :
    (base + ofN o = base + ofN 0x1010) = False := by
  rw [Ssz.RISCV64.Bytes.addr_eq_iff base ho (by decide)]; simp [hne]

theorem callee_name (base : Addr) : Machine.calleeName base (base + ofN 0x1010) = "ssz_encode_value" := by
  unfold Machine.calleeName
  rw [if_neg (by
    unfold Ssz.RISCV64.shaBase Image.shaOffset
    rw [Ssz.RISCV64.Bytes.addr_eq_iff base (by decide) (by decide)]; decide)]
  have nv : Image.ssz_encode_value.name = "ssz_encode_value" := rfl
  simp only [Image.functions, List.find?_cons, routineBase, show Image.ssz_hash_pair.offset = 0x0 from rfl, show Image.ssz_value_level.offset = 0x90 from rfl, show Image.ssz_child_level.offset = 0x220 from rfl, show Image.ssz_level_leaf.offset = 0x340 from rfl, show Image.ssz_level_root.offset = 0x410 from rfl, show Image.ssz_subtree_root.offset = 0x4b0 from rfl, show Image.ssz_progressive_root.offset = 0x680 from rfl, show Image.ssz_active_fields_word.offset = 0x740 from rfl, show Image.ssz_hash_tree_root.offset = 0x7a0 from rfl, show Image.ssz_get_generalized_index.offset = 0x890 from rfl, show Image.ssz_build_proof.offset = 0xb10 from rfl, show Image.ssz_verify_merkle_proof.offset = 0xe80 from rfl, show Image.ssz_encode_value.offset = 0x1010 from rfl,
    off_ne base (o := 0x0) (by decide) (by decide), off_ne base (o := 0x90) (by decide) (by decide), off_ne base (o := 0x220) (by decide) (by decide), off_ne base (o := 0x340) (by decide) (by decide), off_ne base (o := 0x410) (by decide) (by decide), off_ne base (o := 0x4b0) (by decide) (by decide), off_ne base (o := 0x680) (by decide) (by decide), off_ne base (o := 0x740) (by decide) (by decide), off_ne base (o := 0x7a0) (by decide) (by decide), off_ne base (o := 0x890) (by decide) (by decide), off_ne base (o := 0xb10) (by decide) (by decide), off_ne base (o := 0xe80) (by decide) (by decide),
    decide_false, decide_true, Option.map_some, nv, Option.getD_some]

/-- The registers a call keeps. -/
def KeepReg (x : Reg) : Prop := x = 0 ∨ x = 2 ∨ x ∈ Machine.calleeSaved

theorem bytes_of_read64 {m1 m2 : Memory} {a : Addr} (h : m1.read64 a = m2.read64 a) {i : Nat} (hi : i < 8) :
    m1.read8 (a + ofN i) = m2.read8 (a + ofN i) := by
  rw [← Ssz.RISCV64.Bytes.read64_byte _ _ _ hi, ← Ssz.RISCV64.Bytes.read64_byte _ _ _ hi, h]

theorem read64_of_u64 {mem : Memory} {x v : Nat} (h : u64At (fun p => mem.read8 p) x = v) :
    mem.read64 (ofN x) = ofN v := by
  apply BitVec.eq_of_toNat_eq
  rw [← Ssz.RISCV64.ContractBridge.u64At_read64 _ mem (fun _ => rfl), h, toNat_of]
  rw [← h]; exact ssz_child_level.u64_lt _ _

theorem Good.pubCm {C : Call} {e : Env} {m' : Bytes} (g : Good C e m') {W : ByteArray} {H : Nat → Prop}
    {mem : Memory} (I : Inv C e m' W H mem) {p : Crypto.Baseline.Address} (hp : pubRead C.m C.a p)
    (hc : ¬Within C.a.cursor 8 p) : (fun p => mem.read8 p) p = C.m p := I.pub g hp hc

/-- The child's slot reference and node in a call memory. -/
theorem callMemFacts {C : Call} {e : Env} {m' : Bytes} (g : Good C e m') {W : ByteArray} {H : Nat → Prop}
    {mem : Memory} {t : SlotRef} {j : Nat} (I : SlotM C W H t.p t.b (ofN t.form) e m' mem)
    (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64) (hc : ParentCall C.m C.a j t W) :
    DescSame (D C.m C.a) (D (fun p => mem.read8 p) (childArgs C.m C.a j C.sl)) ∧
      nodeIndex (fun p => mem.read8 p) (childArgs C.m C.a j C.sl) = j ∧
      slotRef (fun p => mem.read8 p) (childArgs C.m C.a j C.sl) = t ∧
      SlotAgree C.m (fun p => mem.read8 p) C.a.desc j t := by
  have hsetup := g.setup (j := j) I ht (Ssz.Proofs.Reference.CallSite.EncodeChild.call_len_pos g.ref hc)
  have hdesc : AgreeOn (descriptorBytes C.m C.a.desc) C.m (fun p => mem.read8 p) := by
    intro p hp
    have hp' : descriptorBytes m' C.a.desc p := by
      unfold descriptorBytes at *; rw [show (descriptorAt m' C.a.desc).size = (descriptorAt C.m C.a.desc).size
        from g.same.size]; exact hp
    rw [hsetup.shared p (Or.inl hp'), g.agree p (Or.inl hp)]
  have hS : DescSame (D C.m C.a) (D (fun p => mem.read8 p) (childArgs C.m C.a j C.sl)) :=
    descSame_of_agree g.ref.1.1 hdesc
  obtain ⟨hcv, hsub⟩ := child_slot g.ref hc
  refine ⟨hS, ?_, hsetup.slot, ⟨g.ref.1.1, hcv, hdesc, fun p hp => ?_⟩⟩
  · unfold nodeIndex
    rw [nodeIndex_same hS, show (childArgs C.m C.a j C.sl).node = (D C.m C.a).nodeAddr j from rfl,
      Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  · have h := hsub p hp
    obtain ⟨h1, h2⟩ := span_nc g.ref h
    exact I.1.pub g h1 h2

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m')
include g

theorem Good.caEq (j : Nat) : childArgs m' C.a j C.sl = childArgs C.m C.a j C.sl := by
  unfold childArgs; rw [Ssz.Proofs.Reference.Frame.nodeAddr_same g.same]

theorem Good.nodeLt {j : Nat} (hj : j < (D C.m C.a).nodesCount) : (D C.m C.a).nodeAddr j + 72 ≤ 2 ^ 64 := by
  obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout g.ref
  have : 72 * j + 72 ≤ 72 * (D C.m C.a).nodesCount := by omega
  unfold Descriptor.nodeAddr nodeStride D at *; simp only [descriptorAt] at *; omega

/-- One recursive call. -/
theorem Good.oneCall (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
    {N : Nat} {rel : Addr} (l8 : localAt N = some (.base (.jal 1 rel))) (htg : ofN N + rel = ofN 0x1010)
    (hev : N % 2 = 0) (hNs : N + 4 ≤ imageSpan)
    {R R' : V} {W : ByteArray} {H : Nat → Prop} {t : SlotRef} {j : Nat}
    (hc : ParentCall C.m C.a j t W) (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64)
    (r2 : R e m' 2 = some C.spc) (r10 : R e m' 10 = some (ofN C.a.ctx))
    (r11 : R e m' 11 = some (ofN ((D C.m C.a).nodeAddr j))) (r12 : R e m' 12 = some C.spc)
    (r13 : R e m' 13 = some (ofN C.a.cursor))
    (hR' : ∀ x v, R' e m' x = some v → R e m' x = some v ∧ KeepReg x)
    (pl : Placed C.base e.cpu.mem) {s : CPU}
    (st : E.St C.base e.cpu.mem N (R e m') (SlotM C W H t.p t.b (ofN t.form) e m') s) :
    ∃ (e' : Env) (out : CPU) (trace : List Event) (cb : ByteArray) (ok : Bool),
      Seg C.base e.cpu.mem s 0 out 0 (.fetch (C.base + ofN N) 4 :: Machine.accesses trace) (1 + trace.length)
        ("ssz_encode_value" :: Machine.calls C.base trace) ∧
      e'.base = C.base ∧ e'.cpu.reg 2 = C.spc ∧ entry (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl) ∧
      AdmB (C.B - 144) e' (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl) ∧
      runCall e'.base e'.cpu 0 trace.length = some (out, trace) ∧
      levels (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl) < levels C.m C.a ∧
      frameBytes * levels (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl) ≤ C.B - 144 ∧
      trace.length ≤ stepsFor cb.size (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) j) ∧
      (∀ c ∈ Machine.calls C.base trace, c = "ssz_encode_value") ∧
      (∀ x ∈ Machine.accesses trace, Q C e m' x) ∧
      ChildOk (D C.m C.a) C.m j t cb ok ∧
      encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)) j t W = W ++ cb ∧
      ((nodeRec (D C.m C.a) j).sszSize ≠ 0 → ok = true) ∧ (writes C.m C.a = true → ok = true) ∧
      out.reg 10 = ofN (if ok then Status.OK else Status.RANGE) ∧
      E.St C.base e.cpu.mem (N + 4) (R' e m')
        (fun mem => (ok = true → Inv C e m' (W ++ cb) H mem) ∧ (ok = false → Inv C e m' W H mem)) out := by
  have adm := g.adm
  have I := st.mem
  obtain ⟨cb, ok, hok, hwalk, hroom, hlv, hfx, hwo, hA, CF⟩ := g.callFacts I ht hc
  have hent := CF.1
  have hsh := (g.setup (j := j) I ht (Ssz.Proofs.Reference.CallSite.EncodeChild.call_len_pos g.ref hc)).shared
  have hdesc : AgreeOn (descriptorBytes C.m C.a.desc) C.m (fun p => s.mem.read8 p) := by
    intro p hp
    have hp' : descriptorBytes m' C.a.desc p := by
      unfold descriptorBytes at *; rw [show (descriptorAt m' C.a.desc).size = (descriptorAt C.m C.a.desc).size
        from g.same.size]; exact hp
    rw [hsh p (Or.inl hp'), g.agree p (Or.inl hp)]
  have hS : DescSame (D C.m C.a) (D (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl)) :=
    descSame_of_agree g.ref.1.1 hdesc
  have hlvc : levels (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl) =
      Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) j := by
    unfold levels nodeIndex
    rw [nodeIndex_same hS, show (childArgs m' C.a j C.sl).node = (D m' C.a).nodeAddr j from rfl,
      nodeAddr_same g.same, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr, levelsOf_same hS]
  have hlt : levels (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl) < levels C.m C.a := by
    rw [hlvc]; exact hlv
  have hfb : frameBytes * levels (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl) ≤ C.B - 144 := by
    rw [hlvc]; have h1 := hlv; have h2 := hBl; unfold frameBytes at *; omega
  have eqC := (IH (C.B - 144) _ _ hent hlt hfb (Nat.le_trans (Nat.sub_le _ _) hBb)).1
  have listed : localAt (s.pc - C.base).toNat = some (Op.base (.jal 1 rel)) := st.listed (by have := E.span_lt pl; omega) l8
  have perms : ((Op.base (.jal 1 rel)).accesses s).all (Access.permitted e.cpu.mem) = true := by
    show [Access.fetch s.pc 4].all _ = true
    rw [st.pc]; simp [Ssz.RISCV64.Ops.fetch_ok pl (N := N) (w := 4) hNs hev]
  have hj : j < (D C.m C.a).nodesCount := (child_slot g.ref hc).1.1
  have hnd := g.nodeLt hj
  obtain ⟨e', out, trace, he'c, he'b, adm', hrun, segC, G, opc, osp, osaved, -⟩ :=
    LocalCallL.call eqC adm.view.ram 0 st.auth listed perms rfl (fun sail bd vw =>
      g.calleeAdm (N := N) (rel := rel) (s := s) (W := W) (H := H) (j := j)
        (nd := (D C.m C.a).nodeAddr j) pl st.auth st.pc htg hev hNs (st.known 2 _ r2) (st.known 10 _ r10)
        (st.known 11 _ r11) (st.known 12 _ r12) (st.known 13 _ r13) I.1
        (nodeAddr_same g.same j).symm (by omega) CF sail bd vw)
  have he2 : e'.cpu.reg 2 = C.spc := by rw [he'c, jal_reg' _ _ (by decide) (by decide), st.known 2 _ r2]
  have hlen : encodedLength (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl) = cb.size := by
    rw [g.caEq j]
    obtain ⟨-, hidx, hsr, hAg⟩ := callMemFacts g I ht hc
    unfold encodedLength
    rw [show D (fun p => s.mem.read8 p) (childArgs C.m C.a j C.sl) = descriptorAt (fun p => s.mem.read8 p) C.a.desc
      from rfl, hidx, hsr, Ssz.Proofs.Reference.Frame.encodeWalk_frame hAg]
    exact congrArg ByteArray.size hok.2.2.2
  have hpcN : s.pc + 4#64 = C.base + ofN (N + 4) := by
    rw [st.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have hname : Machine.calleeName C.base ((Op.base (.jal 1 rel)).step s).pc = "ssz_encode_value" := by
    rw [jal_pc, st.pc, BitVec.add_assoc, htg]; exact callee_name C.base
  have heb : e'.base = e.base := by rw [he'b, g.base]
  have hst0 : (out.reg 10).toNat = (if ok then Status.OK else Status.RANGE) := by
    have h := CF.2.1 _ _ G.result
    cases ok
    · exact h.2 rfl
    · exact (h.1 rfl).1
  refine ⟨e', out, trace, cb, ok, ?_, he'b, he2, hent, adm', by rw [he'b, he'c]; exact hrun, hlt, hfb, ?_, ?_,
    g.calleeQ I.1 CF he2 heb G.writes G.reads, hok, hwalk, hfx, hwo, ?_, ?_⟩
  · have e1 : (Op.base (.jal 1 rel)).accesses s = [.fetch (C.base + ofN N) 4] := by
      show [Access.fetch s.pc 4] = _; rw [st.pc]
    rw [e1, hname] at segC; exact segC
  · have hs := G.steps
    have hst : (Machine.project (C.B - 144) e' out trace).steps = trace.length := rfl
    rw [hst] at hs
    have : stepBound (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl) =
        stepsFor cb.size (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) j) := by
      unfold stepBound; rw [hlen, hlvc]
    omega
  · intro c hc
    have := G.calls c (by show c ∈ Machine.calls e'.base trace; rw [he'b]; exact hc)
    simpa [spec] using this
  · apply BitVec.eq_of_toNat_eq
    rw [hst0, toNat_of (by cases ok <;> decide)]
  · refine ⟨by rw [opc, jal_reg, if_neg (by decide), if_pos rfl, hpcN], segC.auth, fun x v hx => ?_,
      g.afterCall I.1 CF hlen hroom hwo he2 G.result G.unchanged G.rollback⟩
    obtain ⟨hr, hk⟩ := hR' x v hx
    have sv := st.known x v hr
    rcases hk with rfl | rfl | hk
    · rw [← sv]; simp [CPU.reg]
    · rw [osp, jal_reg' _ _ (by decide) (by decide), sv]
    · have h0 : x ≠ 0 := by intro h; subst h; simp [Machine.calleeSaved] at hk
      have h1 : x ≠ 1 := by intro h; subst h; simp [Machine.calleeSaved] at hk
      rw [osaved x hk, jal_reg' _ _ h0 h1, sv]

end


/-! ## Two call memories agree on the child's `pubRead` -/

theorem callAgree {C : Call} {e0 e : Env} {m0 m' : Bytes} (g0 : Good C e0 m0) (g : Good C e m')
    {W : ByteArray} {H : Nat → Prop} {mem0 mem : Memory} {t : SlotRef} {j : Nat}
    (I0 : SlotM C W H t.p t.b (ofN t.form) e0 m0 mem0) (I : SlotM C W H t.p t.b (ofN t.form) e m' mem)
    (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64) (hc : ParentCall C.m C.a j t W) :
    ∀ p, pubRead (fun p => mem0.read8 p) (childArgs C.m C.a j C.sl) p → mem.read8 p = mem0.read8 p := by
  obtain ⟨hS, hidx, hsr, hA⟩ := callMemFacts g0 I0 ht hc
  obtain ⟨sl8, slF, slE, -⟩ := g0.slFacts
  have both : ∀ p, pubRead C.m C.a p → ¬Within C.a.cursor 8 p → mem.read8 p = mem0.read8 p := by
    intro p h1 h2; rw [I.1.pub g h1 h2, I0.1.pub g0 h1 h2]
  have w0 : mem.read64 (C.spc + ofN 0) = mem0.read64 (C.spc + ofN 0) := by rw [I.2.1, I0.2.1]
  have w8 : mem.read64 (C.spc + ofN 8) = mem0.read64 (C.spc + ofN 8) := by rw [I.2.2.1, I0.2.2.1]
  have w16 : mem.read64 (C.spc + ofN 16) = mem0.read64 (C.spc + ofN 16) := by rw [I.2.2.2, I0.2.2.2]
  have wc : mem.read64 (ofN C.a.cursor) = mem0.read64 (ofN C.a.cursor) := by
    rw [read64_of_u64 I.1.cur, read64_of_u64 I0.1.cur]
  have curNc := g.curFit
  intro p hp
  change Within C.a.desc (descriptorAt (fun p => mem0.read8 p) C.a.desc).size p ∨ Within C.a.ctx 24 p ∨
    Within C.sl 24 p ∨ Within C.a.cursor 8 p ∨ _ at hp
  rcases hp with h | h | h | h | h
  · -- the descriptor
    have h' : Within C.a.desc (descriptorAt C.m C.a.desc).size p := by
      have := hS.size; unfold D at this; rw [← this]; exact h
    obtain ⟨⟨⟨-, hf, -⟩, -⟩, -, -, -, -, -, -, ⟨hap, -⟩, -⟩ := id g.ref
    exact both p (Or.inl h') (by unfold Within Apart at *; omega)
  · obtain ⟨-, hf, -, hap⟩ := ctx_facts g.ref
    exact both p (Or.inr (Or.inl h)) (by unfold Within Apart at *; omega)
  · -- the child slot's words
    change C.spc.toNat ≤ p.toNat ∧ p.toNat < C.spc.toNat + 24 at h
    have hk : (p - C.spc).toNat < 24 := by bv_omega
    have hp : p = C.spc + ofN (p - C.spc).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [hp]
    generalize (p - C.spc).toNat = k at hk
    by_cases k8 : k < 8
    · have := bytes_of_read64 w0 k8; rwa [off3, Nat.zero_add] at this
    by_cases k16 : k < 16
    · have := bytes_of_read64 w8 (i := k - 8) (by omega); rwa [off3, show 8 + (k - 8) = k by omega] at this
    · have := bytes_of_read64 w16 (i := k - 16) (by omega); rwa [off3, show 16 + (k - 16) = k by omega] at this
  · -- cursor.out
    have hc : (ofN C.a.cursor).toNat = C.a.cursor := toNat_of (by omega)
    unfold Within at h
    have hk : (p - ofN C.a.cursor).toNat < 8 := by bv_omega
    have hp : p = ofN C.a.cursor + ofN (p - ofN C.a.cursor).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [hp]; exact bytes_of_read64 wc hk
  · -- the child's value, inside the parent's
    have hidx' : nodeIndex (fun p => mem0.read8 p) (childArgs C.m C.a j C.sl) = j := hidx
    rw [hidx', hsr] at h
    have hs2 := hA.slotSame.span
    change slotSpan (descriptorAt (fun p => mem0.read8 p) C.a.desc) _ j t p at h
    rw [hs2] at h
    obtain ⟨-, hsub⟩ := child_slot g0.ref hc
    obtain ⟨h1, h2⟩ := span_nc g0.ref (hsub p h)
    exact both p h1 h2

end Ssz.RISCV64.ssz_encode_value
