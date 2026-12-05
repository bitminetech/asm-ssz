import SszProofs.X86_64.ssz_encode_value.ElemLoop
import SszProofs.Reference.CallSiteEncodeChildReads2
import SszProofs.Reference.CallSiteEncodeChildFields

/-! Label 60 (offset 0x275): `count` elements of node `ee` from `A`. The entry tests
(offsets 0x275 to 0x283) and the copy of basic elements (offsets 0x285 to 0x2a8). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep)
open Crypto.ARM64.Imported (DataAccess)

/-- Label 60 with element node `ee`, `c` elements from `A`, nothing written yet. -/
structure At60 (e : Env) (m : Bytes) (a : Args) (u : Cpu) (ee c A : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 671
  rbp : u.regs.get .rbp = nv ((D m a).nodeAddr ee)
  cnt : u64At u.mem.read (R e - 136 + 40) = c
  ptr : u64At u.mem.read (R e - 136 + 48) = A
  out0 : Out m a u.mem ByteArray.empty

/-- Label 70 (offset 0x2f1): variable size elements, nothing written yet. -/
structure AtVar (e : Env) (m : Bytes) (a : Args) (u : Cpu) (ee c A : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 804
  rbp : u.regs.get .rbp = nv ((D m a).nodeAddr ee)
  cnt : u64At u.mem.read (R e - 136 + 40) = c
  ptr : u64At u.mem.read (R e - 136 + 48) = A
  out0 : Out m a u.mem ByteArray.empty

/-- Offset 0x285: basic elements of `sz` bytes each. -/
structure AtBasic (e : Env) (m : Bytes) (a : Args) (u : Cpu) (sz c A : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 687
  rdx : u.regs.get .rdx = nv sz
  cnt : u64At u.mem.read (R e - 136 + 40) = c
  ptr : u64At u.mem.read (R e - 136 + 48) = A
  out0 : Out m a u.mem ByteArray.empty

theorem l_60A : pathListed [(671, i671), (675, i675)] = true := by decide +kernel
theorem l_60B : pathListed [(680, i680)] = true := by decide +kernel
theorem l_678 : listed ev 678 [i678] = true := by decide +kernel
theorem l_685 : listed ev 685 [i685] = true := by decide +kernel
theorem l_60C : pathListed [(687, i687), (693, i693)] = true := by decide +kernel
theorem l_722 : listed ev 722 [i722] = true := by decide +kernel

/-- Instruction sequence of the fixed and variable element dispatches. -/
def at60Code (sz : Nat) : List Instr :=
  [i671, i675, i678] ++ if sz = 0 then [] else [i680, i685]

/-- The size and, for fixed elements, the kind word of the child node. -/
def at60Access (node sz : Nat) : List DataAccess :=
  [⟨false, nv (node + 24), 8⟩] ++ if sz = 0 then [] else [⟨false, nv node, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

omit h in
theorem base_same {u v : Cpu} (hb : Base e m a u) (l : v.ms = none) (d : v.flags.df = false)
    (rg : v.regs = u.regs) (mm : v.mem = u.mem) : Base e m a v :=
  ⟨l, d, by rw [rg]; exact hb.rsp, by rw [rg]; exact hb.rbx, by rw [rg]; exact hb.r12, by rw [rg]; exact hb.r13,
    by rw [mm]; exact hb.mem, by rw [mm]; exact hb.kind,
      by rw [mm]; exact hb.saved⟩

set_option maxHeartbeats 4000000 in
/-- The tests of label 60: variable size, basic or composite elements. -/
theorem at60_observed {u : Cpu} {ee c A : Nat} (hee : ee < (D m a).nodesCount) (L : At60 e m a u ee c A) :
    ∃ tr t n, Piece e m a u t tr n ∧ tr.map Prod.snd = at60Code (nodeRec (D m a) ee).sszSize ∧
      accessList (observe u (tr.map Prod.snd)) = at60Access ((D m a).nodeAddr ee) (nodeRec (D m a) ee).sszSize ∧
      ((nodeRec (D m a) ee).sszSize = 0 ∧ n = 3 ∧ AtVar e m a t ee c A ∨
       (nodeRec (D m a) ee).sszSize ≠ 0 ∧ (nodeRec (D m a) ee).kind ≤ kindBoolean ∧ n = 5 ∧
         AtBasic e m a t (nodeRec (D m a) ee).sszSize c A ∨
       (nodeRec (D m a) ee).sszSize ≠ 0 ∧ ¬(nodeRec (D m a) ee).kind ≤ kindBoolean ∧ n = 5 ∧
         LoopE e m a t ee c A 0) := by
  have hb := L.base
  have S24 := h.nodeJ_load hb.mem hee 24 (by decide)
  have K0 := h.nodeJ_load hb.mem hee 0 (by decide)
  rw [Nat.add_zero] at K0
  have sz : u64At m ((D m a).nodeAddr ee + 24) = (nodeRec (D m a) ee).sszSize := rfl
  have kd : u64At m ((D m a).nodeAddr ee) = (nodeRec (D m a) ee).kind := by
    show u64At m _ = u64At (D m a).mem ((D m a).nodeAddr ee + 0); rw [Nat.add_zero]; rfl
  rw [sz] at S24
  rw [kd] at K0
  have szl : (nodeRec (D m a) ee).sszSize < 2 ^ 64 := by rw [← sz]; exact u64_lt _ _
  have kl : (nodeRec (D m a) ee).kind < 2 ^ 64 := by rw [← kd]; exact u64_lt _ _
  have pA : PathOk e m a [(671, i671), (675, i675)] u := by
    ev_path [hb.live, L.rip, L.rbp, hb.rsp, h.text_of hb.mem, h.depth_sub 136 (by decide), SP]
    exact h.nodeJ_safe hee 24 (by decide)
  obtain ⟨trA, qA, codeA⟩ := path_piece_instrs _ u l_60A pA
  set ua := runPath [(671, i671), (675, i675)] u with hua
  have fa : ua.rip = pcAt e.link 678 ∧ Cc.e.eval ua.flags = decide (nv (nodeRec (D m a) ee).sszSize = 0) ∧
      ua.mem = u.mem ∧ ua.ms = none ∧ ua.flags.df = false ∧ ua.regs.get .rsp = SP e ∧
      ua.regs.get .rbx = nv a.ctx ∧ ua.regs.get .r12 = nv a.node ∧ ua.regs.get .r13 = nv a.cursor ∧
      ua.regs.get .rbp = nv ((D m a).nodeAddr ee) ∧ ua.regs.get .rdx = nv (nodeRec (D m a) ee).sszSize := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hb.live, L.rip, L.rbp, S24, ssz_get_generalized_index.e_logic, df_logic, hb.df, hb.rsp,
        hb.rbx, hb.r12, hb.r13]
  have hba : Base e m a ua :=
    ⟨fa.2.2.2.1, fa.2.2.2.2.1, fa.2.2.2.2.2.1, fa.2.2.2.2.2.2.1, fa.2.2.2.2.2.2.2.1, fa.2.2.2.2.2.2.2.2.1,
      by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  have readSize : accessList (observe u (trA.map Prod.snd)) = [⟨false, nv ((D m a).nodeAddr ee + 24), 8⟩] := by
    rw [codeA]
    ev_path [observe, accessList, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, L.rbp]
  have pj := h.jcc_base hba 678 .e 0x7c 2 l_678 804 (by decide) (by rw [ev_offset]; decide) fa.1
  rw [fa.2.1] at pj
  by_cases hs : (nodeRec (D m a) ee).sszSize = 0
  · have hz : decide (nv (nodeRec (D m a) ee).sszSize = 0) = true := by simp [hs]
    rw [hz, if_pos rfl] at pj
    refine ⟨_, _, _, qA.append pj, ?_, ?_, Or.inl ⟨hs, rfl, ⟨hba.rip _, rfl, fa.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩⟩⟩
    · simp only [List.map_append, codeA, at60Code, if_pos hs]
      rfl
    · rw [List.map_append, observe_append, Machine.Run.final qA.run, accessList_append, readSize]
      simp only [at60Access, if_pos hs]
      rfl
    · show u64At ua.mem.read _ = _; rw [fa.2.2.1]; exact L.cnt
    · show u64At ua.mem.read _ = _; rw [fa.2.2.1]; exact L.ptr
    · show Out m a ua.mem _; rw [fa.2.2.1]; exact L.out0
  · have hz : decide (nv (nodeRec (D m a) ee).sszSize = 0) = false := by
      simp only [decide_eq_false_iff_not]; intro c0; exact hs ((nv_eq_iff szl (by decide)).mp c0)
    rw [hz] at pj
    simp only [Bool.false_eq_true, if_false] at pj
    set ub := {ua with rip := pcAt e.link (678 + 2)} with hub
    have pB : PathOk e m a [(680, i680)] ub := by
      ev_path [hub, fa.2.2.2.1, fa.2.2.2.2.2.2.2.2.2.1, fa.2.2.2.2.2.1, h.text_of hba.mem,
        h.depth_sub 136 (by decide), SP]
      simpa using h.nodeJ_safe hee 0 (by decide)
    obtain ⟨trB, qB, codeB⟩ := path_piece_instrs _ ub l_60B pB
    set uc := runPath [(680, i680)] ub with huc
    have fc : uc.rip = pcAt e.link 685 ∧
        Cc.a.eval uc.flags = decide ((2#64).toNat < (nv (nodeRec (D m a) ee).kind).toNat) ∧
        uc.mem = u.mem ∧ uc.ms = none ∧ uc.flags.df = false ∧ uc.regs = ua.regs := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        ev_path [huc, hub, fa.2.2.2.1, fa.2.2.2.2.2.2.2.2.2.1, fa.2.2.1, K0, Ssz.X86_64.ssz_value_level.a_sub,
          df_sub, fa.2.2.2.2.1]
    have hbc : Base e m a uc := base_same hba fc.2.2.2.1 fc.2.2.2.2.1 fc.2.2.2.2.2 (by rw [fc.2.2.1, fa.2.2.1])
    have pk := h.jcc_base hbc 685 .a 0x28 2 l_685 727 (by decide) (by rw [ev_offset]; decide) fc.1
    rw [fc.2.1, nv_toNat kl] at pk
    have before := qA.append pj
    have readBefore : accessList (observe u ((trA ++ [(ua.rip, i678)]).map Prod.snd)) =
        [⟨false, nv ((D m a).nodeAddr ee + 24), 8⟩] := by
      rw [List.map_append, observe_append, Machine.Run.final qA.run, accessList_append, readSize]
      rfl
    have readKind : accessList (observe ub (trB.map Prod.snd)) = [⟨false, nv ((D m a).nodeAddr ee), 8⟩] := by
      have rbp : ub.regs.get .rbp = nv ((D m a).nodeAddr ee) := fa.2.2.2.2.2.2.2.2.2.1
      rw [codeB]
      ev_path [observe, accessList, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, rbp]
    have mc : uc.mem = u.mem := fc.2.2.1
    have rc : uc.regs = ua.regs := fc.2.2.2.2.2
    by_cases hk : (nodeRec (D m a) ee).kind ≤ kindBoolean
    · have hz2 : decide ((2#64).toNat < (nodeRec (D m a) ee).kind) = false := by
        simp only [decide_eq_false_iff_not]; show ¬2 < _; unfold kindBoolean at hk; omega
      rw [hz2] at pk
      simp only [Bool.false_eq_true, if_false] at pk
      refine ⟨_, _, _, before.append (qB.append pk), ?_, ?_, Or.inr (Or.inl ⟨hs, hk, rfl,
        ⟨hbc.rip _, rfl, ?_, ?_, ?_, ?_⟩⟩)⟩
      · simp only [List.map_append, codeA, codeB, at60Code, if_neg hs]
        rfl
      · rw [List.map_append, observe_append, Machine.Run.final before.run, accessList_append]
        erw [readBefore]
        rw [List.map_append, observe_append, Machine.Run.final qB.run, accessList_append, readKind]
        simp only [at60Access, if_neg hs]
        rfl
      · show uc.regs.get .rdx = _; rw [rc]; exact fa.2.2.2.2.2.2.2.2.2.2
      · show u64At uc.mem.read _ = _; rw [mc]; exact L.cnt
      · show u64At uc.mem.read _ = _; rw [mc]; exact L.ptr
      · show Out m a uc.mem _; rw [mc]; exact L.out0
    · have hz2 : decide ((2#64).toNat < (nodeRec (D m a) ee).kind) = true := by
        simp only [decide_eq_true_eq]; show 2 < _; unfold kindBoolean at hk; omega
      rw [hz2, if_pos rfl] at pk
      refine ⟨_, _, _, before.append (qB.append pk), ?_, ?_, Or.inr (Or.inr ⟨hs, hk, rfl,
        ⟨hbc.rip _, rfl, ?_, ?_, ?_, ?_, Nat.zero_le _⟩⟩)⟩
      · simp only [List.map_append, codeA, codeB, at60Code, if_neg hs]
        rfl
      · rw [List.map_append, observe_append, Machine.Run.final before.run, accessList_append]
        erw [readBefore]
        rw [List.map_append, observe_append, Machine.Run.final qB.run, accessList_append, readKind]
        simp only [at60Access, if_neg hs]
        rfl
      · show uc.regs.get .rbp = _; rw [rc]; exact fa.2.2.2.2.2.2.2.2.2.1
      · show u64At uc.mem.read _ = _; rw [mc, L.cnt, Nat.sub_zero]
      · show u64At uc.mem.read _ = _; rw [mc, L.ptr, Nat.zero_mul, Nat.add_zero]
      · show Out m a uc.mem _; rw [mc]; exact L.out0

/-- The tests of label 60 with their ending state and step count. -/
theorem at60 {u : Cpu} {ee c A : Nat} (hee : ee < (D m a).nodesCount) (L : At60 e m a u ee c A) :
    ∃ tr t n, Piece e m a u t tr n ∧
      ((nodeRec (D m a) ee).sszSize = 0 ∧ n = 3 ∧ AtVar e m a t ee c A ∨
       (nodeRec (D m a) ee).sszSize ≠ 0 ∧ (nodeRec (D m a) ee).kind ≤ kindBoolean ∧ n = 5 ∧
         AtBasic e m a t (nodeRec (D m a) ee).sszSize c A ∨
       (nodeRec (D m a) ee).sszSize ≠ 0 ∧ ¬(nodeRec (D m a) ee).kind ≤ kindBoolean ∧ n = 5 ∧
         LoopE e m a t ee c A 0) := by
  obtain ⟨tr, t, n, piece, _, _, result⟩ := h.at60_observed hee L
  exact ⟨tr, t, n, piece, result⟩

/-- Value bytes inside the slot's span are copy sources. -/
theorem inspan_src {x n : Nat}
    (hs : Ssz.Proofs.Reference.CallSite.EncodeChild.InSpan (D m a) m (nodeIndex m a) (slotRef m a) x n) :
    ∀ k < n, readable m a (nv (x + k)) ∧ ¬Within a.cursor 8 (nv (x + k)) :=
  h.span_src x n hs.1 (fun k hk => by
    have w : Within x n (nv (x + k)) := by
      have := hs.1; unfold Within; rw [nv_toNat (by omega)]; omega
    exact hs.2 _ w)

set_option maxHeartbeats 4000000 in
/-- Basic elements: their `c × sz` bytes from `A` as they are. -/
theorem basic_run {ee c A : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) (hk : (nodeRec (D m a) ee).kind ≤ kindBoolean) {u : Cpu}
    (B : AtBasic e m a u (nodeRec (D m a) ee).sszSize c A) :
    ∃ tr t, Piece e m a u t tr (3 + if writes m a then c * (nodeRec (D m a) ee).sszSize + 7 else 5) ∧
      Done e m a t (W0 m a) := by
  have hb := B.base
  obtain ⟨fit, sp⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_basic_in h.dv h.slotValid hbd hes hk
  have hw : W0 m a = ByteArray.empty ++ bytesAt m A (c * (nodeRec (D m a) ee).sszSize) := by
    show encStep _ _ _ _ _ _ = _
    rw [Ssz.Proofs.Reference.CallSite.EncodeChild.step_elems hbd]
    simp only [encElems, ne_eq, hes, not_false_eq_true, if_true, hk]
  have C40 := h.local_read u.mem 40 (by decide)
  rw [B.cnt] at C40
  have C48 := h.local_read u.mem 48 (by decide)
  rw [B.ptr] at C48
  have fit' : A + c * (nodeRec (D m a) ee).sszSize < 2 ^ 64 := fit
  have cl : c * (nodeRec (D m a) ee).sszSize < 2 ^ 64 := by omega
  have cl' : c < 2 ^ 64 := by rw [← B.cnt]; exact u64_lt _ _
  have pA : PathOk e m a [(687, i687), (693, i693)] u := by
    ev_path [hb.live, B.rip, hb.rsp, h.text_of hb.mem, h.depth_sub 136 (by decide), SP, C40, C48, Acc.imulRM]
    have ex : extraAccesses i687 u = [⟨false, nv (R e - 136 + 40), 8⟩] := by
      simp [extraAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, hb.rsp, SP, nv_add, Size.bytes]
    rw [ex]
    exact ⟨h.safe_frame false 40 8 (by decide), h.safe_frame false 48 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_60C pA
  set ua := runPath [(687, i687), (693, i693)] u with hua
  have fa : ua.rip = pcAt e.link 698 ∧ ua.mem = u.mem ∧ ua.ms = none ∧ ua.flags.df = false ∧
      ua.regs.get .rsp = SP e ∧ ua.regs.get .rbx = nv a.ctx ∧ ua.regs.get .r12 = nv a.node ∧
      ua.regs.get .r13 = nv a.cursor ∧ ua.regs.get .rsi = nv A ∧
      ua.regs.get .rdx = nv (nodeRec (D m a) ee).sszSize * nv c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hb.live, B.rip, hb.rsp, hb.rbx, hb.r12, hb.r13, C40, C48, B.rdx, hb.df, SP, df_mul,
        Ssz.X86_64.ssz_get_generalized_index.imul_eq]
  have hba : Base e m a ua := ⟨fa.2.2.1, fa.2.2.2.1, fa.2.2.2.2.1, fa.2.2.2.2.2.1, fa.2.2.2.2.2.2.1,
    fa.2.2.2.2.2.2.2.1, by rw [fa.2.1]; exact hb.mem, by rw [fa.2.1]; exact hb.kind,
      by rw [fa.2.1]; exact hb.saved⟩
  have mul : nv (nodeRec (D m a) ee).sszSize * nv c = nv (c * (nodeRec (D m a) ee).sszSize) := by
    rw [Nat.mul_comm]; exact (BitVec.ofNat_mul _ _).symm
  rw [mul] at fa
  obtain ⟨tr2, t2, p2, hb2, pc2, out2, _⟩ := h.copy_out (c := 698) (Or.inr (Or.inr (Or.inr rfl))) ua hba fa.1
    A (c * (nodeRec (D m a) ee).sszSize) ByteArray.empty fa.2.2.2.2.2.2.2.2.1 fa.2.2.2.2.2.2.2.2.2
    (by rw [fa.2.1]; exact B.out0) (by rw [h.len_eq, hw]; simp [Ssz.Layout.bytesAt_size])
    (h.inspan_src sp) (by omega)
  have p3 := h.jmp_base hb2 722 0xd8 5 l_722 943 (by decide) (by rw [ev_offset]; decide) pc2
  refine ⟨_, _, ((qA.append p2).append p3).congr rfl (by simp; omega), ⟨hb2.rip _, rfl, ?_⟩⟩
  rw [hw]; exact out2

end Setup

end Ssz.X86_64.ssz_encode_value
