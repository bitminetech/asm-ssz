import SszProofs.X86_64.ssz_hash_pair.Call

/-! `ssz_hash_pair` after `crypto_sha256` returns: `xor %eax, %eax`, LEAVE 0 and
`ret`; and the contract result from the callee's digest. -/
namespace Ssz.X86_64.ssz_hash_pair
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashPair Ssz.X86_64.hash_pair

/-- An 8-byte load through an 8-byte store elsewhere, at natural-number addresses. -/
theorem load_through (mem : Mem) (A B : Nat) (hA : A + 8 ≤ 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64)
    (h : A + 8 ≤ B ∨ B + 8 ≤ A) (v : Val) :
    (mem.writeSize .q (BitVec.ofNat 64 A) v).readSize .q (BitVec.ofNat 64 B) = mem.readSize .q (BitVec.ofNat 64 B) := by
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  exact store_nat_outside _ _ hA _ _ (by rw [toNat_ofNat_lt (by omega)]; omega)

theorem load_store_nat (mem : Mem) (A : Nat) (v : Val) :
    (mem.writeSize .q (BitVec.ofNat 64 A) v).readSize .q (BitVec.ofNat 64 A) = v := load_store _ _ _

/-- The saved registers in ENTER's push slots. -/
theorem pushMem_slot (mem : Mem) (sp : Val) (s : Cpu) (hsp : 48 ≤ sp.toNat) :
    (pushMem mem sp s).readSize .q (BitVec.ofNat 64 (sp.toNat - 48)) = s.regs.get .r15 ∧
    (pushMem mem sp s).readSize .q (BitVec.ofNat 64 (sp.toNat - 40)) = s.regs.get .r14 ∧
    (pushMem mem sp s).readSize .q (BitVec.ofNat 64 (sp.toNat - 32)) = s.regs.get .r13 ∧
    (pushMem mem sp s).readSize .q (BitVec.ofNat 64 (sp.toNat - 24)) = s.regs.get .r12 ∧
    (pushMem mem sp s).readSize .q (BitVec.ofNat 64 (sp.toNat - 16)) = s.regs.get .rbp ∧
    (pushMem mem sp s).readSize .q (BitVec.ofNat 64 (sp.toNat - 8)) = s.regs.get .rbx := by
  have at_ (k : Nat) (hk : k ≤ 48) : sp - BitVec.ofNat 64 k = BitVec.ofNat 64 (sp.toNat - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    have := sp.isLt
    rw [Nat.mod_eq_of_lt (show sp.toNat - k < 2 ^ 64 by omega)]
    omega
  have := sp.isLt
  unfold pushMem
  rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, show (16 : Val) = BitVec.ofNat 64 16 from rfl,
    show (24 : Val) = BitVec.ofNat 64 24 from rfl, show (32 : Val) = BitVec.ofNat 64 32 from rfl,
    show (40 : Val) = BitVec.ofNat 64 40 from rfl, show (48 : Val) = BitVec.ofNat 64 48 from rfl,
    at_ 8 (by omega), at_ 16 (by omega), at_ 24 (by omega), at_ 32 (by omega), at_ 40 (by omega), at_ 48 (by omega)]
  refine ⟨load_store_nat _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [load_through _ _ _ (by omega) (by omega) (by omega), load_store_nat]
  · rw [load_through _ _ _ (by omega) (by omega) (by omega), load_through _ _ _ (by omega) (by omega) (by omega),
      load_store_nat]
  · rw [load_through _ _ _ (by omega) (by omega) (by omega), load_through _ _ _ (by omega) (by omega) (by omega),
      load_through _ _ _ (by omega) (by omega) (by omega), load_store_nat]
  · rw [load_through _ _ _ (by omega) (by omega) (by omega), load_through _ _ _ (by omega) (by omega) (by omega),
      load_through _ _ _ (by omega) (by omega) (by omega), load_through _ _ _ (by omega) (by omega) (by omega),
      load_store_nat]
  · rw [load_through _ _ _ (by omega) (by omega) (by omega), load_through _ _ _ (by omega) (by omega) (by omega),
      load_through _ _ _ (by omega) (by omega) (by omega), load_through _ _ _ (by omega) (by omega) (by omega),
      load_through _ _ _ (by omega) (by omega) (by omega), load_store_nat]

/-- The contract result from the callee's digest. -/
theorem root_of_digest (mem : Mem) (out : Nat) (l r : ByteArray) (hsize : (l ++ r).size = 64)
    (dig : Crypto.ARM64.Imported.memoryBytes32 (Crypto.X86_64.byteView mem) (BitVec.ofNat 64 out) =
      (Crypto.Reference.sha256 ⟨88, 24, l ++ r⟩).2.map UInt8.toBitVec) :
    rootAt mem.read out = Ssz.Reference.hashPair l r := by
  have hd : (Crypto.Reference.sha256 ⟨88, 24, l ++ r⟩).2 = EthLib.Cryptography.Hash.Sha256.hash32 (l ++ r) := by
    simp [Crypto.Reference.sha256, Crypto.Reference.digest, hsize]
  rw [hd] at dig
  rw [Ssz.Reference.hashPair, ← Ssz.Reference.packBytes_hash32]
  unfold rootAt bytesAt EthLib.Base.packBytes
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [List.size_toArray, List.length_map, List.length_range] at h1
    have := congrArg (fun v => v[i]'h1) dig
    simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map,
      Crypto.X86_64.byteView_read] at this
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, byteAt, addr, BitVec.ofNat_add, this]
    rfl

def xorI : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def retI : Instr := ⟨.ret, 1⟩

theorem post_split : post = xorI :: leaveCode 8 4 := rfl

theorem post_listed : listed hash_pair postOffset post = true := by decide +kernel

theorem ret_instr (link : Link) : instrAt link hash_pair retOffset = some retI := by
  rw [instrAt_plain link hash_pair retOffset (plain _ (by decide +kernel) (by decide)), ret_decodes]; rfl

/-- The state after `xor %eax, %eax`. -/
abbrev postV (U : Cpu) : Cpu := X86.step xorI U
/-- The state before `ret`. -/
abbrev postW (U : Cpu) : Cpu := runBlock (leaveCode 8 4) (postV U)
/-- The state after `ret`. -/
abbrev postF (U : Cpu) : Cpu := X86.step retI (postW U)

theorem v_facts (U : Cpu) (live : U.ms = none) :
    (postV U).ms = none ∧ (postV U).rip = U.rip + BitVec.ofNat 64 2 ∧ (postV U).regs.get .rax = 0 ∧
    (∀ g, g ≠ .rax → (postV U).regs.get g = U.regs.get g) ∧ (postV U).mem = U.mem := by
  have st : postV U = _ := zeroEax_step U live 2
  rw [st]
  exact ⟨live, rfl, by simp, fun g hg => by simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)], rfl⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {U : Cpu}
  (res : Crypto.X86_64.CallResult (T2 (e := e)) U (msg m a))
include h res

/-- After the callee, a byte outside `out` and the callee's stack is as at the call. -/
theorem u_read (p : Val) (hout : p.toNat < a.out ∨ a.out + 32 ≤ p.toNat)
    (hst : p.toNat < (e.cpu.regs.get .rsp).toNat - 568 ∨ (e.cpu.regs.get .rsp).toNat - 56 ≤ p.toNat) :
    U.mem.read p = (T2 (e := e)).mem.read p := by
  have ov : (BitVec.ofNat 64 a.out).toNat = a.out := toNat_ofNat_lt (by have := h.outFits; omega)
  apply res.frame p
  · intro ⟨lo, hi⟩
    simp only [Crypto.X86_64.outputRegion, h.t2_rsi] at lo hi
    rw [ov] at lo hi
    omega
  · intro ⟨lo, hi⟩
    simp only [Crypto.X86_64.stackRegion] at lo hi
    rw [h.frame_nat] at lo hi
    have := h.room
    omega

/-- After the callee, a byte outside the stack region and the footprint is the contract byte. -/
theorem u_data (p : Val) (hs : p.toNat < (e.cpu.regs.get .rsp).toNat - 568 ∨ (e.cpu.regs.get .rsp).toNat + 8 ≤ p.toNat)
    (hw : ¬writable m a p) : U.mem.read p = m p := by
  have hout : p.toNat < a.out ∨ a.out + 32 ≤ p.toNat := by
    by_contra c; exact hw (Or.inl ⟨by omega, by omega⟩)
  have hsha : p.toNat < sha m a + 24 ∨ sha m a + 88 ≤ p.toNat := by
    by_contra c; exact hw (Or.inr ⟨by omega, by omega⟩)
  rw [h.u_read res p hout (by omega), h.t2_data p hs hsha]

/-- After the callee, ENTER's slots and the return slot are as ENTER left them. -/
theorem u_slots (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 48 ≤ p.toNat) (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) :
    U.mem.read p = (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu).read p := by
  have room := h.room
  have f := h.shaFits
  have ov : (BitVec.ofNat 64 a.out).toNat = a.out := toNat_ofNat_lt (by have := h.outFits; omega)
  have sv : (BitVec.ofNat 64 (sha m a)).toNat = sha m a := toNat_ofNat_lt (by omega)
  have outOff := h.off_stack (BitVec.ofNat 64 a.out) (Or.inr (Or.inl ⟨by omega, by have := h.outFits; omega⟩))
  have shaOff := h.off_stack (BitVec.ofNat 64 (sha m a)) (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  rw [ov] at outOff
  rw [sv] at shaOff
  rw [h.u_read res p (by omega) (by omega), h.t2_read p (by omega), h.t1_facts.2.2.2.2.2.2, bodyMem_eq,
    copy4_outside _ _ _ _ (by omega) _ (by omega), copy4_outside _ _ _ _ (by omega) _ (by omega)]

theorem u_rsp : U.regs.get .rsp = e.cpu.regs.get .rsp - 56 := by
  rw [res.stack, h.t2_facts.2.2.1]
  bv_omega

theorem u_rip : U.rip = e.link.base + BitVec.ofNat 64 (hash_pair.offset + postOffset) := by
  rw [res.pc, h.t2_facts.2.2.2.2, h.t2_facts.2.2.1, load_store]
  rfl

theorem u_text : TextLoaded e.link U.mem := by
  apply h.textLoaded.frame
  intro p hp
  have nc : code e.link p := Or.inl hp
  have ns : p.toNat < (e.cpu.regs.get .rsp).toNat - 568 ∨ (e.cpu.regs.get .rsp).toNat + 8 ≤ p.toNat := by
    by_contra c; exact h.stack_not_code p (by omega) nc
  rw [h.u_data res p ns (fun w => h.data_not_code p w nc), h.adm.memory]

theorem post_ok : Straight e.link post U := by
  rw [post_split]
  obtain ⟨lv, pv, -, -, mv⟩ := v_facts U res.live
  refine ⟨res.live, h.u_text res, pv, ?_⟩
  apply leave_straight _ lv
  rw [mv]; exact h.u_text res

theorem post_run : ∃ trace, Ssz.X86_64.Run e.link U trace (postW U) ∧ trace.map Prod.snd = post := by
  have ok : BlockOk e.link hash_pair postOffset post U :=
    blockOk_of_straight e.link hash_pair located hp_small post postOffset U post_listed (h.u_rip res) (h.post_ok res)
  have := run_block_instrs e.link hash_pair hp_member post postOffset U ok
  rw [post_split] at this ⊢
  exact this

theorem slot_read (k : Nat) (hk : k ≤ 5) :
    U.mem.readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) =
      (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu).readSize .q
        (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) := by
  have room := h.room
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  have v : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k + j)).toNat =
      (e.cpu.regs.get .rsp).toNat - 48 + 8 * k + j := toNat_ofNat_lt (by omega)
  exact h.u_slots res _ (by omega) (by omega)

theorem return_read : U.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  have room := h.room
  have r : e.cpu.regs.get .rsp = BitVec.ofNat 64 (e.cpu.regs.get .rsp).toNat := by simp
  rw [r]
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  have v : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat + j)).toNat = (e.cpu.regs.get .rsp).toNat + j :=
    toNat_ofNat_lt (by omega)
  rw [h.u_slots res _ (by omega) (by omega), pushMem_outside _ _ _ h.rsp_ge _ (by omega)]

theorem w_facts :
    (postW U).ms = none ∧ (postW U).rip = e.link.base + BitVec.ofNat 64 (hash_pair.offset + retOffset) ∧
    (postW U).regs.get .rsp = e.cpu.regs.get .rsp ∧ (postW U).regs.get .rax = 0 ∧
    (∀ g ∈ calleeSaved, (postW U).regs.get g = e.cpu.regs.get g) ∧ (postW U).mem = U.mem := by
  obtain ⟨lv, pv, av, gv, mv⟩ := v_facts U res.live
  obtain ⟨lw, pw, rw', w15, w14, w13, w12, wbp, wbx, gw, mw⟩ := leave_final (postV U) lv 8 4
  have room := h.room
  have vr : (postV U).regs.get .rsp = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 56) := by
    rw [gv .rsp (by decide), h.u_rsp res, show (56 : Val) = BitVec.ofNat 64 56 from rfl, h.rsp_sub 56 (by omega)]
  have sl (k : Nat) (hk : k ≤ 5) : slot (postV U) 8 k =
      (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu).readSize .q
        (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) := by
    unfold slot
    rw [vr, mv, ofNat_add_lit, ← BitVec.ofNat_add, show (e.cpu.regs.get .rsp).toNat - 56 + 8 + 8 * k =
      (e.cpu.regs.get .rsp).toNat - 48 + 8 * k by omega]
    exact h.slot_read res k hk
  obtain ⟨s15, s14, s13, s12, sbp, sbx⟩ := pushMem_slot e.cpu.mem (e.cpu.regs.get .rsp) e.cpu h.rsp_ge
  refine ⟨lw, ?_, ?_, by rw [gw .rax (by simp)]; exact av, ?_, by rw [mw, mv]⟩
  · rw [pw, pv, h.u_rip res, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    rfl
  · rw [rw', vr]
    bv_omega
  · intro g hg
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wbx, sl 5 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 5 = (e.cpu.regs.get .rsp).toNat - 8 by omega, sbx]
    · rw [wbp, sl 4 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 4 = (e.cpu.regs.get .rsp).toNat - 16 by omega, sbp]
    · rw [w12, sl 3 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 3 = (e.cpu.regs.get .rsp).toNat - 24 by omega, s12]
    · rw [w13, sl 2 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 2 = (e.cpu.regs.get .rsp).toNat - 32 by omega, s13]
    · rw [w14, sl 1 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 1 = (e.cpu.regs.get .rsp).toNat - 40 by omega, s14]
    · rw [w15, sl 0 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 0 = (e.cpu.regs.get .rsp).toNat - 48 by omega, s15]

theorem f_facts :
    (postF U).rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
    (postF U).regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧ (postF U).regs.get .rax = 0 ∧
    (∀ g ∈ calleeSaved, (postF U).regs.get g = e.cpu.regs.get g) ∧ (postF U).mem = U.mem := by
  obtain ⟨lw, -, rw', aw, gw, mw⟩ := h.w_facts res
  have ra : (postW U).mem.readSize .q ((postW U).regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [mw, rw', h.return_read res]
  have st : postF U = _ := ret_step (postW U) lw 1 (by rw [ra]; exact h.adm.returnCanonical)
  rw [st]
  refine ⟨ra, by simp [rw'], by simp [aw], ?_, mw⟩
  intro g hg
  have ne : GPR.rsp ≠ g := by
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [Regs.get_set_ne _ _ _ _ ne]
  exact gw g hg

theorem ret_run : Ssz.X86_64.Run e.link (postW U) [((postW U).rip, retI)] (postF U) := by
  obtain ⟨lw, pw, -, -, -, mw⟩ := h.w_facts res
  exact Run.local lw (by rw [mw]; exact h.u_text res) hash_pair hp_member retOffset pw (by decide +kernel)
    (located _ (by decide +kernel)) (ret_instr _) (by decide +kernel) (.nil _)

open Crypto.ARM64.Imported (DataAccess) in
theorem post_access : accessList (observe U post) =
    [⟨false, e.cpu.regs.get .rsp - 48, 8⟩, ⟨false, e.cpu.regs.get .rsp - 40, 8⟩,
     ⟨false, e.cpu.regs.get .rsp - 32, 8⟩, ⟨false, e.cpu.regs.get .rsp - 24, 8⟩,
     ⟨false, e.cpu.regs.get .rsp - 16, 8⟩, ⟨false, e.cpu.regs.get .rsp - 8, 8⟩] := by
  obtain ⟨lv, -, -, gv, -⟩ := v_facts U res.live
  rw [post_split]
  show accessOf xorI U ++ accessList (observe (postV U) (leaveCode 8 4)) = _
  rw [show accessOf xorI U = [] from accessOf_binRegReg _ _ _ _ _ _, leave_access _ lv, gv .rsp (by decide),
    h.u_rsp res]
  simp only [List.nil_append, List.cons.injEq, DataAccess.mk.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem post_rsp : ∀ x ∈ observe U post, ∃ k ≤ 56, x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k := by
  obtain ⟨lv, -, -, gv, -⟩ := v_facts U res.live
  have lr := leave_rsp (postV U) lv 8 4
  rw [gv .rsp (by decide), h.u_rsp res] at lr
  rw [post_split]
  intro x hx
  simp only [observe, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ⟨56, by omega, h.u_rsp res⟩
  · have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [show X86.step xorI U = postV U from rfl, lr] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with c | c | c | c | c | c | c
    · exact ⟨56, by omega, c⟩
    · exact ⟨48, by omega, by rw [c]; bv_omega⟩
    · exact ⟨40, by omega, by rw [c]; bv_omega⟩
    · exact ⟨32, by omega, by rw [c]; bv_omega⟩
    · exact ⟨24, by omega, by rw [c]; bv_omega⟩
    · exact ⟨16, by omega, by rw [c]; bv_omega⟩
    · exact ⟨8, by omega, by rw [c]; bv_omega⟩

end Setup


end Ssz.X86_64.ssz_hash_pair
