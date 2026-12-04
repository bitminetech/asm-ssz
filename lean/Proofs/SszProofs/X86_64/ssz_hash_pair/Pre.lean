import SszProofs.X86_64.ssz_hash_pair.Entry
import SszProofs.X86_64.ssz_hash_pair.Body

/-! `ssz_hash_pair` from its entry to the `call crypto_sha256`: ENTER, then the body. -/
namespace Ssz.X86_64.ssz_hash_pair
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashPair Ssz.X86_64.hash_pair

theorem pre_split : pre = enterCode 8 4 ++ body := rfl

theorem pre_listed : listed hash_pair 0 pre = true := by decide +kernel

theorem located : ∀ j, j < hash_pair.bytes.size → routineAt (hash_pair.offset + j) = some hash_pair :=
  routineAt_eq hash_pair []
    [value_level, child_level, level_leaf, level_root, subtree_root, progressive_root, active_fields_word, hash_tree_root, get_generalized_index,
      build_proof, verify_merkle_proof, encode_value, serialize_size, serialize, decode_value, deserialize_size,
      deserialize] rfl (by decide +kernel)

theorem hp_small : hash_pair.offset + hash_pair.bytes.size < 2 ^ 64 := by decide +kernel

theorem hp_member : hash_pair ∈ routines := by simp [routines]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The state after ENTER. -/
abbrev T0 : Cpu := runBlock (enterCode 8 4) e.cpu

theorem rsp_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by have := h.room; omega

/-- ENTER's pushes do not touch a byte that the contract lets the call read or write. -/
theorem t0_read (p : Val) (hp : readable m a p ∨ writable m a p) : (T0 (e := e)).mem.read p = e.cpu.mem.read p := by
  rw [(enter_final e.cpu h.adm.live 8 4).2.2.2.2]
  apply pushMem_outside _ _ _ h.rsp_ge
  have := h.off_stack p hp
  omega

theorem t0_sha : (T0 (e := e)).mem.readSize .q ((T0 (e := e)).regs.get .rdi + 0x20) = BitVec.ofNat 64 (sha m a) := by
  have rdi : (T0 (e := e)).regs.get .rdi = BitVec.ofNat 64 a.ctx :=
    ((enter_final e.cpu h.adm.live 8 4).2.2.2.1 .rdi (by decide)).trans h.rdi
  rw [rdi, show BitVec.ofNat 64 a.ctx + 0x20 = BitVec.ofNat 64 (a.ctx + 32) by rw [BitVec.ofNat_add]; rfl]
  rw [load_congr _ e.cpu.mem _ (fun k hk => by
    rw [← BitVec.ofNat_add]
    exact h.t0_read _ (Or.inl (Or.inl (Setup.within_ofNat (by have := h.ctxFits; omega) (by omega)))))]
  rw [u64_read m e.cpu.mem h.adm.memory]
  rfl

theorem textLoaded : TextLoaded e.link e.cpu.mem := h.adm.loaded.text

/-- A natural-number address of a byte the contract lets the call read or write is not code. -/
theorem data_not_code (p : Val) (hp : writable m a p) : ¬code e.link p :=
  h.adm.dataApart p hp

theorem stack_not_code (p : Val) (hp : (e.cpu.regs.get .rsp).toNat - 568 ≤ p.toNat ∧
    p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : ¬code e.link p :=
  (h.adm.stackApart p ((h.stack_iff p).mpr hp)).1

theorem rsp_sub (k : Nat) (hk : k ≤ 568) :
    e.cpu.regs.get .rsp - BitVec.ofNat 64 k = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - k) := by
  have := h.room
  have := (e.cpu.regs.get .rsp).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (e.cpu.regs.get .rsp).toNat - k < 2 ^ 64 by omega)]
  omega

theorem enter_ok : Straight e.link (enterCode 8 4) e.cpu := by
  apply enter_straight e.cpu h.adm.live 8 4 e.link h.textLoaded
  intro d lo hi
  have hd : d = BitVec.ofNat 64 d.toNat := by simp
  rw [hd, h.rsp_sub _ (by omega)]
  apply textApart_nat _ _ (by have := (e.cpu.regs.get .rsp).isLt; omega)
  intro p plo phi
  exact h.stack_not_code p (by have := h.room; omega)

theorem body_ok : Straight e.link body (T0 (e := e)) := by
  apply body_straight e.link _ (enter_final e.cpu h.adm.live 8 4).1
  · rw [(enter_final e.cpu h.adm.live 8 4).2.2.2.2]
    apply h.textLoaded.frame
    intro p hp
    apply pushMem_outside _ _ _ h.rsp_ge
    by_contra c
    exact h.stack_not_code p (by have := h.room; omega) (Or.inl hp)
  · intro d lo hi
    rw [h.t0_sha]
    have hd : BitVec.ofNat 64 (sha m a) + d = BitVec.ofNat 64 (sha m a + d.toNat) := by
      rw [BitVec.ofNat_add]; simp
    rw [hd]
    apply textApart_nat _ _ (by have := h.shaFits; omega)
    intro p plo phi
    apply h.data_not_code p (Or.inr ⟨by omega, by omega⟩)

/-- The state at the call. -/
abbrev T1 : Cpu := runBlock pre e.cpu

omit h in
theorem t1_eq : (T1 (e := e)) = runBlock body (T0 (e := e)) := by
  show runBlock pre e.cpu = _
  rw [pre_split, runBlock_append]

theorem pre_run : ∃ trace, Ssz.X86_64.Run e.link e.cpu trace (T1 (e := e)) ∧ trace.map Prod.snd = pre := by
  have ok : BlockOk e.link hash_pair 0 pre e.cpu := by
    apply blockOk_of_straight e.link hash_pair located hp_small pre 0 e.cpu pre_listed h.adm.pc
    rw [pre_split]
    exact straight_append _ _ _ _ h.enter_ok h.body_ok
  exact run_block_instrs e.link hash_pair hp_member pre 0 e.cpu ok

theorem t1_facts :
    (T1 (e := e)).ms = none ∧
    (T1 (e := e)).rip = e.link.base + BitVec.ofNat 64 (hash_pair.offset + 0x5c) ∧
    (T1 (e := e)).regs.get .rdi = BitVec.ofNat 64 (sha m a) ∧
    (T1 (e := e)).regs.get .rsi = BitVec.ofNat 64 a.out ∧
    (T1 (e := e)).regs.get .rsp = e.cpu.regs.get .rsp - 56 ∧
    (∀ g ∈ [GPR.rbp, .r12, .r13, .r14, .r15], (T1 (e := e)).regs.get g = e.cpu.regs.get g) ∧
    (T1 (e := e)).mem = bodyMem (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu) (BitVec.ofNat 64 (sha m a))
      (BitVec.ofNat 64 a.left) (BitVec.ofNat 64 a.right) := by
  obtain ⟨l0, p0, r0, g0, m0⟩ := enter_final e.cpu h.adm.live 8 4
  obtain ⟨l1, p1, d1, s1, r1, g1, m1⟩ := body_state (T0 (e := e)) l0
  rw [h.t0_sha] at d1 m1
  rw [t1_eq]
  refine ⟨l1, ?_, d1, ?_, ?_, ?_, ?_⟩
  · rw [p1, p0, h.adm.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [s1, g0 .rcx (by decide), h.rcx]
  · rw [r1, r0, BitVec.sub_sub]; rfl
  · intro g hg
    rw [g1 g hg, g0 g (by revert hg; decide +revert)]
  · rw [m1, m0, g0 .rsi (by decide), g0 .rdx (by decide), h.rsi, h.rdx]

theorem pre_access : accessList (observe e.cpu pre) =
    [⟨true, e.cpu.regs.get .rsp - 8, 8⟩, ⟨true, e.cpu.regs.get .rsp - 16, 8⟩, ⟨true, e.cpu.regs.get .rsp - 24, 8⟩,
     ⟨true, e.cpu.regs.get .rsp - 32, 8⟩, ⟨true, e.cpu.regs.get .rsp - 40, 8⟩, ⟨true, e.cpu.regs.get .rsp - 48, 8⟩] ++
    bodyAccess (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.left) (BitVec.ofNat 64 a.right) (BitVec.ofNat 64 (sha m a)) := by
  obtain ⟨l0, -, -, g0, -⟩ := enter_final e.cpu h.adm.live 8 4
  rw [pre_split, observe_append, accessList_append, enter_access e.cpu h.adm.live, body_access _ l0, h.t0_sha,
    g0 .rdi (by decide), g0 .rsi (by decide), g0 .rdx (by decide), h.rdi, h.rsi, h.rdx]

theorem pre_rsp : ∀ x ∈ observe e.cpu pre, ∃ k ≤ 56, x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k := by
  obtain ⟨l0, -, r0, -, -⟩ := enter_final e.cpu h.adm.live 8 4
  rw [pre_split, observe_append]
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [enter_rsp e.cpu h.adm.live] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with c | c | c | c | c | c | c
    · exact ⟨0, by omega, by rw [c]; simp⟩
    · exact ⟨8, by omega, c⟩
    · exact ⟨16, by omega, c⟩
    · exact ⟨24, by omega, c⟩
    · exact ⟨32, by omega, c⟩
    · exact ⟨40, by omega, c⟩
    · exact ⟨48, by omega, c⟩
  · refine ⟨56, by omega, ?_⟩
    rw [body_rsp _ l0 x hx, r0, BitVec.sub_sub]; rfl

end Setup

end Ssz.X86_64.ssz_hash_pair
