import SszProofs.X86_64.ssz_verify_merkle_proof.Call

/-! One whole loop turn of `ssz_verify_merkle_proof`: `Head k cur` with `k < count`
runs to `Head (k + 1) (verifyStep index k cur branch[k])`, as one piece whose
accesses depend only on public values, and whose accesses are in the footprint. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of one loop turn. -/
def iterAcc (sp node : Val) (bit : Bool) (S : List DataAccess) : List DataAccess :=
  copiesAcc sp node bit ++ (⟨true, sp - 8, 8⟩ :: S)

/-- The instructions of one loop turn. -/
def iterLen (bit : Bool) : Nat := (if bit then 30 else 29) + Crypto.X86_64.callSteps 64

theorem verifyStep_eq (g k : Nat) (cur sib : ByteArray) :
    hashPair (leftOf (g.testBit k) cur sib) (rightOf (g.testBit k) cur sib) = verifyStep g k cur sib := by
  unfold verifyStep leftOf rightOf; cases g.testBit k <;> rfl

theorem nodes_get (m : Bytes) (a : Args) (k : Nat) (hk : k < dOf m a) :
    (nodesOf m a)[k]'(by simp [nodesOf, branchNodes, dOf] at *; omega) = nodeOf m a k := by
  simp [nodesOf, branchNodes, nodeOf, rootAt, bOf]

theorem nodes_length (m : Bytes) (a : Args) : (nodesOf m a).length = dOf m a := by
  simp [nodesOf, branchNodes, dOf]

theorem walk_step (m : Bytes) (a : Args) (k : Nat) (hk : k < dOf m a) (cur : ByteArray) :
    verifyClimb (gOf m a) (k + 1) (verifyStep (gOf m a) k cur (nodeOf m a k)) ((nodesOf m a).drop (k + 1)) =
      verifyClimb (gOf m a) k cur ((nodesOf m a).drop k) := by
  have hl : k < (nodesOf m a).length := by rw [nodes_length]; exact hk
  rw [List.drop_eq_getElem_cons hl]
  simp only [verifyClimb]
  rw [nodes_get m a k hk]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem stack_nat (x : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ x) (hi : x < (e.cpu.regs.get .rsp).toNat + 8) :
    stack e (BitVec.ofNat 64 x) := by
  have room := h.room
  rw [h.stack_iff, toNat_ofNat_lt (by omega)]; exact ⟨lo, hi⟩

/-- The bytes `[x + c, x + c + 8)` of an access at `x + c`, at natural-number addresses. -/
theorem acc_byte (x c j : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 c + BitVec.ofNat 64 j = BitVec.ofNat 64 (x + c + j) := by
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]

theorem copyAcc_safe (A B : Nat) (hA : ∀ j < 32, stack e (BitVec.ofNat 64 (A + j)))
    (hB : ∀ j < 32, stack e (BitVec.ofNat 64 (B + j)) ∨ readable m a (BitVec.ofNat 64 (B + j))) :
    Safe e m a (copyAcc (BitVec.ofNat 64 A) (BitVec.ofNat 64 B)) := by
  have rd (x : Nat) (hx : x < 32) (p : Val) (hp : p = BitVec.ofNat 64 (B + x)) :
      stack e p ∨ code e.link p ∨ (if false = true then writable m a p else readable m a p) := by
    subst hp
    rcases hB x hx with s | r
    · exact Or.inl s
    · exact Or.inr (Or.inr (by simpa using r))
  have wr (x : Nat) (hx : x < 32) (p : Val) (hp : p = BitVec.ofNat 64 (A + x)) :
      stack e p ∨ code e.link p ∨ (if true = true then writable m a p else readable m a p) := by
    subst hp; exact Or.inl (hA x hx)
  have o (x c j : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 c + BitVec.ofNat 64 j = BitVec.ofNat 64 (x + (c + j)) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  intro acc hacc j hj
  simp only [copyAcc, List.mem_cons, List.not_mem_nil, or_false] at hacc
  rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
  · exact rd j (by omega) _ (by rw [← BitVec.ofNat_add])
  · exact rd (8 + j) (by omega) _ (o B 8 j)
  · exact rd (16 + j) (by omega) _ (o B 16 j)
  · exact rd (24 + j) (by omega) _ (o B 24 j)
  · exact wr j (by omega) _ (by rw [← BitVec.ofNat_add])
  · exact wr (8 + j) (by omega) _ (o A 8 j)
  · exact wr (16 + j) (by omega) _ (o A 16 j)
  · exact wr (24 + j) (by omega) _ (o A 24 j)

theorem sp_nat (c : Nat) (hc : c ≤ 184) (d : Nat) (hd : (e.cpu.regs.get .rsp).toNat - 184 + c = d) :
    SP (e := e) + (no_index (OfNat.ofNat c : Val)) = BitVec.ofNat 64 d := by
  rw [lit_eq, h.sp_lit c hc, hd]

theorem copies_safe (k : Nat) (hk : k < dOf m a) (bit : Bool) :
    Safe e m a (copiesAcc (SP (e := e)) (BitVec.ofNat 64 (bOf m a + 32 * k)) bit) := by
  have room := h.room
  have stk (x : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 160 ≤ x) (hi : x + 32 ≤ (e.cpu.regs.get .rsp).toNat - 64) :
      ∀ j < 32, stack e (BitVec.ofNat 64 (x + j)) := fun j hj => h.stack_nat _ (by omega) (by omega)
  have nd : ∀ j < 32, stack e (BitVec.ofNat 64 (bOf m a + 32 * k + j)) ∨
      readable m a (BitVec.ofNat 64 (bOf m a + 32 * k + j)) := fun j hj => Or.inr (h.readable_node k j hk hj)
  unfold copiesAcc
  rw [h.sp_nat 0x18 (by omega) ((e.cpu.regs.get .rsp).toNat - 160) (by omega),
    h.sp_nat 0x38 (by omega) ((e.cpu.regs.get .rsp).toNat - 128) (by omega),
    h.sp_nat 0x58 (by omega) ((e.cpu.regs.get .rsp).toNat - 96) (by omega)]
  cases bit
  · exact (h.copyAcc_safe _ _ (stk _ (by omega) (by omega)) (fun j hj => Or.inl (stk _ (by omega) (by omega) j hj))).append
      (h.copyAcc_safe _ _ (stk _ (by omega) (by omega)) nd)
  · exact (h.copyAcc_safe _ _ (stk _ (by omega) (by omega)) nd).append
      (h.copyAcc_safe _ _ (stk _ (by omega) (by omega)) (fun j hj => Or.inl (stk _ (by omega) (by omega) j hj)))

/-- The callee's accesses are stack or code bytes. -/
theorem sha_safe {C : Cpu} {msg : Crypto.Reference.ByteList} (entry : Crypto.X86_64.CallerEntry e.link.sha C msg 88)
    (rdi : C.regs.get .rdi = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184))
    (rsi : C.regs.get .rsi = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 96))
    (rsp : C.regs.get .rsp = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 192)) :
    Safe e m a ((Crypto.X86_64.callEvents e.link.sha C msg).flatMap fun x => x.2.2) := by
  intro acc hacc j hj
  obtain ⟨ev, hev, hin⟩ := List.mem_flatMap.mp hacc
  have within := Crypto.X86_64.sha256_data_within entry ev hev acc hin _ ⟨j, hj, rfl⟩
  generalize acc.address + BitVec.ofNat 64 j = p at within ⊢
  have room := h.room
  have rs : (C.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 192 := by rw [rsp]; exact toNat_ofNat_lt (by omega)
  have fb : (Crypto.X86_64.frameBase C).toNat = (e.cpu.regs.get .rsp).toNat - 696 := by
    unfold Crypto.X86_64.frameBase
    rw [BitVec.toNat_sub, rs, show (504 : Val).toNat = 504 from rfl]
    rw [show 2 ^ 64 - 504 + ((e.cpu.regs.get .rsp).toNat - 192) = ((e.cpu.regs.get .rsp).toNat - 696) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have sv : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184)).toNat = (e.cpu.regs.get .rsp).toNat - 184 :=
    toNat_ofNat_lt (by omega)
  have ov : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 96)).toNat = (e.cpu.regs.get .rsp).toNat - 96 :=
    toNat_ofNat_lt (by omega)
  have inStack (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ p.toNat) (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) :
      stack e p := (h.stack_iff p).mpr ⟨lo, hi⟩
  cases hw : acc.write
  · simp only [hw, Bool.false_eq_true, if_false] at within
    rcases within with ⟨⟨lo, hi⟩, -⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
    · simp only [Crypto.X86_64.inputRegion, rdi] at lo hi
      rw [sv] at lo hi
      exact Or.inl (inStack (by omega) (by omega))
    · refine Or.inr (Or.inl (Or.inr ?_))
      simp only [Crypto.X86_64.imageRegion] at lo hi
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
    · dsimp only at lo hi
      exact Or.inl (inStack (by rw [rs] at lo; omega) (by rw [rs] at hi; omega))
    · dsimp only at lo hi
      exact Or.inl (inStack (by rw [fb] at lo; omega) (by rw [fb] at hi; omega))
  · simp only [hw, if_true] at within
    rcases within with ⟨lo, hi⟩ | ⟨lo, hi⟩
    · simp only [Crypto.X86_64.outputRegion, rsi] at lo hi
      rw [ov] at lo hi
      exact Or.inl (inStack (by omega) (by omega))
    · dsimp only at lo hi
      exact Or.inl (inStack (by rw [fb] at lo; omega) (by rw [fb] at hi; omega))

/-- One loop turn. -/
theorem turn {k : Nat} {cur : ByteArray} {s : Cpu} (hd : Head e m a k cur s) (hk : k < dOf m a) :
    ∃ s' tr, Piece e s s' tr (iterAcc (SP (e := e)) (BitVec.ofNat 64 (bOf m a + 32 * k)) ((gOf m a).testBit k)
        (shaAcc e.link (e.cpu.regs.get .rsp).toNat)) (iterLen ((gOf m a).testBit k)) 1 ∧
      Safe e m a (iterAcc (SP (e := e)) (BitVec.ofNat 64 (bOf m a + 32 * k)) ((gOf m a).testBit k)
        (shaAcc e.link (e.cpu.regs.get .rsp).toNat)) ∧
      Head e m a (k + 1) (verifyStep (gOf m a) k cur (nodeOf m a k)) s' := by
  have room := h.room
  have dsp := h.depth_sp
  obtain ⟨tr1, pc1, l3, p3, ax3, dx3, si3, g3, m3, cf3⟩ := h.head_sel hd hk
  obtain ⟨P, tr2, pc2, md⟩ := h.copies hd hk l3 p3 ax3 dx3 si3 g3 m3 cf3
  obtain ⟨tr3, pc3, lQ, pQ, diQ, siQ, gQ, mQ⟩ := h.prep_piece md
  generalize hQ : runBlock prep P = Q at pc3 lQ pQ diQ siQ gQ mQ
  have rQ : Q.regs.get .rsp = SP (e := e) := by rw [gQ .rsp (by simp), md.rsp]
  have entry := h.caller_entry md lQ pQ rQ diQ siQ mQ
  obtain ⟨lC, pC, rC, gC, mC⟩ := h.call_facts Q lQ pQ rQ
  obtain ⟨U, shaT, sp⟩ := sha_part h.adm.valid entry
  generalize hC : X86.step (call e.link) Q = C at entry lC pC rC gC mC sp
  have rdiC : C.regs.get .rdi = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184) := by rw [gC .rdi (by decide), diQ]
  have rsiC : C.regs.get .rsi = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 96) := by
    rw [gC .rsi (by decide), siQ, h.sp_nat 0x58 (by omega) ((e.cpu.regs.get .rsp).toNat - 96) (by omega)]
  have kQ : Keep e Q.mem := by rw [mQ]; exact md.keep
  have kC : Keep e C.mem := by rw [mC]; exact h.keep_store kQ _ (by omega) (by omega) _
  -- the call piece
  have pcall : Piece e Q U ((Q.rip, call e.link) :: shaT)
      (⟨true, SP (e := e) - 8, 8⟩ :: shaAcc e.link (e.cpu.regs.get .rsp).toNat) (1 + Crypto.X86_64.callSteps 64) 1 := by
    have fetched : fetchLinked e.link Q = some (call e.link) :=
      fetchLinked_of_fetch (fetch_at e.link Q vmp callOffset (call e.link) (h.keep_text kQ) member pQ
        (by have := small; rw [size_eq] at this; unfold callOffset; omega) (located _ (by rw [size_eq]; decide))
        (call_instr _) (by show callOffset + 5 ≤ vmp.bytes.size; rw [size_eq]; decide))
    have obs : observe Q (((Q.rip, call e.link) :: shaT).map Prod.snd) =
        (Q, call e.link) :: observe C (shaT.map Prod.snd) := by
      simp only [List.map_cons, observe, hC]
    refine ⟨.step lQ fetched (hC ▸ sp.run), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [obs, show accessList ((Q, call e.link) :: observe C (shaT.map Prod.snd)) =
          accessOf (call e.link) Q ++ accessList (observe C (shaT.map Prod.snd)) from rfl, sp.accesses,
        show accessOf (call e.link) Q = _ from accessOf_call _ _ _, rQ, ← hC, h.sha_public lQ pQ rQ diQ siQ]
      rfl
    · simp only [List.length_cons, sp.count, h.msg_size]; omega
    · intro d rest
      rw [List.cons_append, closes_call d _ _ _ rfl rfl, sp.closes]
    · intro x hx
      rw [obs] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · show (_ - Q.regs.get .rsp).toNat ≤ 704
        rw [rQ]; exact dsp
      · obtain ⟨used, hu, eq⟩ := sp.depth x hx
        rw [eq, rC]
        refine depth_of room.1 (192 + used) (by omega) ?_
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        rw [show 2 ^ 64 - used + ((e.cpu.regs.get .rsp).toNat - 192) =
          ((e.cpu.regs.get .rsp).toNat - (192 + used)) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · intro c hc
      rw [obs] at hc
      have cons : calls e.link ((Q, call e.link) :: observe C (shaT.map Prod.snd)) =
          (callName e.link Q (call e.link)).toList ++ calls e.link (observe C (shaT.map Prod.snd)) := by
        simp only [calls, List.filterMap_cons]
        cases callName e.link Q (call e.link) <;> rfl
      have target : callName e.link Q (call e.link) = some "crypto_sha256" := by
        show some (calleeName e.link (Q.rip + BitVec.ofNat 64 5 +
          (fieldValue e.link (vmp.offset + callOffset + 1)).signExtend 64)) = _
        rw [h.call_target Q pQ]
        simp [calleeName]
      rw [cons, target, sp.noCalls] at hc
      simpa using hc
    · rw [obs]
      have cons : calls e.link ((Q, call e.link) :: observe C (shaT.map Prod.snd)) =
          (callName e.link Q (call e.link)).toList ++ calls e.link (observe C (shaT.map Prod.snd)) := by
        simp only [calls, List.filterMap_cons]
        cases callName e.link Q (call e.link) <;> rfl
      have target : callName e.link Q (call e.link) = some "crypto_sha256" := by
        show some (calleeName e.link (Q.rip + BitVec.ofNat 64 5 +
          (fieldValue e.link (vmp.offset + callOffset + 1)).signExtend 64)) = _
        rw [h.call_target Q pQ]
        simp [calleeName]
      rw [cons, target, sp.noCalls]; rfl
  -- after the callee
  have res := sp.result
  have uRsp : U.regs.get .rsp = SP (e := e) := by
    rw [res.stack, rC]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    show ((e.cpu.regs.get .rsp).toNat - 192 + 8) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have uRip : U.rip = pcAt e.link 297 := by rw [res.pc, mC, rC, load_store]
  have saved (g : GPR) (i : Fin 6) (hg : Crypto.X86_64.savedReg i = g) : U.regs.get g = C.regs.get g := by
    rw [← hg]; exact res.saved i
  have uKeepRead (p : Val) (out : ¬((e.cpu.regs.get .rsp).toNat - 696 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 184))
      (out' : ¬((e.cpu.regs.get .rsp).toNat - 96 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 64)) :
      U.mem.read p = C.mem.read p := by
    have fb : (Crypto.X86_64.frameBase C).toNat = (e.cpu.regs.get .rsp).toNat - 696 := by
      unfold Crypto.X86_64.frameBase
      rw [BitVec.toNat_sub, rC, toNat_ofNat_lt (by omega), show (504 : Val).toNat = 504 from rfl]
      rw [show 2 ^ 64 - 504 + ((e.cpu.regs.get .rsp).toNat - 192) = ((e.cpu.regs.get .rsp).toNat - 696) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    apply res.frame p
    · intro ⟨lo, hi⟩
      simp only [Crypto.X86_64.outputRegion, rsiC] at lo hi
      rw [toNat_ofNat_lt (by omega)] at lo hi
      omega
    · intro ⟨lo, hi⟩
      simp only [Crypto.X86_64.stackRegion] at lo hi
      rw [fb] at lo hi
      omega
  have kU : Keep e U.mem := fun p hp => (uKeepRead p (by omega) (by omega)).trans (kC p hp)
  have hdrU (c : Nat) (hc : c ≤ 16) : U.mem.readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + c)) =
      P.mem.readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + c)) := by
    rw [← mQ]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add, uKeepRead _ (by rw [toNat_ofNat_lt (by omega)]; omega)
      (by rw [toNat_ofNat_lt (by omega)]; omega), mC,
      store_nat_outside _ _ (by omega) _ _ (by rw [toNat_ofNat_lt (by omega)]; omega)]
  have nodeU : rootAt U.mem.read ((e.cpu.regs.get .rsp).toNat - 96) = verifyStep (gOf m a) k cur (nodeOf m a k) := by
    rw [← verifyStep_eq, ← md.left, ← md.right]
    apply ssz_hash_pair.root_of_digest U.mem _ _ _ (h.msg_size P.mem)
    have := res.digest
    rwa [rsiC] at this
  -- next and the jump back
  obtain ⟨lN, pN, bxN, r15N, gN, mN⟩ := next_facts U res.live
  have tU : TextLoaded e.link U.mem := h.keep_text kU
  obtain ⟨tr4, pc4⟩ := block_piece e 297 next next_listed U uRip (next_straight U res.live _ tU) (by decide) []
    (next_access U res.live) (fun x hx => by rw [next_rsp U res.live x hx, uRsp]; exact dsp)
  generalize hN : runBlock next U = N at pc4 lN pN bxN r15N gN mN
  have pN' : N.rip = pcAt e.link 304 := by rw [pN, uRip, pc_next]
  have rN : N.regs.get .rsp = SP (e := e) := by rw [gN .rsp (by simp), uRsp]
  have pc5 := one_piece e 304 jmpB jmpB_listed N pN' lN (by rw [mN]; exact tU) rfl rfl (by rw [rN]; exact dsp)
  rw [show accessOf jmpB N = [] from accessOf_jmp _ _ _] at pc5
  have jb : pcAt e.link 304 + BitVec.ofNat 64 5 + 0xffffffffffffff4f = pcAt e.link 132 :=
    pc_jump e.link 304 5 132 _ (by decide)
  have sH : X86.step jmpB N = {N with rip := pcAt e.link 132} := by
    rw [show jmpB = ⟨.jmp (.rel 0xffffffffffffff4f), 5⟩ from rfl,
      jmp_eq _ lN _ _ (by rw [pN', jb]; exact pc_canonical e.link h.adm.valid 132 (by omega)), pN', jb]
  have regH (g : GPR) : (X86.step jmpB N).regs.get g = N.regs.get g := by rw [sH]
  have memH : (X86.step jmpB N).mem = U.mem := by rw [sH]; exact mN
  -- callee-saved through the call
  have keepReg (g : GPR) (i : Fin 6) (hg : Crypto.X86_64.savedReg i = g) (hb : g ∉ [GPR.rbx, .r15]) (hr : g ≠ .rsp)
      (hq : g ∉ [GPR.rdi, .rsi]) : (X86.step jmpB N).regs.get g = P.regs.get g := by
    rw [regH, gN g hb, saved g i hg, gC g hr, gQ g hq]
  refine ⟨_, _, ((((pc1.append pc2).append pc3).append pcall).append (pc4.append pc5)).congr ?_ ?_ (by simp), ?_, ?_⟩
  · simp only [iterAcc, List.nil_append, List.append_nil, List.cons_append]
  · unfold iterLen; cases (gOf m a).testBit k <;> simp [next] <;> omega
  · -- safety
    unfold iterAcc
    refine (h.copies_safe k hk _).append ?_
    rw [← h.sha_public lQ pQ rQ diQ siQ P.mem, hC]
    intro acc hacc
    rcases List.mem_cons.mp hacc with rfl | hacc
    · intro j hj
      simp only at hj ⊢
      left
      rw [show SP (e := e) - 8 + BitVec.ofNat 64 j = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 192 + j) by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
          toNat_ofNat_lt (by omega), show (8 : Val).toNat = 8 from rfl]
        rw [show 2 ^ 64 - 8 + ((e.cpu.regs.get .rsp).toNat - 184) = ((e.cpu.regs.get .rsp).toNat - 192) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (show (e.cpu.regs.get .rsp).toNat - 192 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (by omega)]]
      exact h.stack_nat _ (by omega) (by omega)
    · exact h.sha_safe entry rdiC rsiC rC acc hacc
  · -- the invariant
    refine ⟨by rw [sH]; exact lN, by rw [sH], by rw [regH, rN], ?_, ?_, ?_, ?_, ?_, ?_, by rw [memH]; exact kU,
      ?_, ?_, ?_, by rw [memH]; exact nodeU, by omega, ?_, md.depth, md.g0⟩
    · rw [regH, r15N, saved .r15 5 rfl, gC .r15 (by decide), gQ .r15 (by simp), md.r15, lit_eq, ← BitVec.ofNat_add]
    · rw [keepReg .rbp 1 rfl (by simp) (by decide) (by simp), md.rbp]
    · rw [keepReg .r12 2 rfl (by simp) (by decide) (by simp), md.r12]
    · rw [keepReg .r13 3 rfl (by simp) (by decide) (by simp), md.r13]
    · rw [keepReg .r14 4 rfl (by simp) (by decide) (by simp), md.r14]
    · rw [regH, bxN, saved .rbx 0 rfl, gC .rbx (by decide), gQ .rbx (by simp), md.rbx,
        show (0x20 : Val) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_assoc]
    · rw [memH]
      have := hdrU 0 (by omega); simp only [Nat.add_zero] at this
      rw [this]; exact md.size
    · rw [memH, lit_eq, h.sp_lit 8 (by omega), hdrU 8 (by omega), ← h.sp_lit 8 (by omega), ← lit_eq]; exact md.offset
    · rw [memH, lit_eq, h.sp_lit 16 (by omega), hdrU 16 (by omega), ← h.sp_lit 16 (by omega), ← lit_eq]; exact md.count
    · rw [walk_step m a k hk cur]; exact md.walk

end Setup

end Ssz.X86_64.ssz_verify_merkle_proof
