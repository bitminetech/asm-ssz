import SszProofs.X86_64.ssz_verify_merkle_proof.Loop1
import SszProofs.X86_64.ssz_hash_pair.Call

/-! One loop turn, the call: the `crypto_sha256` arguments, the `call`, the
asm-crypto `CallerEntry` on the function's own stack ByteList (input at RSP, 88
bytes; output the node at RSP + 0x58; the callee's 512 stack bytes below RSP), and
the callee run as a piece. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The message `crypto_sha256` hashes at a state: the two halves at RSP + 24. -/
def msgOf (e : Env) (M : Mem) : Crypto.Reference.ByteList :=
  ⟨88, 24, rootAt M.read ((e.cpu.regs.get .rsp).toNat - 160) ++ rootAt M.read ((e.cpu.regs.get .rsp).toNat - 128)⟩

/-- A reference call state with the public facts of every loop call. -/
def refCpu (link : Link) (R : Nat) : Cpu :=
  { regs := ((({} : Regs).set .rsp (BitVec.ofNat 64 (R - 192))).set .rdi (BitVec.ofNat 64 (R - 184))).set .rsi
      (BitVec.ofNat 64 (R - 96)),
    mem := ({} : Mem).writeSize .q (BitVec.ofNat 64 (R - 192)) (pcAt link 297) }

def refMsg : Crypto.Reference.ByteList := ⟨88, 24, ⟨Array.replicate 64 0⟩⟩

/-- The data accesses of every `crypto_sha256` call of the loop. -/
def shaAcc (link : Link) (R : Nat) : List DataAccess :=
  (Crypto.X86_64.callEvents link.sha (refCpu link R) refMsg).flatMap fun x => x.2.2

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem call_target (s : Cpu) (p : s.rip = pcAt e.link 292) : s.rip + BitVec.ofNat 64 5 +
    (fieldValue e.link (vmp.offset + callOffset + 1)).signExtend 64 = e.link.sha := by
  rw [h.adm.valid.reach _ call_field, p]
  simp only [pcAt, callOffset, BitVec.ofNat_add]
  generalize e.link.base = b
  generalize e.link.sha = c
  generalize BitVec.ofNat 64 vmp.offset = o
  bv_omega

theorem ret_addr (s : Cpu) (p : s.rip = pcAt e.link 292) : s.rip + BitVec.ofNat 64 5 = pcAt e.link 297 := by
  rw [p, pc_next]

/-- The state at the call, after the `crypto_sha256` arguments. -/
theorem prep_piece {k : Nat} {cur : ByteArray} {P : Cpu} (md : Mid e m a k cur P) :
    ∃ tr, Piece e P (runBlock prep P) tr [] 2 0 ∧ (runBlock prep P).ms = none ∧
      (runBlock prep P).rip = pcAt e.link 292 ∧ (runBlock prep P).regs.get .rdi = SP (e := e) ∧
      (runBlock prep P).regs.get .rsi = SP (e := e) + 0x58 ∧
      (∀ g, g ∉ [GPR.rdi, .rsi] → (runBlock prep P).regs.get g = P.regs.get g) ∧ (runBlock prep P).mem = P.mem := by
  obtain ⟨l, p, di, si, g, mm⟩ := prep_facts P md.live
  have t : TextLoaded e.link P.mem := h.keep_text md.keep
  obtain ⟨tr, pc⟩ := block_piece e 284 prep prep_listed P md.rip (prep_straight P md.live _ t) (by decide) []
    (prep_access P md.live) (fun x hx => by rw [prep_rsp P md.live x hx, md.rsp]; exact h.depth_sp)
  exact ⟨tr, pc, l, by rw [p, md.rip, pc_next], by rw [di, md.rsp], by rw [si, md.rsp], g, mm⟩

/-- The state after the `call`. -/
theorem call_facts (Q : Cpu) (l : Q.ms = none) (p : Q.rip = pcAt e.link 292) (r : Q.regs.get .rsp = SP (e := e)) :
    (X86.step (call e.link) Q).ms = none ∧ (X86.step (call e.link) Q).rip = e.link.sha ∧
    (X86.step (call e.link) Q).regs.get .rsp = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 192) ∧
    (∀ g, g ≠ .rsp → (X86.step (call e.link) Q).regs.get g = Q.regs.get g) ∧
    (X86.step (call e.link) Q).mem =
      Q.mem.writeSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 192)) (pcAt e.link 297) := by
  have room := h.room
  have can : canonical (Q.rip + BitVec.ofNat 64 5 +
      (fieldValue e.link (vmp.offset + callOffset + 1)).signExtend 64) = true := by
    rw [h.call_target Q p]
    have := h.adm.valid.canonicalSha 0 (by decide +kernel)
    simpa using this
  have st : X86.step (call e.link) Q = _ := call_step Q l _ 5 can
  have r8 : Q.regs.get .rsp - 8 = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 192) := by
    rw [r]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    show (2 ^ 64 - 8 + ((e.cpu.regs.get .rsp).toNat - 184)) % 2 ^ 64 = _
    rw [show 2 ^ 64 - 8 + ((e.cpu.regs.get .rsp).toNat - 184) = ((e.cpu.regs.get .rsp).toNat - 192) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [st]; exact l, by rw [st]; exact h.call_target Q p, by rw [st]; simp only [Regs.get_set_same]; exact r8, ?_, ?_⟩
  · intro g hg; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  · rw [st]; simp only; rw [r8, h.ret_addr Q p]

theorem msg_size (M : Mem) : (msgOf e M).bytes.size = 64 := ssz_hash_pair.pair_size _ _ _

/-- The callee entry of a loop call. -/
theorem caller_entry {k : Nat} {cur : ByteArray} {P Q : Cpu} (md : Mid e m a k cur P)
    (l : Q.ms = none) (p : Q.rip = pcAt e.link 292) (r : Q.regs.get .rsp = SP (e := e))
    (di : Q.regs.get .rdi = SP (e := e)) (si : Q.regs.get .rsi = SP (e := e) + 0x58) (mq : Q.mem = P.mem) :
    Crypto.X86_64.CallerEntry e.link.sha (X86.step (call e.link) Q) (msgOf e P.mem) 88 := by
  obtain ⟨l2, p2, r2, g2, m2⟩ := h.call_facts Q l p r
  have room := h.room
  have al := h.aligned
  have rdi : (X86.step (call e.link) Q).regs.get .rdi = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184) := by
    rw [g2 .rdi (by decide), di]
  have rsi : (X86.step (call e.link) Q).regs.get .rsi = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 96) := by
    rw [g2 .rsi (by decide), si, lit_eq, h.sp_lit 88 (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
  have sv : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184)).toNat = (e.cpu.regs.get .rsp).toNat - 184 :=
    toNat_ofNat_lt (by omega)
  have ov : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 96)).toNat = (e.cpu.regs.get .rsp).toNat - 96 :=
    toNat_ofNat_lt (by omega)
  have rs : ((X86.step (call e.link) Q).regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 192 := by
    rw [r2]; exact toNat_ofNat_lt (by omega)
  have fb : (Crypto.X86_64.frameBase (X86.step (call e.link) Q)).toNat = (e.cpu.regs.get .rsp).toNat - 696 := by
    unfold Crypto.X86_64.frameBase
    rw [BitVec.toNat_sub, rs, show (504 : Val).toNat = 504 from rfl]
    rw [show 2 ^ 64 - 504 + ((e.cpu.regs.get .rsp).toNat - 192) = ((e.cpu.regs.get .rsp).toNat - 696) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have ms : (msgOf e P.mem).size = 88 := rfl
  have mo : (msgOf e P.mem).offset = 24 := rfl
  have mb : (msgOf e P.mem).bytes.size = 64 := h.msg_size _
  have ib : Crypto.X86_64.image.size = 1200 := by decide +kernel
  have kc : Keep e (X86.step (call e.link) Q).mem := by
    rw [m2, mq]; exact h.keep_store md.keep _ (by omega) (by omega) _
  have notCode (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ p.toNat) (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) :
      ¬code e.link p := h.stack_not_code p ⟨lo, hi⟩
  have hdr (c : Nat) (hc : c ≤ 16) : (X86.step (call e.link) Q).mem.readSize .q
      (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + c)) =
      P.mem.readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + c)) := by
    rw [m2, mq, ssz_hash_pair.load_through _ _ _ (by omega) (by omega) (by omega)]
  refine {
    live := l2, pc := p2, layout := ?layout, size64 := by rw [ms]; decide, accessible := by rw [ms],
    bound := by rw [mb]; decide,
    loaded := ?loaded, stackAligned := ?stackAligned, inputAligned := ?inputAligned, inputValid := ?inputValid,
    outputValid := ?outputValid, stackValid := ?stackValid, imageValid := h.adm.valid.sha, inputStack := ?inputStack,
    imageStack := ?imageStack, stackOutput := ?stackOutput, imageOutput := ?imageOutput,
    inputOutput := ?inputOutput, imageCanonical := ?imageCanonical, returnCanonical := ?returnCanonical,
    sizeWord := ?sizeWord, offsetWord := ?offsetWord, countWord := ?countWord, bytes := ?bytes }
  case layout =>
    refine ⟨by rw [mo], by rw [mo], by rw [mo, ms]; decide, ?_⟩
    rw [mb, ms, mo]
  case loaded => exact h.keep_sha kc
  case stackAligned => rw [rs]; omega
  case inputAligned => rw [rdi, sv]; omega
  case inputValid =>
    unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Valid; simp only; rw [rdi, sv]; omega
  case outputValid =>
    unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Valid; simp only; rw [rsi, ov]; omega
  case stackValid =>
    show (Crypto.X86_64.frameBase _).toNat + 512 ≤ 2 ^ 64
    rw [fb]; omega
  case inputStack =>
    intro p ⟨⟨lo, hi⟩, ⟨lo', hi'⟩⟩
    simp only [Crypto.X86_64.inputRegion, Crypto.X86_64.stackRegion, rdi] at lo hi lo' hi'
    rw [sv] at lo hi
    rw [fb] at lo' hi'
    omega
  case imageStack =>
    intro p ⟨⟨lo, hi⟩, ⟨lo', hi'⟩⟩
    simp only [Crypto.X86_64.imageRegion, Crypto.X86_64.stackRegion, fb] at lo hi lo' hi'
    have hp : (p - e.link.sha).toNat < Crypto.X86_64.image.size := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
    exact notCode p (by omega) (by omega) (Or.inr hp)
  case stackOutput =>
    intro p ⟨⟨lo, hi⟩, ⟨lo', hi'⟩⟩
    simp only [Crypto.X86_64.outputRegion, Crypto.X86_64.stackRegion, rsi, ov, fb] at lo hi lo' hi'
    omega
  case imageOutput =>
    intro p ⟨⟨lo, hi⟩, ⟨lo', hi'⟩⟩
    simp only [Crypto.X86_64.imageRegion, Crypto.X86_64.outputRegion, rsi, ov] at lo hi lo' hi'
    have hp : (p - e.link.sha).toNat < Crypto.X86_64.image.size := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
    exact notCode p (by omega) (by omega) (Or.inr hp)
  case inputOutput =>
    intro p ⟨⟨lo, hi⟩, ⟨lo', hi'⟩⟩
    simp only [Crypto.X86_64.inputRegion, Crypto.X86_64.outputRegion, rsi, ov, rdi, sv] at lo hi lo' hi'
    omega
  case imageCanonical =>
    intro p ⟨lo, hi⟩
    simp only [Crypto.X86_64.imageRegion] at lo hi
    have d : (p - e.link.sha).toNat < Crypto.X86_64.image.size := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
    have := h.adm.valid.canonicalSha _ d
    rwa [Crypto.ARM64.Imported.address_reconstruct] at this
  case returnCanonical =>
    rw [m2, r2, load_store]
    exact pc_canonical e.link h.adm.valid 297 (by omega)
  case sizeWord =>
    rw [rdi, ms]
    have := hdr 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this, md.size]; rfl
  case offsetWord =>
    unfold Crypto.X86_64.headerOffset
    rw [rdi, mo, lit_eq, h.sp_lit 8 (by omega), hdr 8 (by omega), ← h.sp_lit 8 (by omega), ← lit_eq, md.offset]; rfl
  case countWord =>
    unfold Crypto.X86_64.headerLength
    rw [rdi, mb, lit_eq, h.sp_lit 16 (by omega), hdr 16 (by omega), ← h.sp_lit 16 (by omega), ← lit_eq, md.count]; rfl
  case bytes =>
    intro ⟨i, hi⟩
    rw [mb] at hi
    simp only [rdi, mo]
    rw [← BitVec.ofNat_add, show (e.cpu.regs.get .rsp).toNat - 184 + (24 + i) = (e.cpu.regs.get .rsp).toNat - 160 + i by
      omega, m2, mq, store_nat_outside _ _ (by omega) _ _ (by rw [toNat_ofNat_lt (by omega)]; omega)]
    rcases Nat.lt_or_ge i 32 with c | c
    · simp only [msgOf]; rw [ssz_hash_pair.pair_left _ _ _ _ c]; rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = 32 + j := ⟨i - 32, by omega⟩
      rw [show (e.cpu.regs.get .rsp).toNat - 160 + (32 + j) = (e.cpu.regs.get .rsp).toNat - 128 + j by omega]
      simp only [msgOf]; rw [ssz_hash_pair.pair_right _ _ _ _ (by omega)]
      rfl

/-- The callee of a loop call has the public accesses `shaAcc`. -/
theorem sha_public {Q : Cpu} (l : Q.ms = none) (p : Q.rip = pcAt e.link 292) (r : Q.regs.get .rsp = SP (e := e))
    (di : Q.regs.get .rdi = SP (e := e)) (si : Q.regs.get .rsi = SP (e := e) + 0x58) (M : Mem) :
    ((Crypto.X86_64.callEvents e.link.sha (X86.step (call e.link) Q) (msgOf e M)).flatMap fun x => x.2.2) =
      shaAcc e.link (e.cpu.regs.get .rsp).toNat := by
  obtain ⟨l2, p2, r2, g2, m2⟩ := h.call_facts Q l p r
  have room := h.room
  unfold shaAcc
  rw [Crypto.X86_64.same_call_events (base := e.link.sha) (show Crypto.X86_64.SameContext (X86.step (call e.link) Q)
      (refCpu e.link (e.cpu.regs.get .rsp).toNat) (msgOf e M) refMsg from
    { input := by rw [g2 .rdi (by decide), di]; simp [refCpu, Regs.get_set_same]
      output := by
        rw [g2 .rsi (by decide), si, lit_eq, h.sp_lit 88 (by omega)]
        simp [refCpu, Regs.get_set_same]; exact congrArg (BitVec.ofNat 64) (by omega)
      stack := by rw [r2]; simp (config := {decide := true}) [refCpu, Regs.get_set_ne, Regs.get_set_same]
      link := by
        rw [m2, r2, load_store]
        simp (config := {decide := true}) [refCpu, Regs.get_set_ne, Regs.get_set_same, load_store]
      offset := rfl
      count := by rw [h.msg_size]; rfl })]

end Setup

end Ssz.X86_64.ssz_verify_merkle_proof
