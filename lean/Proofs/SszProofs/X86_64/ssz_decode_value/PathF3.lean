import SszProofs.X86_64.ssz_decode_value.PathF2

/-! Group (f) on x86-64: jumps and memory reads of the passes.

- `Setup.pf_jt`, `pf_jf`, `pf_jm`: a taken or fallen `jcc` and a `jmp` with the passes' state kept.
- `Setup.pf_ctxWord`, `pf_nodeWord`, `pf_recWord`, `pf_curWord`, `pf_enc32`: a word of the context,
  of a node record, of a field record, of the cursor, a `u32` of the encoding, as machine reads
  (value and safety).
- `pf_noerr`: a refusal of the walk is impossible in write mode.
- `pf_walk_err_of_kid`: a child refusal of the top step is the walk's refusal.
- numbers: `pf_shl5`, `pf_and1`, `pf_mul72`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000

/-! ## Numbers -/

theorem PF.shl5 (x : Nat) (hx : x < 2 ^ 59) : nv x <<< 5 = nv (32 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt (show 32 * x < 2 ^ 64 by omega), toNat_ofNat_lt (show x < 2 ^ 64 by omega),
    Nat.shiftLeft_eq]
  have : x * 2 ^ 5 = 32 * x := by omega
  rw [this]
  exact Nat.mod_eq_of_lt (by omega)

theorem PF.and1 (x : Nat) : (nv x &&& 1#64 = 0#64) ↔ x % 2 = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and] at this
    simp only [BitVec.toNat_ofNat] at this
    have e1 : (1 : Nat) % 2 ^ 64 = 1 := by decide
    rw [e1, Nat.and_one_is_mod] at this
    have : x % 2 ^ 64 % 2 = 0 := this
    have h2 : (2 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 63, by decide⟩
    rw [Nat.mod_mod_of_dvd _ h2] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    simp only [BitVec.toNat_ofNat]
    have e1 : (1 : Nat) % 2 ^ 64 = 1 := by decide
    rw [e1, Nat.and_one_is_mod]
    have h2 : (2 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 63, by decide⟩
    rw [Nat.mod_mod_of_dvd _ h2, h]

theorem PF.mul72 (x : Nat) (hx : 72 * x < 2 ^ 64) : nv x * 0x48#64 = nv (72 * x) := by
  rw [show (0x48#64 : Val) = nv 72 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-! ## Jumps -/

theorem pf_jt {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st) {j T len : Nat} {c : Cc} {d : Val}
    (hl : listed dv j [⟨.jcc c d, len⟩] = true) (hT : T < 2164)
    (tgt : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T))
    (pc : u.rip = pcOf dv e.link j) (hold : c.eval u.flags = true) :
    ∃ tr s1, DPiece e m a u s1 tr 1 ∧ FSt e m a s1 V st ∧ s1.rip = pcOf dv e.link T ∧ s1.regs = u.regs ∧
      s1.flags = u.flags ∧ s1.mem = u.mem := by
  have p := jcc_taken_piece (m := m) (a := a) j c d len hl T hT tgt u pc hs.core.fr.live hs.core.fr.text hold
    (by rw [hs.core.fr.rsp]; exact h.dsp) h.adm.valid
  exact ⟨_, _, p, hs.fin p rfl hs.core.fr.live (fun _ _ => rfl), rfl, rfl, rfl, rfl⟩

theorem pf_jf {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st) {j len : Nat} {c : Cc} {d : Val}
    (hl : listed dv j [⟨.jcc c d, len⟩] = true) (pc : u.rip = pcOf dv e.link j) (hold : c.eval u.flags = false) :
    ∃ tr s1, DPiece e m a u s1 tr 1 ∧ FSt e m a s1 V st ∧ s1.rip = pcOf dv e.link (j + len) ∧ s1.regs = u.regs ∧
      s1.flags = u.flags ∧ s1.mem = u.mem := by
  have p := jcc_fall_piece (m := m) (a := a) j c d len hl u pc hs.core.fr.live hs.core.fr.text hold
    (by rw [hs.core.fr.rsp]; exact h.dsp)
  exact ⟨_, _, p, hs.fin p rfl hs.core.fr.live (fun _ _ => rfl), rfl, rfl, rfl, rfl⟩

theorem pf_jm {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st) {j T len : Nat} {d : Val}
    (hl : listed dv j [⟨.jmp (.rel d), len⟩] = true) (hT : T < 2164)
    (tgt : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T))
    (pc : u.rip = pcOf dv e.link j) :
    ∃ tr s1, DPiece e m a u s1 tr 1 ∧ FSt e m a s1 V st ∧ s1.rip = pcOf dv e.link T ∧ s1.regs = u.regs ∧
      s1.flags = u.flags ∧ s1.mem = u.mem := by
  have p := jmp_piece (m := m) (a := a) j d len hl T hT tgt u pc hs.core.fr.live hs.core.fr.text
    (by rw [hs.core.fr.rsp]; exact h.dsp) h.adm.valid
  exact ⟨_, _, p, hs.fin p rfl hs.core.fr.live (fun _ _ => rfl), rfl, rfl, rfl, rfl⟩

/-! ## Memory reads -/

/-- The context words 0, 8, 0x10, 0x18, as machine reads. -/
theorem pf_ctxWord {u : Cpu} {st : DState} (c : CurAt e m a u st) (k : Nat) (hk : k = 0 ∨ k = 8 ∨ k = 0x18) :
    u.mem.readSize .q (nv (a.ctx + k)) = nv (u64At m (a.ctx + k)) ∧
      ∀ j < 8, Allowed m a false (nv (a.ctx + k) + BitVec.ofNat 64 j) := by
  have hcf := ctxFits_of_entry h.entry
  have hs : ∀ q : Address, Within (a.ctx + k) 8 q → sharedReads m a.ctx a.desc q := by
    intro q hq
    right; left
    unfold Within at hq ⊢; rcases hk with rfl | rfl | rfl <;> omega
  refine ⟨h.shared_word c _ (by rcases hk with rfl | rfl | rfl <;> omega) hs, ?_⟩
  intro j hj
  apply allowed_rd; left; left
  apply hs
  unfold Within; rw [← BitVec.ofNat_add, toNat_ofNat_lt (by rcases hk with rfl | rfl | rfl <;> omega)]; omega

/-- A word of node record `j` (`k + 8 ≤ 72`), as a machine read. -/
theorem pf_nodeWord {u : Cpu} {st : DState} (c : CurAt e m a u st) {j : Nat} (hj : j < (D m a).nodesCount)
    (k : Nat) (hk : k + 8 ≤ 72) :
    u.mem.readSize .q (nv ((D m a).nodeAddr j + k)) = nv (u64At m ((D m a).nodeAddr j + k)) ∧
      ∀ i < 8, Allowed m a false (nv ((D m a).nodeAddr j + k) + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3⟩ : a.desc ≤ (D m a).nodeAddr j ∧ (D m a).nodeAddr j + 72 ≤ a.desc + (D m a).size ∧
      a.desc + (D m a).size ≤ 2 ^ 64 := node_fit (descValid_of_entry h.entry) j hj
  have hs : ∀ q : Address, Within ((D m a).nodeAddr j + k) 8 q → sharedReads m a.ctx a.desc q := by
    intro q hq
    left
    show a.desc ≤ q.toNat ∧ q.toNat < a.desc + (D m a).size
    unfold Within at hq; omega
  refine ⟨h.shared_word c _ (by omega) hs, ?_⟩
  intro i hi
  apply allowed_rd; left; left
  apply hs
  unfold Within; rw [← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]; omega

/-- A word `c` (`c + 8 ≤ 32`) of field record `k < length` of a container call, as a machine read. -/
theorem pf_recWord {u : Cpu} {st : DState} (c : CurAt e m a u st) (hk : (nd m a).kind = kindContainer) {k : Nat}
    (hkl : k < (nd m a).length) (w : Nat) (hw : w + 8 ≤ 32) :
    u.mem.readSize .q (nv (PF.fa m a k + w)) = nv (u64At m (PF.fa m a k + w)) ∧
      ∀ i < 8, Allowed m a false (nv (PF.fa m a k + w) + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2⟩ := PF.fa_fit h.entry hk (k := k + 1) (by omega)
  have hs := PF.fa_succ (m := m) (a := a) k
  have hg := PF.fa_ge h.entry k
  have hs' : ∀ q : Address, Within (PF.fa m a k + w) 8 q → sharedReads m a.ctx a.desc q := by
    intro q hq
    left
    show a.desc ≤ q.toNat ∧ q.toNat < a.desc + (D m a).size
    unfold Within at hq; omega
  refine ⟨h.shared_word c _ (by omega) hs', ?_⟩
  intro i hi
  apply allowed_rd; left; left
  apply hs'
  unfold Within; rw [← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]; omega

theorem pf_curIn (d : Nat) (hd : d ≤ 8) (j : Nat) (hj : j < 8) :
    Within a.cursor 16 (nv (a.cursor + d) + BitVec.ofNat 64 j) := by
  have := h.cursor_fits
  unfold Within; rw [← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]; omega

/-- A word of the cursor. -/
theorem pf_curWord {u : Cpu} {st : DState} (c : CurAt e m a u st) :
    u.mem.readSize .q (nv a.cursor) = nv st.pos ∧
      u.mem.readSize .q (nv (a.cursor + 8)) = nv st.next ∧
      (∀ j < 8, Allowed m a false (nv a.cursor + BitVec.ofNat 64 j)) ∧
      (∀ j < 8, Allowed m a false (nv (a.cursor + 8) + BitVec.ofNat 64 j)) := by
  have cf := h.cursor_fits
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [u64_read u.mem.read u.mem (fun _ => rfl), c.pos]
  · exact c.nextWord
  · intro j hj
    apply allowed_rd; left
    apply h.cursor_readable
    have := h.pf_curIn 0 (by omega) j hj
    rwa [Nat.add_zero] at this
  · intro j hj
    apply allowed_rd; left
    apply h.cursor_readable
    exact h.pf_curIn 8 (by omega) j hj

/-- Four bytes of the encoding at `x`, as a machine read. -/
theorem pf_enc32 {u : Cpu} {st : DState} (c : CurAt e m a u st) {x : Nat}
    (hx : pos m a ≤ x ∧ x + 4 ≤ endAddr m a) :
    u.mem.readSize .d (nv x) = nv (u32At m x) ∧
      ∀ j < 4, Allowed m a false (nv x + BitVec.ofNat 64 j) := by
  have he := h.entry
  have hend : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h16, _⟩ := he; exact h16
  have hin : ∀ j < 4, Within (pos m a) (endAddr m a - pos m a) (nv (x + j)) := by
    intro j hj
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  refine ⟨?_, ?_⟩
  · show u.mem.readN (nv x) 4 = _
    rw [readN_ofNat m u.mem 4 x (fun j hj => h.enc_byte c _ (hin j hj))]
    rfl
  · intro j hj
    apply allowed_rd; left; right; right; right
    rw [← BitVec.ofNat_add]
    exact hin j hj

/-! ## Refusals and child refusals -/

theorem pf_noerr (hw : writes m a = true) {c : Nat} (hwk : walk m a = .error c) : False := by
  obtain ⟨r, hr, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a h.entry hw
  rw [← walk_eq, hwk] at hr
  cases hr

theorem pf_measure {c : Nat} (hwk : walk m a = .error c) : writes m a = false := by
  cases hw : writes m a
  · rfl
  · exact (h.pf_noerr hw hwk).elim

end Setup

/-- A child refusal of the top step is the walk's refusal. -/
theorem PF.walk_err_of_kid {m : Bytes} {a : Args} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (h : TopCall m a j t sc st') {c : Nat} (hk : kid m a j t sc st' = .error c) : walk m a = .error c := by
  have hs := Ssz.Proofs.Reference.CallSite.DecodeRel.step_hit h c
  have hf : Ssz.Proofs.Reference.CallSite.DecodeRel.hit (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st' c =
      kid m a := by
    funext j' t' sc' st''
    unfold Ssz.Proofs.Reference.CallSite.DecodeRel.hit
    split
    · rename_i heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact hk.symm
    · rfl
  rw [hf] at hs
  rw [walk_step]; exact hs

end Ssz.X86_64.ssz_decode_value
