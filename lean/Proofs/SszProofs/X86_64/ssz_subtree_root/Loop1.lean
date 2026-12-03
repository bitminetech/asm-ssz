import SszProofs.X86_64.ssz_subtree_root.CallL2
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps

/-! Shared pieces of the loops of `ssz_subtree_root`: the accesses of the frame-slot forms,
one instruction whose accesses are frame slots as a piece (`one_frame`), the loop state
`LSt` (Core, RBP, frontier, node `h`), and the facts that keep it. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

theorem accessOf_cmpRM (a b : GPR) (d : Val) (len : Nat) (s : Cpu) :
    accessOf ⟨.bin .cmp .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_cmpMI (b : GPR) (d v : Val) (len : Nat) (s : Cpu) :
    accessOf ⟨.bin .cmp .q (.mem {base := some b, disp := d}) (.imm v), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_incM (b : GPR) (d : Val) (len : Nat) (s : Cpu) :
    ∀ x ∈ accessOf ⟨.un .inc .q (.mem {base := some b, disp := d}), len⟩ s, x.address = s.regs.get b + d ∧ x.bytes = 8 := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_incR (r : GPR) (len : Nat) (s : Cpu) : accessOf ⟨.un .inc .q (.reg r), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_xorD (r : GPR) (s : Cpu) : accessOf (xorD r) s = [] := by
  simp [xorD, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

/-- The size word of the work area as at entry. -/
def WZ (m : Bytes) (a : Args) (M : Mem) : Prop := ∀ i < 8, M.read (addr (a.work + i)) = m (addr (a.work + i))

/-- The loop state: `Core`, RBP, the frontier, the node `h`, the work size word. -/
structure LSt (e : Env) (m : Bytes) (a : Args) (u : Cpu) (k : Nat) (F : Frontier) (hv : ByteArray) : Prop where
  core : Core e m a u
  rbp : u.regs.get .rbp = nv k
  fr : FrOK m a u.mem F
  hv : rootAt u.mem.read (hN m a) = hv
  wz : WZ m a u.mem

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- One instruction whose accesses are 8-byte frame slots `SP + k` (k ≤ 0x38) as a piece. -/
theorem one_frame (j : Nat) (i : Instr) (ok : listed st j [i] = true) (u : Cpu) (c : Core e m a u)
    (pc : u.rip = pcAt e.link j) (hr : Crypto.X86_64.isReturn i = false) (hc : isCall i = false)
    (acc : ∀ x ∈ accessOf i u, x.bytes = 8 ∧ ∃ k, k ≤ 0x38 ∧ x.address = u.regs.get .rsp + BitVec.ofNat 64 k) :
    SPiece e m a N u (X86.step i u) [(u.rip, i)] 1 := by
  refine one_piece st member j i ok u pc c.live (h.text_core c) hr hc ?_ (by rw [c.rsp]; exact h.dsp)
  intro x hx jj hj
  obtain ⟨hb, k, hk, ha⟩ := acc x hx
  left
  rw [ha, c.rsp, h.sp_add, toNat_ofNat_lt (by omega)]
  exact h.fs_stack k jj (by omega)

/-- The bytes of frontier slot `j ≤ depth` are work bytes below `h`: not stack bytes, not `h`,
not the `sha` input. -/
theorem slot_bytes (j : Nat) (hj : j ≤ dp m a) (p : Val) (hp : Within (subtreeSlotAt a.work j) 32 p) :
    ¬stack e p ∧ ¬Within (hN m a) 32 p ∧ ¬shaInput m a.ctx p ∧ writable m a p := by
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have wS : ApartFromShared m a.ctx a.desc a.work (workSize m a.work) := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, w3, _⟩ := wS
  unfold Apart at w3
  unfold Within subtreeSlotAt at hp
  have hw : writable m a p := by
    have := h.within_work (p.toNat - a.work) (by omega)
    rwa [show a.work + (p.toNat - a.work) = p.toNat by omega, show nv p.toNat = p by simp] at this
  refine ⟨h.writable_not_stack hw, ?_, ?_, hw⟩
  · unfold Within; omega
  · unfold shaInput Within; omega

/-- The node `h` bytes: not stack, not `sha` input, writable. -/
theorem node_bytes (p : Val) (hp : Within (hN m a) 32 p) : ¬stack e p ∧ ¬shaInput m a.ctx p ∧ writable m a p := by
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have wS : ApartFromShared m a.ctx a.desc a.work (workSize m a.work) := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, w3, _⟩ := wS
  unfold Apart at w3
  unfold Within at hp
  have hw : writable m a p := by
    have := h.within_work (p.toNat - a.work) (by omega)
    rwa [show a.work + (p.toNat - a.work) = p.toNat by omega, show nv p.toNat = p by simp] at this
  refine ⟨h.writable_not_stack hw, ?_, hw⟩
  unfold shaInput Within; omega

/-- A frontier slot is a node of the hash calls. -/
theorem slot_node (j : Nat) (hj : j ≤ dp m a) :
    Ssz.Proofs.Reference.CallSite.SubtreeCall.Node m a (subtreeSlotAt a.work j) := Or.inl ⟨j, hj, rfl⟩

theorem h_node : Ssz.Proofs.Reference.CallSite.SubtreeCall.Node m a (hN m a) := Or.inr (Or.inl rfl)

theorem zero_node (j : Nat) (hj : j ≤ 64) :
    Ssz.Proofs.Reference.CallSite.SubtreeCall.Node m a (ctxZero m a.ctx + 32 * j) := Or.inr (Or.inr ⟨j, hj, rfl⟩)

/-- Memory that agrees off the stack, off `h` and off the `sha` input keeps the frontier. -/
theorem fr_keep {M M' : Mem} {F : Frontier} (fr : FrOK m a M F)
    (hk : ∀ p, ¬Within (hN m a) 32 p → ¬stack e p → ¬shaInput m a.ctx p → M'.read p = M.read p) :
    FrOK m a M' F := by
  intro j hj
  rw [← fr j hj]
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  apply Ssz.Proofs.Reference.Frame.rootAt_same
  intro t ht'
  obtain ⟨n1, n2, n3, _⟩ := h.slot_bytes j hj (addr (subtreeSlotAt a.work j + t)) (by
    unfold Within subtreeSlotAt; rw [show addr _ = nv _ from rfl, toNat_ofNat_lt (by omega)]
    omega)
  exact hk _ n2 n1 n3

/-- The `rootAt` of 32 bytes kept by a memory that agrees on them. -/
theorem rootAt_keep {M M' : Mem} (A : Nat) (hA : A + 32 ≤ 2 ^ 64)
    (hk : ∀ t < 32, M'.read (addr (A + t)) = M.read (addr (A + t))) :
    rootAt M'.read A = rootAt M.read A :=
  Ssz.Proofs.Reference.Frame.rootAt_same (fun t ht => hk t ht)

/-- The work size word: not stack, not `h`, not the `sha` input, below the frontier. -/
theorem wz_bytes (i : Nat) (hi : i < 8) :
    ¬stack e (addr (a.work + i)) ∧ ¬Within (hN m a) 32 (addr (a.work + i)) ∧ ¬shaInput m a.ctx (addr (a.work + i)) ∧
      (addr (a.work + i)).toNat = a.work + i := by
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have wS : ApartFromShared m a.ctx a.desc a.work (workSize m a.work) := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, w3, _⟩ := wS
  unfold Apart at w3
  have hp : (addr (a.work + i)).toNat = a.work + i := toNat_ofNat_lt (by omega)
  have hw := h.within_work i (by omega)
  refine ⟨h.writable_not_stack hw, ?_, ?_, hp⟩
  · unfold Within; rw [hp]; omega
  · unfold shaInput Within; rw [hp]; omega

theorem wz_keep {M M' : Mem} (w : WZ m a M)
    (hk : ∀ p, ¬Within (hN m a) 32 p → ¬stack e p → ¬shaInput m a.ctx p → M'.read p = M.read p) : WZ m a M' := by
  intro i hi
  obtain ⟨n1, n2, n3, _⟩ := h.wz_bytes i hi
  rw [hk _ n2 n1 n3]; exact w i hi

/-- `Core` moves to a state with the same loop registers whose memory agrees on the stack, on
the bytes that are not writable, on the level and on the leaf work's size word. -/
theorem core_mem {u v : Cpu} (c : Core e m a u) (live : v.ms = none) (df : v.flags.df = false)
    (regs : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 → v.regs.get g = u.regs.get g)
    (mem : ∀ p, (stack e p ∨ ¬writable m a p ∨ Within a.level 96 p ∨ ((L m a).mode ≠ modePacked ∧ Within (lw m a) 8 p)) →
      v.mem.read p = u.mem.read p) :
    Core e m a v := by
  have lf := h.levelFits
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have slot : ∀ k, k ≤ 112 → v.mem.readSize .q (fs e k) = u.mem.readSize .q (fs e k) := fun k hk =>
    load_congr _ _ _ (fun i hi => mem _ (Or.inl (h.fs_stack k i (by omega))))
  have lvl : levelAt v.mem.read a.level = levelAt u.mem.read a.level := by
    apply Ssz.Proofs.Reference.Frame.levelAt_same
    intro i hi
    exact mem _ (Or.inr (Or.inr (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))))
  refine ⟨live, df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c.lt⟩
  · rw [regs _ (by simp)]; exact c.rsp
  · rw [regs _ (by simp)]; exact c.rbx
  · rw [regs _ (by simp)]; exact c.r12
  · rw [regs _ (by simp)]; exact c.r13
  · rw [regs _ (by simp)]; exact c.r14
  · rw [regs _ (by simp)]; exact c.r15
  · rw [slot 0 (by omega)]; exact c.sLo
  · rw [slot 8 (by omega)]; exact c.sDp
  · rw [slot 16 (by omega)]; exact c.sOut
  · rw [slot 0x18 (by omega)]; exact c.sM
  · rw [slot 0x30 (by omega)]; exact c.sLw
  · intro p ns nw; rw [mem p (Or.inr (Or.inl nw))]; exact c.keep p ns nw
  · rw [lvl]; exact c.walk
  · intro hm
    obtain ⟨h1, h2⟩ := c.lwsz hm
    have l8 := h.lws_ge hm c.lt
    refine ⟨h1, ?_⟩
    rw [← h2]
    apply Ssz.Proofs.Reference.Frame.u64At_same
    intro i hi
    exact mem _ (Or.inr (Or.inr (Or.inr ⟨hm, by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega⟩)))
  · intro p lo hi
    rw [mem p (Or.inl (h.stack_frame p (by omega) hi))]; exact c.saved p lo hi

/-- The zero root `j ≤ 64` as a state with the entry's zero table bytes reads it. -/
theorem zero_root {M : Mem} (c : ∀ p, ¬stack e p → ¬writable m a p → M.read p = m p) (j : Nat) (hj : j ≤ 64) :
    rootAt M.read (ctxZero m a.ctx + 32 * j) = EthLib.Serialization.Ssz.zeroSubtree j := by
  have zf := h.zeroFits
  rw [← h.zeroTable j hj]
  have wO : ApartFromShared m a.ctx a.desc a.out 32 := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wW : ApartFromShared m a.ctx a.desc a.work (workSize m a.work) := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wL : ApartFromShared m a.ctx a.desc a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have zS : Apart (ctxZero m a.ctx) (65 * 32) (ctxSha m a.ctx) 88 :=
    (Ssz.Proofs.Reference.CallSite.SubtreeCall.extraOf h.entry).2.2.1
  obtain ⟨_, _, _, o4⟩ := wO
  obtain ⟨_, _, _, w4⟩ := wW
  obtain ⟨_, _, _, l4⟩ := wL
  unfold Apart at o4 w4 l4 zS
  unfold levelSize at l4
  apply Ssz.Proofs.Reference.Frame.rootAt_same
  intro t ht'
  have hp : (addr (ctxZero m a.ctx + 32 * j + t)).toNat = ctxZero m a.ctx + 32 * j + t :=
    toNat_ofNat_lt (by omega)
  have rd : readable m a (addr (ctxZero m a.ctx + 32 * j + t)) := by
    have := h.within_zero (32 * j + t) (by omega)
    rwa [← Nat.add_assoc] at this
  refine c _ (h.readable_not_stack rd) (by
    intro w
    rcases w with w | w | w | w
    · unfold Within at w; rw [hp] at w; omega
    · unfold Within at w; rw [hp] at w; omega
    · unfold walkBytes Within at w; rw [hp] at w; omega
    · unfold shaInput Within at w; rw [hp] at w; omega)

end Setup

end Ssz.X86_64.ssz_subtree_root
