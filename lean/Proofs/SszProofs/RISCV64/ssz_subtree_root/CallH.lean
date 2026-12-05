import SszProofs.RISCV64.ssz_subtree_root.Keep

/-! `ssz_subtree_root`: one call of `ssz_hash_pair` into `h` (`hashCall`), at any of its three
call sites, through `ssz_hash_pair.equal` and `callStep`. The loops keep their memory state, the
frame, the frontier, and `h` becomes the hash of the two nodes. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (subtreeOwnBytes subtreeSlotAt subtreeNodeAt subtreeLeafWorkAt subtreeLeafWorkSize subtreeLeaves
  valueLevel)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.Frame (AgreeOn sameBytes_of_agree within_addr)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (Node HashSetup hashArgs hashPair_call)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- Layout facts of the work area. -/
theorem lay (ent : entry m a) :
    hN m a = a.work + 8 + 32 * (dp m a + 1) ∧ lw m a = hN m a + 32 ∧ lw m a + lws m a = a.work + sz m a ∧
      8 + 32 * (dp m a + 2) ≤ sz m a ∧ a.work + sz m a < 2 ^ 64 := by
  obtain ⟨w1, -, -, w4, -, w6, -⟩ := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.subtree_work m a ent
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, wend⟩ := ent
  unfold subtreeOwnBytes at w1
  exact ⟨rfl, w4.symm, w6, w1, wend⟩

/-- A level that is not packed gives the leaf work at least a size field and a `Level`. -/
theorem lws_big (ent : entry m a) (hlt : lo m a < cnt m a) (hm : (L m a).mode ≠ modePacked) : 104 ≤ lws m a := by
  obtain ⟨-, -, -, -, -, -, w7⟩ := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.subtree_work m a ent
  have hc := Ssz.Proofs.Reference.ChildShape.child_work m a.desc a.node a.slot _ _ ent.1.1 ent.2.1 hm hlt
  have w7' : leafWorkNeed (D m a) a.node ≤ lws m a := w7
  unfold levelSize at hc
  have : leafWorkNeed (descriptorAt m a.desc) a.node = leafWorkNeed (D m a) a.node := rfl
  omega

/-- A byte of the work area's size word. -/
theorem ws_byte (ent : entry m a) {i : Nat} (hi : i < 8) :
    writable m a (addr (a.work + i)) ∧ (addr (a.work + i)).toNat = a.work + i := by
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  have ht : (addr (a.work + i)).toNat = a.work + i := toNat_of (by omega)
  exact ⟨Or.inr (Or.inl (by unfold Within; rw [ht]; omega)), ht⟩

/-- The bytes a hash call of the loops writes. -/
def Hw (m : Bytes) (a : Args) (p : Address) : Prop := Within (hN m a) 32 p ∨ shaInput m a.ctx p

theorem hw_level (ent : entry m a) {p : Address} (h : Within a.level 80 p) : ¬Hw m a p := by
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, -, -, h16, -, h18, -⟩ := ent
  have s1 := h16.2.2.1
  have s2 := h18.2.2.1
  unfold Hw shaInput
  unfold Apart Within levelSize at *
  intro hw
  rcases hw with hw | hw <;> omega

theorem hw_lw (ent : entry m a) (h8 : 8 ≤ lws m a) {p : Address} (h : Within (lw m a) 8 p) : ¬Hw m a p := by
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := ent
  have s1 := h16.2.2.1
  unfold Hw shaInput
  unfold Apart Within at *
  intro hw
  rcases hw with hw | hw <;> omega

theorem hw_fr (ent : entry m a) {i : Nat} (hi : i ≤ dp m a) {p : Address} (h : Within (fr a i) 32 p) : ¬Hw m a p := by
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := ent
  have s1 := h16.2.2.1
  have e1 : fr a i = a.work + 8 + 32 * i := rfl
  unfold Hw shaInput
  unfold Apart Within at *
  intro hw
  rcases hw with hw | hw <;> omega

theorem inWork (ent : entry m a) {x n : Nat} (h1 : a.work ≤ x) (h2 : x + n ≤ a.work + sz m a) {p : Address}
    (h : Within x n p) : writable m a p := by
  have eS : sz m a = workSize m a.work := rfl
  unfold Within at h
  exact Or.inr (Or.inl (by unfold Within; omega))

/-- After a hash call: what the loops need. -/
structure HPost (b : Nat) (e : Env) (m : Bytes) (a : Args) (s out : CPU) : Prop where
  pc : out.pc = s.pc + 4#64
  saved : ∀ x ∈ calleeSaved, out.reg x = s.reg x
  regs : Regs9 e m a out
  mem : MemOk b e m a out.mem
  frame : ∀ p, Frame e 128 p → out.mem.read8 p = s.mem.read8 p
  front : ∀ i, i ≤ dp m a → rootAt (fun p => out.mem.read8 p) (fr a i) = rootAt (fun p => s.mem.read8 p) (fr a i)

/-- **One hash call into `h`.** -/
theorem hashCall (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a) {s : CPU}
    {N : Nat} {rel : Addr} (pc : s.pc = e.base + ofN N) (listed : localAt N = some (.base (.jal 1 rel)))
    (hN' : N + 4 ≤ imageSpan) (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_hash_pair.offset)
    (R9 : Regs9 e m a s) (M : MemOk b e m a s.mem) {left right : Nat} (hl : Node m a left) (hr : Node m a right)
    (r10 : s.reg 10 = ofN a.ctx) (r11 : s.reg 11 = ofN left) (r12 : s.reg 12 = ofN right)
    (r13 : s.reg 13 = ofN (hN m a)) :
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 1 + ssz_hash_pair.steps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ HPost b e m a s out ∧
      rootAt (fun p => out.mem.read8 p) (hN m a) =
        Ssz.Reference.hashPair (rootAt (fun p => s.mem.read8 p) left) (rootAt (fun p => s.mem.read8 p) right) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have LY := lay ent
  have F := facts ent adm
  have MS : HashSetup m (fun p => s.mem.read8 p) a := ⟨l0agree ent adm M.chg⟩
  obtain ⟨hE, hres, hRd, hWr⟩ := hashPair_call ent MS hl hr
  have eqH := (MachineL.equal_iff _ _ _ _).mp ssz_hash_pair.equal _ _ hE
  have fl := (Ssz.Proofs.Reference.CallSite.SubtreeCall.node_facts ent MS hl).1.2
  have frr := (Ssz.Proofs.Reference.CallSite.SubtreeCall.node_facts ent MS hr).1.2
  unfold Fits at fl frr
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P⟩ := callStep eqH adm M.auth pc listed hN' even target (fun _ => rfl)
    M.chg (R9.sp.trans sp1_eq) (show ssz_hash_pair.bound + 128 ≤ b by unfold ssz_hash_pair.bound; omega) (by decide)
    (Ssz.RISCV64.ssz_level_root.argRegs4 r10 r11 r12 r13)
    (by
      intro y hy
      simp only [ssz_hash_pair.args, hashArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h' | h' | h' | h' <;> rw [h']
      · have := F.cF; omega
      · omega
      · omega
      · show hN m a < 2 ^ 64
        omega)
    (by simp only [ssz_hash_pair.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h'))
    hWr
  have hsha : Ssz.Contract.HashPair.sha (fun p => s.mem.read8 p) (hashArgs m a left right) = ctxSha m a.ctx :=
    MS.agree.shaEq
  -- a byte that the call does not write and that is not a stack byte keeps its value
  have keep : ∀ p, ¬Hw m a p → ¬Machine.stack b e p → out.mem.read8 p = s.mem.read8 p := by
    intro p hw hs
    refine P.keep p ?_ (fun hcs => hs (cstack_stack (show ssz_hash_pair.bound + 128 ≤ b by
      unfold ssz_hash_pair.bound; omega) hcs))
    intro hw'
    apply hw
    rcases hw' with h' | h'
    · exact Or.inl h'
    · right
      have h'' : Within (Ssz.Contract.HashPair.sha (fun p => s.mem.read8 p) (hashArgs m a left right) + 24) 64 p := h'
      rw [hsha] at h''; exact h''
  have fk : ∀ p, Frame e 128 p → out.mem.read8 p = s.mem.read8 p := fun p hp => P.fkeep p hp
  refine ⟨out, A, n, cs, seg, ok, hn, ?_, ⟨P.pc, P.saved, R9.post P.sp P.saved, ⟨P.auth, P.chg, ?_, ?_, ?_, ?_, ?_⟩,
    fk, ?_⟩, ?_⟩
  · intro c hcs
    rcases hc c hcs with h' | h'
    · rw [h', name_hash]; exact (by decide : "ssz_hash_pair" ∈ spec.callees)
    · exact (by decide : ∀ c ∈ Ssz.Contract.HashPair.spec.callees, c ∈ spec.callees) c h'
  · intro k hk
    rw [← M.slots k hk]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => fk _ (slot_frame big hk hi))
  · rw [← M.lwSlot]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => fk _ (loc_frame big 0x10 (by decide) hi))
  · have lF := F.lF
    rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => s.mem.read8 p) (fun i hi => ?_)]
    · exact M.walk
    · have hw : Within a.level 80 (addr (a.level + i)) := within_addr _ _ _ hi (by omega)
      exact keep _ (hw_level ent hw) (rd_notStack adm (Or.inr (Or.inl (by unfold Within levelSize at *; omega))))
  · intro hm
    have h8 := lws_big ent hlt hm
    obtain ⟨v1, v2⟩ := M.lwSize hm
    refine ⟨v1, Eq.trans (Ssz.Proofs.Reference.Frame.u64At_same (m := fun p => s.mem.read8 p) (fun i hi => ?_)) v2⟩
    have hw : Within (lw m a) 8 (addr (lw m a + i)) := within_addr _ _ _ hi (by omega)
    exact keep _ (hw_lw ent (by omega) hw) (wr_notStack adm (inWork ent (by omega) (by omega) hw))
  · refine Eq.trans (Ssz.Proofs.Reference.Frame.u64At_same (m := fun p => s.mem.read8 p) (fun i hi => ?_)) M.wsize
    obtain ⟨hw, ht⟩ := ws_byte ent hi
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := id ent
    have s1 := h16.2.2.1
    refine keep _ (fun hh => ?_) (wr_notStack adm hw)
    unfold Hw shaInput Within at hh; rw [ht] at hh
    unfold Apart at s1
    rcases hh with hh | hh <;> omega
  · intro i hi
    apply Ssz.Proofs.Reference.Frame.rootAt_same (m := fun p => s.mem.read8 p)
    intro j hj
    have e1 : fr a i = a.work + 8 + 32 * i := rfl
    have hw : Within (fr a i) 32 (addr (fr a i + j)) := within_addr _ _ _ hj (by omega)
    exact keep _ (hw_fr ent hi hw) (wr_notStack adm (inWork ent (by omega) (by omega) hw))
  · exact (hres _ _ P.res).2

end

end Ssz.RISCV64.ssz_subtree_root
