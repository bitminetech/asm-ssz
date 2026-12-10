import SszProofs.X86_64.ssz_hash_tree_root.CallVRun

/-! Step 6 and the arguments of `ssz_level_root`: the work size word at `scratch + 256`
(offsets 0xbb to 0xd8, 7 instructions), to the state `AtR` at the `call`. -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved leaI)

/-- The bytes the run writes in `scratch` before `ssz_level_root`: the `sha` header, the
`Ctx`, the `Level` and the work size word. -/
def PreBytes (a : Args) (p : Address) : Prop :=
  CtxBytes a p ∨ Within (a.scratch + 160) 96 p ∨ Within (a.scratch + 256) 8 p

/-- The state at the call of `ssz_level_root` (offset 0xd8). -/
structure AtR (e : Env) (m : Bytes) (a : Args) (x : Cpu) : Prop where
  live : x.ms = none
  text : TextLoaded e.link x.mem
  df : x.flags.df = false
  rip : x.rip = pcAt e.link 0xd8
  rsp : x.regs.get .rsp = SP e
  rdi : x.regs.get .rdi = nv (a.scratch + 96)
  rsi : x.regs.get .rsi = nv (a.scratch + 160)
  rdx : x.regs.get .rdx = nv (a.scratch + 256)
  rcx : x.regs.get .rcx = nv a.root
  saved : Saved e x.mem
  keep : ∀ p, ¬stack e p → ¬PreBytes a p → x.mem.read p = m p
  ctx : CtxWords e m a x.mem
  hold : HoldsLevel x.mem.read (scrLevelAt a.scratch) (CallSite.HashTreeRootCall.topLevel m a)
  work : HoldsU64 x.mem.read (scrWorkAt a.scratch) (scrWorkSize (scratchSize m a.scratch))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem work_part (hb : Big m a) {f : Cpu} (hf : AfterV e m a f) :
    ∃ tr x, HPiece e m a f x tr 7 ∧ AtR e m a x := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 5792 := by rw [h.depth_sp]; omega
  have tw : TextApart e.link (f.regs.get .rbp + BitVec.ofNat 64 0x100) := by
    rw [hf.rbp, nv_nv]
    exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  obtain ⟨tr, p⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) htr member 0xbb workB l_work f hf.rip
    (work_straight f hf.live e.link hf.text tw) work_plain (by
      rw [work_access f hf.live, hf.rbp]
      intro acc hacc j hj
      right; right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only [Allowed, Bool.false_eq_true, if_false, if_true] at hj ⊢ <;>
        simp only [ofNat_add_lit, nv_nv, Nat.add_zero]
      · left; right; right; exact within_nv (by omega) hj
      · exact h.scr_w _ (by omega) (by omega))
    (fun x hx => by rw [work_rsp f hf.live x hx, hf.rsp]; exact dsp)
  obtain ⟨l, rip, mem, df, rdi, rsi, rdx, rcx, oth⟩ := work_facts f hf.live
  -- the scratch size word, unchanged
  have szw : f.mem.readSize .q (nv a.scratch) = nv (scratchSize m a.scratch) := by
    apply u64_read_local m f.mem a.scratch
    intro j hj
    have rd : readable m a (nv (a.scratch + j)) := Or.inr (Or.inr (within_nv (by omega) hj))
    apply hf.keep _ (h.readable_not_stack rd) (h.readable_not_ctx hb _ rd)
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  have ww : workW f = nv (scrWorkSize (scratchSize m a.scratch)) := by
    unfold workW scrWorkSize scrWork
    rw [hf.rbp, show (0 : Val) = nv 0 from rfl, nv_add, toNat_ofNat_lt (by decide), Nat.add_zero, szw]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), show (0x100 : Val).toNat = 256 from rfl]
    omega
  have M_eq : (runBlock workB f).mem = f.mem.writeSize .q (nv (a.scratch + 256)) (nv (scrWorkSize (scratchSize m a.scratch))) := by
    rw [mem, hf.rbp, ww]; simp only [ofNat_add_lit, Nat.add_zero]
  have off (p : Val) (hp : ¬Within (a.scratch + 256) 8 p) : (runBlock workB f).mem.read p = f.mem.read p := by
    rw [M_eq]; unfold Within at hp; exact store_nat_outside _ _ (by omega) _ _ (by omega)
  have gg (q : GPR) (n1 : q ≠ .rax) (n2 : q ≠ .rdi) (n3 : q ≠ .rsi) (n4 : q ≠ .rdx) (n5 : q ≠ .rcx) :
      (runBlock workB f).regs.get q = f.regs.get q := oth q n1 n2 n3 n4 n5
  refine ⟨tr, _, p, ⟨l, ?_, by rw [df, hf.df], by rw [rip, hf.rip, pcOf_next],
    by rw [gg .rsp (by decide) (by decide) (by decide) (by decide) (by decide), hf.rsp],
    by rw [rdi, hf.rbx], by rw [rsi, hf.r13], by rw [rdx, hf.rbp, ofNat_add_lit], by rw [rcx, hf.r15], ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [M_eq]; exact (textLoaded_store (h.textApart_writable _ (by omega)
      (fun j hj => h.scr_w _ (by omega) (by omega)))).mpr hf.text
  · intro q lo hi
    have st' := h.stack_frame q (by omega) hi
    have nw : ¬Within (a.scratch + 256) 8 q := fun w => h.writable_not_stack
      (Or.inr (show Within a.scratch (scratchSize m a.scratch) q by unfold Within at w ⊢; omega)) st'
    rw [off q nw, hf.saved q lo hi]
  · intro q ns np
    have n1 : ¬CtxBytes a q := fun c' => np (Or.inl c')
    have n2 : ¬Within (a.scratch + 160) 96 q := fun c' => np (Or.inr (Or.inl c'))
    have n3 : ¬Within (a.scratch + 256) 8 q := fun c' => np (Or.inr (Or.inr c'))
    rw [off q n3, hf.keep q ns n1 n2]
  · exact hf.ctx.transfer (by omega) (fun q cb => off q (fun w => by
      unfold Within at w; rcases cb with cb | cb <;> (unfold Within at cb; omega)))
  · exact ssz_level_leaf.holdsLevel_same hf.hold (fun i hi => by
      unfold scrLevelAt scrLevel
      exact off _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  · refine ⟨by unfold scrWorkSize; omega, ?_⟩
    unfold scrWorkAt scrWork
    exact u64_of_read _ _ _ (by omega) (by unfold scrWorkSize; omega) (by rw [M_eq]; exact load_store _ _ _)

end Setup

end Ssz.X86_64.ssz_hash_tree_root
