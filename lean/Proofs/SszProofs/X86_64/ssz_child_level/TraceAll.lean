import SszProofs.X86_64.ssz_child_level.TraceCall

/-! The whole run of `ssz_child_level` with its exact access list, calls and length. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of the mode path. -/
def accMode (S : Val) (m : Bytes) (a : Args) : List DataAccess :=
  if (L m a).mode = modeFixed then accFix S a
  else if (L m a).mode = modeVariable then accVar S a (L m a) (idx m a) (fun j => walkFrom m j (L m a).b)
  else accFld S a ((D m a).nodeAddr a.node) ((D m a).fieldAddr (fieldK m a))

/-- The length of the mode path. -/
def nMode (m : Bytes) (a : Args) : Nat :=
  if (L m a).mode = modeFixed then 9 else if (L m a).mode = modeVariable then nVar (L m a) (idx m a) else 19

/-- The accesses and length of the mode path: for the other modes the fixed formulas; in positions
mode the scan to the first record whose position is the index, then the found tail. -/
def ModeAcc (S : Val) (m : Bytes) (a : Args) (A : List DataAccess) (k : Nat) : Prop :=
  ((L m a).mode ≠ modePositions ∧ A = accMode S m a ∧ k = nMode m a) ∨
  ((L m a).mode = modePositions ∧ ∃ n r, (D m a).node? a.node = some n ∧ r < n.length ∧
    posOf m a n r = idx m a ∧ (∀ j, j < r → posOf m a n j ≠ idx m a) ∧
    A = accPosHead a ((D m a).nodeAddr a.node) ++ accScan m a n 0 (r + 1) ++
      accFound S a ((D m a).fieldAddr (n.element + r)) ∧ k = 25 + 9 * r)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem modeT {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e) (pc0 : u0.rip = pcAt e.link 0x22)
    (rax0 : u0.regs.get .rax = nv (L m a).mode) (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1))
    (hg : childGap (D m a) (L m a) (idx m a) = false) :
    ∃ tr u k A, PT e u0 u tr k A [] ∧ Ready e m a u ∧ ModeAcc (SP e) m a A k := by
  rcases h.mode_cases with hm | hm | hm | hm
  · obtain ⟨tr, u, q, r⟩ := h.fixedT hm hd mem0 pc0 ne0
    refine ⟨tr, u, _, _, q, r, Or.inl ⟨by rw [hm]; decide, ?_, ?_⟩⟩
    · unfold accMode; rw [if_pos hm]
    · unfold nMode; rw [if_pos hm]
  · obtain ⟨tr, u, q, r⟩ := h.varModeT hm hd mem0 pc0 rax0 ne0
    have n1 : (L m a).mode ≠ modeFixed := by rw [hm]; decide
    refine ⟨tr, u, _, _, q, r, Or.inl ⟨by rw [hm]; decide, ?_, ?_⟩⟩
    · unfold accMode; rw [if_neg n1, if_pos hm]
    · unfold nMode; rw [if_neg n1, if_pos hm]
  · obtain ⟨tr, u, q, r⟩ := h.fieldsT hm hd mem0 pc0 rax0 ne0
    have n1 : (L m a).mode ≠ modeFixed := by rw [hm]; decide
    have n2 : (L m a).mode ≠ modeVariable := by rw [hm]; decide
    refine ⟨tr, u, _, _, q, r, Or.inl ⟨by rw [hm]; decide, ?_, ?_⟩⟩
    · unfold accMode; rw [if_neg n1, if_neg n2]
    · unfold nMode; rw [if_neg n1, if_neg n2]
  · obtain ⟨n, r, k, tr, u, hn, hlen, hr, hp, hb, hk, p, rd⟩ := h.positions hm hg hd mem0 pc0 rax0 ne0
    exact ⟨tr, u, k, _, p.toPT, rd, Or.inr ⟨hm, n, r, hn, hr, hp, hb, rfl, hk⟩⟩

/-- The whole run to the `ret`, with its access list, calls and length. -/
theorem chainT (hg : childGap (D m a) (L m a) (idx m a) = false) :
    ∃ T fin s A k, Ssz.X86_64.Run e.link e.cpu T fin ∧ closes 0 T = true ∧ AtCall e m a s ∧ ModeAcc (SP e) m a A k ∧
    accessList (observe e.cpu (T.map Prod.snd)) =
      accHead (e.cpu.regs.get .rsp) a ++ A ++ [] ++
        (⟨true, SP e - 8, 8⟩ ::
          (calleeTr (fun p => (X86.step callI s).mem.read p) (cargs e m a) (nv ((e.cpu.regs.get .rsp).toNat - 96))).2) ++
        accPost (SP e) ++ [⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
    T.length = 13 + k + 3 +
      (1 + (calleeTr (fun p => (X86.step callI s).mem.read p) (cargs e m a) (nv ((e.cpu.regs.get .rsp).toNat - 96))).1) +
      8 + 1 ∧
    Machine.calls e.link (observe e.cpu (T.map Prod.snd)) = ["ssz_value_level"] := by
  obtain ⟨tr0, u0, q0, hd, mem0, pc0, rax0, ne0⟩ := h.headT
  obtain ⟨tr1, u1, k, A, q1, r1, hA⟩ := h.modeT hd mem0 pc0 rax0 ne0 hg
  obtain ⟨tr2, s, q2, c⟩ := h.toCallT r1
  obtain ⟨tr3, f, q3, lf, tf, pf, rf⟩ := h.callT s c
  obtain ⟨tr4, W, q4, lW, pW, rW, mW⟩ := h.postT lf tf pf rf
  have q := (((q0.append q1).append q2).append q3).append q4
  have tW : TextLoaded e.link W.mem := by rw [mW]; exact tf
  have run := q.run.append (one_run e.link 0x131 retI l305 W pW lW tW)
  have obs : observe e.cpu ((tr0 ++ tr1 ++ tr2 ++ (s.rip, callI) :: tr3 ++ tr4 ++ [(W.rip, retI)]).map Prod.snd) =
      observe e.cpu ((tr0 ++ tr1 ++ tr2 ++ (s.rip, callI) :: tr3 ++ tr4).map Prod.snd) ++ [(W, retI)] := by
    rw [List.map_append, observe_append, Run.final q.run]; rfl
  refine ⟨_, _, s, A, k, run, by rw [q.bal 0 _]; rfl, c, hA, ?_, ?_, ?_⟩
  · rw [obs, accessList_append, q.acc, rW.symm]
    simp [accessList, retI, accessOf_ret]
  · rw [List.length_append, q.len]; rfl
  · rw [obs, calls_append, q.calls]
    simp [Machine.calls, callName, retI]

/-- The whole run at a gap: no call, the path ends in `ret` with `PATH_INTO_GAP`. -/
theorem chainG (hm : (L m a).mode = modePositions) (hg : childGap (D m a) (L m a) (idx m a) = true) :
    ∃ T fin n, Ssz.X86_64.Run e.link e.cpu T fin ∧ closes 0 T = true ∧ (D m a).node? a.node = some n ∧
    (∀ j, j < n.length → posOf m a n j ≠ idx m a) ∧
    accessList (observe e.cpu (T.map Prod.snd)) =
      accHead (e.cpu.regs.get .rsp) a ++ (accPosHead a ((D m a).nodeAddr a.node) ++ accScan m a n 0 n.length ++
        accPost (SP e)) ++ [⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
    T.length = 13 + (21 + 9 * n.length) + 1 ∧
    Machine.calls e.link (observe e.cpu (T.map Prod.snd)) = [] := by
  obtain ⟨tr0, u0, q0, hd, mem0, pc0, rax0, ne0⟩ := h.headT
  obtain ⟨n, hn, hlen, hb, k, tr1, W, hk, p, lW, pW, rW, sW, aW, mW⟩ := h.gapRun hm hg hd mem0 pc0 rax0 ne0
  have q := q0.append p.toPT
  have tW : TextLoaded e.link W.mem := by rw [mW]; exact h.keep_text (keep_of0 h.keep0_M1)
  have run := q.run.append (one_run e.link 0x131 retI l305 W pW lW tW)
  have obs : observe e.cpu ((tr0 ++ tr1 ++ [(W.rip, retI)]).map Prod.snd) =
      observe e.cpu ((tr0 ++ tr1).map Prod.snd) ++ [(W, retI)] := by
    rw [List.map_append, observe_append, Run.final q.run]; rfl
  refine ⟨_, _, n, run, by rw [q.bal 0 _]; rfl, hn, hb, ?_, ?_, ?_⟩
  · rw [obs, accessList_append, q.acc, rW.symm]
    simp [accessList, retI, accessOf_ret]
  · rw [List.length_append, q.len, hk]; rfl
  · rw [obs, calls_append, q.calls]
    simp [Machine.calls, callName, retI]

end Setup

end Ssz.X86_64.ssz_child_level
