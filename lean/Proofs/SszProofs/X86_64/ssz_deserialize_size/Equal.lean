import SszProofs.X86_64.ssz_deserialize_size.Tail6
import SszProofs.X86_64.ssz_deserialize_size.Leave
import SszProofs.X86_64.ssz_deserialize_size.Res

/-! `ssz_deserialize_size` on x86-64: the sites of the code, the whole run to the exit state
(`to_exit`), the reference result of each path, and the run up to the `ret`. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.DeserializeSize MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (movE)
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deState deSlot_fixed deSlot_var)

def chkSite : ChkSite dsz 0 where
  member := by simp [routines]
  l_chk := l_chk_s
  l_jne5 := l_jne5_s
  l_c28 := l_c28_s
  bound := by rw [size_s]; decide
  t_9 := by decide
  t_7 := by decide
  t_n := by decide
  t_ne := by decide
  t_jmp := by decide

def decSiteF : DecSite dsz 0x10d where
  member := by simp [routines]
  dc := 0xfffffffffffff66e
  nxt := testRR .rax
  l_call := l_fixCall_s
  l_nxt := (listed_cons2 l_fixE_s (j' := 0x112 + 3) (by show _ + 3 = _; omega)).1
  nr := rfl
  tgt := by rw [Ssz.X86_64.ssz_decode_value.offset_eq]; decide
  lt := by rw [size_s]; decide

def decSiteV : DecSite dsz 0x13a where
  member := by simp [routines]
  dc := 0xfffffffffffff641
  nxt := testRR .rax
  l_call := l_varCall_s
  l_nxt := (listed_cons2 l_varE_s (j' := 0x13f + 3) (by show _ + 3 = _; omega)).1
  nr := rfl
  tgt := by rw [Ssz.X86_64.ssz_decode_value.offset_eq]; decide
  lt := by rw [size_s]; decide

theorem l_err184 : listed dsz 0x184 [movE] = true := by
  obtain ⟨-, h1⟩ := listed_cons2 l_ok_s (j' := 0x17d) (by show _ + 5 = _; omega)
  obtain ⟨-, h2⟩ := listed_cons2 h1 (j' := 0x180) (by show _ + 3 = _; omega)
  obtain ⟨-, h3⟩ := listed_cons2 h2 (j' := 0x182) (by show _ + 2 = _; omega)
  obtain ⟨-, h4⟩ := listed_cons2 h3 (j' := 0x184) (by show _ + 2 = _; omega)
  exact h4

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem dsw_var_err' (hs' : ¬scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch)
    (hz : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0) {c : Nat} (hW : varWalk m a = .error c) :
    dsw m a = .error c := dsw_var_err hs' hz hW

/-- The size check failed (label 80): `mov $1, %eax`. -/
theorem small_exit {u : Cpu} (hu : Mid dsz e m a 0x184 u) :
    ∃ tr g, SPiece e m a u g tr 1 ∧ DExit e m a g Status.BUFFER_TOO_SMALL 0 := by
  have room := h.room
  have dsp := h.dsp
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  have p := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsz (by simp [routines]) 0x184 movE l_err184 u hu.rip
    hu.live text rfl rfl (by simp [movE, accessOf_movImmD, safeAcc_nil]) (by rw [hu.rsp]; exact dsp)
  have st : X86.step movE u = {u with regs := u.regs.set .rax ((1 : Val) &&& Size.d.mask &&& Size.d.mask), rip := u.rip + BitVec.ofNat 64 5} :=
    ssz_get_generalized_index.movImmD_step u hu.live .rax 1 5
  rw [st] at p
  have one : ((1 : Val) &&& Size.d.mask &&& Size.d.mask) = nv 1 := by decide
  rw [one] at p
  generalize hg : ({u with regs := u.regs.set .rax (nv 1), rip := u.rip + BitVec.ofNat 64 5} : Cpu) = g at p
  have gm : g.mem = u.mem := by rw [← hg]
  refine ⟨_, g, p, ⟨by rw [← hg]; exact hu.live, by rw [← hg]; exact hu.df, by rw [gm, hu.mem]; exact h.keep0_text h.keep0_M1,
    by rw [← hg]; show u.rip + _ = _; rw [hu.rip, pcOf_next],
    by rw [← hg]; show (u.regs.set .rax _).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp,
    by rw [← hg]; show (u.regs.set .rax _).get .rax = _; rw [Regs.get_set_same]; rfl,
    by rw [gm, hu.mem]; exact fun _ _ _ => rfl, fun p ns _ => ?_, fun h0 => absurd h0 (by decide)⟩⟩
  rw [gm, hu.mem, h.keep0_M1 p ns, h.adm.memory]

theorem res_of_exit (ent : spec.entry m a) {g : Cpu} {st sz : Nat} (hd : DExit e m a g st sz) (h64 : st < 2 ^ 64)
    (hr : dsw m a = .error st ∨ (dsw m a = .ok sz ∧ st = 0)) :
    spec.result m a (g.regs.get .rax).toNat (fun p => g.mem.read p) := by
  rw [res_iff ent]
  have hrax : (g.regs.get .rax).toNat = st := by rw [hd.rax, toNat_ofNat_lt h64]
  rcases hr with q | ⟨q, s0⟩
  · rw [q]; exact hrax
  · rw [q]; exact ⟨hrax.trans s0, hd.size s0⟩

theorem mwalk_fix (hs0 : (rootNode m a.type).sszSize ≠ 0) : mwalk m a = fixWalk m a := by
  have hs0' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by rw [h.nodeRec_root]; exact hs0
  obtain ⟨e1, e2⟩ := deSlot_fixed (descriptorAt m a.type) 0 (startOf m a) hs0'
  unfold mwalk fixWalk
  rw [e1, e2]

theorem mwalk_var (hs0 : (rootNode m a.type).sszSize = 0) : mwalk m a = varWalk m a := by
  have hs0' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by rw [h.nodeRec_root]; exact hs0
  obtain ⟨e1, e2⟩ := deSlot_var (descriptorAt m a.type) 0 (startOf m a) hs0'
  unfold mwalk varWalk
  rw [e1, e2]

set_option maxHeartbeats 8000000 in
/-- The run to the exit state at LEAVE, with the status and size word, and the reference's value. -/
theorem to_exit {SB : Bytes → Ssz.Contract.DecodeValue.Args → Nat} (hE : DecodeFrame SB)
    (hSB : ∀ m a, Ssz.X86_64.ssz_decode_value.rank m a ≤ 22 → SB m a ≤ 2 ^ (72 * 23)) :
    ∃ tr g n st sz, n ≤ 83 + 2 ^ (72 * 23) ∧ SPiece e m a e.cpu g tr n ∧ DExit e m a g st sz ∧ st < 2 ^ 64 ∧
      (dsw m a = .error st ∨ (dsw m a = .ok sz ∧ st = 0)) := by
  have nrr := h.nodeRec_root
  obtain ⟨tr0, u, p0, mu⟩ := h.head hcode
  by_cases hs : scratchSize m a.scratch < (rootNode m a.type).scratch
  · rw [if_pos hs] at mu
    obtain ⟨tr1, g, p1, d1⟩ := h.small_exit mu
    refine ⟨_, g, _, _, 0, by omega, p0.append p1, d1, by decide, Or.inl ?_⟩
    exact dsw_small (by rw [nrr]; exact hs)
  rw [if_neg hs] at mu
  have hb : Big m a := hs
  have hs' : ¬scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch := by
    rw [nrr]; exact hs
  obtain ⟨tr1, v, p1, cv⟩ := h.ctx_part dcode mu hb
  obtain ⟨tr2, w0, p2, hu0⟩ := h.zero_piece (by simp [routines]) l_zero15_s cv hb
  obtain ⟨tr3, w1, p3, hF, hV⟩ := h.top_piece topSite hu0 hb
  by_cases hz : (rootNode m a.type).sszSize = 0
  · -- variable size
    have hz' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by rw [nrr]; exact hz
    obtain ⟨tr4, f, p4, c⟩ := h.var_pre preSite (hV hz) hb hz
    obtain ⟨tr5, f2, k, hk, p5, hf⟩ := h.call_run decSiteV hb f c (by
      rw [(deSlot_var _ 0 0 hz').1]; rfl) hE hSB
    obtain ⟨tr6, g, n6, hn6, p6, e1, e2, e3, e4, _⟩ := h.var_tail hb c hf
    have hW := h.mwalk_var hz
    rcases hm : mwalk m a with c' | st
    · have hc64 : c' < 2 ^ 64 := by
        have := hf.ver; rw [hm] at this; unfold MVerdict at this; rw [← this]; exact (f2.regs.get .rax).isLt
      refine ⟨_, g, _, c', 0, ?_, (((((p0.append p1).append p2).append p3).append p4).append p5).append p6,
        e1 c' hm, hc64, Or.inl ?_⟩
      · omega
      · exact h.dsw_var_err' hs' hz' (by rw [← hW]; exact hm)
    · by_cases hk : (rootNode m a.type).kind = kindByteList ∨ (rootNode m a.type).kind = kindBitList
      · refine ⟨_, g, _, 0, st.next, ?_, (((((p0.append p1).append p2).append p3).append p4).append p5).append p6,
          e2 st hm hk, by decide, Or.inr ⟨?_, rfl⟩⟩
        · omega
        · rw [dsw_var_ok hs' hz' (by rw [← hW]; exact hm), if_pos (by rw [nrr]; exact hk)]; rfl
      · by_cases hp : st.pos = startOf m a + countOf m a
        · refine ⟨_, g, _, 0, st.next, ?_, (((((p0.append p1).append p2).append p3).append p4).append p5).append p6,
            e4 st hm hk hp, by decide, Or.inr ⟨?_, rfl⟩⟩
          · omega
          · rw [dsw_var_ok hs' hz' (by rw [← hW]; exact hm), if_neg (by rw [nrr]; exact hk), if_neg (by simpa using hp)]; rfl
        · refine ⟨_, g, _, 6, 0, ?_, (((((p0.append p1).append p2).append p3).append p4).append p5).append p6,
            e3 st hm hk hp, by decide, Or.inl ?_⟩
          · omega
          · rw [dsw_var_ok hs' hz' (by rw [← hW]; exact hm), if_neg (by rw [nrr]; exact hk), if_pos (by simpa using hp)]; rfl
  · -- fixed size
    have hz' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by rw [nrr]; exact hz
    obtain ⟨tr4, w2, n4, hn4, p4, y, nn, _⟩ := h.chk_piece chkSite (hF hz)
    by_cases hp : FixPass m a
    · have hg : ¬((nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindContainer ∧
          (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindVector ∧
          countOf m a ≠ (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize) := by
        rw [nrr]; rintro ⟨q1, q2, q3⟩
        rcases hp with q | q | q
        exacts [q1 q, q2 q, q3 q]
      obtain ⟨tr5, f, p5, c⟩ := h.fix_pre preSite (y hp) hb hz
      obtain ⟨tr6, f2, k, hk, p6, hf⟩ := h.call_run decSiteF hb f c (by
        rw [(deSlot_fixed _ 0 0 hz').1]; rfl) hE hSB
      obtain ⟨tr7, g, n7, hn7, p7, e1, e2, e3, _⟩ := h.fix_tail hb c hf
      have hW := h.mwalk_fix hz
      rcases hm : mwalk m a with c' | st
      · have hc64 : c' < 2 ^ 64 := by
          have := hf.ver; rw [hm] at this; unfold MVerdict at this; rw [← this]; exact (f2.regs.get .rax).isLt
        refine ⟨_, g, _, c', 0, ?_, ((((((p0.append p1).append p2).append p3).append p4).append p5).append p6).append p7,
          e1 c' hm, hc64, Or.inl ?_⟩
        · omega
        · exact dsw_fix_err hs' hz' hg (by rw [← hW]; exact hm)
      · by_cases hq : st.pos = startOf m a + countOf m a
        · refine ⟨_, g, _, 0, (rootNode m a.type).memSize, ?_,
            ((((((p0.append p1).append p2).append p3).append p4).append p5).append p6).append p7,
            e3 st hm hq, by decide, Or.inr ⟨?_, rfl⟩⟩
          · omega
          · rw [dsw_fix_ok hs' hz' hg (by rw [← hW]; exact hm), if_neg (by simpa using hq), nrr]
        · refine ⟨_, g, _, 6, 0, ?_, ((((((p0.append p1).append p2).append p3).append p4).append p5).append p6).append p7,
            e2 st hm hq, by decide, Or.inl ?_⟩
          · omega
          · rw [dsw_fix_ok hs' hz' hg (by rw [← hW]; exact hm), if_pos (by simpa using hq)]; rfl
    · obtain ⟨tr5, g, p5, d5, _⟩ := h.err_exit (nn hp) (by unfold FixCode; split <;> decide) (by unfold FixCode; split <;> decide)
      refine ⟨_, g, _, FixCode m a, 0, ?_, (((((p0.append p1).append p2).append p3).append p4).append p5), d5,
        by unfold FixCode; split <;> decide, Or.inl ?_⟩
      · omega
      · have hg : ((nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindContainer ∧
            (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindVector ∧
            countOf m a ≠ (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize) := by
          rw [nrr]; unfold FixPass at hp
          push_neg at hp
          exact hp
        rw [dsw_ref hs' hz' hg, nrr]; rfl

end Setup

end Ssz.X86_64.DeSer
