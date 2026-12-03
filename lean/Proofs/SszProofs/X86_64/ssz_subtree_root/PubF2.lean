import SszProofs.X86_64.ssz_subtree_root.PubF1

/-! Exact access lists (`XP`) of the start of `ssz_subtree_root` after the head: `count_x`
(0x6f to 0x8c), `work_x` (0x8c to label 20), `zero_x` (the zero path, 0x3a to label 90).
Copies of `count_part`, `work_part`, `zero_path` with `XP` pieces. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem count_x {u : Cpu} (hu : AtB e m a u) (rip : u.rip = pcAt e.link 0x6f) (hc : lo0 m a < cnt m a) :
    ∃ v, XP e m a N u v (if 64 ≤ dp m a then 4 else 8) [⟨false, fs e 8, 8⟩] ∧ AtW e m a v := by
  have d64 := h.depth_le64
  have text := h.text_off hu.off
  have sp8 : u.regs.get .rsp + 8 = fs e 8 := by rw [hu.rsp, h.sp_add]; rfl
  have lc : lo0 m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have cc : cnt m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have p1 := xp_block (N := N) (m := m) (a := a) 0x6f cntB l_cnt u rip
    (cnt_straight u hu.live e.link text) cnt_plain
    (by rw [cnt_access u hu.live, sp8]; intro acc hacc j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        subst hacc; left; exact h.fs_stack 8 j (by simp at hj; omega))
    (fun x hx => by rw [cnt_rsp u hu.live x hx, hu.rsp]; exact h.dsp)
  rw [cnt_access u hu.live, sp8] at p1
  obtain ⟨l1, rip1, mem1, df1, fl1, ax1, cx1, oth1⟩ := cnt_facts u hu.live
  generalize hs1 : runBlock cntB u = s1 at p1 l1 rip1 mem1 df1 fl1 ax1 cx1 oth1
  have ax : s1.regs.get .rax = nv (cnt m a - lo0 m a) := by
    rw [ax1, hu.rax, hu.rcx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt cc, toNat_ofNat_lt lc, toNat_ofNat_lt (by omega)]; omega
  have cx : s1.regs.get .rcx = nv (dp m a) := by rw [cx1, sp8, hu.sDp]
  have off1 : ∀ p, ¬stack e p → s1.mem.read p = m p := by rw [mem1]; exact hu.off
  have t1 : TextLoaded e.link s1.mem := h.text_off off1
  have sp1 : s1.regs.get .rsp = SP e := by rw [oth1 .rsp (by decide) (by decide), hu.rsp]
  have p2 := xp_one (jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x7b 2 0x8c .ae 0xf l_jae (t_jae e.link)
    (by decide) h.adm.valid s1 (by rw [rip1, rip, pcOf_next]) l1 t1 (by rw [sp1]; exact h.dsp)) rfl
  have ev : Cc.ae.eval s1.flags = decide (64 ≤ dp m a) := by
    rw [fl1, sp8, hu.sDp, ssz_get_generalized_index.ae_sub, toNat_ofNat_lt (by omega)]; rfl
  rw [ev] at p2
  generalize hb : decide (64 ≤ dp m a) = b at p2
  have base (w : Cpu) (lw : w.ms = none) (dw : w.flags.df = false) (pw : w.rip = pcAt e.link 0x8c)
      (gw : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rcx → w.regs.get g = u.regs.get g) (mw : w.mem = u.mem)
      (aw : w.regs.get .rax = nv (mm m a)) : AtW e m a w :=
    ⟨lw, dw, pw, by rw [gw .rsp (by decide) (by decide) (by decide), hu.rsp],
      by rw [gw .rbx (by decide) (by decide) (by decide), hu.rbx], by rw [gw .r12 (by decide) (by decide) (by decide), hu.r12],
      by rw [gw .r13 (by decide) (by decide) (by decide), hu.r13], aw, by rw [mw]; exact hu.off,
      by rw [mw]; exact hu.saved, by rw [mw]; exact hu.sLo, by rw [mw]; exact hu.sDp, by rw [mw]; exact hu.sOut⟩
  cases b
  · -- depth < 64: the cap block
    have dlt : dp m a < 64 := by have := of_decide_eq_false hb; omega
    generalize hs2 : ({s1 with rip := if false = true then pcAt e.link 0x8c else pcAt e.link (0x7b + 2)} : Cpu) = s2 at p2
    have l2 : s2.ms = none := by rw [← hs2]; exact l1
    have pc2 : s2.rip = pcAt e.link 0x7d := by rw [← hs2]; rfl
    have t2 : TextLoaded e.link s2.mem := by rw [← hs2]; exact t1
    have sp2 : s2.regs.get .rsp = SP e := by rw [← hs2]; exact sp1
    have p3 := xp_block (N := N) (m := m) (a := a) 0x7d capB l_cap s2 pc2
      (cap_straight s2 l2 e.link t2) cap_plain (by rw [cap_access s2 l2]; exact safeAcc_nil _ _)
      (fun x hx => by rw [cap_rsp s2 l2 x hx, sp2]; exact h.dsp)
    rw [cap_access s2 l2] at p3
    obtain ⟨l3, rip3, mem3, df3, ax3, oth3⟩ := cap_facts s2 l2
    have ax2 : s2.regs.get .rax = nv (cnt m a - lo0 m a) := by rw [← hs2]; exact ax
    have cx2 : s2.regs.get .rcx = nv (dp m a) := by rw [← hs2]; exact cx
    have d3 : (runBlock capB s2).flags.df = false := by
      rw [df3, ← hs2]; show s1.flags.df = _; rw [df1, hu.df]
    have g3 : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rcx → (runBlock capB s2).regs.get g = u.regs.get g := by
      intro g n1 n2 n3
      rw [oth3 g n1 n2, ← hs2]; show s1.regs.get g = _; rw [oth1 g n1 n3]
    have m3 : (runBlock capB s2).mem = u.mem := by rw [mem3, ← hs2]; exact mem1
    refine ⟨_, ((p1.append p2).append p3).congr rfl (by rw [if_neg (by omega)]; rfl)
      (by simp [jcc, accessOf_jcc]), base _ l3 d3 (by rw [rip3, pc2, pcOf_next]) g3 m3 ?_⟩
    rw [ax3, ax2, cx2, toNat_ofNat_lt (by omega), shl1 _ dlt, toNat_ofNat_lt (by omega)]
    show _ = nv (subtreeLeaves (cnt m a) (lo0 m a) (dp m a))
    unfold subtreeLeaves
    rw [if_pos dlt]
    split
    · rename_i q
      rw [Nat.min_eq_right (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [shl1 _ dlt, toNat_ofNat_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    · rw [Nat.min_eq_left (by omega)]
  · -- depth = 64
    have dge : 64 ≤ dp m a := of_decide_eq_true hb
    have d1 : s1.flags.df = false := by rw [df1, hu.df]
    refine ⟨_, (p1.append p2).congr rfl (by rw [if_pos dge]; rfl) (by simp [jcc, accessOf_jcc]),
      base _ l1 d1 rfl (fun g n1 n2 n3 => by show s1.regs.get g = _; rw [oth1 g n1 n3])
        (by show s1.mem = _; exact mem1) ?_⟩
    show s1.regs.get .rax = nv (subtreeLeaves (cnt m a) (lo0 m a) (dp m a))
    unfold subtreeLeaves
    rw [if_neg (by omega), ax]

/-- The accesses of the work part: the work block, and the size block when the level is not packed. -/
def workAcc (m : Bytes) (a : Args) (e : Env) : List DataAccess :=
  [⟨true, fs e 0x18, 8⟩, ⟨false, fs e 8, 8⟩, ⟨true, fs e 0x30, 8⟩, ⟨false, nv a.level + 0, 8⟩] ++
    (if (L m a).mode = modePacked then [] else [⟨false, nv a.work + 0, 8⟩, ⟨true, nv (lw m a) + 0, 8⟩])

theorem work_x {u : Cpu} (hu : AtW e m a u) (hc : lo0 m a < cnt m a) :
    ∃ v, XP e m a N u v (if (L m a).mode = modePacked then 11 else 16) (workAcc m a e) ∧ Core e m a v ∧
      v.rip = pcAt e.link 0xc7 ∧ v.regs.get .rbp = 0 ∧ WZ m a v.mem ∧
      (∀ p, ¬stack e p → ¬Within a.work (workSize m a.work) p → v.mem.read p = m p) := by
  have r := h.room; have := h.big
  have d64 := h.depth_le64
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have lf := h.levelFits
  have text := h.text_off hu.off
  have s18 : u.regs.get .rsp + 0x18 = fs e 0x18 := by rw [hu.rsp, h.sp_add]; rfl
  have s8 : u.regs.get .rsp + 8 = fs e 8 := by rw [hu.rsp, h.sp_add]; rfl
  have s30 : u.regs.get .rsp + 0x30 = fs e 0x30 := by rw [hu.rsp, h.sp_add]; rfl
  have safe : SafeAcc e (Allowed m a) (accessList (observe u workB)) := by
    rw [work_access u hu.live, s18, s8, s30, hu.r12]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl
    · left; exact h.fs_stack 0x18 j (by simp at hj; omega)
    · left; exact h.fs_stack 8 j (by simp at hj; omega)
    · left; exact h.fs_stack 0x30 j (by simp at hj; omega)
    · right; right; show readable m a _ ∨ writable m a _; left
      have hj' : j < 8 := hj
      rw [show (0 : Val) = nv 0 from rfl, nv_add, nv_add, toNat_ofNat_lt (show (0 : Nat) < 2 ^ 64 by omega),
        toNat_ofNat_lt (show j < 2 ^ 64 by omega), Nat.add_zero]
      exact h.within_level _ (by omega)
  have p1 := xp_block (N := N) (m := m) (a := a) 0x8c workB l_work u hu.rip
    (work_straight u hu.live e.link text (by rw [s18]; exact h.textApart_stack _ (by omega) (by omega))
      (by rw [s30]; exact h.textApart_stack _ (by omega) (by omega))) work_plain safe
    (fun x hx => by rw [work_rsp u hu.live x hx, hu.rsp]; exact h.dsp)
  rw [work_access u hu.live, s18, s8, s30, hu.r12] at p1
  obtain ⟨l1, rip1, mem1, df1, fl1, r141, r151, ax1, oth1⟩ := work_facts u hu.live
  generalize hs1 : runBlock workB u = s1 at p1 l1 rip1 mem1 df1 fl1 r141 r151 ax1 oth1
  have dval : (u.mem.writeSize .q (u.regs.get .rsp + 0x18) (u.regs.get .rax)).readSize .q (u.regs.get .rsp + 8) =
      nv (dp m a) := by
    rw [s18, s8, h.slot_other _ 8 0x18 (by omega) (by omega) (by omega)]; exact hu.sDp
  rw [dval] at mem1 fl1 r151 ax1
  have sh : (nv (dp m a) + 1#64) <<< 5 = nv (32 * (dp m a + 1)) := by
    rw [show nv (dp m a) + 1#64 = nv (dp m a + 1) by rw [nv_add]; rfl]
    exact ssz_level_leaf.shl5 _ (by omega)
  have hN' : nv a.work + 8 + (nv (dp m a) + 1#64) <<< 5 * 1 + 0 = nv (hN m a) := by
    have e8 : nv a.work + ((8 : Nat) : Val) = nv (a.work + 8) := by rw [nv_add]; rfl
    rw [e8, sh, ws2]
    apply BitVec.eq_of_toNat_eq
    simp
  have lw' : workLw u (nv (dp m a)) = nv (lw m a) := by
    unfold workLw; rw [hu.r13, hN', nv_add, ws3]; rfl
  rw [lw'] at mem1 ax1
  have r15 : s1.regs.get .r15 = nv (hN m a) := by rw [r151, hu.r13, hN']
  have r14 : s1.regs.get .r14 = nv (a.work + 8) := by rw [r141, hu.r13, nv_add]; rfl
  rw [s18, s30] at mem1
  have off1 : ∀ p, ¬stack e p → s1.mem.read p = m p := by
    intro p ns
    rw [mem1, h.store_fs_off _ 0x30 (by omega) _ p ns, h.store_fs_off _ 0x18 (by omega) _ p ns]
    exact hu.off p ns
  have t1 : TextLoaded e.link s1.mem := h.text_off off1
  have sp1 : s1.regs.get .rsp = SP e := by rw [oth1 .rsp (by decide) (by decide) (by decide), hu.rsp]
  have mode : s1.mem.readSize .q (u.regs.get .r12 + 0) = nv (L m a).mode := by
    rw [hu.r12, show (0 : Val) = nv 0 from rfl, h.level_u64 off1 0 (by omega)]; rfl
  rw [s18, s30, lw', ← mem1] at fl1
  have p2 := xp_one (jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0xb3 2 0xc5 .e 0x10 l_je0 (t_je0 e.link)
    (by decide) h.adm.valid s1 (by rw [rip1, hu.rip, pcOf_next]) l1 t1 (by rw [sp1]; exact h.dsp)) rfl
  have ml : (L m a).mode < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have ev : Cc.e.eval s1.flags = decide ((L m a).mode = modePacked) := by
    rw [fl1, mode, ssz_value_level.e_sub]
    simp only [decide_eq_decide]
    constructor
    · intro q; have := congrArg BitVec.toNat q; rwa [toNat_ofNat_lt ml] at this
    · intro q; rw [q]; rfl
  rw [ev] at p2
  generalize hb : decide ((L m a).mode = modePacked) = b at p2
  -- common facts of the final memory
  have slots : ∀ M : Mem, (∀ k, k ≤ 112 → M.readSize .q (fs e k) = s1.mem.readSize .q (fs e k)) →
      (∀ p, ¬stack e p → ¬writable m a p → M.read p = m p) →
      levelAt M.read a.level = L m a → Saved e M → ((L m a).mode ≠ modePacked → HoldsU64 M.read (lw m a) (lws m a)) →
      ∀ v : Cpu, v.ms = none → v.flags.df = false → v.mem = M →
      (∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 → v.regs.get g = s1.regs.get g) →
      Core e m a v := by
    intro M sl kp lv sv lz v lv' dv mv gv
    refine ⟨lv', dv, by rw [gv _ (by simp), sp1], by rw [gv _ (by simp), oth1 .rbx (by decide) (by decide) (by decide), hu.rbx],
      by rw [gv _ (by simp), oth1 .r12 (by decide) (by decide) (by decide), hu.r12],
      by rw [gv _ (by simp), oth1 .r13 (by decide) (by decide) (by decide), hu.r13], by rw [gv _ (by simp), r14],
      by rw [gv _ (by simp), r15], ?_, ?_, ?_, ?_, ?_, by rw [mv]; exact kp, by rw [mv, lv]; exact h.entry.2.1.2,
      by rw [mv]; exact lz, by rw [mv]; exact sv, hc⟩
    all_goals rw [mv, sl _ (by omega), mem1]
    · rw [h.slot_other _ 0 0x30 (by omega) (by omega) (by omega), h.slot_other _ 0 0x18 (by omega) (by omega) (by omega)]
      exact hu.sLo
    · rw [h.slot_other _ 8 0x30 (by omega) (by omega) (by omega), h.slot_other _ 8 0x18 (by omega) (by omega) (by omega)]
      exact hu.sDp
    · rw [h.slot_other _ 16 0x30 (by omega) (by omega) (by omega), h.slot_other _ 16 0x18 (by omega) (by omega) (by omega)]
      exact hu.sOut
    · rw [h.slot_other _ 0x18 0x30 (by omega) (by omega) (by omega), load_store, hu.rax]
    · rw [load_store]
  have kp1 : ∀ p, ¬stack e p → ¬writable m a p → s1.mem.read p = m p := fun p ns _ => off1 p ns
  have lv1 : levelAt s1.mem.read a.level = L m a :=
    Ssz.Proofs.Reference.Frame.levelAt_same (fun i hi => off1 _ (h.readable_not_stack (h.within_level i (by omega))))
  have sv1 : Saved e s1.mem := by
    rw [mem1]; exact h.saved_fs (h.saved_fs hu.saved 0x18 (by omega) _) 0x30 (by omega) _
  have ws_lt : workSize m a.work < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  cases b
  · -- not packed: the size block
    have hm : (L m a).mode ≠ modePacked := of_decide_eq_false hb
    have l8 := h.lws_ge hm hc
    generalize hs2 : ({s1 with rip := if false = true then pcAt e.link 0xc5 else pcAt e.link (0xb3 + 2)} : Cpu) = s2 at p2
    have l2 : s2.ms = none := by rw [← hs2]; exact l1
    have pc2 : s2.rip = pcAt e.link 0xb5 := by rw [← hs2]; rfl
    have t2 : TextLoaded e.link s2.mem := by rw [← hs2]; exact t1
    have sp2 : s2.regs.get .rsp = SP e := by rw [← hs2]; exact sp1
    have ax2 : s2.regs.get .rax = nv (lw m a) := by rw [← hs2]; exact ax1
    have r132 : s2.regs.get .r13 = nv a.work := by
      rw [← hs2]; show s1.regs.get .r13 = _; rw [oth1 .r13 (by decide) (by decide) (by decide), hu.r13]
    have m2 : s2.mem = s1.mem := by rw [← hs2]
    have lwnot : ∀ j < 8, ¬stack e (nv (lw m a + j)) := fun j hj => by
      have := h.within_work (lw m a - a.work + j) (by omega)
      rw [show a.work + (lw m a - a.work + j) = lw m a + j by omega] at this
      exact h.writable_not_stack this
    have safe3 : SafeAcc e (Allowed m a) (accessList (observe s2 sizeB)) := by
      rw [size_access s2 l2, r132, ax2]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> right <;> right
      · show readable m a _ ∨ writable m a _; right
        have hj' : j < 8 := hj
        rw [show (0 : Val) = nv 0 from rfl, nv_add, nv_add, toNat_ofNat_lt (show (0 : Nat) < 2 ^ 64 by omega),
          toNat_ofNat_lt (show j < 2 ^ 64 by omega), Nat.add_zero]
        exact h.within_work _ (by omega)
      · show writable m a _
        have hj' : j < 8 := hj
        rw [show (0 : Val) = nv 0 from rfl, nv_add, nv_add, toNat_ofNat_lt (show (0 : Nat) < 2 ^ 64 by omega),
          toNat_ofNat_lt (show j < 2 ^ 64 by omega), Nat.add_zero,
          show lw m a + j = a.work + (lw m a - a.work + j) by omega]
        exact h.within_work _ (by omega)
    have p3 := xp_block (N := N) (m := m) (a := a) 0xb5 sizeB l_size s2 pc2
      (size_straight s2 l2 e.link t2 (by rw [ax2]; exact h.textApart_writable _ (by omega) (fun p lo hi =>
        h.within_work (p.toNat - a.work) (by omega) |> fun w => by
          rw [show a.work + (p.toNat - a.work) = p.toNat by omega, show nv p.toNat = p by simp] at w; exact w)))
      size_plain safe3 (fun x hx => by rw [size_rsp s2 l2 x hx, sp2]; exact h.dsp)
    rw [size_access s2 l2, r132, ax2] at p3
    obtain ⟨l3, rip3, mem3, df3, oth3⟩ := size_facts s2 l2
    generalize hs3 : runBlock sizeB s2 = s3 at p3 l3 rip3 mem3 df3 oth3
    have wv : s2.mem.readSize .q (s2.regs.get .r13 + 0) - (s2.regs.get .rax - s2.regs.get .r13) = nv (lws m a) := by
      rw [r132, ax2, m2, show (0 : Val) = nv 0 from rfl, nv_add, toNat_ofNat_lt (by omega), Nat.add_zero,
        u64_read_local m s1.mem a.work (fun j hj => off1 _ (h.writable_not_stack (h.within_work j (by omega))))]
      apply BitVec.eq_of_toNat_eq
      have := ws4
      have e1 : (BitVec.ofNat 64 a.work).toNat = a.work := toNat_ofNat_lt (by omega)
      have e2 : (BitVec.ofNat 64 (lw m a)).toNat = lw m a := toNat_ofNat_lt (by omega)
      have e3 : (BitVec.ofNat 64 (u64At m a.work)).toNat = u64At m a.work := toNat_ofNat_lt ws_lt
      have e4 : (BitVec.ofNat 64 (lws m a)).toNat = lws m a := toNat_ofNat_lt (by omega)
      rw [BitVec.toNat_sub, BitVec.toNat_sub]
      simp only [e1, e2, e3, e4]
      have : workSize m a.work = u64At m a.work := rfl
      omega
    have mf : s3.mem = s1.mem.writeSize .q (nv (lw m a)) (nv (lws m a)) := by
      rw [mem3, wv, ax2, m2, show (0 : Val) = nv 0 from rfl, nv_add, toNat_ofNat_lt (by omega), Nat.add_zero]
    have t3 : TextLoaded e.link s3.mem := by
      rw [mf]; exact (textLoaded_store (h.textApart_writable _ (by omega) (fun p lo hi =>
        h.within_work (p.toNat - a.work) (by omega) |> fun w => by
          rw [show a.work + (p.toNat - a.work) = p.toNat by omega, show nv p.toNat = p by simp] at w; exact w))).mpr t1
    have sp3 : s3.regs.get .rsp = SP e := by rw [oth3 .rsp (by decide) (by decide), sp2]
    obtain ⟨p4, l4, rip4, mem4, df4, rbp4, oth4⟩ := h.xor_piece s3 (by rw [rip3, pc2, pcOf_next]) l3 t3 sp3
    have q4 := xp_one p4 rfl
    rw [accessOf_xorD] at q4
    have off_lw : ∀ p, ¬Within (lw m a) 8 p → s3.mem.read p = s1.mem.read p := fun p hp => by
      rw [mf]; exact store_nat_outside _ _ (by omega) _ _ (by unfold Within at hp; omega)
    have lww : ∀ p, Within (lw m a) 8 p → writable m a p := fun p w => by
      unfold Within at w
      have := h.within_work (p.toNat - a.work) (by omega)
      rwa [show a.work + (p.toNat - a.work) = p.toNat by omega, show nv p.toNat = p by simp] at this
    have kpf : ∀ p, ¬stack e p → ¬writable m a p → s3.mem.read p = m p := fun p ns nw => by
      rw [off_lw p (fun w => nw (lww p w))]; exact off1 p ns
    have lvf : levelAt s3.mem.read a.level = L m a := by
      rw [← lv1]
      apply Ssz.Proofs.Reference.Frame.levelAt_same
      intro i hi
      have wl' : Apart a.work (workSize m a.work) a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.1
      unfold Apart levelSize at wl'
      exact off_lw _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
    have svf : Saved e s3.mem := by rw [mf]; exact h.saved_far sv1 _ (by omega) lwnot _
    have lzf : (L m a).mode ≠ modePacked → HoldsU64 s3.mem.read (lw m a) (lws m a) := fun _ =>
      ⟨by omega, by rw [mf]; exact ssz_level_root.u64_of_read _ _ _ (by omega) (load_store _ _ _)⟩
    have regs4 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 →
        (X86.step (xorD .rbp) s3).regs.get g = s1.regs.get g := by
      intro g hg
      have n1 : g ≠ .rbp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have n2 : g ≠ .rdx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have n3 : g ≠ .rcx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [oth4 g n1, oth3 g n2 n3, ← hs2]
    have dff : (X86.step (xorD .rbp) s3).flags.df = false := by
      rw [df4, df3, ← hs2]; show s1.flags.df = false; rw [df1, hu.df]
    refine ⟨_, (((p1.append p2).append p3).append q4).congr rfl (by rw [if_neg hm]; rfl)
        (by simp [workAcc, if_neg hm, jcc, accessOf_jcc]),
      slots _ (fun k hk => by rw [mf]; exact h.slot_far _ _ (by omega) lwnot k hk _) kpf lvf svf lzf _ l4 dff mem4
        regs4, rip4, rbp4, fun i hi => by
          rw [mem4, off_lw _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)]
          exact off1 _ (h.writable_not_stack (h.within_work i (by omega))),
      fun p ns nw => by
        rw [mem4, off_lw p (fun w => nw (by unfold Within at w ⊢; omega)), off1 p ns]⟩
  · have hm : (L m a).mode = modePacked := of_decide_eq_true hb
    generalize hs2 : ({s1 with rip := if true = true then pcAt e.link 0xc5 else pcAt e.link (0xb3 + 2)} : Cpu) = s2 at p2
    have l2 : s2.ms = none := by rw [← hs2]; exact l1
    have pc2 : s2.rip = pcAt e.link 0xc5 := by rw [← hs2]; rfl
    have t2 : TextLoaded e.link s2.mem := by rw [← hs2]; exact t1
    have sp2 : s2.regs.get .rsp = SP e := by rw [← hs2]; exact sp1
    obtain ⟨p4, l4, rip4, mem4, df4, rbp4, oth4⟩ := h.xor_piece s2 pc2 l2 t2 sp2
    have q4 := xp_one p4 rfl
    rw [accessOf_xorD] at q4
    have regs4 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 →
        (X86.step (xorD .rbp) s2).regs.get g = s1.regs.get g := by
      intro g hg
      have n1 : g ≠ .rbp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [oth4 g n1, ← hs2]
    have dff : (X86.step (xorD .rbp) s2).flags.df = false := by
      rw [df4, ← hs2]; show s1.flags.df = false; rw [df1, hu.df]
    refine ⟨_, ((p1.append p2).append q4).congr rfl (by rw [if_pos hm]; rfl)
        (by simp [workAcc, if_pos hm, jcc, accessOf_jcc]),
      slots _ (fun k hk => rfl) kp1 lv1 sv1 (fun c => absurd hm c) _ l4 dff (by rw [mem4, ← hs2]) regs4, rip4, rbp4,
      fun i hi => by
        rw [mem4, ← hs2]; exact off1 _ (h.writable_not_stack (h.within_work i (by omega))),
      fun p ns _ => by rw [mem4, ← hs2]; exact off1 p ns⟩

end Setup

end Ssz.X86_64.ssz_subtree_root
