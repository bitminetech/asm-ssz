import SszProofs.X86_64.ssz_decode_value.PathD5

/-! Group (d) on x86-64: offsets 466 to 485, to label 288.

- `Setup.d_meas`: measure mode: 466 `je 481`, 481 `jmp 1967` (the `PartRef` is a store of the
  walk only).
- `Setup.d_write`: write mode: 468 `mov %r8, %rdx`, 471 `sub %r15, %rdx` (`c − b`), 474 and
  477 the `PartRef` `(c − b, 1)` at `slot.p`, 481 `jmp 1967`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Crypto.ARM64.Imported (DataAccess)

theorem CurAt.store_meas {e : Env} {m : Bytes} {a : Args} {u : Cpu} {st : DState} (c : CurAt e m a u st)
    (hw : writes m a = false) (w : Nat × ByteArray) : CurAt e m a u (st.store w) :=
  ⟨c.pos, c.next, fun h' => (by rw [hw] at h'; cases h'),
    fun p ns nc _ => c.keep p ns nc (fun h' => (by rw [hw] at h'; cases h')), fun h' => (by rw [hw] at h'; cases h')⟩

theorem wC_size (m : Bytes) (a : Args) : (wC m a).2.size = 16 := by
  show (u64Bytes _ ++ u64Bytes _).size = 16
  rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size,
    Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Measure mode: 466 to label 288. -/
theorem d_meas {v : Cpu} (hc : Core e m a v) (pc : v.rip = pcOf dv e.link 472) (live : v.ms = none)
    (hf : Cc.e.eval v.flags = decide (nv (ctxWrite m a.ctx) = nv 0)) (w0 : ctxWrite m a.ctx = 0) :
    ∃ tr t, DPiece e m a v t tr 2 ∧ Core e m a t ∧ t.rip = pcOf dv e.link 1994 ∧ t.mem = v.mem := by
  have hold : Cc.e.eval v.flags = true := by rw [hf, w0]; rfl
  have p1 := jcc_taken_piece (m := m) (a := a) 472 .e 0xd#64 2 i472_l 487 (by decide) (by rw [offset_eq]; rfl)
    v pc live hc.fr.text hold (by rw [hc.fr.rsp]; exact h.dsp) h.adm.valid
  have p2 := jmp_piece (m := m) (a := a) 487 0x5de#64 5 i487_l 1994 (by decide) (by rw [offset_eq]; rfl)
    {v with rip := pcOf dv e.link 487} rfl live hc.fr.text
    (by show (e.cpu.regs.get .rsp + 8 - v.regs.get .rsp).toNat ≤ e.bound; rw [hc.fr.rsp]; exact h.dsp) h.adm.valid
  have P := p1.append p2
  have df : ({{v with rip := pcOf dv e.link 487} with rip := pcOf dv e.link 1994} : Cpu).flags.df = false := hc.fr.df
  exact ⟨_, _, P, Core.same hc rfl live df rfl rfl rfl rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- Write mode: 468 to label 288, the `PartRef` stored. -/
theorem d_write_observed {v : Cpu} {r : DState} (hc : Core e m a v) (cur : CurAt e m a v r)
    (pc : v.rip = pcOf dv e.link 474) (live : v.ms = none)
    (r14 : v.regs.get .r14 = nv (slotRef m a).p) (r15 : v.regs.get .r15 = nv (slotRef m a).b)
    (r8 : v.regs.get .r8 = nv (next m a)) (r9 : v.regs.get .r9 = nv 1) (hw : writes m a = true)
    (hpl : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize = 0)
    (hwk : walk m a = .ok (r.store (wC m a))) :
    ∃ tr t, DPiece e m a v t tr 5 ∧ Core e m a t ∧ t.rip = pcOf dv e.link 1994 ∧
      CurAt e m a t (r.store (wC m a)) ∧ tr.map Prod.snd = [i474, i477, i480, i483, i487] ∧
      accessList (observe v (tr.map Prod.snd)) =
        [⟨true, nv (slotRef m a).p, 8⟩, ⟨true, nv (slotRef m a).p + 8#64, 8⟩] := by
  have ds := h.dsp
  have he := h.entry
  have cf := h.cursor_fits
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  obtain ⟨hbp, hp16, hbn⟩ := Ssz.Proofs.Reference.DecodeRequests.part_base_le m a he hpl hs
  have hn64 : next m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hb64 : (slotRef m a).b < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  generalize hP : (slotRef m a).p = p at r14 hbp hp16
  have hwCe : wC m a = (p, u64Bytes (next m a - (slotRef m a).b) ++ u64Bytes 1) := by subst hP; rfl
  have hwC : (wC m a).1 = p := by rw [hwCe]
  -- the 16 bytes of the `PartRef`
  have wr : ∀ k, k < 16 → writableW m a (nv (p + k)) := by
    intro k hk
    right
    refine ⟨hw, _, hwk, wC m a, List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
    · rw [hwC, toNat_ofNat_lt (by omega)]; omega
    · rw [hwC, wC_size, toNat_ofNat_lt (by omega)]; omega
  have ns : ∀ k, k < 16 → ¬stack e (nv (p + k)) := fun k hk => h.writable_not_stack (wr k hk)
  have nc : ∀ k, k < 16 → ¬code e.link (nv (p + k)) := fun k hk => h.adm.dataApart _ (wr k hk)
  have inR : ∀ k, k < 16 → InRegion m a (addr (p + k)) := by
    intro k hk; have := (part_region he hpl hs k hk).2; rw [hP] at this; exact this
  -- 468: rdx := r8
  have st1 := movReg_step v live .rdx .r8 3
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 474 i474 i474_l v pc
    live hc.fr.text rfl rfl (by rw [show accessOf i474 v = _ from accessOf_movReg v 3 .rdx .r8]; exact safeAcc_nil _ _)
    (by rw [hc.fr.rsp]; exact ds)
  generalize hs1 : X86.step i474 v = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have rp1 : s1.rip = pcOf dv e.link 477 := by rw [st1]; show v.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = v.mem := by rw [st1]
  have g1 : ∀ g, g ≠ .rdx → s1.regs.get g = v.regs.get g := by
    intro g hg; rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x1 : s1.regs.get .rdx = nv (next m a) := by rw [st1]; simp only [Regs.get_set_same]; exact r8
  have sp1 : s1.regs.get .rsp = SP e := by rw [g1 .rsp (by decide)]; exact hc.fr.rsp
  -- 471: rdx := rdx − r15
  have st2 := subRR_step s1 l1 .rdx .r15 3
  have p2 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 477 i477 i477_l s1 rp1
    l1 (by rw [m1]; exact hc.fr.text) rfl rfl (by
      rw [show accessOf i477 s1 = _ from accessOf_binRegReg s1 3 .sub .q .rdx .r15]; exact safeAcc_nil _ _)
    (by rw [sp1]; exact ds)
  generalize hs2 : X86.step i477 s1 = s2 at p2 st2
  have l2 : s2.ms = none := by rw [st2]; exact l1
  have rp2 : s2.rip = pcOf dv e.link 480 := by rw [st2]; show s1.rip + _ = _; rw [rp1, pcOf_next]
  have m2 : s2.mem = v.mem := by rw [st2]; exact m1
  have g2 : ∀ g, g ≠ .rdx → s2.regs.get g = v.regs.get g := by
    intro g hg; rw [st2]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]; exact g1 g hg
  have x2 : s2.regs.get .rdx = nv (next m a - (slotRef m a).b) := by
    rw [st2]; simp only [Regs.get_set_same]
    rw [x1, g1 .r15 (by decide), r15]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt hn64, toNat_ofNat_lt hb64, toNat_ofNat_lt (by omega)]
    omega
  have sp2 : s2.regs.get .rsp = SP e := by rw [g2 .rsp (by decide)]; exact hc.fr.rsp
  -- 474: [p] := rdx
  have st3 := movStore_step s2 l2 .rdx .r14 0x0#64 3
  have p3 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 480 i480 i480_l s2 rp2
    l2 (by rw [m2]; exact hc.fr.text) rfl rfl (by
      rw [show accessOf i480 s2 = _ from accessOf_store s2 3 .r14 .rdx 0x0#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_wr
      rw [g2 .r14 (by decide), r14]
      simp only [BitVec.add_zero]
      rw [← BitVec.ofNat_add]
      exact wr j (by simp only at hj; omega))
    (by rw [sp2]; exact ds)
  generalize hs3 : X86.step i480 s2 = s3 at p3 st3
  have l3 : s3.ms = none := by rw [st3]; exact l2
  have rp3 : s3.rip = pcOf dv e.link 483 := by rw [st3]; show s2.rip + _ = _; rw [rp2, pcOf_next]
  have g3 : ∀ g, s3.regs.get g = s2.regs.get g := by intro g; rw [st3]
  have m3 : s3.mem = v.mem.writeSize .q (nv p) (nv (next m a - (slotRef m a).b)) := by
    rw [st3]; show s2.mem.writeSize .q (s2.regs.get .r14 + 0x0#64) (s2.regs.get .rdx) = _
    rw [g2 .r14 (by decide), r14]
    simp only [BitVec.add_zero]
    rw [x2, m2]
  have tA : ∀ A, A + 8 ≤ p + 16 → p ≤ A → TextApart e.link (nv A) := by
    intro A hA1 hA2
    apply textApart_nat _ _ (by omega)
    intro q lo hi c
    have := nc (q.toNat - p) (by omega)
    rw [show p + (q.toNat - p) = q.toNat by omega, show nv q.toNat = q by simp] at this
    exact this c
  have t3 : TextLoaded e.link s3.mem := by
    rw [m3]; exact (textLoaded_store (tA p (by omega) (by omega))).mpr hc.fr.text
  have sp3 : s3.regs.get .rsp = SP e := by rw [g3]; exact sp2
  -- 477: [p + 8] := r9
  have st4 := movStore_step s3 l3 .r9 .r14 0x8#64 4
  have p4 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 483 i483 i483_l s3 rp3
    l3 t3 rfl rfl (by
      rw [show accessOf i483 s3 = _ from accessOf_store s3 4 .r14 .r9 0x8#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_wr
      rw [g3 .r14, g2 .r14 (by decide), r14, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      have := wr (8 + j) (by simp only at hj; omega)
      rw [← Nat.add_assoc] at this
      exact this)
    (by rw [sp3]; exact ds)
  generalize hs4 : X86.step i483 s3 = s4 at p4 st4
  have l4 : s4.ms = none := by rw [st4]; exact l3
  have rp4 : s4.rip = pcOf dv e.link 487 := by rw [st4]; show s3.rip + _ = _; rw [rp3, pcOf_next]
  have g4 : ∀ g, s4.regs.get g = s2.regs.get g := by intro g; rw [st4]; exact g3 g
  have m4 : s4.mem = (v.mem.writeSize .q (nv p) (nv (next m a - (slotRef m a).b))).writeSize .q (nv (p + 8)) (nv 1) := by
    rw [st4]; show s3.mem.writeSize .q (s3.regs.get .r14 + 0x8#64) (s3.regs.get .r9) = _
    rw [g3 .r14, g3 .r9, g2 .r14 (by decide), r14, g2 .r9 (by decide), r9, m3, ← BitVec.ofNat_add]
  have t4 : TextLoaded e.link s4.mem := by
    rw [m4]; refine (textLoaded_store (tA (p + 8) (by omega) (by omega))).mpr ?_
    rw [← m3]; exact t3
  have sp4 : s4.regs.get .rsp = SP e := by rw [g4]; exact sp2
  -- 481: jmp 1967
  have p5 := jmp_piece (m := m) (a := a) 487 0x5de#64 5 i487_l 1994 (by decide) (by rw [offset_eq]; rfl)
    s4 rp4 l4 t4 (by rw [sp4]; exact ds) h.adm.valid
  have P := (((p1.append p2).append p3).append p4).append p5
  -- the memory after the two stores
  have out : ∀ q : Address, (q.toNat < p ∨ p + 16 ≤ q.toNat) → s4.mem.read q = v.mem.read q := by
    intro q hq
    rw [m4, store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
  have stk : ∀ q : Address, stack e q → q.toNat < p ∨ p + 16 ≤ q.toNat := by
    intro q hq
    by_contra c0
    have := ns (q.toNat - p) (by omega)
    rw [show p + (q.toNat - p) = q.toNat by omega, show nv q.toNat = q by simp] at this
    exact this hq
  have curOut : ∀ q : Address, Within a.cursor 16 q → q.toNat < p ∨ p + 16 ≤ q.toNat := by
    intro q hq
    by_contra c0
    have := inR (q.toNat - p) (by omega)
    rw [show p + (q.toNat - p) = q.toNat by omega, addr_toNat] at this
    exact (region_apart' he hw q this).1 hq
  have core : Core e m a ({s4 with rip := pcOf dv e.link 1994} : Cpu) := by
    refine h.core_keep hc l4 (by rw [P.run.df]; exact hc.fr.df) ?_ ?_ ?_ ?_ t4 ?_ ?_
    · show s4.regs.get .rsp = _; rw [g4, g2 .rsp (by decide)]
    · show s4.regs.get .r13 = _; rw [g4, g2 .r13 (by decide)]
    · show s4.regs.get .rbx = _; rw [g4, g2 .rbx (by decide)]
    · show s4.regs.get .r12 = _; rw [g4, g2 .r12 (by decide)]
    · intro c hc'
      apply load_congr
      intro k hk
      apply out
      apply stk
      have : nv (rE e - 168 + c) + BitVec.ofNat 64 k = nv (rE e - 168 + c + k) := by rw [← BitVec.ofNat_add]
      rw [this]
      exact h.stack_nat _ (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
        (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
    · intro q lo hi
      apply out; apply stk
      have : q = nv q.toNat := by simp
      rw [this]; exact h.stack_nat _ (by omega) hi
  have o1 : accessList (observe v [i474]) = [] := by
    change accessOf i474 v ++ [] = _
    rw [show accessOf i474 v = _ from accessOf_movReg v 3 .rdx .r8] <;> rfl
  have o2 : accessList (observe s1 [i477]) = [] := by
    change accessOf i477 s1 ++ [] = _
    rw [show accessOf i477 s1 = _ from accessOf_binRegReg s1 3 .sub .q .rdx .r15] <;> rfl
  have o3 : accessList (observe s2 [i480]) = [⟨true, nv p, 8⟩] := by
    change accessOf i480 s2 ++ [] = _
    rw [show accessOf i480 s2 = _ from accessOf_store s2 3 .r14 .rdx 0x0#64,
      g2 .r14 (by decide), r14, BitVec.add_zero] <;> rfl
  have o4 : accessList (observe s3 [i483]) = [⟨true, nv p + 8#64, 8⟩] := by
    change accessOf i483 s3 ++ [] = _
    rw [show accessOf i483 s3 = _ from accessOf_store s3 4 .r14 .r9 0x8#64,
      g3 .r14, g2 .r14 (by decide), r14] <;> rfl
  have o5 : accessList (observe s4 [i487]) = [] := by
    simp [observe, accessList, accessOf_jmp]
  have obs12 := piece_access_append p1 p2 o1 o2
  have obs123 := piece_access_append (p1.append p2) p3 obs12 o3
  have obs1234 := piece_access_append ((p1.append p2).append p3) p4 obs123 o4
  have obs := piece_access_append (((p1.append p2).append p3).append p4) p5 obs1234 o5
  refine ⟨_, _, P, core, rfl, ⟨?_, ?_, fun hw' => ?_, fun q nsq ncq hin => ?_, ?_⟩, rfl, obs⟩
  · show u64At s4.mem.read a.cursor = r.pos
    rw [u64At_congr' (M' := v.mem.read) a.cursor (fun j hj => out _ (curOut _ (by
      unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega)))]
    exact cur.pos
  · show u64At s4.mem.read (a.cursor + 8) = r.next % 2 ^ 64
    rw [u64At_congr' (M' := v.mem.read) (a.cursor + 8) (fun j hj => out _ (curOut _ (by
      unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega)))]
    exact cur.next
  · have e1 : (r.store (wC m a)).writes = r.writes ++ [(p, u64Bytes (next m a - (slotRef m a).b) ++ u64Bytes 1)] := by
      subst hP; rfl
    show HoldsStores s4.mem.read (r.store (wC m a)).writes
    rw [e1, m4]
    exact h.store16_holds (by omega) (by omega) (by decide) (cur.stores hw) (fun x y hl => (cur.inR hw x y hl).1)
  · show s4.mem.read q = m q
    have hq : q.toNat < p ∨ p + 16 ≤ q.toNat := by
      by_contra c0
      apply hin hw
      refine ⟨wC m a, List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
      · rw [hwC]; omega
      · rw [hwC, wC_size]; omega
    rw [out q hq]
    exact cur.keep q nsq ncq (fun hw2 hin2 => hin hw2 (by
      obtain ⟨w, hwm, h1, h2⟩ := hin2
      exact ⟨w, List.mem_append_left _ hwm, h1, h2⟩))
  · apply Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_store cur.inR (wC m a)
    intro _ k hk
    rw [wC_size] at hk
    rw [hwC]
    exact ⟨by omega, (inRegion_iff m a _).mp (inR k hk)⟩

theorem d_write {v : Cpu} {r : DState} (hc : Core e m a v) (cur : CurAt e m a v r)
    (pc : v.rip = pcOf dv e.link 474) (live : v.ms = none)
    (r14 : v.regs.get .r14 = nv (slotRef m a).p) (r15 : v.regs.get .r15 = nv (slotRef m a).b)
    (r8 : v.regs.get .r8 = nv (next m a)) (r9 : v.regs.get .r9 = nv 1) (hw : writes m a = true)
    (hpl : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize = 0)
    (hwk : walk m a = .ok (r.store (wC m a))) :
    ∃ tr t, DPiece e m a v t tr 5 ∧ Core e m a t ∧ t.rip = pcOf dv e.link 1994 ∧
      CurAt e m a t (r.store (wC m a)) := by
  obtain ⟨tr, t, piece, core, rip, cursor, _, _⟩ :=
    h.d_write_observed hc cur pc live r14 r15 r8 r9 hw hpl hs hwk
  exact ⟨tr, t, piece, core, rip, cursor⟩

end Setup

end Ssz.X86_64.ssz_decode_value
