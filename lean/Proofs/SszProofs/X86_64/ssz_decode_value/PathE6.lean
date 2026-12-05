import SszProofs.X86_64.ssz_decode_value.PathE5

/-! Group (e) on x86-64: the macro `WRITE_PARTREF X, Y` as five instructions from `J`:
`cmpq $0, 0x10(%rbx)`, `je J + 20`, `mov %X, %rdx`, `sub %r15, %rdx`, `mov %rdx, (%r14)`,
`mov %Y, 8(%r14)`. `Setup.wpr`: to `J + 20` with the walk state `st.store (partRefWrite r xv b yv)`:
in measure mode nothing is stored; in write mode the `PartRef` (the caller gives that its bytes are
bytes the walk stores: `hW`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (ne_sub e_sub a_sub ae_sub ne_logic e_logic imulRI_step testRR_step
  addRR_step cmpMI_step stImm_step zeroD_step movImmD_step imul_eq)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

-- The bytes of a `PartRef` the walk stores: writable, in the value region, below 2^64.
set_option maxHeartbeats 1000000 in
theorem part_bytes (hw : writes m a = true) {r xv yv : Nat} {b : Nat}
    (hW : ∀ fin, walk m a = .ok fin → partRefWrite r xv b yv ∈ fin.writes) :
    r + 16 ≤ 2 ^ 64 ∧ (∀ k, k < 16 → writableW m a (nv (r + k))) ∧ (∀ k, k < 16 → InRegion m a (addr (r + k))) := by
  obtain ⟨fin, hfin, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a h.entry hw
  rw [← walk_eq] at hfin
  have hm := hW fin hfin
  have hsz : (partRefWrite r xv b yv).2.size = 16 := wr_size _ _
  have hn := Ssz.Proofs.Reference.DecodeRequests.stores_nat m a h.entry hw fin (walk_ok_eq hfin) _ hm
  have hr : r + 16 ≤ 2 ^ 64 := by
    have := (hn (r + 15) (by show r ≤ r + 15; omega) (by show r + 15 < r + (partRefWrite r xv b yv).2.size; omega)).1
    omega
  refine ⟨hr, fun k hk => ?_, fun k hk => ?_⟩
  · right
    refine ⟨hw, fin, hfin, partRefWrite r xv b yv, hm, ?_, ?_⟩
    · show r ≤ (nv (r + k)).toNat; rw [toNat_ofNat_lt (by omega)]; omega
    · show (nv (r + k)).toNat < r + (partRefWrite r xv b yv).2.size
      rw [toNat_ofNat_lt (by omega), hsz]; omega
  · have := Ssz.Proofs.Reference.DecodeRequests.stores_in_region m a h.entry hw fin (walk_ok_eq hfin) _ hm (addr (r + k))
      ⟨by show r ≤ (addr (r + k)).toNat; unfold addr; rw [toNat_ofNat_lt (by omega)]; omega,
       by show (addr (r + k)).toNat < r + (partRefWrite r xv b yv).2.size; unfold addr
          rw [toNat_ofNat_lt (by omega), hsz]; omega⟩
    exact (inRegion_iff m a _).mpr this

theorem tAr {r : Nat} (hr : r + 16 ≤ 2 ^ 64) (wr : ∀ k, k < 16 → writableW m a (nv (r + k))) :
    ∀ A, A + 8 ≤ r + 16 → r ≤ A → TextApart e.link (nv A) := by
  have nc : ∀ k, k < 16 → ¬code e.link (nv (r + k)) := fun k hk => h.adm.dataApart _ (wr k hk)
  intro A hA1 hA2
  apply textApart_nat _ _ (by omega)
  intro q lo hi c
  have := nc (q.toNat - r) (by omega)
  rw [show r + (q.toNat - r) = q.toNat by omega, show nv q.toNat = q by simp] at this
  exact this c

set_option maxHeartbeats 4000000 in
theorem wpr {s0 : Cpu} {n J : Nat} {st : DState} (g0 : Gd e m a s0 n J st) (rs : RegionOffStack e m a)
    {X Y : GPR} {xv yv r b : Nat} (hX : s0.regs.get X = nv xv) (hY : s0.regs.get Y = nv yv)
    (r14 : s0.regs.get .r14 = nv r) (r15 : s0.regs.get .r15 = nv b)
    (hx64 : xv < 2 ^ 64) (hy64 : yv < 2 ^ 64) (hb64 : b < 2 ^ 64) (hYd : Y ≠ .rdx)
    (hbx : writes m a = true → b ≤ xv)
    (hW : writes m a = true → ∀ fin, walk m a = .ok fin → partRefWrite r xv b yv ∈ fin.writes)
    (ok1 : listed dv J [⟨.bin .cmp .q (.mem {base := some .rbx, disp := 0x10#64}) (.imm 0x0#64), 5⟩] = true)
    (ok2 : listed dv (J + 5) [⟨.jcc .e 0xd#64, 2⟩] = true)
    (ok3 : listed dv (J + 7) [⟨.mov .q (.reg .rdx) (.reg X), 3⟩] = true)
    (ok4 : listed dv (J + 10) [⟨.bin .sub .q (.reg .rdx) (.reg .r15), 3⟩] = true)
    (ok5 : listed dv (J + 13) [⟨.mov .q (.mem {base := some .r14, disp := 0x0#64}) (.reg .rdx), 3⟩] = true)
    (ok6 : listed dv (J + 16) [⟨.mov .q (.mem {base := some .r14, disp := 0x8#64}) (.reg Y), 4⟩] = true)
    (T : BitVec.ofNat 64 (dv.offset + (J + 5)) + BitVec.ofNat 64 2 + 0xd#64 = BitVec.ofNat 64 (dv.offset + (J + 20)))
    (hT : J + 20 < 2164) :
    ∃ s k, k ≤ 6 ∧ Gd e m a s (n + k) (J + 20) (st.store (partRefWrite r xv b yv)) ∧
      (∀ g, g ≠ .rdx → s.regs.get g = s0.regs.get g) ∧ (∀ c, c + 8 ≤ 176 → lw e s c = lw e s0 c) := by
  have co0 := g0.core
  have l0 := co0.fr.live
  have hc64 : a.ctx + 64 ≤ 2 ^ 64 := ctxFits_of_entry h.entry
  obtain ⟨sf1, v1⟩ := h.rdX g0 0x10 (by omega)
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g0 ok1 rfl rfl
    (by rw [accessOf_cmpMI .rbx 0x10#64 0x0#64 5 s0]; exact sf1)
    (Ssz.X86_64.ssz_get_generalized_index.cmpMI_step s0 l0 .rbx 0x10#64 0x0#64 5) (keepR0 _) (df_sub _ _ _ _)
  have l1 := g1.core.fr.live
  have hcw : u64At m (a.ctx + 16) < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have fz : Cc.e.eval s1.flags = decide (ctxWrite m a.ctx = 0) := by
    rw [ff1, e_sub]
    show decide (s0.mem.readSize .q (s0.regs.get .rbx + BitVec.ofNat 64 16) = 0) = _
    rw [v1]
    simp only [decide_eq_decide]
    exact nvz hcw
  by_cases hw : writes m a = true
  · -- write mode
    have hw1 : ctxWrite m a.ctx = 1 := by
      rcases h.write_cases with w0 | w1
      · exact absurd ((writes_iff m a).mp hw) (by rw [w0]; decide)
      · exact w1
    have hf : Cc.e.eval s1.flags = false := by rw [fz, hw1]; rfl
    have g2 := h.jf g1 ok2 hf
    generalize hs2 : ({s1 with rip := pcOf dv e.link (J + 5 + 2)} : Cpu) = s2 at g2
    have l2 := g2.core.fr.live
    obtain ⟨hr16, wr, inR⟩ := h.part_bytes hw (hW hw)
    have hxe : s2.regs.get X = nv xv := by rw [← hs2]; show s1.regs.get X = _; rw [rg1]; exact hX
    -- mov %X, %rdx
    obtain ⟨s3, g3, rg3, mm3, ff3⟩ := h.adv g2 ok3 rfl rfl
      (by rw [show accessOf ⟨.mov .q (.reg .rdx) (.reg X), 3⟩ s2 = [] from accessOf_movReg s2 3 .rdx X]
          exact safeAcc_nil _ _)
      (movReg_step s2 l2 .rdx X 3) (keepR .rdx (by decide) _ _) rfl
    have l3 := g3.core.fr.live
    have x3 : s3.regs.get .rdx = nv xv := by rw [rg3, Regs.get_set_same]; exact hxe
    -- sub %r15, %rdx
    have r15' : s3.regs.get .r15 = nv b := by
      rw [rg3, Regs.get_set_ne _ _ _ _ (by decide), ← hs2]; show s1.regs.get .r15 = _; rw [rg1]; exact r15
    obtain ⟨s4, g4, rg4, mm4, ff4⟩ := h.adv g3 ok4 rfl rfl
      (by rw [show accessOf ⟨.bin .sub .q (.reg .rdx) (.reg .r15), 3⟩ s3 = [] from
            accessOf_binRegReg s3 3 .sub .q .rdx .r15]; exact safeAcc_nil _ _)
      (subRR_step s3 l3 .rdx .r15 3) (keepR .rdx (by decide) _ _) (df_sub _ _ _ _)
    have l4 := g4.core.fr.live
    have x4 : s4.regs.get .rdx = nv (xv - b) := by
      rw [rg4, Regs.get_set_same, x3, r15']
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, toNat_ofNat_lt hx64, toNat_ofNat_lt hb64, toNat_ofNat_lt (by have := hbx hw; omega)]
      have := hbx hw; omega
    have co4 := g4.core
    have r14' : s4.regs.get .r14 = nv r := by
      rw [rg4, Regs.get_set_ne _ _ _ _ (by decide), rg3, Regs.get_set_ne _ _ _ _ (by decide), ← hs2]
      show s1.regs.get .r14 = _; rw [rg1]; exact r14
    have yv4 : s4.regs.get Y = nv yv := by
      rw [rg4, Regs.get_set_ne _ _ _ _ (Ne.symm hYd), rg3, Regs.get_set_ne _ _ _ _ (Ne.symm hYd), ← hs2]
      show s1.regs.get Y = _; rw [rg1]; exact hY
    have ds := h.dsp
    obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
    -- mov %rdx, (%r14)
    have st5 := movStore_step s4 l4 .rdx .r14 0x0#64 3
    have p5 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member (J + 13) _ ok5 s4 g4.rip
      l4 co4.fr.text rfl rfl (by
        rw [accessOf_store s4 3 .r14 .rdx 0x0#64]
        intro acc hacc j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        subst hacc
        right; right
        apply allowed_wr
        simp only at hj ⊢
        rw [r14', BitVec.add_zero, ← BitVec.ofNat_add]
        exact wr j (by omega)) (by rw [co4.fr.rsp]; exact ds)
    generalize hs5 : X86.step ⟨.mov .q (.mem {base := some .r14, disp := 0x0#64}) (.reg .rdx), 3⟩ s4 = s5 at p5 st5
    have l5 : s5.ms = none := by rw [st5]; exact l4
    have rp5 : s5.rip = pcOf dv e.link (J + 16) := by rw [st5]; show s4.rip + _ = _; rw [g4.rip, pcOf_next]; rfl
    have g5 : ∀ g, s5.regs.get g = s4.regs.get g := by intro g; rw [st5]
    have m5 : s5.mem = s4.mem.writeSize .q (nv r) (nv (xv - b)) := by
      rw [st5]; show s4.mem.writeSize .q (s4.regs.get .r14 + 0x0#64) (s4.regs.get .rdx) = _
      rw [r14', BitVec.add_zero, x4]
    have t5 : TextLoaded e.link s5.mem := by
      rw [m5]; exact (textLoaded_store (h.tAr hr16 wr r (by omega) (by omega))).mpr co4.fr.text
    -- mov %Y, 8(%r14)
    have st6 := movStore_step s5 l5 Y .r14 0x8#64 4
    have p6 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member (J + 16) _ ok6 s5 rp5
      l5 t5 rfl rfl (by
        rw [accessOf_store s5 4 .r14 Y 0x8#64]
        intro acc hacc j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        subst hacc
        right; right
        apply allowed_wr
        simp only at hj ⊢
        rw [g5, r14', ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        have := wr (8 + j) (by omega)
        rw [← Nat.add_assoc] at this
        exact this) (by rw [g5, co4.fr.rsp]; exact ds)
    generalize hs6 : X86.step ⟨.mov .q (.mem {base := some .r14, disp := 0x8#64}) (.reg Y), 4⟩ s5 = s6 at p6 st6
    have l6 : s6.ms = none := by rw [st6]; exact l5
    have rp6 : s6.rip = pcOf dv e.link (J + 20) := by rw [st6]; show s5.rip + _ = _; rw [rp5, pcOf_next]
    have g6 : ∀ g, s6.regs.get g = s4.regs.get g := by intro g; rw [st6]; exact g5 g
    have m6 : s6.mem = (s4.mem.writeSize .q (nv r) (nv (xv - b))).writeSize .q (nv (r + 8)) (nv yv) := by
      rw [st6]; show s5.mem.writeSize .q (s5.regs.get .r14 + 0x8#64) (s5.regs.get Y) = _
      rw [g5, g5, r14', yv4, m5, ← BitVec.ofNat_add]
    obtain ⟨core6, cur6, lw6⟩ := h.store2 rs co4 g4.cur hw hr16 (by omega) hy64 wr inR m6 l6
      (by rw [st6]; show s5.flags.df = false; rw [st5]; exact co4.fr.df)
      (by rw [g6]) (by rw [g6]) (by rw [g6]) (by rw [g6])
    refine ⟨s6, 6, le_refl _, ⟨(g4.reach.append p5).append p6 |>.cast (by omega), core6, ?_, rp6⟩, ?_, ?_⟩
    · exact cur6
    · intro g hg
      rw [g6, rg4, Regs.get_set_ne _ _ _ _ (Ne.symm hg), rg3, Regs.get_set_ne _ _ _ _ (Ne.symm hg), ← hs2]
      show s1.regs.get g = _; rw [rg1]
    · intro c hc
      refine (lw6 c hc).trans ?_
      show s4.mem.readSize .q _ = s0.mem.readSize .q _
      rw [mm4, mm3]; show s2.mem.readSize .q _ = _; rw [← hs2]; show s1.mem.readSize .q _ = _; rw [mm1]
  · -- measure mode
    have hw0 : writes m a = false := by simpa using hw
    have hw0' : ctxWrite m a.ctx = 0 := by
      rcases h.write_cases with w0 | w1
      · exact w0
      · exact absurd ((writes_iff m a).mpr w1) hw
    have gj := h.jt g1 ok2 (J + 20) hT T (by rw [fz, hw0']; rfl)
    have gs := gj
    generalize hs2 : ({s1 with rip := pcOf dv e.link (J + 20)} : Cpu) = s2 at gs
    refine ⟨s2, 1 + 1, by omega, ⟨gs.reach, gs.core, CurAt.store_meas gs.cur hw0 _, gs.rip⟩, fun g _ => ?_, fun c _ => ?_⟩
    · rw [← hs2]; show s1.regs.get g = _; rw [rg1]
    · rw [← hs2]; show s1.mem.readSize .q _ = s0.mem.readSize .q _; rw [mm1]

end Setup

end Ssz.X86_64.ssz_decode_value
