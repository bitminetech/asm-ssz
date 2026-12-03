import SszProofs.RISCV64.ssz_subtree_root.PubCall

/-! `ssz_subtree_root`: copies of the leaf-loop blocks for the two-run proof: `pathSetupT`,
`turnLeafT`, `mergeHashT` (each call with its callee run and the pieces around it), `mergeEndT`,
each with the first 80 bytes of `level` it keeps. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (subtreeOwnBytes subtreeSlotAt subtreeNodeAt subtreeLeafWorkAt subtreeLeafWorkSize subtreeLeaves
  valueLevel leafRoot)
open Ssz.RISCV64 (localAt routineBase Event runCall)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn sameBytes_of_agree within_addr)
open Ssz.Proofs.Reference.CallSite (L0Agree)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (LeafSetup leafArgs levelLeaf_call Node HashSetup hashArgs hashPair_call)
open Ssz.Proofs.Reference.CallSite.Bounds (leafSteps)
open Ssz.Reference (Frontier leafLoop leafTurn mergeRun setSlot hashPair)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_subtree_root.Listed

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- Stores on the stack keep the first 80 bytes of `level`. -/
theorem lvl_keepW (ent : entry m a) (adm : Adm b e m a) {M : Memory} {W : List (Addr × Addr)}
    (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i)) :
    ∀ i < 80, (writes M W).read8 (addr (a.level + i)) = M.read8 (addr (a.level + i)) := by
  intro i hi
  have lF := (facts ent adm).lF
  have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by omega)
  exact writes_keep_stack hW (rd_notStack adm (Or.inr (Or.inl hw)))

/-- The setup's stores keep the first 80 bytes of `level` as at entry. -/
theorem lvl0 (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hlt : lo m a < cnt m a)
    {W2 : List (Addr × Addr)} (hW2 : ((L m a).mode = modePacked ∧ W2 = []) ∨ ((L m a).mode ≠ modePacked ∧ W2 = lwW m a))
    {M : Memory} (hM : M = writes e.cpu.mem (W1 e m a ++ W2)) :
    ∀ i < 80, M.read8 (addr (a.level + i)) = m (addr (a.level + i)) := by
  have F := facts ent adm
  obtain ⟨e1, e2, e3, e4, e5⟩ := lay ent
  have eS : sz m a = workSize m a.work := rfl
  have hL := rawL_eq ent
  have eL0 : (rawL a (dp m a) + 0x0 : Addr) = ofN (lw m a) := by rw [addZ, hL]
  have w2W : ∀ w ∈ W2, ∀ i < 8, (L m a).mode ≠ modePacked ∧ writable m a (w.1 + ofN i) ∧
      (w.1 + ofN i).toNat = lw m a + i := by
    intro w hw i hi
    rcases hW2 with ⟨_, h⟩ | ⟨hm, h⟩
    · subst h; exact absurd hw List.not_mem_nil
    · subst h
      rw [List.mem_singleton] at hw; subst hw
      show (L m a).mode ≠ modePacked ∧ writable m a (rawL a (dp m a) + 0x0 + ofN i) ∧ _
      rw [eL0]
      exact ⟨hm, lw_writable ent hlt hm hi⟩
  intro i hi
  have lF := F.lF
  have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by omega)
  have ns := rd_notStack adm (Or.inr (Or.inl hw))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, h13, -, -, -, -, h18, -⟩ := id ent
  have hpn : (addr (a.level + i)).toNat = a.level + i := toNat_of (by omega)
  rw [hM, Ssz.RISCV64.Mem.writes_append]
  rw [writes_read8_keep (fun w hw j hj he => by
    have h1 := (w2W w hw j hj).2.2
    have h2 := (w2W w hw j hj).1
    have h104 := lws_big ent hlt h2
    rw [← he, hpn] at h1
    unfold Apart levelSize at h12
    omega), writes_keep_stack (w1_stack adm hb) ns, adm.memory]

theorem pathSetupT (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hlt : lo m a < cnt m a) {s : CPU}
    (st : St Tr e.base e.cpu 0x143c (enterWrites e.cpu) (viewB e m a) s) :
    ∃ u A n, Seg e.base e.cpu.mem s 0 u 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 21 ∧
      AtL b e m a (leafLoop (leafF m a) (lo m a) (mm m a) 0 (Fm m a u.mem) (Hm m a u.mem)) 0 u ∧
      (∀ i < 80, u.mem.read8 (addr (a.level + i)) = m (addr (a.level + i))) := by
  obtain ⟨A1, n1, hn1, R1⟩ := capRun ent adm hlt
  obtain ⟨A2, R2⟩ := layA ent adm hb
  by_cases hp : (L m a).mode = modePacked
  · obtain ⟨A3, R3⟩ := layP ent adm hp
    have R := (R1.trans R2).trans R3
    obtain ⟨u, g, stu⟩ := R.1 adm.placed s st
    have M := memOk0 ent adm hb hlt (W2 := []) (Or.inl ⟨hp, rfl⟩) (by rw [stu.mem, List.append_nil]) stu.auth
    exact ⟨u, _, _, g, R.2, by omega, atL0 ent stu M,
      lvl0 ent adm hb hlt (W2 := []) (Or.inl ⟨hp, rfl⟩) (by rw [stu.mem, List.append_nil])⟩
  · obtain ⟨A3, R3⟩ := layN ent adm hb hlt hp
    have R := (R1.trans R2).trans R3
    obtain ⟨u, g, stu⟩ := R.1 adm.placed s st
    have M := memOk0 ent adm hb hlt (W2 := lwW m a) (Or.inr ⟨hp, rfl⟩) stu.mem stu.auth
    exact ⟨u, _, _, g, R.2, by omega, atL0 ent stu M, lvl0 ent adm hb hlt (W2 := lwW m a) (Or.inr ⟨hp, rfl⟩) stu.mem⟩


theorem turnLeafT (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    (eqL : LeafEq b m a) {r0 : Frontier × ByteArray} {k : Nat} {u : CPU} (h : AtL b e m a r0 k u)
    (hkm : k < mm m a) :
    ∃ (s out v : CPU) (ec : Env) (trace : List Event) (A1 : List Access) (n1 : Nat) (A3 : List Access) (n3 : Nat),
      s.pc = e.base + ofN 0x14c4 ∧ MemOk b e m a s.mem ∧ s.mem = writes u.mem [(sp1 e + 0x0, ofN (lo m a) + ofN k)] ∧
      (∀ i < 80, s.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i))) ∧ ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      Admissible Image.ssz_level_leaf (Leaf.args (leafArgs m a (sp1 e).toNat)) (b - 128)
        (Ssz.Contract.LevelLeaf.spec.readable (fun p => s.mem.read8 p) (leafArgs m a (sp1 e).toNat))
        (Ssz.Contract.LevelLeaf.spec.writable (fun p => s.mem.read8 p) (leafArgs m a (sp1 e).toNat)) ec
        (fun p => s.mem.read8 p) ∧
      Ssz.Contract.LevelLeaf.entry (fun p => s.mem.read8 p) (leafArgs m a (sp1 e).toNat) ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      (∀ i < 64, out.mem.read8 (addr (a.level + i)) = s.mem.read8 (addr (a.level + i))) ∧
      Ssz.Contract.LevelLeaf.result (fun p => s.mem.read8 p) (leafArgs m a (sp1 e).toNat) (out.reg 10).toNat
        (fun p => out.mem.read8 p) ∧ (∀ i < 80, v.mem.read8 (addr (a.level + i)) = out.mem.read8 (addr (a.level + i))) ∧
      Seg e.base e.cpu.mem u 0 s 0 A1 n1 [] ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName e.base (routineBase e.base Image.ssz_level_leaf) :: Machine.calls e.base trace) ∧
      Seg e.base e.cpu.mem out 0 v 0 A3 n3 [] ∧ AtM b e m a r0 k 0 (Fm m a u.mem) v := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  obtain ⟨A1, R1⟩ := toLeafCall adm (by omega) hkm h.mem (mm_lt ent)
  have st0 : St Tr e.base u 0x14b0 [] (regsOf (cv e m a ++ [(24, ofN k)])) u := stOf h.pc (cvk_holds h.regs h.k24)
  obtain ⟨s, g1, st⟩ := R1.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have Ms : MemOk b e m a s.mem := by
    have au := LocalCallL.Auth.trans h.mem.auth st.auth
    rw [st.mem] at au ⊢
    exact memOk_loc ent hlt adm (by omega) h.mem 0x0 (by decide) (by decide) (by decide) _ au
  have st' : St Tr e.base u 0x14c4 [(sp1 e + 0x0, ofN (lo m a) + ofN k)]
      (regsOf (cv e m a ++ [(24, ofN k), (10, ofN a.ctx), (11, ofN a.level), (12, sp1 e), (13, ofN (lw m a)),
        (14, ofN (hN m a))])) s := st
  have R9s := Regs9.ofSt st' rfl rfl h.regs
  have idx : s.mem.read64 (sp1 e + 0x0) = ofN (lo m a + k) := by
    rw [st.mem, BitVec.ofNat_add]
    exact Ssz.RISCV64.Mem.writes_read64_at u.mem [] [] _ _ (fun w hw => absurd hw List.not_mem_nil)
  obtain ⟨out, ec, trace, heb, hsp, admc, hE, hrun, g2, lv64, hres, P, hroot⟩ := leafCallT ent adm (by omega) eqL st.pc R9s Ms hkm
    (st'.known 10 _ rfl) (st'.known 11 _ rfl) (st'.known 12 _ rfl) (st'.known 13 _ rfl) (st'.known 14 _ rfl) idx
  have k24 : out.reg 24 = ofN k := (P.saved 24 (by decide)).trans (st'.known 24 _ rfl)
  have st1 : St Tr e.base out 0x14c8 [] (regsOf (cv e m a ++ [(24, ofN k)])) out :=
    stOf (pc4 P.pc st.pc) (cvk_holds P.regs k24)
  have B2 : RQ Tr e.base out (Q b e m a) 0x14c8 [] (regsOf (cv e m a ++ [(24, ofN k)])) 0x14ca
      [(sp1 e + 0x18, 0)] (regsOf (cv e m a ++ [(24, ofN k)])) _ 1 :=
    q2 hf (storeZ at_b8 (by imgS) (by decide) rfl (loc_al spA big 0x18 (by decide) (by decide))
      (loc_perm adm (by omega) P.mem.auth 0x18 (by decide)).2) (loc_q adm (by omega) 0x18 (by decide)).2
  obtain ⟨v, g3, stv⟩ := B2.1 (placed_of_chg adm P.mem.auth P.mem.chg) out st1
  have Mv : MemOk b e m a v.mem := by
    have au := LocalCallL.Auth.trans P.mem.auth stv.auth
    rw [stv.mem] at au ⊢
    exact memOk_loc ent hlt adm (by omega) P.mem 0x18 (by decide) (by decide) (by decide) _ au
  have hFv : Fm m a v.mem = Fm m a u.mem := by
    rw [stv.mem, Fm_keepS ent adm (locW adm (by omega) 0x18 0 (by decide)), Fm_congr P.front, st.mem,
      Fm_keepS ent adm (locW adm (by omega) 0x0 _ (by decide))]
  have hHv : Hm m a v.mem = leafF m a (lo m a + k) := by
    rw [stv.mem, Hm_keepS ent adm (locW adm (by omega) 0x18 0 (by decide))]
    exact hroot
  refine ⟨s, out, v, ec, trace, _, _, _, _, st.pc, Ms, st'.mem, ?_, heb, hsp, admc, hE, hrun, lv64, hres, ?_,
    Seg.lift h.mem.auth g1, g2, Seg.lift P.mem.auth g3,
    ⟨stv.pc, Regs9.ofSt stv rfl rfl P.regs, stv.known 24 _ rfl, Mv, hkm, ?_, by rw [Nat.pow_zero, Nat.mod_one], hFv, by rw [hHv], ?_⟩⟩
  · intro i hi; rw [st.mem]; exact lvl_keepW ent adm (locW adm (by omega) 0x0 _ (by decide)) i hi
  · intro i hi; rw [stv.mem]; exact lvl_keepW ent adm (locW adm (by omega) 0x18 _ (by decide)) i hi
  · rw [stv.mem]
    exact Ssz.RISCV64.Mem.writes_read64_at out.mem [] [] _ _ (fun w hw => absurd hw List.not_mem_nil)
  · have hi := h.inv
    rw [leafLoop, if_pos hkm] at hi
    exact hi


theorem mergeHashT (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {r0 : Frontier × ByteArray} {k j : Nat} {Fk : Frontier} {u : CPU} (h : AtM b e m a r0 k j Fk u)
    (hbit : k / 2 ^ j % 2 = 1) :
    ∃ (s out v : CPU) (ec : Env) (trace : List Event) (A1 : List Access) (n1 : Nat) (A3 : List Access) (n3 : Nat),
      s.pc = e.base + ofN 0x14e6 ∧ ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      ssz_hash_pair.Adm ec (fun p => s.mem.read8 p) (hashArgs m a (fr a j) (hN m a)) ∧
      Ssz.Contract.HashPair.entry (fun p => s.mem.read8 p) (hashArgs m a (fr a j) (hN m a)) ∧
      Ssz.Contract.HashPair.sha (fun p => s.mem.read8 p) (hashArgs m a (fr a j) (hN m a)) = ctxSha m a.ctx ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧ (∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i))) ∧
      Seg e.base e.cpu.mem u 0 s 0 A1 n1 [] ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) :: Machine.calls e.base trace) ∧
      Seg e.base e.cpu.mem out 0 v 0 A3 n3 [] ∧ j < 64 ∧ AtM b e m a r0 k (j + 1) Fk v := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have hk : k < 2 ^ 64 := by have := mm_lt ent; have := h.hk; omega
  have hj64 := bit_j_lt hk hbit
  have hjd := jle ent h.hj h.hk
  obtain ⟨A1, R1⟩ := mergeTest (k := k) adm (by omega) h.mem h.jslot
  obtain ⟨A2, R2⟩ := toMergeCall (e := e) (m := m) (a := a) (u := u) (b := b) (by omega) hk hj64 hbit
  have R := R1.trans R2
  have st0 : St Tr e.base u 0x14ca [] (regsOf (cv e m a ++ [(24, ofN k)])) u := stOf h.pc (cvk_holds h.regs h.k24)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have st' : St Tr e.base u 0x14e6 [] (regsOf (cv e m a ++ [(24, ofN k), (10, ofN a.ctx),
      (11, ofN (a.work + 8) + ofN j <<< (5 : BitVec 6).toNat), (12, ofN (hN m a)), (13, ofN (hN m a))])) s := st
  have hsm : s.mem = u.mem := st.mem
  have Ms : MemOk b e m a s.mem := by rw [hsm]; exact h.mem
  have R9s := Regs9.ofSt st' rfl rfl h.regs
  have r11 : s.reg 11 = ofN (fr a j) := by
    have e1 : fr a j = a.work + 8 + 32 * j := rfl
    have eS : sz m a = workSize m a.work := rfl
    rw [e1, st'.known 11 _ rfl, shl5 (by omega), add_ofN (by have := fr_in ent hjd; have := (lay ent).2.2.2.2; omega)]
  obtain ⟨out, ec, trace, heb, hsp, admc, hE, hsha, hrun, g3, lv80, P, hroot⟩ := hashCallT ent adm hb hlt st.pc at_d6 (by imgS) (by decide)
    (by decide) R9s Ms (left := fr a j) (right := hN m a) (Or.inl ⟨j, hjd, rfl⟩) (Or.inr (Or.inl rfl))
    (st'.known 10 _ rfl) r11 (st'.known 12 _ rfl) (st'.known 13 _ rfl)
  have k24 : out.reg 24 = ofN k := (P.saved 24 (by decide)).trans (st'.known 24 _ rfl)
  have st1 : St Tr e.base out 0x14ea [] (regsOf (cv e m a ++ [(24, ofN k)])) out :=
    stOf (pc4 P.pc st.pc) (cvk_holds P.regs k24)
  have jo : out.mem.read64 (sp1 e + 0x18) = ofN j := by
    rw [← h.jslot, ← hsm]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => P.frame _ (loc_frame big 0x18 (by decide) hi))
  have B : RQ Tr e.base out (Q b e m a) 0x14ea [] (regsOf (cv e m a ++ [(24, ofN k)])) 0x14ec []
      (Function.update (regsOf (cv e m a ++ [(24, ofN k)])) 6 (some (ofN j)))
      [.fetch (e.base + ofN 0x14ea) 2, .read (sp1 e + 0x18) .double] 1 :=
    q2 hf (load at_da (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x18 (by decide) (by decide))
      (loc_perm adm (by omega) P.mem.auth 0x18 (by decide)).1 jo) (loc_q adm (by omega) 0x18 (by decide)).1
  have C := ((B.trans (q1 hf (addiR at_dc (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (store at_de (by imgS) (by decide) rfl rfl (loc_al spA big 0x18 (by decide) (by decide))
      (loc_perm adm (by omega) P.mem.auth 0x18 (by decide)).2) (loc_q adm (by omega) 0x18 (by decide)).2)).trans
    (q1 hf (jumpR at_e0 (by imgS) (by decide) (T := 0x14ca) (by decide)))
  obtain ⟨v, g4, stv⟩ := C.1 (placed_of_chg adm P.mem.auth P.mem.chg) out st1
  have stv' : St Tr e.base out 0x14ca [(sp1 e + 0x18, ofN j + 0x1)] _ v := stv
  have Mv : MemOk b e m a v.mem := by
    have au := LocalCallL.Auth.trans P.mem.auth stv'.auth
    rw [stv'.mem] at au ⊢
    exact memOk_loc ent hlt adm (by omega) P.mem 0x18 (by decide) (by decide) (by decide) _ au
  have hFv : Fm m a v.mem = Fk := by
    rw [stv'.mem, Fm_keepS ent adm (locW adm (by omega) 0x18 _ (by decide)), Fm_congr P.front, hsm, h.front]
  have hHv : Hm m a v.mem = hashPair (Fk j) (Hm m a u.mem) := by
    rw [stv'.mem, Hm_keepS ent adm (locW adm (by omega) 0x18 _ (by decide))]
    show rootAt _ (hN m a) = _
    rw [hroot, ← h.front, hsm]
    unfold Fm; rw [if_pos hjd]; rfl
  have hR : Regs9 e m a v := ⟨stv'.known 2 _ rfl, (stv'.frame 8 rfl).trans P.regs.r8,
    (stv'.frame 27 rfl).trans P.regs.r27, stv'.known 9 _ rfl, stv'.known 18 _ rfl, stv'.known 19 _ rfl,
    stv'.known 20 _ rfl, stv'.known 21 _ rfl, stv'.known 22 _ rfl, stv'.known 23 _ rfl, stv'.known 25 _ rfl,
    stv'.known 26 _ rfl⟩
  refine ⟨s, out, v, ec, trace, _, _, _, _, st.pc, heb, hsp, admc, hE, hsha, hrun, ?_, Seg.lift h.mem.auth g1, g3,
    Seg.lift P.mem.auth g4, hj64, ⟨stv'.pc, hR, ?_, Mv, h.hk, ?_, ?_, hFv, ?_, h.turn⟩⟩
  · intro i hi
    rw [stv'.mem, lvl_keepW ent adm (locW adm (by omega) 0x18 _ (by decide)) i hi, lv80 i hi, hsm]
  · exact (stv'.known 24 _ rfl)
  · rw [stv'.mem]
    exact (Ssz.RISCV64.Mem.writes_read64_at out.mem [] [] _ _ (fun w hw => absurd hw List.not_mem_nil)).trans
      (by rw [BitVec.ofNat_add]; rfl)
  · exact Ssz.Proofs.Reference.SubtreeArith.low_step k j h.hj hbit
  · rw [hHv, ← h.inv]
    conv => rhs; rw [mergeRun]
    rw [dif_pos ((testBit_iff k j).mpr hbit)]


theorem mergeEndT (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hlt : lo m a < cnt m a)
    {r0 : Frontier × ByteArray} {k j : Nat} {Fk : Frontier} {u : CPU} (h : AtM b e m a r0 k j Fk u)
    (hbit : k / 2 ^ j % 2 = 0) :
    ∃ v A n, Seg e.base e.cpu.mem u 0 v 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 17 ∧ AtL b e m a r0 (k + 1) v ∧ (∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i))) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have hmm := mm_lt ent
  have hk : k < 2 ^ 64 := by have := h.hk; omega
  have hj64 : j < 64 := j_lt64 h.hj (by have := h.hk; omega)
  have hjd := jle ent h.hj h.hk
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  have e1 : fr a j = a.work + 8 + 32 * j := rfl
  obtain ⟨A1, R1⟩ := mergeTest (k := k) adm hb h.mem h.jslot
  obtain ⟨A2, R2⟩ := toStore ent adm hb h.mem h.jslot hk hj64 hjd hbit
  have R := R1.trans R2
  have st0 : St Tr e.base u 0x14ca [] (regsOf (cv e m a ++ [(24, ofN k)])) u := stOf h.pc (cvk_holds h.regs h.k24)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hsm : s.mem = u.mem := st.mem
  have R9s : Regs9 e m a s := Regs9.ofSt' st (by unfold viewS cv; wkr) rfl rfl h.regs
  have r6 : s.reg 6 = ofN (fr a j) := (st.known 6 _ rfl).trans (frv ent hjd)
  have hN8 : hN m a % 8 = 0 := by have := (facts ent adm).w8; omega
  obtain ⟨t, A3, g3, q3, tpc, treg, tau, tchg, tkeep, troot⟩ := copyStep adm st.pc (by imgS) (by decide)
    (src := 26) (dst := 6) (by decide) (by decide) at_e8 at_ec at_f0 at_f4 at_f8 at_fc at_100 at_104 R9s.s10 r6
    (by omega) (by omega) hN8 (by have := (facts ent adm).w8; omega) (Or.inr (by omega))
    (fun p hp => Or.inr (inWork ent (hN_in ent).1 (hN_in ent).2 hp))
    (fun p hp => inWork ent (fr_in ent hjd).1 (fr_in ent hjd).2 hp)
    (LocalCallL.Auth.trans h.mem.auth st.auth) (by rw [hsm]; exact h.mem.chg)
  have R9t := Regs9.copy R9s treg
  have k24t : t.reg 24 = ofN k := (treg 24 (by decide) (by decide)).trans (st.known 24 _ rfl)
  have st1 : St Tr e.base t (0x14f8 + 32) [] (regsOf (cv e m a ++ [(24, ofN k)])) t := stOf tpc (cvk_holds R9t k24t)
  have B : RQ Tr e.base t (Q b e m a) (0x14f8 + 32) [] (regsOf (cv e m a ++ [(24, ofN k)])) (0x14f8 + 32 + 2) []
      (Function.update (regsOf (cv e m a ++ [(24, ofN k)])) 24 (some (ofN k + 0x1)))
      [.fetch (e.base + ofN (0x14f8 + 32)) 2] 1 :=
    q1 hf (addiR at_108 (by imgS) (by decide) rfl (by decide) rfl)
  have C := B.trans
    (q1 hf (jumpR at_10a (by imgS) (by decide) (T := 0x14b0) (by decide)))
  have hpl := placed_of_chg adm tau tchg
  obtain ⟨v, g4, stv⟩ := C.1 hpl t st1
  have hvm : v.mem = t.mem := stv.mem
  have hFv : Fm m a v.mem = setSlot Fk j (Hm m a u.mem) := by
    rw [hvm, ← h.front]
    apply Fm_set hjd
    · rw [troot, hsm]; rfl
    · intro i hi hij
      apply Ssz.Proofs.Reference.Frame.rootAt_same
      intro q hq
      have ei : fr a i = a.work + 8 + 32 * i := rfl
      show t.mem.read8 _ = u.mem.read8 _
      rw [tkeep _ (fun hw => by
        have hp : (addr (fr a i + q)).toNat = fr a i + q := toNat_of (by have := (fr_in ent hi).2; omega)
        unfold Within at hw; rw [hp] at hw
        rcases Nat.lt_or_gt_of_ne hij with hl | hl <;> omega), hsm]
  have hHv : Hm m a v.mem = Hm m a u.mem := by
    rw [hvm]
    apply Ssz.Proofs.Reference.Frame.rootAt_same
    intro q hq
    show t.mem.read8 _ = u.mem.read8 _
    rw [tkeep _ (fun hw => by
      have hp : (addr (hN m a + q)).toNat = hN m a + q := toNat_of (by omega)
      unfold Within at hw; rw [hp] at hw; omega), hsm]
  refine ⟨v, _, _, (Seg.lift h.mem.auth g1).trans (g3.trans (Seg.lift tau g4)), ?_, by omega,
    ⟨stv.pc, Regs9.ofSt' stv (by unfold cv; wkr) rfl rfl R9t, ?_, ?_, h.hk, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact R.2 x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact q3 x hx
      · exact C.2 x hx
  · rw [stv.known 24 _ rfl, BitVec.ofNat_add]; rfl
  · have au : Auth e.cpu.mem v.mem := by rw [hvm]; exact tau
    exact memOk_fr ent hlt adm hb h.mem hjd au (by rw [hvm]; exact tchg)
      (fun p hp => by rw [hvm, tkeep p hp, hsm])
  · have ht := h.turn
    have hm0 : mergeRun Fk k 0 (leafF m a (lo m a + k)) = (j, Hm m a u.mem) := by
      rw [← h.inv, mergeRun, dif_neg (by rw [testBit_iff]; omega)]
    unfold leafTurn at ht
    simp only [hm0] at ht
    rw [hFv, hHv]
    exact ht

  · intro i hi
    have lF := (facts ent adm).lF
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -⟩ := id ent
    have hfr := fr_in ent hjd
    have hp : (addr (a.level + i)).toNat = a.level + i := toNat_of (by omega)
    rw [hvm, tkeep _ (fun hw => by unfold Within at hw; rw [hp] at hw; unfold Apart levelSize at h12; omega), hsm]

end

end Ssz.RISCV64.ssz_subtree_root
