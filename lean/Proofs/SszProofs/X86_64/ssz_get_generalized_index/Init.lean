import SszProofs.X86_64.ssz_get_generalized_index.Exit

/-! ENTER and the set-up of the locals and loop registers (offsets 0 to 73), up to
label 1 with step 0 and the walk's start state. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

/-- The six pushes of ENTER write these slots. -/
def enterAcc (r : Nat) : List DataAccess :=
  [wr (r - 8), wr (r - 16), wr (r - 24), wr (r - 32), wr (r - 40), wr (r - 48)]

/-- The accesses of the set-up block. -/
def initAcc (x t p : Nat) : List DataAccess :=
  [wr x, rd (t + 8), rd (t + 24), rd (t + 40), rd (p + 8), rd (p + 16), wr (x + 16)]

/-- The walk's start state. -/
def st0 (D : Descriptor) : GState := ⟨D.root, 1, false, false⟩

theorem i1_l : listed gi 14 [st .rsp .rdx 0 4] = true := by decide +kernel
theorem i2_l : listed gi 18 [ld .r12 .rdi 8 4] = true := by decide +kernel
theorem i3_l : listed gi 22 [addR .r12 .rdi] = true := by decide +kernel
theorem i4_l : listed gi 25 [ld .r13 .rdi 0x18 4] = true := by decide +kernel
theorem i5_l : listed gi 29 [addR .r13 .rdi] = true := by decide +kernel
theorem i6_l : listed gi 32 [ld .r14 .rdi 0x28 4] = true := by decide +kernel
theorem i7_l : listed gi 36 [imul72 .r14] = true := by decide +kernel
theorem i8_l : listed gi 40 [addR .r14 .r12] = true := by decide +kernel
theorem i9_l : listed gi 43 [ld .r15 .rsi 8 4] = true := by decide +kernel
theorem i10_l : listed gi 47 [addR .r15 .rsi] = true := by decide +kernel
theorem i11_l : listed gi 50 [ld .rbx .rsi 0x10 4] = true := by decide +kernel
theorem i12_l : listed gi 54 [⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩] = true := by decide +kernel
theorem i13_l : listed gi 56 [movD .r8 1 6] = true := by decide +kernel
theorem i14_l : listed gi 62 [⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩] = true := by decide +kernel
theorem i15_l : listed gi 65 [sti .rsp 0x10 0 9] = true := by decide +kernel

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem seg_enter :
    ∃ tr T, Piece e e.cpu T tr (enterAcc (e.cpu.regs.get .rsp).toNat) 7 ∧ T.ms = none ∧ T.rip = pcAt e.link 14 ∧
      T.regs.get .rsp = nv (sp e) ∧ (∀ g, g ≠ .rsp → T.regs.get g = e.cpu.regs.get g) ∧
      T.mem = pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu := by
  have room := h.room
  have live := h.adm.live
  have text := h.adm.loaded.text
  have rs : ∀ k, k ≤ 88 → e.cpu.regs.get .rsp - BitVec.ofNat 64 k = nv ((e.cpu.regs.get .rsp).toNat - k) :=
    fun k hk => h.rsp_sub k hk
  obtain ⟨l0, p0, r0, g0, m0⟩ := enter_final e.cpu live 0x28 4
  obtain ⟨tr, run, eq⟩ := block_run e.link 0 (enterCode 0x28 4) enter_listed e.cpu
    (by rw [h.adm.pc]; simp [pcAt]) (enter_straight e.cpu live 0x28 4 e.link text (fun d lo hi => by
      have := (e.cpu.regs.get .rsp).isLt
      rw [show e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) by
        rw [← rs d.toNat (by omega)]; simp]
      exact h.textApart_stack _ (by omega) (by omega)))
  refine ⟨tr, _, ⟨run, ?_, ?_, ?_, ?_⟩, l0, ?_, ?_, g0, m0⟩
  · rw [eq, enter_access e.cpu live, show (8 : Val) = BitVec.ofNat 64 8 from rfl,
      show (16 : Val) = BitVec.ofNat 64 16 from rfl, show (24 : Val) = BitVec.ofNat 64 24 from rfl,
      show (32 : Val) = BitVec.ofNat 64 32 from rfl, show (40 : Val) = BitVec.ofNat 64 40 from rfl,
      show (48 : Val) = BitVec.ofNat 64 48 from rfl, rs 8 (by omega), rs 16 (by omega), rs 24 (by omega),
      rs 32 (by omega), rs 40 (by omega), rs 48 (by omega)]
    rfl
  · rw [← List.length_map (f := Prod.snd), eq]; rfl
  · intro x hx; apply enter_plain 0x28 4; rw [← eq]; exact List.mem_map_of_mem hx
  · intro x hx
    rw [eq] at hx
    have hm := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [enter_rsp e.cpu live] at hm
    have dep : ∀ d : Val, d.toNat ≤ 88 → (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - d)).toNat ≤ 96 := by
      intro d hk
      have := (e.cpu.regs.get .rsp).isLt
      rw [show e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) by
        rw [← rs d.toNat hk]; simp]
      rw [BitVec.toNat_sub, BitVec.toNat_add, nv_toNat (by omega), show (8 : Val).toNat = 8 from rfl]
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0]
    · bv_omega
    all_goals exact dep _ (by simp)
  · rw [p0, h.adm.pc]; exact pc_next e.link 0 14
  · rw [r0, BitVec.sub_sub, show (48 : Val) + 0x28 = BitVec.ofNat 64 88 from rfl, rs 88 (by omega)]

/-- Offsets 14 to 73: the locals and the loop registers, to label 1 with step 0. -/
theorem seg_init {T : Cpu} (live : T.ms = none) (pc : T.rip = pcAt e.link 14) (rsp : T.regs.get .rsp = nv (sp e))
    (others : ∀ g, g ≠ .rsp → T.regs.get g = e.cpu.regs.get g)
    (mem : T.mem = pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu) :
    ∃ tr t, Piece e T t tr (initAcc (sp e) a.type a.path) 15 ∧ Head e m a 0 (st0 (dOf m a)) t := by
  have room := h.room
  have rm := room.1
  have lay := h.layout
  have dvs := h.dfits
  have hh := h.header
  unfold PathHeader at hh
  unfold descFixed at lay
  have rdi : T.regs.get .rdi = nv a.type := by rw [others _ (by decide), h.rdi]
  have rsi : T.regs.get .rsi = nv a.path := by rw [others _ (by decide), h.rsi]
  have rdx : T.regs.get .rdx = nv a.gindex := by rw [others _ (by decide), h.rdx]
  have k0 : Keep e T.mem := by rw [mem]; exact h.keep_push
  have tx : ∀ M, Keep e M → TextLoaded e.link M := fun M k => h.keep_text k
  have a0 : T.regs.get .rsp + 0 = nv (sp e) := by rw [rsp, add0]
  -- 1
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e rm 14 _ i1_l T pc live (tx _ k0) rsp rfl rfl
    T.regs (T.mem.writeSize .q (nv (sp e)) (nv a.gindex)) (by rw [st, movStore_step T live])
    (by rw [st, movStore_step T live, a0, rdx]) (by rw [st, movStore_step T live]) (by rw [st, movStore_step T live]; exact live)
  rw [st, accessOf_store, a0] at p1
  have k1 : Keep e u1.mem := by rw [m1]; exact h.keep_store k0 _ (by simp only [sp]; omega) (by simp only [sp]; omega) _
  have sp1 : u1.regs.get .rsp = nv (sp e) := by rw [g1, rsp]
  -- loads from the descriptor and the path header
  have dl : ∀ (u : Cpu) (off : Nat), Keep e u.mem → off ≤ 40 → u.regs.get .rdi = nv a.type →
      u.mem.readSize .q (u.regs.get .rdi + BitVec.ofNat 64 off) = nv (u64At m (a.type + off)) := by
    intro u off k ho hr
    rw [hr]; unfold nv; rw [← BitVec.ofNat_add]
    exact h.desc_u64 k _ (by omega) (by omega)
  have pl : ∀ (u : Cpu) (off : Nat), Keep e u.mem → off ≤ 16 → u.regs.get .rsi = nv a.path →
      u.mem.readSize .q (u.regs.get .rsi + BitVec.ofNat 64 off) = nv (u64At m (a.path + off)) := by
    intro u off k ho hr
    rw [hr]; unfold nv; rw [← BitVec.ofNat_add]
    exact h.path_u64 k _ (by omega) (by omega)
  -- 2, 3
  have no : (dOf m a).nodesOffset = u64At m (a.type + 8) := rfl
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e rm 18 _ i2_l u1 rp1 l1 (tx _ k1) sp1 rfl rfl
    (u1.regs.set .r12 (nv (u64At m (a.type + 8)))) u1.mem
    (by rw [ld, movLoad_step u1 l1, show (8 : Val) = BitVec.ofNat 64 8 from rfl,
      dl u1 8 k1 (by omega) (by rw [g1, rdi])])
    (by rw [ld, movLoad_step u1 l1]) (by rw [ld, movLoad_step u1 l1]) (by rw [ld, movLoad_step u1 l1]; exact l1)
  rw [ld, accessOf_load, g1, rdi, ofNat_add_lit] at p2
  have k2 : Keep e u2.mem := by rw [m2]; exact k1
  have sp2 : u2.regs.get .rsp = nv (sp e) := by rw [g2, Regs.get_set_ne _ _ _ _ (by decide), sp1]
  have v3 : nv (u64At m (a.type + 8)) + nv a.type = nv (nodesBase m a) := by
    unfold nv nodesBase; rw [← BitVec.ofNat_add, no, Nat.add_comm]
  have r12_2 : u2.regs.get .r12 = nv (u64At m (a.type + 8)) := by rw [g2, Regs.get_set_same]
  have rdi2 : u2.regs.get .rdi = nv a.type := by rw [g2, Regs.get_set_ne _ _ _ _ (by decide), g1, rdi]
  obtain ⟨tr3, u3, p3, g3, m3, rp3, l3⟩ := one_step e rm 22 _ i3_l u2 rp2 l2 (tx _ k2) sp2
    rfl rfl (u2.regs.set .r12 (nv (nodesBase m a))) u2.mem
    (by rw [addR, addRR_step u2 l2, r12_2, rdi2, v3])
    (by rw [addR, addRR_step u2 l2]) (by rw [addR, addRR_step u2 l2]) (by rw [addR, addRR_step u2 l2]; exact l2)
  rw [addR, accessOf_binRegReg] at p3
  have k3 : Keep e u3.mem := by rw [m3]; exact k2
  -- 4, 5
  have fo : (dOf m a).fieldsOffset = u64At m (a.type + 24) := rfl
  obtain ⟨tr4, u4, p4, g4, m4, rp4, l4⟩ := one_step e rm 25 _ i4_l u3 rp3 l3 (tx _ k3) (by simp (config := {decide := true}) only [g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    (u3.regs.set .r13 (nv (u64At m (a.type + 24)))) u3.mem
    (by rw [ld, movLoad_step u3 l3, show (0x18 : Val) = BitVec.ofNat 64 24 from rfl,
      dl u3 24 k3 (by omega) (by simp (config := {decide := true}) only [g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp])])
    (by rw [ld, movLoad_step u3 l3]) (by rw [ld, movLoad_step u3 l3]) (by rw [ld, movLoad_step u3 l3]; exact l3)
  rw [ld, accessOf_load, show u3.regs.get .rdi = nv a.type by simp (config := {decide := true}) only [g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp], ofNat_add_lit] at p4
  have k4 : Keep e u4.mem := by rw [m4]; exact k3
  have v5 : nv (u64At m (a.type + 24)) + nv a.type = nv (fieldsBase m a) := by
    unfold nv fieldsBase; rw [← BitVec.ofNat_add, fo, Nat.add_comm]
  obtain ⟨tr5, u5, p5, g5, m5, rp5, l5⟩ := one_step e rm 29 _ i5_l u4 rp4 l4 (tx _ k4) (by simp (config := {decide := true}) only [g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    (u4.regs.set .r13 (nv (fieldsBase m a))) u4.mem
    (by rw [addR, addRR_step u4 l4, show u4.regs.get .r13 = nv (u64At m (a.type + 24)) by simp (config := {decide := true}) only [g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp],
      show u4.regs.get .rdi = nv a.type by simp (config := {decide := true}) only [g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp], v5])
    (by rw [addR, addRR_step u4 l4]) (by rw [addR, addRR_step u4 l4]) (by rw [addR, addRR_step u4 l4]; exact l4)
  rw [addR, accessOf_binRegReg] at p5
  have k5 : Keep e u5.mem := by rw [m5]; exact k4
  -- 6, 7, 8
  have ro : (dOf m a).root = u64At m (a.type + 40) := rfl
  obtain ⟨tr6, u6, p6, g6, m6, rp6, l6⟩ := one_step e rm 32 _ i6_l u5 rp5 l5 (tx _ k5) (by simp (config := {decide := true}) only [g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    (u5.regs.set .r14 (nv (u64At m (a.type + 40)))) u5.mem
    (by rw [ld, movLoad_step u5 l5, show (0x28 : Val) = BitVec.ofNat 64 40 from rfl,
      dl u5 40 k5 (by omega) (by simp (config := {decide := true}) only [g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp])])
    (by rw [ld, movLoad_step u5 l5]) (by rw [ld, movLoad_step u5 l5]) (by rw [ld, movLoad_step u5 l5]; exact l5)
  rw [ld, accessOf_load, show u5.regs.get .rdi = nv a.type by simp (config := {decide := true}) only [g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp], ofNat_add_lit] at p6
  have k6 : Keep e u6.mem := by rw [m6]; exact k5
  obtain ⟨tr7, u7, p7, g7, m7, rp7, l7⟩ := one_step e rm 36 _ i7_l u6 rp6 l6 (tx _ k6) (by simp (config := {decide := true}) only [g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    (u6.regs.set .r14 (nv (u64At m (a.type + 40)) * 0x48)) u6.mem
    (by rw [imul72, imulRI_step u6 l6, imul_eq, show u6.regs.get .r14 = nv (u64At m (a.type + 40)) by simp (config := {decide := true}) only [g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]])
    (by rw [imul72, imulRI_step u6 l6]) (by rw [imul72, imulRI_step u6 l6]) (by rw [imul72, imulRI_step u6 l6]; exact l6)
  rw [imul72, acc_imulRI] at p7
  have k7 : Keep e u7.mem := by rw [m7]; exact k6
  obtain ⟨tr8, u8, p8, g8, m8, rp8, l8⟩ := one_step e rm 40 _ i8_l u7 rp7 l7 (tx _ k7) (by simp (config := {decide := true}) only [g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    (u7.regs.set .r14 (nv ((dOf m a).nodeAddr (dOf m a).root))) u7.mem
    (by rw [addR, addRR_step u7 l7, show u7.regs.get .r14 = nv (u64At m (a.type + 40)) * 0x48 by simp (config := {decide := true}) only [g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp],
      show u7.regs.get .r12 = nv (nodesBase m a) by simp (config := {decide := true}) only [g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp], nodeAddr_mul, nodeAddr_eq, ro])
    (by rw [addR, addRR_step u7 l7]) (by rw [addR, addRR_step u7 l7]) (by rw [addR, addRR_step u7 l7]; exact l7)
  rw [addR, accessOf_binRegReg] at p8
  have k8 : Keep e u8.mem := by rw [m8]; exact k7
  -- 9, 10, 11
  obtain ⟨tr9, u9, p9, g9, m9, rp9, l9⟩ := one_step e rm 43 _ i9_l u8 rp8 l8 (tx _ k8) (by simp (config := {decide := true}) only [g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    (u8.regs.set .r15 (nv (pathOffset m a.path))) u8.mem
    (by rw [ld, movLoad_step u8 l8, show (8 : Val) = BitVec.ofNat 64 8 from rfl,
      pl u8 8 k8 (by omega) (by simp (config := {decide := true}) only [g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp])]; rfl)
    (by rw [ld, movLoad_step u8 l8]) (by rw [ld, movLoad_step u8 l8]) (by rw [ld, movLoad_step u8 l8]; exact l8)
  rw [ld, accessOf_load, show u8.regs.get .rsi = nv a.path by simp (config := {decide := true}) only [g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp], ofNat_add_lit] at p9
  have k9 : Keep e u9.mem := by rw [m9]; exact k8
  obtain ⟨tr10, u10, p10, g10, m10, rp10, l10⟩ := one_step e rm 47 _ i10_l u9 rp9 l9 (tx _ k9) (by simp (config := {decide := true}) only [g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    (u9.regs.set .r15 (nv (stepsBase m a))) u9.mem
    (by rw [addR, addRR_step u9 l9, show u9.regs.get .r15 = nv (pathOffset m a.path) by simp (config := {decide := true}) only [g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp],
      show u9.regs.get .rsi = nv a.path by simp (config := {decide := true}) only [g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp], stepsBase, Nat.add_comm a.path]; unfold nv; rw [BitVec.ofNat_add])
    (by rw [addR, addRR_step u9 l9]) (by rw [addR, addRR_step u9 l9]) (by rw [addR, addRR_step u9 l9]; exact l9)
  rw [addR, accessOf_binRegReg] at p10
  have k10 : Keep e u10.mem := by rw [m10]; exact k9
  obtain ⟨tr11, u11, p11, g11, m11, rp11, l11⟩ := one_step e rm 50 _ i11_l u10 rp10 l10 (tx _ k10) (by simp (config := {decide := true}) only [g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    (u10.regs.set .rbx (nv (cnt m a))) u10.mem
    (by rw [ld, movLoad_step u10 l10, show (0x10 : Val) = BitVec.ofNat 64 16 from rfl,
      pl u10 16 k10 (by omega) (by simp (config := {decide := true}) only [g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp])]; rfl)
    (by rw [ld, movLoad_step u10 l10]) (by rw [ld, movLoad_step u10 l10]) (by rw [ld, movLoad_step u10 l10]; exact l10)
  rw [ld, accessOf_load, show u10.regs.get .rsi = nv a.path by simp (config := {decide := true}) only [g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp], ofNat_add_lit] at p11
  have k11 : Keep e u11.mem := by rw [m11]; exact k10
  -- 12, 13, 14
  obtain ⟨tr12, u12, p12, g12, m12, rp12, l12⟩ := one_step e rm 54 _ i12_l u11 rp11 l11 (tx _ k11) (by simp (config := {decide := true}) only [g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    (u11.regs.set .rbp 0) u11.mem (by rw [zeroD_step u11 l11]) (by rw [zeroD_step u11 l11])
    (by rw [zeroD_step u11 l11]) (by rw [zeroD_step u11 l11]; exact l11)
  rw [accessOf_binRegReg] at p12
  have k12 : Keep e u12.mem := by rw [m12]; exact k11
  obtain ⟨tr13, u13, p13, g13, m13, rp13, l13⟩ := one_step e rm 56 _ i13_l u12 rp12 l12 (tx _ k12) (by simp (config := {decide := true}) only [g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    (u12.regs.set .r8 (nv 1)) u12.mem
    (by rw [movD, movImmD_step u12 l12, show ((1 : Val) &&& Size.d.mask &&& Size.d.mask) = nv 1 by decide])
    (by rw [movD, movImmD_step u12 l12]) (by rw [movD, movImmD_step u12 l12]) (by rw [movD, movImmD_step u12 l12]; exact l12)
  rw [movD, acc_movImmD] at p13
  have k13 : Keep e u13.mem := by rw [m13]; exact k12
  obtain ⟨tr14, u14, p14, g14, m14, rp14, l14⟩ := one_step e rm 62 _ i14_l u13 rp13 l13 (tx _ k13) (by simp (config := {decide := true}) only [g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    (u13.regs.set .r9 0) u13.mem (by rw [zeroD_step u13 l13]) (by rw [zeroD_step u13 l13])
    (by rw [zeroD_step u13 l13]) (by rw [zeroD_step u13 l13]; exact l13)
  rw [accessOf_binRegReg] at p14
  have k14 : Keep e u14.mem := by rw [m14]; exact k13
  -- 15
  have a16 : u14.regs.get .rsp + 0x10 = nv (sp e + 16) := by
    rw [show u14.regs.get .rsp = nv (sp e) by simp (config := {decide := true}) only [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]]; exact sp_add e 16
  obtain ⟨tr15, u15, p15, g15, m15, rp15, l15⟩ := one_step e rm 65 _ i15_l u14 rp14 l14 (tx _ k14) (by simp (config := {decide := true}) only [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]) rfl rfl
    u14.regs (u14.mem.writeSize .q (nv (sp e + 16)) 0) (by rw [sti, stImm_step u14 l14])
    (by rw [sti, stImm_step u14 l14, a16]) (by rw [sti, stImm_step u14 l14]) (by rw [sti, stImm_step u14 l14]; exact l14)
  rw [sti, acc_stImm, a16] at p15
  have k15 : Keep e u15.mem := by rw [m15]; exact h.keep_store k14 _ (by simp only [sp]; omega) (by simp only [sp]; omega) _
  have rg : ∀ r v, u15.regs.get r = v → u15.regs.get r = v := fun _ _ x => x
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7 ++ tr8 ++ tr9 ++ tr10 ++ tr11 ++ tr12 ++ tr13 ++ tr14 ++ tr15,
    u15, ?_, ⟨⟨l15, ?_, k15, ?_, ?_, ?_, ?_, ?_, ?_⟩, rp15, ?_, ?_, ?_, ?_⟩⟩
  · have := (((((((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append p9).append
      p10).append p11).append p12).append p13).append p14).append p15
    simpa [initAcc, rd, wr] using this
  · rw [g15]; simp (config := {decide := true}) only [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]
  · rw [m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1]
    rw [Ssz.X86_64.ssz_hash_pair.load_through _ _ _ (by simp only [sp]; omega) (by simp only [sp]; omega)
      (by omega), load_store]
  · rw [g15]; simp (config := {decide := true}) only [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]
  · rw [g15]; simp (config := {decide := true}) only [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]
  · rw [g15]; simp (config := {decide := true}) only [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]
  · rw [g15]; simp (config := {decide := true}) only [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]
  · rw [g15]; simp (config := {decide := true}) only [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]
  · rw [g15]; simp (config := {decide := true}) only [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]; rfl
  · rw [g15]; simp (config := {decide := true}) only [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]; rfl
  · rw [g15]; simp (config := {decide := true}) only [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, Regs.get_set_ne, Regs.get_set_same, rdi, rsi, rsp]; rfl
  · rw [m15, load_store]; rfl

end

end Ssz.X86_64.ssz_get_generalized_index
