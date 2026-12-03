import SszProofs.X86_64.ssz_build_proof.Blocks0
import SszProofs.X86_64.ssz_child_level.Head
import SszProofs.X86_64.ssz_hash_tree_root.Head

/-! ENTER, `argB`, the index checks and the scratch size check of `ssz_build_proof`: from the
entry to offset 786 (index 0, label 82), 779 (index 1, label 81), 772 (scratch too small,
label 80) or 88 (SETUP_CTX). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The stack slots `argB` fills: value, branch, scratch, root node address. -/
structure ArgSlots (e : Env) (m : Bytes) (a : Args) (M : Mem) : Prop where
  value : M.readSize .q (SP e + 0x60) = nv a.value
  branch : M.readSize .q (SP e + 0x68) = nv a.branch
  scratch : M.readSize .q (SP e + 0x70) = nv a.scratch
  root : M.readSize .q (SP e + 0x78) = nv (rootAddr m a)

/-- The state after the head, at offset `j`. -/
structure Hd (e : Env) (m : Bytes) (a : Args) (j : Nat) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link j
  rsp : u.regs.get .rsp = SP e
  rdi : u.regs.get .rdi = nv a.type
  rcx : u.regs.get .rcx = nv a.scratch
  r12 : u.regs.get .r12 = nv (rootAddr m a)
  r15 : u.regs.get .r15 = nv (index m a)
  keep : Keep0 e u.mem
  saved : Saved e u.mem
  slots : ArgSlots e m a u.mem

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem desc_facts :
    let D := descriptorAt m a.type
    a.type % 8 = 0 ∧ a.type + D.size ≤ 2 ^ 64 ∧ 48 ≤ D.nodesOffset ∧
      rootAddr m a + 72 ≤ a.type + D.size ∧ rootAddr m a = a.type + D.nodesOffset + 72 * D.root ∧
      a.type + D.nodesOffset ≤ a.type + D.size ∧ a.type + D.fieldsOffset ≤ a.type + D.size := by
  obtain ⟨d8, fit, n48, _, nf, _, ff, hr, _⟩ := h.desc_valid
  unfold Fits at fit
  have : 72 * (descriptorAt m a.type).root + 72 ≤ 72 * (descriptorAt m a.type).nodesCount := by
    have := Nat.mul_le_mul_left 72 (show (descriptorAt m a.type).root + 1 ≤ (descriptorAt m a.type).nodesCount by omega)
    omega
  unfold nodeStride fieldStride at *
  refine ⟨d8, fit, n48, ?_, ?_, ?_, ?_⟩ <;> (try simp only [rootAddr, Descriptor.nodeAddr, nodeStride] at *) <;>
    (try simp only [descriptorAt] at *) <;> omega

/-- `type + fieldsOffset` ends below 2^64 (entry: the descriptor ends below 2^64). -/
theorem fields_fit : a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, ff⟩ := h.desc_facts
  have := h.type_end; omega

theorem desc_u64 {M : Mem} (hk : Keep0 e M) (k : Nat) (hk8 : a.type + k + 8 ≤ a.type + (descriptorAt m a.type).size) :
    M.readSize .q (nv (a.type + k)) = nv (u64At m (a.type + k)) := by
  obtain ⟨_, fit, _⟩ := h.desc_facts
  apply h.u64_off hk
  intro j hj
  exact h.readable_not_stack (Or.inl (by
    show Within a.type (descriptorAt m a.type).size _
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))

theorem desc_readable (k : Nat) (hk : a.type + k < a.type + (descriptorAt m a.type).size) :
    readable m a (nv (a.type + k)) := by
  obtain ⟨_, fit, _⟩ := h.desc_facts
  left; show Within a.type (descriptorAt m a.type).size _
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem rootNode_eq : rootNode m a.type = nodeAt m (rootAddr m a) := by
  obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := h.desc_valid
  unfold rootNode Descriptor.node?
  rw [if_pos hr]; rfl

theorem gindex_fit : a.gindex + 8 ≤ 2 ^ 64 := by
  obtain ⟨_, ⟨_, f⟩, _⟩ := h.entry; exact f

theorem index_lt : index m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

theorem enter_piece : ∃ tr, BPiece e m a e.cpu (runBlock (enterCode 0x88 7) e.cpu) tr 7 := by
  have r := h.room
  have live := h.adm.live
  have rsps := enter_rsp e.cpu live 0x88 7
  have safe : SafeAcc e (Allowed e m a) (accessList (observe e.cpu (enterCode 0x88 7))) := by
    rw [enter_access e.cpu live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    left
    have st (d : Nat) (hd : 8 ≤ d ∧ d ≤ 48) (hj : j < 8) : stack e (e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
      rw [h.rsp_sub d (by omega), nv_add, toNat_ofNat_lt (by omega)]
      apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj
    · exact st 8 (by omega) hj
    · exact st 16 (by omega) hj
    · exact st 24 (by omega) hj
    · exact st 32 (by omega) hj
    · exact st 40 (by omega) hj
    · exact st 48 (by omega) hj
  have dep : ∀ x ∈ observe e.cpu (enterCode 0x88 7), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 4240 := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with c | c | c | c | c | c | c <;> rw [c]
    · exact h.depth_le _ 0 (by omega) (by simp)
    · exact h.depth_le _ 8 (by omega) rfl
    · exact h.depth_le _ 16 (by omega) rfl
    · exact h.depth_le _ 24 (by omega) rfl
    · exact h.depth_le _ 32 (by omega) rfl
    · exact h.depth_le _ 40 (by omega) rfl
    · exact h.depth_le _ 48 (by omega) rfl
  exact block_piece bp member 0 (enterCode 0x88 7) l_enter e.cpu (by rw [h.adm.pc]; rfl)
    (enter_straight e.cpu live 0x88 7 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega)))
    (enter_plain _ _) safe dep

omit h in
theorem saved_store' {M : Mem} (hs : Saved e M) (A : Nat) (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat - 48 ∨
    (e.cpu.regs.get .rsp).toNat + 8 ≤ A) (fit : A + 8 ≤ 2 ^ 64) (v : Val) : Saved e (M.writeSize .q (nv A) v) := by
  intro p lo hi'
  rw [store_nat_outside _ _ fit _ _ (by omega)]
  exact hs p lo hi'

omit h in
/-- A word read past a store that does not overlap it. -/
theorem rd_over' (M : Mem) (A B : Nat) (v : Val) (hA : A + 8 ≤ 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64)
    (hh : A + 8 ≤ B ∨ B + 8 ≤ A) : (M.writeSize .q (nv B) v).readSize .q (nv A) = M.readSize .q (nv A) := by
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  apply store_nat_outside _ _ hB
  rw [toNat_ofNat_lt (by omega)]; omega

theorem dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 4240 := by rw [h.depth_sp]; omega

/-- The head: ENTER, `argB`, the index checks and the scratch size check. -/
theorem head : ∃ tr u n, BPiece e m a e.cpu u tr n ∧ n ≤ 23 ∧
    Hd e m a (if index m a = 0 then 786 else if index m a = 1 then 779
      else if scratchSize m a.scratch < (rootNode m a.type).scratch then 772 else 88) u := by
  have r := h.room
  have live := h.adm.live
  have dsp := h.dsp
  obtain ⟨tr1, p1⟩ := h.enter_piece
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x88 7
  generalize hs1 : runBlock (enterCode 0x88 7) e.cpu = s1 at p1 l1 rip1 rsp1 g1 mem1
  have df1 : s1.flags.df = false := by rw [← hs1, ssz_child_level.enter_df e.cpu live, h.adm.direction]
  have sp1 : s1.regs.get .rsp = SP e := by
    rw [rsp1]; unfold SP; rw [← h.rsp_sub 184 (by omega)]; bv_omega
  have k1 : Keep0 e s1.mem := by rw [mem1]; exact h.keep0_M1
  have sv1 : Saved e s1.mem := by rw [mem1]; exact fun _ _ _ => rfl
  have t1 : TextLoaded e.link s1.mem := h.keep0_text k1
  have pc1 : s1.rip = pcAt e.link 17 := by
    rw [rip1, h.adm.pc]; exact pcOf_next bp e.link 0 17
  have rdi1 : s1.regs.get .rdi = nv a.type := by rw [g1 .rdi (by decide), h.rdi]
  have rdx1 : s1.regs.get .rdx = nv a.gindex := by rw [g1 .rdx (by decide), h.rdx]
  have rcx1 : s1.regs.get .rcx = nv a.scratch := by rw [g1 .rcx (by decide), h.rcx]
  have rsi1 : s1.regs.get .rsi = nv a.value := by rw [g1 .rsi (by decide), h.rsi]
  have r81 : s1.regs.get .r8 = nv a.branch := by rw [g1 .r8 (by decide), h.r8]
  -- the frame addresses of the stores
  have R0 := h.sp_toNat
  have spk (k : Nat) (hk : k ≤ 184) : s1.regs.get .rsp + BitVec.ofNat 64 k = nv ((e.cpu.regs.get .rsp).toNat - 184 + k) := by
    rw [sp1]; exact h.sp_add k hk
  have a60 : s1.regs.get .rsp + 0x60 = nv ((e.cpu.regs.get .rsp).toNat - 184 + 96) := spk 96 (by omega)
  have a68 : s1.regs.get .rsp + 0x68 = nv ((e.cpu.regs.get .rsp).toNat - 184 + 104) := spk 104 (by omega)
  have a70 : s1.regs.get .rsp + 0x70 = nv ((e.cpu.regs.get .rsp).toNat - 184 + 112) := spk 112 (by omega)
  have a78 : s1.regs.get .rsp + 0x78 = nv ((e.cpu.regs.get .rsp).toNat - 184 + 120) := spk 120 (by omega)
  have kA : Keep0 e (argM0 s1) := by
    unfold argM0; rw [a60, a68, a70]
    exact h.keep0_store (h.keep0_store (h.keep0_store k1 _ (by omega) (by omega) _) _ (by omega) (by omega) _) _
      (by omega) (by omega) _
  have svA : Saved e (argM0 s1) := by
    unfold argM0; rw [a60, a68, a70]
    exact saved_store' (saved_store' (saved_store' sv1 _ (by omega) (by omega) _) _ (by omega) (by omega) _) _
      (by omega) (by omega) _
  obtain ⟨d8, fit, n48, rA, rE, nE, _⟩ := h.desc_facts
  have gf := h.gindex_fit
  have w40 : (argM0 s1).readSize .q (s1.regs.get .rdi + 0x28) = nv (descriptorAt m a.type).root := by
    rw [rdi1, nv_add]; exact h.desc_u64 kA 40 (by omega)
  have w8 : (argM0 s1).readSize .q (s1.regs.get .rdi + 8) = nv (descriptorAt m a.type).nodesOffset := by
    rw [rdi1, nv_add]; exact h.desc_u64 kA 8 (by omega)
  have hroot : rootW s1 = nv (rootAddr m a) := by
    unfold rootW
    rw [w40, w8, rdi1, rE]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [show (0x48 : Val).toNat = 72 from rfl]
    have : a.type + (descriptorAt m a.type).nodesOffset + 72 * (descriptorAt m a.type).root < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
    have h1 : (descriptorAt m a.type).root % 2 ^ 64 * 72 % 2 ^ 64 = 72 * (descriptorAt m a.type).root := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1, Nat.mod_eq_of_lt (show (descriptorAt m a.type).nodesOffset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a.type < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hg : gidxW s1 = nv (index m a) := by
    unfold gidxW
    rw [rdx1, show (0 : Val) = nv 0 from rfl, nv_add, toNat_ofNat_lt (by decide), Nat.add_zero]
    apply h.u64_off kA
    intro j hj
    exact h.readable_not_stack (Or.inr (Or.inr (Or.inl (within_nv (by omega) hj))))
  have dsp1 : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 4240 := dsp
  obtain ⟨tr2, p2⟩ := block_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 17 argB l_argB s1 pc1
    (argB_straight s1 l1 e.link t1 (fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> rw [spk _ (by omega)] <;>
        exact h.textApart_stack _ (by omega) (by omega))) argB_plain (by
      have addj (X j : Nat) (hj : j < 8) : nv X + BitVec.ofNat 64 j = nv (X + j) := by
        rw [nv_add, toNat_ofNat_lt (by omega)]
      rw [argB_access s1 l1]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      have stk (k : Nat) (hk : k ≤ 120) (hj : j < 8) : stack e (s1.regs.get .rsp + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
        rw [spk k (by omega), addj _ _ hj]
        apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega
      rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact stk 96 (by omega) hj
      · left; exact stk 104 (by omega) hj
      · left; exact stk 112 (by omega) hj
      · right; right; simp only [Allowed, Bool.false_eq_true, if_false]; left
        rw [rdx1, show (0 : Val) = nv 0 from rfl, nv_add, toNat_ofNat_lt (by decide), Nat.add_zero, addj _ _ hj]
        right; right; left; exact within_nv (by omega) hj
      · right; right; simp only [Allowed, Bool.false_eq_true, if_false]; left
        rw [rdi1, nv_add, show (0x28 : Val).toNat = 40 from rfl, addj _ _ hj, Nat.add_assoc]
        exact h.desc_readable _ (by omega)
      · right; right; simp only [Allowed, Bool.false_eq_true, if_false]; left
        rw [rdi1, nv_add, show (8 : Val).toNat = 8 from rfl, addj _ _ hj, Nat.add_assoc]
        exact h.desc_readable _ (by omega)
      · left; exact stk 120 (by omega) hj)
    (fun x hx => by rw [argB_rsp s1 l1 x hx, sp1]; exact dsp1)
  obtain ⟨l2, rip2, mem2, df2, ze2, r152, r122, rsp2, rdi2, rcx2, rbx2, rbp2, r132, r142⟩ := argB_facts s1 l1
  generalize hs2 : runBlock argB s1 = s2 at p2 l2 rip2 mem2 df2 ze2 r152 r122 rsp2 rdi2 rcx2 rbx2 rbp2 r132 r142
  have pc2 : s2.rip = pcAt e.link 58 := by rw [rip2, pc1, pcOf_next]
  have k2 : Keep0 e s2.mem := by
    rw [mem2]; unfold argM; rw [a78]; exact h.keep0_store kA _ (by omega) (by omega) _
  have sv2 : Saved e s2.mem := by
    rw [mem2]; unfold argM; rw [a78]; exact saved_store' svA _ (by omega) (by omega) _
  have t2 : TextLoaded e.link s2.mem := h.keep0_text k2
  have sp2 : s2.regs.get .rsp = SP e := by rw [rsp2, sp1]
  have slots2 : ArgSlots e m a s2.mem := by
    have spa (k : Nat) (hk : k ≤ 184) : SP e + BitVec.ofNat 64 k = nv ((e.cpu.regs.get .rsp).toNat - 184 + k) :=
      h.sp_add k hk
    rw [mem2]; unfold argM argM0; rw [a60, a68, a70, a78]
    generalize hR : (e.cpu.regs.get .rsp).toNat - 184 = R
    have hR1 : R + 184 ≤ (e.cpu.regs.get .rsp).toNat := by omega
    have ro (M : Mem) (x y : Nat) (v : Val) (hx : x ≤ 120) (hy : y ≤ 120) (hxy : x + 8 ≤ y ∨ y + 8 ≤ x) :
        (M.writeSize .q (nv (R + y)) v).readSize .q (nv (R + x)) = M.readSize .q (nv (R + x)) :=
      rd_over' M _ _ v (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (0x60 : Val) = BitVec.ofNat 64 96 from rfl, spa 96 (by omega), hR, ro _ 96 120 _ (by omega) (by omega)
        (by omega), ro _ 96 112 _ (by omega) (by omega) (by omega), ro _ 96 104 _ (by omega) (by omega) (by omega),
        load_store, rsi1]
    · rw [show (0x68 : Val) = BitVec.ofNat 64 104 from rfl, spa 104 (by omega), hR, ro _ 104 120 _ (by omega) (by omega)
        (by omega), ro _ 104 112 _ (by omega) (by omega) (by omega), load_store, r81]
    · rw [show (0x70 : Val) = BitVec.ofNat 64 112 from rfl, spa 112 (by omega), hR, ro _ 112 120 _ (by omega) (by omega)
        (by omega), load_store, rcx1]
    · rw [show (0x78 : Val) = BitVec.ofNat 64 120 from rfl, spa 120 (by omega), hR, load_store, hroot]
  have hd (j : Nat) (u : Cpu) (ul : u.ms = none) (ud : u.flags.df = false) (up : u.rip = pcAt e.link j)
      (us : u.regs.get .rsp = SP e) (urdi : u.regs.get .rdi = s2.regs.get .rdi) (urcx : u.regs.get .rcx = s2.regs.get .rcx)
      (u12 : u.regs.get .r12 = s2.regs.get .r12) (u15 : u.regs.get .r15 = s2.regs.get .r15) (um : u.mem = s2.mem) :
      Hd e m a j u :=
    ⟨ul, ud, up, us, by rw [urdi, rdi2, rdi1], by rw [urcx, rcx2, rcx1], by rw [u12, r122, hroot],
      by rw [u15, r152, hg], by rw [um]; exact k2, by rw [um]; exact sv2, by rw [um]; exact slots2⟩
  have il := h.index_lt
  -- jz 82
  have p3 := one_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 58 jz82 l_jz82 s2 pc2 l2 t2
    rfl rfl (by simp [jz82, accessOf_jcc, safeAcc_nil]) (by rw [sp2]; exact dsp)
  have e3 : Cc.e.eval s2.flags = decide (index m a = 0) := by
    rw [ze2, hg]
    by_cases q : index m a = 0
    · rw [q]; decide
    · have : nv (index m a) ≠ 0 := fun c => q (by
        have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt il] at this; simpa using this)
      rw [decide_eq_false this, decide_eq_false q]
  by_cases i0 : index m a = 0
  · have cn : canonical (s2.rip + BitVec.ofNat 64 6 + 0x2d2) = true := by
      rw [pc2, jz82_target]; exact pcOf_canonical bp member e.link h.adm.valid 786 (by rw [size_eq]; decide)
    rw [jz82, jcc_taken s2 l2 .e 0x2d2 6 (by rw [e3]; simp [i0]) cn] at p3
    refine ⟨_, _, _, (p1.append p2).append p3, by simp [argB], ?_⟩
    rw [if_pos i0]
    exact hd 786 _ l2 (by rw [df2, df1]) (by show s2.rip + _ + _ = _; rw [pc2, jz82_target]) sp2 rfl rfl rfl rfl rfl
  rw [jz82, jcc_not s2 l2 .e 0x2d2 6 (by rw [e3]; simp [i0])] at p3
  generalize hs3 : ({s2 with rip := s2.rip + BitVec.ofNat 64 6} : Cpu) = s3 at p3
  have pc3 : s3.rip = pcAt e.link 64 := by rw [← hs3]; show s2.rip + _ = _; rw [pc2, pcOf_next]
  have l3 : s3.ms = none := by rw [← hs3]; exact l2
  have t3 : TextLoaded e.link s3.mem := by rw [← hs3]; exact t2
  -- cmp 1; je 81
  have p4 := one_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 64 cmp1 l_cmp1 s3 pc3 l3 t3
    rfl rfl (by simp [cmp1, accessOf_cmpRI, safeAcc_nil])
    (by rw [← hs3]; show (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ _; rw [sp2]; exact dsp)
  rw [cmp1, cmpRegImm_step s3 l3] at p4
  generalize hs4 : ({s3 with rip := s3.rip + BitVec.ofNat 64 4, flags := Flags.sub .q (s3.regs.get .r15) 1 s3.flags} : Cpu) = s4 at p4
  have pc4 : s4.rip = pcAt e.link 68 := by rw [← hs4]; show s3.rip + _ = _; rw [pc3, pcOf_next]
  have l4 : s4.ms = none := by rw [← hs4]; exact l3
  have t4 : TextLoaded e.link s4.mem := by rw [← hs4]; exact t3
  have reg4 : s4.regs = s2.regs := by rw [← hs4, ← hs3]
  have mem4 : s4.mem = s2.mem := by rw [← hs4, ← hs3]
  have df4 : s4.flags.df = false := by
    rw [← hs4]; show (Flags.sub _ _ _ s3.flags).df = _; rw [df_sub, ← hs3]; show s2.flags.df = _
    rw [df2, df1]
  have sp4 : s4.regs.get .rsp = SP e := by rw [reg4, sp2]
  have p5 := one_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 68 je81 l_je81 s4 pc4 l4 t4
    rfl rfl (by simp [je81, accessOf_jcc, safeAcc_nil]) (by rw [sp4]; exact dsp)
  have e5 : Cc.e.eval s4.flags = decide (index m a = 1) := by
    rw [← hs4]; show Cc.e.eval (Flags.sub .q (s3.regs.get .r15) 1 s3.flags) = _
    rw [ssz_value_level.e_sub]
    rw [show s3.regs.get .r15 = s2.regs.get .r15 by rw [← hs3], r152, hg]
    by_cases q : index m a = 1
    · rw [q]; decide
    · have : nv (index m a) ≠ 1 := fun c => q (by
        have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt il] at this; simpa using this)
      rw [decide_eq_false this, decide_eq_false q]
  by_cases i1 : index m a = 1
  · have cn : canonical (s4.rip + BitVec.ofNat 64 6 + 0x2c1) = true := by
      rw [pc4, je81_target]; exact pcOf_canonical bp member e.link h.adm.valid 779 (by rw [size_eq]; decide)
    rw [je81, jcc_taken s4 l4 .e 0x2c1 6 (by rw [e5]; simp [i1]) cn] at p5
    refine ⟨_, _, _, (((p1.append p2).append p3).append p4).append p5, by simp [argB], ?_⟩
    rw [if_neg i0, if_pos i1]
    exact hd 779 _ l4 df4 (by show s4.rip + _ + _ = _; rw [pc4, je81_target]) sp4
      (by show s4.regs.get _ = _; rw [reg4]) (by show s4.regs.get _ = _; rw [reg4])
      (by show s4.regs.get _ = _; rw [reg4]) (by show s4.regs.get _ = _; rw [reg4]) mem4
  rw [je81, jcc_not s4 l4 .e 0x2c1 6 (by rw [e5]; simp [i1])] at p5
  generalize hs5 : ({s4 with rip := s4.rip + BitVec.ofNat 64 6} : Cpu) = s5 at p5
  have pc5 : s5.rip = pcAt e.link 74 := by rw [← hs5]; show s4.rip + _ = _; rw [pc4, pcOf_next]
  have l5 : s5.ms = none := by rw [← hs5]; exact l4
  have t5 : TextLoaded e.link s5.mem := by rw [← hs5]; exact t4
  have reg5 : s5.regs = s2.regs := by rw [← hs5, ← reg4]
  have mem5 : s5.mem = s2.mem := by rw [← hs5, ← mem4]
  have df5 : s5.flags.df = false := by rw [← hs5]; exact df4
  have sp5 : s5.regs.get .rsp = SP e := by rw [reg5, sp2]
  -- the size check
  have sfit := h.scratch_fits
  obtain ⟨_, _, ⟨sc8, _, sF⟩, _⟩ := h.entry
  have sz : s5.mem.readSize .q (s5.regs.get .rcx + 0) = nv (scratchSize m a.scratch) := by
    rw [reg5, mem5, rcx2, rcx1, show (0 : Val) = nv 0 from rfl, nv_add, toNat_ofNat_lt (by decide), Nat.add_zero]
    apply h.u64_off k2
    intro j hj
    exact h.readable_not_stack (Or.inr (Or.inr (Or.inr (Or.inl (within_nv (by unfold Fits at sF; omega) hj)))))
  have scr : s5.mem.readSize .q (s5.regs.get .r12 + 0x40) = nv (rootNode m a.type).scratch := by
    rw [reg5, mem5, r122, hroot, nv_add, show (0x40 : Val).toNat = 64 from rfl, h.rootNode_eq]
    show _ = nv (u64At m (rootAddr m a + 64))
    have e1 : rootAddr m a + 64 = a.type + (rootAddr m a + 64 - a.type) := by omega
    rw [e1]
    exact h.desc_u64 k2 _ (by omega)
  obtain ⟨tr6, p6⟩ := block_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 74 sizeB l_sizeB s5 pc5
    (sizeB_straight s5 l5 e.link t5) sizeB_plain (by
      have addj (X j : Nat) (hj : j < 8) : nv X + BitVec.ofNat 64 j = nv (X + j) := by
        rw [nv_add, toNat_ofNat_lt (by omega)]
      rw [sizeB_access s5 l5]
      intro acc hacc j hj
      right; right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only [Allowed, Bool.false_eq_true, if_false] at hj ⊢ <;> left
      · rw [reg5, rcx2, rcx1, show (0 : Val) = nv 0 from rfl, nv_add, toNat_ofNat_lt (by decide), Nat.add_zero,
          addj _ _ hj]
        right; right; right; left; exact within_nv (by unfold Fits at sF; omega) hj
      · rw [reg5, r122, hroot, nv_add, show (0x40 : Val).toNat = 64 from rfl, addj _ _ hj,
          show rootAddr m a + 64 + j = a.type + (rootAddr m a + 64 + j - a.type) by omega]
        exact h.desc_readable _ (by omega))
    (fun x hx => by rw [sizeB_rsp s5 l5 x hx, sp5]; exact dsp)
  obtain ⟨l6, rip6, mem6, df6, cf6, reg6⟩ := sizeB_facts s5 l5
  generalize hs6 : runBlock sizeB s5 = s6 at p6 l6 rip6 mem6 df6 cf6 reg6
  have pc6 : s6.rip = pcAt e.link 82 := by rw [rip6, pc5, pcOf_next]
  have t6 : TextLoaded e.link s6.mem := by rw [mem6]; exact t5
  have sp6 : s6.regs.get .rsp = SP e := by rw [reg6 _ (by decide), sp5]
  have p7 := one_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 82 jb80 l_jb80 s6 pc6 l6 t6
    rfl rfl (by simp [jb80, accessOf_jcc, safeAcc_nil]) (by rw [sp6]; exact dsp)
  have sl : scratchSize m a.scratch < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have nl : (rootNode m a.type).scratch < 2 ^ 64 := by
    rw [h.rootNode_eq]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have ev : Cc.b.eval s6.flags = decide (scratchSize m a.scratch < (rootNode m a.type).scratch) := by
    show s6.flags.cf = _
    rw [cf6, sz, scr, toNat_ofNat_lt sl, toNat_ofNat_lt nl]
  have g6 (q : GPR) (hq : q ≠ .rax) : s6.regs.get q = s2.regs.get q := by rw [reg6 q hq, reg5]
  have fin (j : Nat) (pc : (X86.step jb80 s6).rip = pcAt e.link j) : Hd e m a j (X86.step jb80 s6) := by
    have st : X86.step jb80 s6 = {s6 with rip := (X86.step jb80 s6).rip} := by
      unfold jb80
      cases hc : Cc.b.eval s6.flags
      · rw [jcc_not s6 l6 .b 0x2ac 6 hc]
      · have cn : canonical (s6.rip + BitVec.ofNat 64 6 + 0x2ac) = true := by
          rw [pc6, jb80_target]; exact pcOf_canonical bp member e.link h.adm.valid 772 (by rw [size_eq]; decide)
        rw [jcc_taken s6 l6 .b 0x2ac 6 hc cn]
    rw [st]
    exact hd j _ l6 (by rw [df6, df5]) pc sp6 (g6 _ (by decide)) (g6 _ (by decide)) (g6 _ (by decide))
      (g6 _ (by decide)) (by show s6.mem = _; rw [mem6, mem5])
  refine ⟨_, _, _, (((((p1.append p2).append p3).append p4).append p5).append p6).append p7, by simp [argB, sizeB], ?_⟩
  rw [if_neg i0, if_neg i1]
  by_cases hb : scratchSize m a.scratch < (rootNode m a.type).scratch
  · rw [if_pos hb]
    have cn : canonical (s6.rip + BitVec.ofNat 64 6 + 0x2ac) = true := by
      rw [pc6, jb80_target]; exact pcOf_canonical bp member e.link h.adm.valid 772 (by rw [size_eq]; decide)
    exact fin 772 (by rw [jb80, jcc_taken s6 l6 .b 0x2ac 6 (by rw [ev]; simp [hb]) cn]; show s6.rip + _ + _ = _
                      rw [pc6, jb80_target])
  · rw [if_neg hb]
    exact fin 88 (by rw [jb80, jcc_not s6 l6 .b 0x2ac 6 (by rw [ev]; simp [hb])]; show s6.rip + _ = _
                     rw [pc6, pcOf_next])

end Setup

end Ssz.X86_64.ssz_build_proof
