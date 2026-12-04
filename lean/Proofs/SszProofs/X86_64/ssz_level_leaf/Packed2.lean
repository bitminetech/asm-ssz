import SszProofs.X86_64.ssz_level_leaf.Packed
import SszProofs.Reference.LevelWalk

/-! The packed path of `ssz_level_leaf` from offset 0x24 to label 90: `packed`. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved mixMem mixMem_byte)
open Crypto.ARM64.Imported (DataAccess)

theorem shl5 (x : Nat) (hx : 32 * x < 2 ^ 64) : nv x <<< 5 = nv (32 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt (by omega), toNat_ofNat_lt hx, Nat.shiftLeft_eq]
  omega

/-- The result of a packed leaf from its three facts. -/
theorem result_packed (m : Bytes) (a : Args) (hp : (L m a).mode = modePacked) (M' : Bytes)
    (h1 : rootAt M' a.out = packedChunk m (L m a) (idx m a))
    (h2 : u64At M' (a.level + 64) = u64At m (a.level + 64)) (h3 : u64At M' (a.level + 72) = u64At m (a.level + 72)) :
    result m a Status.OK M' := by
  refine ⟨rfl, ?_, ?_, ?_, fun c => absurd hp c⟩
  · unfold leafRoot; rw [if_pos hp]; exact h1
  · rw [if_pos hp]; exact ⟨ssz_child_level.u64_lt _ _, h2⟩
  · rw [if_pos hp]; exact ⟨ssz_child_level.u64_lt _ _, h3⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem zread_u64 (B : Nat) (hB : B + 8 ≤ 2 ^ 64) (ho : B + 8 ≤ a.out ∨ a.out + 32 ≤ B)
    (ns : ∀ j < 8, ¬stack e (nv (B + j))) :
    (mixMem (M1 e) a.out 0).readSize .q (nv B) = nv (u64At m B) :=
  u64_read_local m _ B (fun j hj => h.zread _ (by omega) (by omega) (ns j hj))

/-- The packed path: 14 + (count + 1) + 1 instructions to label 90. -/
theorem packed {u : Cpu} (hu : AtJ e m a 0x24 u) (hp : (L m a).mode = modePacked) :
    ∃ tr g n, LPiece e m a N u g tr n ∧ n ≤ 48 ∧ Exit e g ∧ OffOut e a g.mem ∧ result m a Status.OK g.mem.read := by
  have of := h.outFits
  have lf := h.levelFits
  have xf := h.indexFits
  have ol := h.out_level
  have oi := h.out_index
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; have := h.big; omega
  obtain ⟨hb32, src⟩ := copy_src m a h.entry hp
  have bl : (L m a).b < 2 ^ 64 := ssz_child_level.u64_lt _ _
  generalize hn : packedCopyCount (L m a) (idx m a) = n at src
  have n32 : n ≤ 32 ∧ 0 < n := by rw [← hn]; unfold packedCopyCount; split <;> omega
  have off0 : OffOut e a (M1 e) := fun _ _ => rfl
  have text0 := h.text_off off0
  have z : packZ u = mixMem (M1 e) a.out 0 := by
    have e0 : nv a.out + (0 : Val) = nv a.out := BitVec.add_zero _
    have e8 : nv a.out + (8 : Val) = nv (a.out + 8) := by rw [nv_add]; rfl
    have e16 : nv a.out + (16 : Val) = nv (a.out + 16) := by rw [nv_add]; rfl
    have e24 : nv a.out + (24 : Val) = nv (a.out + 24) := by rw [nv_add]; rfl
    unfold packZ mixMem; rw [hu.r15, hu.mem, e0, e8, e16, e24]; rfl
  -- the block
  have safe : SafeAcc e (Allowed m a) (accessList (observe u packB)) := by
    rw [pack_access u hu.live, hu.r15, hu.r12, hu.r13]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    right; right
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · exact h.allow_out 0 j (by show 0 + j < 32; omega)
    · exact h.allow_out 8 j (by show 8 + j < 32; omega)
    · exact h.allow_out 0x10 j (by show 16 + j < 32; omega)
    · exact h.allow_out 0x18 j (by show 24 + j < 32; omega)
    · exact h.allow_level 0x10 j (by show 16 + j < 96; omega)
    · exact h.allow_level 0x18 j (by show 24 + j < 96; omega)
    · exact h.allow_index j hj
  have ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10, 0x18] → TextApart e.link (u.regs.get .r15 + d) := by
    intro d hd
    have hd' : d.toNat + 8 ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> decide
    rw [hu.r15, nv_add]
    apply textApart_nat _ _ (by omega)
    intro p lo hi c
    exact h.adm.dataApart p (Or.inl ⟨by omega, by omega⟩) c
  obtain ⟨tr1, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x24 packB l_pack u hu.rip
    (pack_straight u hu.live e.link (by rw [hu.mem]; exact text0) ta) pack_plain safe
    (fun x hx => by rw [pack_rsp u hu.live x hx, hu.rsp]; exact dsp)
  obtain ⟨l1, rip1, mem1, df1, rsi1, rdi1, rcx1, oth1⟩ := pack_facts u hu.live
  generalize hs1 : runBlock packB u = s1 at p1 l1 rip1 mem1 df1 rsi1 rdi1 rcx1 oth1
  have nsr : ∀ B k, k < 96 → B = a.level + k → ¬stack e (nv B) := fun B k hk hB => by
    subst hB; exact h.readable_not_stack (h.within_level k hk)
  have rA : packA u = nv (L m a).a := by
    unfold packA; rw [z, hu.r12, show nv a.level + (0x10 : Val) = nv (a.level + 16) by rw [nv_add]; rfl]
    exact h.zread_u64 _ (by omega) (by omega) (fun j hj => nsr _ (16 + j) (by omega) (by omega))
  have rB : packB' u = nv (L m a).b := by
    unfold packB'; rw [z, hu.r12, show nv a.level + (0x18 : Val) = nv (a.level + 24) by rw [nv_add]; rfl]
    exact h.zread_u64 _ (by omega) (by omega) (fun j hj => nsr _ (24 + j) (by omega) (by omega))
  have rI : packI u = nv (idx m a) := by
    unfold packI; rw [z, hu.r13, show nv a.index + (0 : Val) = nv a.index from BitVec.add_zero _]
    exact h.zread_u64 _ (by omega) (by omega) (fun j hj => h.readable_not_stack (h.within_index j hj))
  have sh := shl5 (idx m a) (by omega)
  have rC : packC u = nv n := by
    unfold packC
    rw [rB, rI, sh, show nv (L m a).b - nv (32 * idx m a) = nv ((L m a).b - 32 * idx m a) by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, toNat_ofNat_lt bl, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; omega,
      toNat_ofNat_lt (by omega), ← hn]
    unfold packedCopyCount
    split <;> rfl
  have si1 : s1.regs.get .rsi = nv ((L m a).a + 32 * idx m a) := by
    rw [rsi1, rA, rI, sh, ← BitVec.ofNat_add]
  have di1 : s1.regs.get .rdi = nv (a.out + 0) := by rw [rdi1, hu.r15, Nat.add_zero]
  have cx1 : s1.regs.get .rcx = nv n := by rw [rcx1, rC]
  have sp1 : s1.regs.get .rsp = SP e := by rw [oth1 .rsp (by decide) (by decide) (by decide) (by decide) (by decide), hu.rsp]
  have pc1 : s1.rip = pcAt e.link 0x6a := by rw [rip1, hu.rip, pcOf_next]
  have dfs1 : s1.flags.df = false := by rw [df1, hu.df]
  have off1 : OffOut e a s1.mem := by
    intro p hp
    rw [mem1, z, mixMem_outside _ _ _ of p (by unfold Within at hp; omega)]
  have last := src (n - 1) (by omega)
  obtain ⟨tr2, t, p2, lt, pt, ft, mt, others⟩ := h.copy_piece n s1 ((L m a).a + 32 * idx m a) (a.out + 0)
    l1 pc1 dfs1 sp1 off1 si1 di1 cx1 (by omega)
    (fun k hk => Or.inr (Or.inr (Or.inr (src k hk).2)))
    (fun k hk => ⟨by rw [toNat_ofNat_lt (by omega)]; omega, by rw [toNat_ofNat_lt (by omega)]; omega⟩)
    (by omega) (by omega)
  have afv : ApartFromValue (D m a) m a.node a.slot a.out 32 := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have srcOut : ∀ k < n, ¬(a.out ≤ (L m a).a + 32 * idx m a + k ∧ (L m a).a + 32 * idx m a + k < a.out + 32) := by
    intro k hk c
    exact afv _ (src k hk).2 ⟨by rw [toNat_ofNat_lt (src k hk).1]; omega, by rw [toNat_ofNat_lt (src k hk).1]; omega⟩
  have disj : (L m a).a + 32 * idx m a + n ≤ a.out + 0 ∨ a.out + 0 + n ≤ (L m a).a + 32 * idx m a := by
    by_contra q
    rcases Nat.lt_or_ge ((L m a).a + 32 * idx m a) a.out with c | c
    · exact srcOut (a.out - ((L m a).a + 32 * idx m a)) (by omega) (by omega)
    · exact srcOut 0 (by omega) (by omega)
  have cm := copyMem_nat n s1.mem _ _ (by omega) (by omega) disj
  have off2 : OffOut e a t.mem := by
    intro p hp
    have q := cm p.toNat p.isLt
    rw [show nv p.toNat = p by simp] at q
    rw [mt, q, if_neg (by unfold Within at hp; omega)]
    exact off1 p hp
  have tt : TextLoaded e.link t.mem := h.text_off off2
  -- the jmp
  have cn : canonical (pcAt e.link 0x9f) = true :=
    pcOf_canonical ll member e.link h.adm.valid 0x9f (by rw [size_eq]; decide)
  have st : X86.step jmpI t = {t with rip := pcAt e.link 0x9f} := by
    rw [jmpI, jmp_step t lt _ _ (by rw [pt, jmp_target]; exact cn), pt, jmp_target]
  have spt : t.regs.get .rsp = SP e := by rw [others .rsp (by decide) (by decide) (by decide), sp1]
  have p3 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x6c jmpI l_jmp t pt lt tt rfl rfl
    (by simp [jmpI, accessOf_jmp, safeAcc_nil]) (by rw [spt]; exact dsp)
  rw [st] at p3
  have pl : packB.length = 14 := rfl
  refine ⟨_, _, _, (p1.append p2).append p3, by omega,
    ⟨lt, tt, by show t.flags.df = false; rw [ft, dfs1], rfl, spt, h.saved_off off2⟩, off2, ?_⟩
  have offm : ∀ p, ¬Within a.out 32 p → ¬stack e p → t.mem.read p = m p := fun p hp ns => by
    rw [off2 p hp, h.keep0_M1 p ns, h.adm.memory]
  have walk (d : Nat) (hd : d + 8 ≤ 96) : u64At t.mem.read (a.level + d) = u64At m (a.level + d) := by
    apply Ssz.Proofs.Reference.Frame.u64At_same
    intro i hi
    exact offm _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
      (nsr _ (d + i) (by omega) (by omega))
  apply result_packed m a hp _ ?_ (walk 64 (by omega)) (walk 72 (by omega))
  rw [← Ssz.Proofs.Reference.LevelWalk.packedLeafWalk_eq]
  have key : ∀ k, k < 32 → byteAt t.mem.read (a.out + k) =
      (if k < packedCopyCount (L m a) (idx m a) then byteAt m ((L m a).a + 32 * idx m a + k) else 0) := by
    intro k hk
    rw [hn]
    unfold byteAt
    have q := cm (a.out + k) (by omega)
    rw [← mt] at q
    show (⟨t.mem.read (nv (a.out + k))⟩ : UInt8) = _
    rw [q]
    by_cases kn : k < n
    · rw [if_pos (by omega), if_pos kn, mem1, z, show (L m a).a + 32 * idx m a + (a.out + k - (a.out + 0)) =
        (L m a).a + 32 * idx m a + k by omega]
      rw [h.zread _ (src k kn).1 (by have := srcOut k kn; omega)
        (h.readable_not_stack (Or.inr (Or.inr (Or.inr (src k kn).2))))]
    · rw [if_neg (by omega), if_neg kn, mem1, z]
      exact mixMem_zero _ _ of k hk
  unfold rootAt bytesAt packedLeafWalk
  rw [List.map_congr_left (fun k hk => key k (List.mem_range.mp hk))]

end Setup

end Ssz.X86_64.ssz_level_leaf
