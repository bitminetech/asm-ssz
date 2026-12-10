import SszProofs.X86_64.ssz_level_leaf.PubLocal

/-! The packed path of `ssz_level_leaf` (offset 0x24 to label 90) with its exact length
`14 + (count + 1) + 1` and its exact access list, for the two-run proof. `Setup.packed` gives
only a bound on the length; this is the same proof with the copy loop identified with
`copy_run` (`run_unique`), which gives the byte accesses `copyAcc`. The count, the source and
the target are functions of the `Level` fields, the index and `out`. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved mixMem mixMem_byte)
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of the packed block: four zero stores into `out`, the loads of the part start,
the part length and the index. -/
def packAccL (a : Args) : List DataAccess :=
  [⟨true, nv a.out + 0, 8⟩, ⟨true, nv a.out + 8, 8⟩, ⟨true, nv a.out + 0x10, 8⟩, ⟨true, nv a.out + 0x18, 8⟩,
    ⟨false, nv a.level + 0x10, 8⟩, ⟨false, nv a.level + 0x18, 8⟩, ⟨false, nv a.index + 0, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The packed path with its length and access list. -/
theorem packed_x {u : Cpu} (hu : AtJ e m a 0x24 u) (hp : (L m a).mode = modePacked) :
    ∃ tr g, LPiece e m a N u g tr (packB.length + (packedCopyCount (L m a) (idx m a) + 1) + 1) ∧ Exit e g ∧
      accessList (observe u (tr.map Prod.snd)) = packAccL a ++
        copyAcc (nv ((L m a).a + 32 * idx m a)) (nv (a.out + 0)) (packedCopyCount (L m a) (idx m a)) ∧
      Machine.calls e.link (observe u (tr.map Prod.snd)) = [] := by
  have of := h.outFits
  have lf := h.levelFits
  have xf := h.indexFits
  have ol := h.out_level
  have oi := h.out_index
  have small := routines_end ll member
  have ts : textSize < 2 ^ 64 := by decide
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; have := h.big; omega
  obtain ⟨hb32, src⟩ := copy_src m a h.entry hp
  have bl : (L m a).b < 2 ^ 64 := ssz_child_level.u64_lt _ _
  generalize hn : packedCopyCount (L m a) (idx m a) = n at src ⊢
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
  have stB := pack_straight u hu.live e.link (by rw [hu.mem]; exact text0) ta
  obtain ⟨tr1, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x24 packB l_pack u hu.rip
    stB pack_plain safe (fun x hx => by rw [pack_rsp u hu.live x hx, hu.rsp]; exact dsp)
  obtain ⟨T1, R1, E1⟩ := run_block_instrs e.link ll member packB 0x24 u
    (blockOk_of_straight e.link ll (fun j hj => routineAt_member member j hj) (by omega) _ 0x24 u l_pack hu.rip stB)
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique p1.run R1 (by
    rw [p1.len, ← List.length_map (f := Prod.snd) (as := T1), E1])
  obtain ⟨l1, rip1, mem1, df1, rsi1, rdi1, rcx1, oth1⟩ := pack_facts u hu.live
  generalize hs1 : runBlock packB u = s1 at p1 R1 l1 rip1 mem1 df1 rsi1 rdi1 rcx1 oth1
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
  -- the copy loop as `copy_run`: its access list
  obtain ⟨T2, t', R2, len2, ins2, acc2, -⟩ := copy_run ll member e.link 0x6a l_movsb n s1 l1 pc1 dfs1 cx1 (by omega)
    (h.text_off off1) (fun k hk p hp c => by
      rw [di1, nv_add, toNat_ofNat_lt (show k < 2 ^ 64 by omega)] at c
      subst c
      exact h.adm.dataApart _ (Or.inl ⟨by rw [toNat_ofNat_lt (by omega)]; omega,
        by rw [toNat_ofNat_lt (by omega)]; omega⟩) (Or.inl hp))
  obtain ⟨rfl, ht⟩ := ssz_child_level.run_unique p2.run R2 (by rw [p2.len, len2])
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
  have cn : canonical (pcAt e.link 0xc5) = true :=
    pcOf_canonical ll member e.link h.adm.valid 0xc5 (by rw [size_eq]; decide)
  have st : X86.step jmpI t = {t with rip := pcAt e.link 0xc5} := by
    rw [jmpI, jmp_step t lt _ _ (by rw [pt, jmp_target]; exact cn), pt, jmp_target]
  have spt : t.regs.get .rsp = SP e := by rw [others .rsp (by decide) (by decide) (by decide), sp1]
  have p3 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x6c jmpI l_jmp t pt lt tt rfl rfl
    (by simp [jmpI, accessOf_jmp, safeAcc_nil]) (by rw [spt]; exact dsp)
  have obs : observe u (((tr1 ++ tr2) ++ [(t.rip, jmpI)]).map Prod.snd) =
      observe u packB ++ (observe s1 (tr2.map Prod.snd) ++ [(t, jmpI)]) := by
    rw [List.map_append, observe_append, Run.final (R1.append R2), ← ht, List.map_append, observe_append, Run.final R1, E1,
      List.append_assoc]
    rfl
  rw [st] at p3
  refine ⟨_, _, (p1.append p2).append p3,
    ⟨lt, tt, by show t.flags.df = false; rw [ft, dfs1], rfl, spt, h.saved_off off2⟩, ?_, ?_⟩
  · rw [obs, accessList_append, accessList_append, pack_access u hu.live, hu.r15, hu.r12, hu.r13, acc2, si1, di1]
    simp [accessList, jmpI, accessOf_jmp, packAccL]
  · apply MerkleRec.calls_none
    intro x hx
    rw [obs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · have hi : x.2 ∈ packB := by
        rw [← MerkleRec.observe_instr packB u]; exact List.mem_map_of_mem hx
      exact (pack_plain x.2 hi).2
    · rcases List.mem_append.mp hx with hx | hx
      · have hi : x.2 ∈ tr2.map Prod.snd := by
          rw [← MerkleRec.observe_instr (tr2.map Prod.snd) s1]; exact List.mem_map_of_mem hx
        obtain ⟨y, hy, hy2⟩ := List.mem_map.mp hi
        rw [← hy2, ins2 y hy]; rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; rfl

end Setup

end Ssz.X86_64.ssz_level_leaf
