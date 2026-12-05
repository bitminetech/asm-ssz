import SszProofs.X86_64.ssz_decode_value.PathB7

/-! Group (b) on x86-64: `Bd` forms of the `BitList` instructions and the local words.

`bd_ldB` (`movzbl`), `bd_testD`, `bd_testQ`, `bd_inc`, `bd_bsr`, `bd_lea8`, `bd_shrI`, `bd_mov1`,
`bd_shlCl`, `bd_notD`; `ld_local`, `local_safe`, `bd_stLocal` (a store to the local at `SP + d`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt step_part)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `movzbl m8 → r32`. -/
theorem bd_ldB {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {dst base : GPR} {disp : Val}
    (hd : Wr dst)
    (ok : listed dv j [⟨.movx .zero .d .b dst (.mem {base := some base, disp := disp}), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j)
    (safe : ∀ k < 1, stack e (u.regs.get base + disp + BitVec.ofNat 64 k) ∨
      Allowed m a false (u.regs.get base + disp + BitVec.ofNat 64 k)) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get dst = BitVec.ofNat 64 (u.mem.read (u.regs.get base + disp)).toNat ∧
      (∀ g, g ≠ dst → v.regs.get g = u.regs.get g) := by
  obtain ⟨hr, hp, hm, hl⟩ := movzxB_facts u b.core.fr.live dst base disp len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.movx .zero .d .b dst (.mem {base := some base, disp := disp}), len⟩ u = _ from
        acc_movzxB u len dst base disp]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      rcases safe k hk with s | w
      · exact Or.inl s
      · exact Or.inr (Or.inr w))
    hl hm (fun g hg => by
      have hne : g ≠ dst := fun e' => hg (by rw [e']; exact hd)
      rw [hr]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]), by rw [hp, pc, pcOf_next], hm,
    by rw [hr]; simp, fun g hg => by rw [hr]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

/-- `test r32, r32`: the zero flag. -/
theorem bd_testD {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {r : GPR}
    (ok : listed dv j [⟨.bin .test .d (.reg r) (.reg r), len⟩] = true) (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧ (∀ g, v.regs.get g = u.regs.get g) ∧
      v.flags.zf = decide (u.regs.get r &&& Size.d.mask = 0) := by
  obtain ⟨hz, hr, hp, hm, hl⟩ := testD_facts u b.core.fr.live r len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.bin .test .d (.reg r) (.reg r), len⟩ u = _ from accessOf_binRegReg u len .test .d r r]
      exact safeAcc_nil _ _) hl hm (fun g _ => by rw [hr]), by rw [hp, pc, pcOf_next], hm, fun g => by rw [hr], hz⟩

/-- `test r64, r64`: the zero flag. -/
theorem bd_testQ {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {r : GPR}
    (ok : listed dv j [⟨.bin .test .q (.reg r) (.reg r), len⟩] = true) (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧ (∀ g, v.regs.get g = u.regs.get g) ∧
      v.flags.zf = decide (u.regs.get r = 0) := by
  have st1 := Ssz.X86_64.ssz_get_generalized_index.testRR_step u b.core.fr.live r len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.bin .test .q (.reg r) (.reg r), len⟩ u = _ from accessOf_binRegReg u len .test .q r r]
      exact safeAcc_nil _ _) (by rw [st1]; exact b.core.fr.live) (by rw [st1]) (fun g _ => by rw [st1]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1], fun g => by rw [st1], ?_⟩
  rw [st1]
  exact Ssz.X86_64.ssz_value_level.logic_zf _ _ _

/-- `inc r64`. -/
theorem bd_inc {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {r : GPR} (hd : Wr r)
    (ok : listed dv j [⟨.un .inc .q (.reg r), len⟩] = true) (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get r = u.regs.get r + 1#64 ∧ (∀ g, g ≠ r → v.regs.get g = u.regs.get g) := by
  have st1 := Ssz.X86_64.ssz_get_generalized_index.inc_step u b.core.fr.live r len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.un .inc .q (.reg r), len⟩ u = _ from Ssz.X86_64.ssz_get_generalized_index.acc_inc u len r]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ r := fun e' => hg (by rw [e']; exact hd)
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1],
    by rw [st1]; simp, fun g hg => by rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

/-- `bsr r32, r32`. -/
theorem bd_bsr {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {d r : GPR} (hd : Wr d)
    (ok : listed dv j [⟨.bitcnt .bsr .d d (.reg r), len⟩] = true) (pc : u.rip = pcOf dv e.link j)
    (hz : Value.isZero .d (Value.trunc .d (u.regs.get r)) = false) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get d = Value.trunc .d (BitVec.ofNat 64 (Value.bitScanReverse .d (Value.trunc .d (u.regs.get r)))) ∧
      (∀ g, g ≠ d → v.regs.get g = u.regs.get g) := by
  obtain ⟨hr, hp, hm, hl⟩ := bsrD_facts u b.core.fr.live d r len hz
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.bitcnt .bsr .d d (.reg r), len⟩ u = [] from by
        simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses]]
      exact safeAcc_nil _ _)
    hl hm (fun g hg => by
      have hne : g ≠ d := fun e' => hg (by rw [e']; exact hd)
      rw [hr]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]), by rw [hp, pc, pcOf_next], hm,
    by rw [hr]; simp, fun g hg => by rw [hr]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

/-- `lea (base, idx, 8), dst`. -/
theorem bd_lea8 {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {dst base idx : GPR}
    (hd : Wr dst)
    (ok : listed dv j [⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s8, disp := 0#64}, len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get dst = u.regs.get base + u.regs.get idx * 8#64 ∧ (∀ g, g ≠ dst → v.regs.get g = u.regs.get g) := by
  obtain ⟨hr, hp, hm, hl⟩ := lea8_facts u b.core.fr.live dst base idx len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s8, disp := 0#64}, len⟩ u =
        _ from accessOf_lea u len dst _]
      exact safeAcc_nil _ _)
    hl hm (fun g hg => by
      have hne : g ≠ dst := fun e' => hg (by rw [e']; exact hd)
      rw [hr]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]), by rw [hp, pc, pcOf_next], hm,
    by rw [hr]; simp, fun g hg => by rw [hr]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

/-- `shr $3, r64`. -/
theorem bd_shr3 {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j : Nat} {r : GPR} (hd : Wr r)
    (ok : listed dv j [⟨.shift .shr .q (.reg r) (.imm8 3#8), 4⟩] = true) (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + 4) ∧ v.mem = u.mem ∧
      v.regs.get r = u.regs.get r >>> 3 ∧ (∀ g, g ≠ r → v.regs.get g = u.regs.get g) := by
  have st1 := Ssz.X86_64.ssz_get_generalized_index.shrI_step u b.core.fr.live r 3#8 4 (by decide)
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.shift .shr .q (.reg r) (.imm8 3#8), 4⟩ u = _ from accessOf_shift u 4 r 3#8]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ r := fun e' => hg (by rw [e']; exact hd)
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1],
    by rw [st1]; simp, fun g hg => by rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

/-- `mov $1, %eax`. -/
theorem bd_mov1 {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) (pc : u.rip = pcOf dv e.link 798) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link 803 ∧ v.mem = u.mem ∧ v.regs.get .rax = 1#64 ∧
      (∀ g, g ≠ .rax → v.regs.get g = u.regs.get g) := by
  have st1 := Ssz.X86_64.ssz_get_generalized_index.movImmD_step u b.core.fr.live .rax 0x1#64 5
  refine ⟨_, h.bd_adv b i798_l pc rfl rfl (by
      rw [show accessOf i798 u = [] from by
        simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ .rax := fun e' => hg (by rw [e']; simp [Wr])
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1],
    by rw [st1]; simp; decide, fun g hg => by rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

/-- `shl %cl, %eax`. -/
theorem bd_shlCl {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) (pc : u.rip = pcOf dv e.link 803) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link 805 ∧ v.mem = u.mem ∧
      v.regs.get .rax = ((u.regs.get .rax &&& Size.d.mask) <<<
        (((u.regs.get .rcx).toNat % 256 &&& BitVec.toNat Size.b.mask % 256) % 32)) &&& Size.d.mask &&& Size.d.mask ∧
      (∀ g, g ≠ .rax → v.regs.get g = u.regs.get g) := by
  obtain ⟨hr, hp, hm, hl⟩ := shlCl_facts u b.core.fr.live
  refine ⟨_, h.bd_adv b i803_l pc rfl rfl (by
      rw [show accessOf i803 u = [] from by
        simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
      exact safeAcc_nil _ _)
    hl hm (fun g hg => by
      have hne : g ≠ .rax := fun e' => hg (by rw [e']; simp [Wr])
      rw [show (X86.step i803 u).regs = _ from hr]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [show (X86.step i803 u).rip = _ from hp, pc, pcOf_next], hm,
    by rw [show (X86.step i803 u).regs = _ from hr]; simp,
    fun g hg => by rw [show (X86.step i803 u).regs = _ from hr]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

/-- `not %eax`. -/
theorem bd_notD {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) (pc : u.rip = pcOf dv e.link 805) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link 807 ∧ v.mem = u.mem ∧
      v.regs.get .rax = ~~~(u.regs.get .rax &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask ∧
      (∀ g, g ≠ .rax → v.regs.get g = u.regs.get g) := by
  obtain ⟨hr, hp, hm, hl⟩ := notD_facts u b.core.fr.live
  refine ⟨_, h.bd_adv b i805_l pc rfl rfl (by
      rw [show accessOf i805 u = [] from by
        simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
      exact safeAcc_nil _ _)
    hl hm (fun g hg => by
      have hne : g ≠ .rax := fun e' => hg (by rw [e']; simp [Wr])
      rw [show (X86.step i805 u).regs = _ from hr]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [show (X86.step i805 u).rip = _ from hp, pc, pcOf_next], hm,
    by rw [show (X86.step i805 u).regs = _ from hr]; simp,
    fun g hg => by rw [show (X86.step i805 u).regs = _ from hr]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

/-! ## The locals -/

theorem ld_local {u : Cpu} (c : Core e m a u) (d : Nat) :
    u.mem.readSize .q (u.regs.get .rsp + BitVec.ofNat 64 d) = u.mem.readSize .q (nv (rE e - 168 + d)) := by
  rw [c.fr.rsp, h.sp_add]

theorem local_safe {u : Cpu} (c : Core e m a u) (d : Nat) (hd : d + 8 ≤ 168) :
    ∀ k < 8, stack e (u.regs.get .rsp + BitVec.ofNat 64 d + BitVec.ofNat 64 k) ∨
      Allowed m a false (u.regs.get .rsp + BitVec.ofNat 64 d + BitVec.ofNat 64 k) := by
  intro k hk
  left
  rw [c.fr.rsp]
  exact h.stack_local d hd k hk

set_option maxHeartbeats 4000000 in
/-- A store of a register to the local at `SP + d`. -/
theorem stLocal_piece {u : Cpu} {st : DState} (co : Core e m a u) (cur : CurAt e m a u st) {j len : Nat} {src : GPR} {d : Nat}
    (hd : 0x48 ≤ d ∧ d + 8 ≤ 0x78)
    (ok : listed dv j [⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}) (.reg src), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ tr v, DPiece e m a u v tr 1 ∧ Core e m a v ∧ CurAt e m a v st ∧ v.rip = pcOf dv e.link (j + len) ∧ (∀ g, v.regs.get g = u.regs.get g) ∧
      (∀ q, ¬stack e q → v.mem.read q = u.mem.read q) ∧
      v.mem.readSize .q (nv (rE e - 168 + d)) = u.regs.get src ∧
      (∀ c, c + 8 ≤ 176 → (c + 8 ≤ d ∨ d + 8 ≤ c) →
        v.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c))) ∧
      tr.map Prod.snd = [⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}) (.reg src), len⟩] ∧
      accessList (observe u (tr.map Prod.snd)) = [⟨true, SP e + BitVec.ofNat 64 d, 8⟩] := by
  have ds := h.dsp
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have st1 := movStore_step u co.fr.live src .rsp (BitVec.ofNat 64 d) len
  have ad : u.regs.get .rsp + BitVec.ofNat 64 d = nv (rE e - 168 + d) := by rw [co.fr.rsp, h.sp_add]
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ ok u pc co.fr.live co.fr.text
    rfl rfl (by
      rw [show accessOf ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}) (.reg src), len⟩ u = _ from
        accessOf_store u len .rsp src (BitVec.ofNat 64 d)]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left
      simp only at hk ⊢
      rw [co.fr.rsp]
      exact h.stack_local d (by omega) k hk) (by rw [co.fr.rsp]; exact ds)
  have hm : (X86.step ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}) (.reg src), len⟩ u).mem =
      u.mem.writeSize .q (nv (rE e - 168 + d)) (u.regs.get src) := by
    rw [st1]; show u.mem.writeSize .q (u.regs.get .rsp + BitVec.ofNat 64 d) (u.regs.get src) = _
    rw [ad]
  obtain ⟨f1, f2, f3, f4⟩ := h.frame_store (u := u)
    (v := X86.step ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}) (.reg src), len⟩ u) d
    (by right; exact hd) (u.regs.get src) hm
  have ta : TextApart e.link (nv (rE e - 168 + d)) := h.textApart_stack _ (by omega) (by omega)
  have core' : Core e m a (X86.step ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}) (.reg src), len⟩ u) :=
    h.core_keep co (by rw [st1]; exact co.fr.live) (by rw [p.run.df]; exact co.fr.df) (by rw [st1]) (by rw [st1]) (by rw [st1])
      (by rw [st1]) (by rw [hm]; exact (textLoaded_store ta).mpr co.fr.text)
      (fun c' hc' => f2 c' (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
        (Or.inl (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)))
      (fun q lo _ => f4 q lo)
  refine ⟨_, _, p, core', h.curAt_stack h.regionOffStack cur f1,
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], fun g => by rw [st1], f1, f3, f2, rfl, ?_⟩
  simp [observe, accessList, accessOf_store, co.fr.rsp]

theorem bd_stLocal {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {src : GPR} {d : Nat}
    (hd : 0x48 ≤ d ∧ d + 8 ≤ 0x78)
    (ok : listed dv j [⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}) (.reg src), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ (∀ g, v.regs.get g = u.regs.get g) ∧
      (∀ q, ¬stack e q → v.mem.read q = u.mem.read q) ∧
      v.mem.readSize .q (nv (rE e - 168 + d)) = u.regs.get src ∧
      (∀ c, c + 8 ≤ 176 → (c + 8 ≤ d ∨ d + 8 ≤ c) →
        v.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c))) := by
  obtain ⟨_, v, P, C, cur, ip, regs, off, word, kept, _, _⟩ := h.stLocal_piece b.core b.cur hd ok pc
  exact ⟨v, ⟨b.reach.append P, C, cur⟩, ip, regs, off, word, kept⟩

end Setup

end Ssz.X86_64.ssz_decode_value
