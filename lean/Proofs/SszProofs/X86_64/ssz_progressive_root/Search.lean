import SszProofs.X86_64.ssz_progressive_root.Final
import SszReference.Progressive.Spine

/-! The first loop of `ssz_progressive_root` (0x4f to 0x6f): it ends at 0x71 with `rax`, `rcx` the
pair `spineLast count lo d` of the reference, in at most `6 * (64 - d) + 8` instructions. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The memory the first loop keeps. -/
structure MemOK (e : Env) (m : Bytes) (a : Args) (M : Mem) : Prop where
  off : ∀ p, ¬stack e p → ¬Within a.out 32 p → M.read p = m p
  zero : ∀ i < 32, M.read (nv (a.out + i)) = 0
  saved : Saved e M
  sD : M.readSize .q (fs e 0x10) = nv (d0 m a)

/-- The registers and memory every state of the loops shares. -/
structure Base (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  r12 : u.regs.get .r12 = nv a.level
  r13 : u.regs.get .r13 = nv a.work
  r14 : u.regs.get .r14 = nv a.out
  rsi : u.regs.get .rsi = nv (cnt m a)
  mem : MemOK e m a u.mem

theorem AtC.base {e : Env} {m : Bytes} {a : Args} {u : Cpu} (c : AtC e m a u) : Base e m a u :=
  ⟨c.live, c.df, c.rsp, c.rbx, c.r12, c.r13, c.r14, c.rsi, ⟨c.off, c.zero, c.saved, c.sD⟩⟩

theorem Base.transfer {e : Env} {m : Bytes} {a : Args} {u : Cpu} (b : Base e m a u) (v : Cpu) (live : v.ms = none)
    (df : v.flags.df = false)
    (regs : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .rsi → v.regs.get g = u.regs.get g)
    (mem : v.mem = u.mem) : Base e m a v :=
  ⟨live, df, by rw [regs _ (by simp)]; exact b.rsp, by rw [regs _ (by simp)]; exact b.rbx,
    by rw [regs _ (by simp)]; exact b.r12, by rw [regs _ (by simp)]; exact b.r13,
    by rw [regs _ (by simp)]; exact b.r14, by rw [regs _ (by simp)]; exact b.rsi, by rw [mem]; exact b.mem⟩

theorem shl_one (d : Nat) (hd : d < 64) : (1#64 <<< d : Val) = nv (2 ^ d) := by
  apply BitVec.eq_of_toNat_eq
  have h : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hd
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt h]
  show 1 <<< d % 2 ^ 64 = 2 ^ d
  rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt h]

theorem nv_sub_nv (lo cnt : Nat) (hl : lo ≤ cnt) (hc : cnt < 2 ^ 64) : nv cnt - nv lo = nv (cnt - lo) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hc, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  have : 2 ^ 64 - lo + cnt = (cnt - lo) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem nv_add_nv (x y : Nat) (h : x + y < 2 ^ 64) : nv x + nv y = nv (x + y) := by
  rw [nv_add, toNat_ofNat_lt (by omega)]

/-- The number of instructions of the first loop from `(lo, d)` with fuel `n`: a function of the numbers only. -/
def sLen (c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, lo, d => if 64 ≤ d then 2 else if c - lo ≤ 2 ^ d then 8 else 11 + sLen c n (lo + 2 ^ d) (d + 2)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- `cmp $64, %rcx` and its `jae`: to 0x71 when `64 ≤ d`, else to 0x55. -/
theorem search_cmp (u : Cpu) (b : Base e m a u) (pc : u.rip = pcAt e.link 0x4f) (d : Nat) (hd : d < 2 ^ 64)
    (hcx : u.regs.get .rcx = nv d) :
    ∃ tr v, AP e m a N u v tr 2 [] ∧ Base e m a v ∧ (∀ g, v.regs.get g = u.regs.get g) ∧ v.mem = u.mem ∧
      v.rip = (if 64 ≤ d then pcAt e.link 0x71 else pcAt e.link 0x55) := by
  have t0 : TextLoaded e.link u.mem := h.text_off2 b.mem.off
  have dsp : (e.cpu.regs.get .rsp + 8 - u.regs.get .rsp).toNat ≤ N := by rw [b.rsp]; exact h.dsp
  have p1 := one_ap (e := e) (m := m) (a := a) (N := N) 0x4f (cmpRI .rcx 0x40) l_cmp u pc b.live t0
    rfl rfl (by simp [cmpRI, accessOf_binRegImm]) dsp
  have e1 : X86.step (cmpRI .rcx 0x40) u = {u with rip := u.rip + BitVec.ofNat 64 4, flags := Flags.sub .q (u.regs.get .rcx) 0x40 u.flags} :=
    cmpRI_step u b.live .rcx 0x40 4
  generalize hv1 : X86.step (cmpRI .rcx 0x40) u = v1 at p1 e1
  have fl : v1.ms = none := by rw [e1]; exact b.live
  have fr : ∀ g, v1.regs.get g = u.regs.get g := fun g => by rw [e1]
  have fm : v1.mem = u.mem := by rw [e1]
  have fd : v1.flags.df = false := by
    rw [e1]; show (Flags.sub .q (u.regs.get .rcx) 0x40 u.flags).df = false
    rw [df_sub]; exact b.df
  have pc1 : v1.rip = pcAt e.link 0x53 := by rw [e1]; show u.rip + BitVec.ofNat 64 4 = _; rw [pc]; exact pcOf_next pr e.link 0x4f 4
  have p2 := jcc_ap (e := e) (m := m) (a := a) (N := N) 0x53 0x71 .ae 0x1c l_jae1 (t_jae1 e.link) (by decide)
    h.adm.valid v1 pc1 fl (by rw [fm]; exact t0) (by rw [fr]; exact dsp)
  have ev : Cc.ae.eval v1.flags = decide (64 ≤ d) := by
    rw [e1]; show Cc.ae.eval (Flags.sub .q (u.regs.get .rcx) 0x40 u.flags) = _
    rw [ae_sub', hcx, toNat_ofNat_lt hd]; rfl
  simp only [ev] at p2
  refine ⟨_, _, p1.append p2, b.transfer _ fl fd (fun g _ => fr g) fm, fr, fm, ?_⟩
  by_cases c : 64 ≤ d
  · simp [c]
  · simp [c]

/-- `levB` and the `jbe` at 0x66: rdx = 2^d; to 0x71 when `count - lo ≤ 2^d`, else to 0x68. -/
theorem search_mid (u : Cpu) (b : Base e m a u) (pc : u.rip = pcAt e.link 0x55) (d lo : Nat) (hd : d < 64)
    (hcx : u.regs.get .rcx = nv d) (hax : u.regs.get .rax = nv lo) (hl : lo ≤ cnt m a) (hc : cnt m a < 2 ^ 64) :
    ∃ tr v, AP e m a N u v tr 6 [] ∧ Base e m a v ∧ v.mem = u.mem ∧ v.regs.get .rax = nv lo ∧
      v.regs.get .rcx = nv d ∧ v.regs.get .rdx = nv (2 ^ d) ∧
      v.rip = (if cnt m a - lo ≤ 2 ^ d then pcAt e.link 0x71 else pcAt e.link 0x68) := by
  have t0 : TextLoaded e.link u.mem := h.text_off2 b.mem.off
  have dsp : (e.cpu.regs.get .rsp + 8 - u.regs.get .rsp).toNat ≤ N := by rw [b.rsp]; exact h.dsp
  obtain ⟨tr1, p1⟩ := block_ap (e := e) (m := m) (a := a) (N := N) 0x55 levB l_lev u pc
    (lev_straight u b.live e.link t0) lev_plain (by rw [lev_access u b.live]; exact safeAcc_nil _ _)
    (fun x hx => by rw [lev_rsp u b.live x hx, b.rsp]; exact h.dsp)
  have p1 := p1.congr (lev_access u b.live)
  obtain ⟨l1, rip1, mem1, df1, rdx1, r81, ⟨f0, fl1⟩, oth1⟩ := lev_facts u b.live
  generalize hs1 : runBlock levB u = s1 at p1 l1 rip1 mem1 df1 rdx1 r81 fl1 oth1
  have pc1 : s1.rip = pcAt e.link 0x66 := by rw [rip1, pc]; exact pcOf_next pr e.link 0x55 17
  have t1 : TextLoaded e.link s1.mem := by rw [mem1]; exact t0
  have rsp1 : s1.regs.get .rsp = SP e := by rw [oth1 .rsp (by decide) (by decide), b.rsp]
  have p2 := jcc_ap (e := e) (m := m) (a := a) (N := N) 0x66 0x71 .be 9 l_jbe (t_jbe e.link) (by decide)
    h.adm.valid s1 pc1 l1 t1 (by rw [rsp1]; exact h.dsp)
  have a1 : u.regs.get .rsi - u.regs.get .rax = nv (cnt m a - lo) := by rw [b.rsi, hax]; exact nv_sub_nv lo _ hl hc
  have a2 : (1#64 <<< ((u.regs.get .rcx).toNat % 64) : Val) = nv (2 ^ d) := by
    rw [hcx, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hd]; exact shl_one d hd
  have ev : Cc.be.eval s1.flags = decide (cnt m a - lo ≤ 2 ^ d) := by
    have h2 : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hd
    rw [fl1, be_sub', a1, a2, toNat_ofNat_lt (by omega), toNat_ofNat_lt h2]
  simp only [ev] at p2
  have gg (g : GPR) (n1 : g ≠ .rdx) (n2 : g ≠ .r8) : s1.regs.get g = u.regs.get g := oth1 g n1 n2
  refine ⟨_, _, p1.append p2, b.transfer _ l1 (by show s1.flags.df = false; rw [df1]; exact b.df)
    (fun g hg => by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact gg _ (by decide) (by decide)) mem1,
    mem1, by rw [gg .rax (by decide) (by decide), hax], by rw [gg .rcx (by decide) (by decide), hcx],
    by rw [rdx1, a2], ?_⟩
  by_cases c : cnt m a - lo ≤ 2 ^ d
  · simp [c]
  · simp [c]

/-- `stepB` and the `jmp` at 0x6f: lo += 2^d, d += 2, back to 0x4f. -/
theorem search_next (u : Cpu) (b : Base e m a u) (pc : u.rip = pcAt e.link 0x68) (d lo : Nat)
    (hcx : u.regs.get .rcx = nv d) (hax : u.regs.get .rax = nv lo) (hdx : u.regs.get .rdx = nv (2 ^ d))
    (hw : lo + 2 ^ d < 2 ^ 64) (hd : d + 2 < 2 ^ 64) :
    ∃ tr v, AP e m a N u v tr 3 [] ∧ Base e m a v ∧ v.mem = u.mem ∧ v.regs.get .rax = nv (lo + 2 ^ d) ∧
      v.regs.get .rcx = nv (d + 2) ∧ v.rip = pcAt e.link 0x4f := by
  have t0 : TextLoaded e.link u.mem := h.text_off2 b.mem.off
  obtain ⟨tr1, p1⟩ := block_ap (e := e) (m := m) (a := a) (N := N) 0x68 stepB l_step u pc
    (step_straight u b.live e.link t0) step_plain (by rw [step_access u b.live]; exact safeAcc_nil _ _)
    (fun x hx => by rw [step_rsp u b.live x hx, b.rsp]; exact h.dsp)
  have p1 := p1.congr (step_access u b.live)
  obtain ⟨l1, rip1, mem1, df1, rax1, rcx1, oth1⟩ := step_facts u b.live
  generalize hs1 : runBlock stepB u = s1 at p1 l1 rip1 mem1 df1 rax1 rcx1 oth1
  have pc1 : s1.rip = pcAt e.link 0x6f := by rw [rip1, pc]; exact pcOf_next pr e.link 0x68 7
  have t1 : TextLoaded e.link s1.mem := by rw [mem1]; exact t0
  have rsp1 : s1.regs.get .rsp = SP e := by rw [oth1 .rsp (by decide) (by decide), b.rsp]
  have p2 := jmp_ap (e := e) (m := m) (a := a) (N := N) 0x6f 0x4f 0xffffffffffffffde l_jmp1 (t_jmp1 e.link)
    (by decide) h.adm.valid s1 pc1 l1 t1 (by rw [rsp1]; exact h.dsp)
  have gg (g : GPR) (n1 : g ≠ .rax) (n2 : g ≠ .rcx) : s1.regs.get g = u.regs.get g := oth1 g n1 n2
  refine ⟨_, _, p1.append p2, b.transfer _ l1 (by show s1.flags.df = false; rw [df1]; exact b.df)
    (fun g hg => by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact gg _ (by decide) (by decide)) mem1,
    mem1, ?_, ?_, rfl⟩
  · show s1.regs.get .rax = _
    rw [rax1, hax, hdx, nv_add_nv _ _ hw]
  · show s1.regs.get .rcx = _
    rw [rcx1, hcx]
    rw [show (2 : Val) = nv 2 from rfl, nv_add]; rfl

/-- The first loop, by induction on `count - lo`. -/
theorem search_loop : ∀ (n lo d j : Nat) (u : Cpu), cnt m a - lo ≤ n → SearchInv (cnt m a) lo d j → Base e m a u →
    u.rip = pcAt e.link 0x4f → u.regs.get .rax = nv lo → u.regs.get .rcx = nv d →
    ∃ tr f k, k ≤ 6 * (64 - d) + 8 ∧ k = sLen (cnt m a) n lo d ∧ AP e m a N u f tr k [] ∧ Base e m a f ∧ f.mem = u.mem ∧
      f.regs.get .rax = nv (spineLast (cnt m a) lo d).1 ∧ f.regs.get .rcx = nv (spineLast (cnt m a) lo d).2 ∧
      f.rip = pcAt e.link 0x71 := by
  have hc : cnt m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  intro n
  induction n with
  | zero =>
    intro lo d j u hn hi
    obtain ⟨_, _, hlt⟩ := hi
    omega
  | succ n ih =>
    intro lo d j u hn hi b pc hax hcx
    have hi' := hi
    obtain ⟨hdm, hlo, hlt⟩ := hi
    have hlt2 : spineLo j < cnt m a := by rw [← hlo]; exact hlt
    have h32 : j ≤ 32 := level_le_32 hc hlt2
    have hd64 : d ≤ 64 := by omega
    have hev : d % 2 = 0 := by omega
    have hdl : d < 2 ^ 64 := by omega
    obtain ⟨tr1, v1, p1, b1, r1, m1, rip1⟩ := h.search_cmp u b pc d hdl hcx
    by_cases c64 : 64 ≤ d
    · rw [if_pos c64] at rip1
      have hng : ¬ SearchGo (cnt m a) lo d := fun hg => by have := hg.1; omega
      refine ⟨_, v1, 2, by omega, by simp [sLen, c64], p1, b1, m1, ?_, ?_, rip1⟩
      · rw [r1, hax]
        have hg' : ¬ (d < 64 ∧ 2 ^ d < cnt m a - lo) := hng
        rw [spineLast, dif_neg hg']
      · rw [r1, hcx]
        have hg' : ¬ (d < 64 ∧ 2 ^ d < cnt m a - lo) := hng
        rw [spineLast, dif_neg hg']
    · rw [if_neg c64] at rip1
      have hd : d < 64 := by omega
      obtain ⟨tr2, v2, p2, b2, m2, ax2, cx2, dx2, rip2⟩ :=
        h.search_mid v1 b1 rip1 d lo hd (by rw [r1, hcx]) (by rw [r1, hax]) (by omega) hc
      by_cases cle : cnt m a - lo ≤ 2 ^ d
      · rw [if_pos cle] at rip2
        have hng : ¬ SearchGo (cnt m a) lo d := fun hg => by have := hg.2; omega
        have hg' : ¬ (d < 64 ∧ 2 ^ d < cnt m a - lo) := hng
        refine ⟨_, v2, 2 + 6, by omega, by simp [sLen, c64, cle], p1.append p2, b2, by rw [m2, m1], ?_, ?_, rip2⟩
        · rw [ax2, spineLast, dif_neg hg']
        · rw [cx2, spineLast, dif_neg hg']
      · rw [if_neg cle] at rip2
        have hg : SearchGo (cnt m a) lo d := ⟨hd, by omega⟩
        obtain ⟨hlt', hw, hd2, hp⟩ := search_step_nowrap hc hev hg
        obtain ⟨tr3, v3, p3, b3, m3, ax3, cx3, rip3⟩ := h.search_next v2 b2 rip2 d lo cx2 ax2 dx2 hw (by omega)
        have hv := search_variant hg
        obtain ⟨tr4, f, k, hk, hkl, p4, b4, m4, ax4, cx4, rip4⟩ :=
          ih (lo + 2 ^ d) (d + 2) (j + 1) v3 (by omega) (search_step_inv hi' hg) b3 rip3 ax3 cx3
        have eqL : spineLast (cnt m a) lo d = spineLast (cnt m a) (lo + 2 ^ d) (d + 2) := by
          rw [spineLast, dif_pos (show d < 64 ∧ 2 ^ d < cnt m a - lo from hg)]
        refine ⟨_, f, 2 + 6 + (3 + k), by omega, by simp only [sLen, if_neg c64, if_neg cle, hkl]; omega, (p1.append p2).append (p3.append p4), b4, by rw [m4, m3, m2, m1], ?_, ?_, rip4⟩
        · rw [ax4, eqL]
        · rw [cx4, eqL]

end Setup

end Ssz.X86_64.ssz_progressive_root
