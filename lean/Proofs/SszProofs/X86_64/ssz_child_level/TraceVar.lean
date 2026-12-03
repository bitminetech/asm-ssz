import SszProofs.X86_64.ssz_child_level.TraceHead

/-! Exact access list and length of the variable mode path of `ssz_child_level`. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The size header reads of `n` walk turns from nested value `i`; `wk j` is the address of
the header of nested value `j`. -/
def accLoop (wk : Nat → Nat) : Nat → Nat → List DataAccess
  | _, 0 => []
  | i, n + 1 => ⟨false, nv (wk i) + 0, 8⟩ :: accLoop wk (i + 1) n

/-- The first nested value of the walk. -/
def varI0 (L : Level) (k : Nat) : Nat := if k < L.walkI then 0 else L.walkI

/-- The accesses of the variable mode path: `L` the level, `k` the index, `wk` the walk. -/
def accVar (S : Val) (a : Args) (L : Level) (k : Nat) (wk : Nat → Nat) : List DataAccess :=
  [⟨false, nv a.level + 0x40, 8⟩, ⟨false, nv a.level + 0x48, 8⟩] ++
    ((if k < L.walkI then [⟨false, nv a.level + 0x18, 8⟩] else []) ++
    (accLoop wk (varI0 L k) (k - varI0 L k) ++
    [⟨true, nv a.level + 0x40, 8⟩, ⟨true, nv a.level + 0x48, 8⟩, ⟨true, S + 0, 8⟩, ⟨true, S + 8, 8⟩,
      ⟨true, S + 0x10, 8⟩, ⟨false, nv a.level + 0x10, 8⟩]))

/-- The length of the variable mode path. -/
def nVar (L : Level) (k : Nat) : Nat :=
  6 + ((if k < L.walkI then 3 else 1) + ((5 * (k - varI0 L k) + 2) + 7))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem loopT (hm : (L m a).mode = modeVariable) :
    ∀ n i (u : Cpu), idx m a - i = n → i ≤ idx m a → Head e m a u → u.mem = M1 e → u.rip = pcAt e.link 0x6a →
      u.regs.get .rcx = nv i → u.regs.get .rdx = nv (walkFrom m i (L m a).b) →
      ∃ tr w, PT e u w tr (5 * n + 2) (accLoop (fun j => walkFrom m j (L m a).b) i n) [] ∧ Head e m a w ∧
        w.mem = M1 e ∧ w.rip = pcAt e.link 0x77 ∧
        w.regs.get .rcx = nv (idx m a) ∧ w.regs.get .rdx = nv (walkFrom m (idx m a) (L m a).b) := by
  have r := h.room
  have kM : Keep0 e (M1 e) := h.keep0_M1
  have tM : TextLoaded e.link (M1 e) := h.keep_text (keep_of0 kM)
  have ilt : idx m a < 2 ^ 64 := u64_lt m a.index
  have hcnt := h.hk
  intro n
  induction n with
  | zero =>
    intro i u hn hi hd mem pc rcx rdx
    have e1 : i = idx m a := by omega
    subst e1
    have p1 := one_pt e 0x6a (cmpR .rcx .r13) l106 u pc hd.live (by rw [mem]; exact tM) rfl rfl
    have st : X86.step (cmpR .rcx .r13) u = {u with rip := pcAt e.link 0x6d, flags := Flags.sub .q (nv (idx m a)) (nv (idx m a)) u.flags} := by
      rw [cmpR, cmpRegReg_step u hd.live, rcx, hd.r13, pc, pc_next]
    rw [st] at p1
    set u1 : Cpu := {u with rip := pcAt e.link 0x6d, flags := Flags.sub .q (nv (idx m a)) (nv (idx m a)) u.flags}
    have hae : Cc.ae.eval u1.flags = true := by
      show Cc.ae.eval (Flags.sub _ _ _ _) = true; rw [ae_sub]; simp only [Nat.lt_irrefl, decide_false, Bool.not_false]
    have p2 := jcc_pt_taken e 0x6d .ae 8 2 l109 0x77 (by decide) (by decide +kernel) u1 rfl hd.live
      (by rw [show u1.mem = M1 e from mem]; exact tM) hae h.adm.valid
    refine ⟨_, _, (p1.append p2).congr rfl rfl (by simp [cmpR, accessOf_cmpRR, accLoop]) rfl,
      Head.of hd hd.live (by show (Flags.sub _ _ _ _).df = false; rw [df_sub]; exact hd.df)
      (fun _ _ _ _ _ => rfl), mem, rfl, rcx, rdx⟩
  | succ n ih =>
    intro i u hn hi hd mem pc rcx rdx
    have ilt' : i < idx m a := by omega
    have p1 := one_pt e 0x6a (cmpR .rcx .r13) l106 u pc hd.live (by rw [mem]; exact tM) rfl rfl
    have st : X86.step (cmpR .rcx .r13) u = {u with rip := pcAt e.link 0x6d, flags := Flags.sub .q (nv i) (nv (idx m a)) u.flags} := by
      rw [cmpR, cmpRegReg_step u hd.live, rcx, hd.r13, pc, pc_next]
    rw [st] at p1
    set u1 : Cpu := {u with rip := pcAt e.link 0x6d, flags := Flags.sub .q (nv i) (nv (idx m a)) u.flags}
    have nae : Cc.ae.eval u1.flags = false := by
      show Cc.ae.eval (Flags.sub _ _ _ _) = false
      rw [ae_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt ilt]; simp [ilt']
    have p2 := jcc_pt_fall e 0x6d .ae 8 2 l109 u1 rfl hd.live (by rw [show u1.mem = M1 e from mem]; exact tM) nae
    set u2 : Cpu := {u1 with rip := pcAt e.link (0x6d + 2)}
    have l2 : u2.ms = none := hd.live
    have hdr := fun t ht => h.header_ok hm i (by omega) t ht
    obtain ⟨l3, rip3, regs3, mem3, df3⟩ := step_facts u2 l2
    obtain ⟨tr3, p3⟩ := block_pt e 0x6f stepB l_step u2 rfl
      (step_straight u2 l2 e.link (by rw [show u2.mem = M1 e from mem]; exact tM)) (plain_of stepB (by decide))
    rw [step_access u2 l2, show u2.regs.get .rdx = nv (walkFrom m i (L m a).b) from rdx] at p3
    set u3 := runBlock stepB u2
    have m3 : u3.mem = M1 e := by rw [mem3]; exact mem
    have p4 := jmp_pt e 0x75 0xfffffffffffffff3 2 l117 0x6a (by decide) (by decide +kernel)
      {u3 with rip := pcAt e.link 0x75} rfl l3 (m3 ▸ tM) h.adm.valid
    have e3 : u3 = {u3 with rip := pcAt e.link 0x75} := by
      rw [show pcAt e.link 0x75 = u3.rip by rw [rip3, show u2.rip = pcAt e.link 0x6f from rfl, pc_next]]
    rw [← e3] at p4
    have hd4 : Head e m a {u3 with rip := pcAt e.link 0x6a} := Head.of hd l3 (by
        show u3.flags.df = false; rw [df3]; exact hd.df)
      (fun g n1 n2 _ _ => by
        show u3.regs.get g = _
        rw [regs3, Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)])
    have rcx4 : ({u3 with rip := pcAt e.link 0x6a} : Cpu).regs.get .rcx = nv (i + 1) := by
      show u3.regs.get .rcx = _
      rw [regs3, Regs.get_set_same, show u2.regs.get .rcx = nv i from rcx]
      exact (nv_add_nat i 1)
    have rdx4 : ({u3 with rip := pcAt e.link 0x6a} : Cpu).regs.get .rdx = nv (walkFrom m (i + 1) (L m a).b) := by
      show u3.regs.get .rdx = _
      rw [regs3, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same,
        show u2.regs.get .rdx = nv (walkFrom m i (L m a).b) from rdx, show u2.mem = M1 e from mem,
        h.keep0_u64 kM _ 0 (by simp; have := (hdr 7 (by omega)).1; omega)
          (fun j hj => by simpa using (hdr j hj).2.1), walkFrom_succ, nv_add_nat]
      simp
    obtain ⟨tr5, w, p5, rest⟩ := ih (i + 1) {u3 with rip := pcAt e.link 0x6a} (by omega) (by omega) hd4
      (by show u3.mem = _; rw [mem3]; exact mem) rfl rcx4 rdx4
    refine ⟨_, w, (((p1.append p2).append p3).append p4).append p5 |>.congr rfl
      (by simp only [stepB, List.length_cons, List.length_nil]; omega)
      (by simp [cmpR, accessOf_cmpRR, accLoop]) rfl, rest⟩

end Setup

end Ssz.X86_64.ssz_child_level
