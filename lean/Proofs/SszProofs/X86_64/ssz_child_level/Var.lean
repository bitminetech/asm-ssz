import SszProofs.X86_64.ssz_child_level.Fields

/-! The variable mode path of `ssz_child_level`: the walk fields, the restart, the walk
loop at label 3 with its invariant against `walkFrom` (`walkScan`), and label 4. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem Head.of {e : Env} {m : Bytes} {a : Args} {u w : Cpu} (hd : Head e m a u) (live : w.ms = none)
    (df : w.flags.df = false) (same : ∀ g, g ≠ .rcx → g ≠ .rdx → g ≠ .rax → g ≠ .rsi → w.regs.get g = u.regs.get g) :
    Head e m a w :=
  ⟨live, df, by rw [same _ (by decide) (by decide) (by decide) (by decide)]; exact hd.rsp,
    by rw [same _ (by decide) (by decide) (by decide) (by decide)]; exact hd.rbx,
    by rw [same _ (by decide) (by decide) (by decide) (by decide)]; exact hd.r12,
    by rw [same _ (by decide) (by decide) (by decide) (by decide)]; exact hd.r13,
    by rw [same _ (by decide) (by decide) (by decide) (by decide)]; exact hd.r14,
    by rw [same _ (by decide) (by decide) (by decide) (by decide)]; exact hd.rbp,
    by rw [same _ (by decide) (by decide) (by decide) (by decide)]; exact hd.r15⟩

theorem walkFrom_succ (m : Bytes) (i v : Nat) : walkFrom m (i + 1) v = walkFrom m i v + u64At m (walkFrom m i v) := by
  rw [MerkleLevels.walkFrom_add]; rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The size header of nested value `j` of a variable-mode level is readable and off `level`. -/
theorem header_ok (hm : (L m a).mode = modeVariable) (j : Nat) (hj : j < (L m a).count) (t : Nat) (ht : t < 8) :
    walkFrom m j (L m a).b + t < 2 ^ 64 ∧ readable m a (nv (walkFrom m j (L m a).b + t)) ∧
      ¬walkBytes a.level (nv (walkFrom m j (L m a).b + t)) := by
  obtain ⟨_, hv, hsub⟩ := ChildMain.child_slot m a.desc a.node a.slot (L m a) j h.hv h.hL h.hmode (by rw [hm]; decide) hj
  rw [ChildSlot.childSlot_var _ _ _ _ hm] at hv hsub
  simp only at hv hsub
  obtain ⟨h8, hfit, hspan, _⟩ := Frame.nested_header (descriptorAt m a.desc) h.allValid m _ _
    (by decide : formNested ≠ formPlace) hv
  simp only at h8 hfit hspan
  have lt : walkFrom m j (L m a).b + t < 2 ^ 64 := by omega
  have w : Within (walkFrom m j (L m a).b) (u64At m (walkFrom m j (L m a).b)) (nv (walkFrom m j (L m a).b + t)) := by
    show _ ≤ (nv _).toNat ∧ (nv _).toNat < _
    rw [toNat_ofNat_lt lt]; omega
  have par := hsub _ (by rw [hspan]; exact w)
  refine ⟨lt, Or.inr (Or.inr (Or.inr par)), fun wb => ?_⟩
  have := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ par
  apply this
  unfold walkBytes Within at wb; unfold Within levelSize; omega

theorem var_start (hm : (L m a).mode = modeVariable) :
    (L m a).walkI ≤ idx m a → (L m a).walkV = walkFrom m (L m a).walkI (L m a).b :=
  LevelBounds.walk_fields (D m a) m a.node a.slot (L m a) (idx m a) h.hL.2 hm

/-- The walk loop at label 3 (offset 0x6a), `n` turns from `i` to `idx`. -/
theorem loop (hm : (L m a).mode = modeVariable) :
    ∀ n i (u : Cpu), idx m a - i = n → i ≤ idx m a → Head e m a u → u.mem = M1 e → u.rip = pcAt e.link 0x6a →
      u.regs.get .rcx = nv i → u.regs.get .rdx = nv (walkFrom m i (L m a).b) →
      ∃ tr w, Piece e m a u w tr (5 * n + 2) ∧ Head e m a w ∧ w.mem = M1 e ∧ w.rip = pcAt e.link 0x77 ∧
        w.regs.get .rcx = nv (idx m a) ∧ w.regs.get .rdx = nv (walkFrom m (idx m a) (L m a).b) := by
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have kM : Keep0 e (M1 e) := h.keep0_M1
  have tM : TextLoaded e.link (M1 e) := h.keep_text (keep_of0 kM)
  have hcnt := h.hk
  have ilt : idx m a < 2 ^ 64 := u64_lt m a.index
  intro n
  induction n with
  | zero =>
    intro i u hn hi hd mem pc rcx rdx
    have e1 : i = idx m a := by omega
    subst e1
    have p1 := one_piece e m a 0x6a (cmpR .rcx .r13) l106 u pc hd.live (by rw [mem]; exact tM) rfl rfl
      (by simp [cmpR, accessOf_cmpRR, safeAcc_nil]) (by rw [hd.rsp]; exact dsp)
    have st : X86.step (cmpR .rcx .r13) u = {u with rip := pcAt e.link 0x6d, flags := Flags.sub .q (nv (idx m a)) (nv (idx m a)) u.flags} := by
      rw [cmpR, cmpRegReg_step u hd.live, rcx, hd.r13, pc, pc_next]
    rw [st] at p1
    set u1 : Cpu := {u with rip := pcAt e.link 0x6d, flags := Flags.sub .q (nv (idx m a)) (nv (idx m a)) u.flags}
    have hae : Cc.ae.eval u1.flags = true := by
      show Cc.ae.eval (Flags.sub _ _ _ _) = true; rw [ae_sub]; simp only [Nat.lt_irrefl, decide_false, Bool.not_false]
    have p2 := jcc_piece_taken e m a 0x6d .ae 8 2 l109 0x77 (by decide) (by decide +kernel) u1 rfl hd.live
      (by rw [show u1.mem = M1 e from mem]; exact tM) hae
      (by rw [show u1.regs.get .rsp = SP e from hd.rsp]; exact dsp) h.adm.valid
    refine ⟨_, _, p1.append p2, Head.of hd hd.live (by show (Flags.sub _ _ _ _).df = false; rw [df_sub]; exact hd.df)
      (fun _ _ _ _ _ => rfl), mem, rfl, rcx, rdx⟩
  | succ n ih =>
    intro i u hn hi hd mem pc rcx rdx
    have ilt' : i < idx m a := by omega
    have p1 := one_piece e m a 0x6a (cmpR .rcx .r13) l106 u pc hd.live (by rw [mem]; exact tM) rfl rfl
      (by simp [cmpR, accessOf_cmpRR, safeAcc_nil]) (by rw [hd.rsp]; exact dsp)
    have st : X86.step (cmpR .rcx .r13) u = {u with rip := pcAt e.link 0x6d, flags := Flags.sub .q (nv i) (nv (idx m a)) u.flags} := by
      rw [cmpR, cmpRegReg_step u hd.live, rcx, hd.r13, pc, pc_next]
    rw [st] at p1
    set u1 : Cpu := {u with rip := pcAt e.link 0x6d, flags := Flags.sub .q (nv i) (nv (idx m a)) u.flags}
    have nae : Cc.ae.eval u1.flags = false := by
      show Cc.ae.eval (Flags.sub _ _ _ _) = false
      rw [ae_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt ilt]; simp [ilt']
    have p2 := jcc_piece_fall e m a 0x6d .ae 8 2 l109 u1 rfl hd.live (by rw [show u1.mem = M1 e from mem]; exact tM) nae
      (by show _ ≤ _; rw [show u1.regs.get .rsp = SP e from hd.rsp]; exact dsp)
    set u2 : Cpu := {u1 with rip := pcAt e.link (0x6d + 2)}
    have l2 : u2.ms = none := hd.live
    obtain ⟨_, hok, nw⟩ := h.header_ok hm i (by omega) 0 (by omega)
    have hdr := fun t ht => h.header_ok hm i (by omega) t ht
    have bnd := ((MerkleWalkBounds.ChildLevel.child_nowrap m a h.entry).2.2 hm i (by omega)).2 (by omega)
    have safe : SafeAcc e m a (accessList (observe u2 stepB)) := by
      rw [step_access u2 l2]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      simp only at hj ⊢
      right; right
      simp only [Allowed, Bool.false_eq_true, if_false]
      left
      rw [show u2.regs.get .rdx = nv (walkFrom m i (L m a).b) from rdx, nv_add, ← BitVec.ofNat_add]
      exact (hdr j hj).2.1
    obtain ⟨l3, rip3, regs3, mem3, df3⟩ := step_facts u2 l2
    obtain ⟨tr3, p3⟩ := block_piece e m a 0x6f stepB l_step u2 rfl
      (step_straight u2 l2 e.link (by rw [show u2.mem = M1 e from mem]; exact tM))
      (plain_of stepB (by decide)) safe (fun x hx => by rw [step_rsp u2 l2 x hx]; exact (hd.rsp ▸ dsp))
    set u3 := runBlock stepB u2
    have m3 : u3.mem = M1 e := by rw [mem3]; exact mem
    have d3 : (e.cpu.regs.get .rsp + 8 - u3.regs.get .rsp).toNat ≤ 104 := by
      rw [regs3, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
      exact (hd.rsp ▸ dsp)
    have p4 := jmp_piece e m a 0x75 0xfffffffffffffff3 2 l117 0x6a (by decide) (by decide +kernel)
      {u3 with rip := pcAt e.link 0x75} rfl l3 (m3 ▸ tM) d3 h.adm.valid
    have e3 : u3 = {u3 with rip := pcAt e.link 0x75} := by
      rw [show pcAt e.link 0x75 = u3.rip by rw [rip3, show u2.rip = pcAt e.link 0x6f from rfl, pc_next]]
    rw [← e3] at p4
    -- the next turn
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
    refine ⟨_, w, (((p1.append p2).append p3).append p4).append p5 |>.congr rfl (by simp only [stepB, List.length_cons, List.length_nil]; omega), rest⟩

end Setup

end Ssz.X86_64.ssz_child_level
