import SszProofs.X86_64.ssz_encode_value.Equal

/-! From the induction machine (stack bound 144 × levels) to the contract's machine (stack
bound 12 × 144 bytes): an admissible entry of the contract's machine, with its stack region
cut to 144 × levels bytes, is an admissible entry of the induction machine, and a run's
guarantees carry over. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference

theorem stack_iff_gen (e : Env) (hb0 : 1 ≤ e.bound) (hb : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8) (hb2 : e.bound < 2 ^ 64)
    (hr : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64) (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat + 8 - e.bound ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have low : (stackLow e).toNat = (e.cpu.regs.get .rsp).toNat + 8 - e.bound := by
    unfold stackLow
    rw [BitVec.toNat_sub, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have := (e.cpu.regs.get .rsp).isLt
    rw [show (8 : Val).toNat = 8 from rfl, Nat.mod_eq_of_lt hb2]
    by_cases c : (e.cpu.regs.get .rsp).toNat + 8 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt c]; omega
    · have : (e.cpu.regs.get .rsp).toNat + 8 = 2 ^ 64 := by omega
      rw [this, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  unfold Machine.stack
  rw [delta_toNat, low]
  have := p.isLt
  omega

/-- The entry with the stack region cut to `b` bytes. -/
def cut (e : Env) (b : Nat) : Env := {e with bound := b}

theorem cut_link (e : Env) (b : Nat) : (cut e b).link = e.link := rfl
theorem cut_cpu (e : Env) (b : Nat) : (cut e b).cpu = e.cpu := rfl
theorem cut_bound (e : Env) (b : Nat) : (cut e b).bound = b := rfl

section
variable (e : Env) (b : Nat) (f : X86.Cpu) (T : List (Val × X86.Instr))
theorem pc_status : (project (cut e b) f T).status = (project e f T).status := rfl
theorem pc_after : (project (cut e b) f T).after = (project e f T).after := rfl
theorem pc_calls : (project (cut e b) f T).calls = (project e f T).calls := rfl
theorem pc_steps : (project (cut e b) f T).steps = (project e f T).steps := rfl
theorem pc_stack : (project (cut e b) f T).stack = (project e f T).stack := rfl
theorem pc_reads : (project e f T).reads = dataBytes e false (observe e.cpu (T.map Prod.snd)) := rfl
theorem pc_writes : (project e f T).writes = dataBytes e true (observe e.cpu (T.map Prod.snd)) := rfl
theorem pc_reads' : (project (cut e b) f T).reads = dataBytes (cut e b) false (observe e.cpu (T.map Prod.snd)) := rfl
theorem pc_writes' : (project (cut e b) f T).writes = dataBytes (cut e b) true (observe e.cpu (T.map Prod.snd)) := rfl
theorem exec_cut (r : Ssz.X86_64.Run e.link e.cpu T f) (c : closes 0 T = true) :
    Exec (cut e b) f (project (cut e b) f T) := ⟨T, r, c, rfl⟩
theorem exec_uncut (run : Ssz.Contract.Run) : Exec (cut e b) f run → ∃ T', Exec e f (project e f T') :=
  fun ⟨T', r, c, _⟩ => ⟨T', T', r, c, rfl⟩
theorem returned_cut : Returned (cut e b) f → Returned e f := id
end

theorem cut_stack {e : Env} {b : Nat} (hb0 : 1 ≤ b) (hb : b ≤ e.bound) (hb1 : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8)
    (hb2 : e.bound < 2 ^ 64) (hr : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64) (p : Address)
    (hp : stack (cut e b) p) : stack e p := by
  have hc : (cut e b).cpu = e.cpu := rfl
  have hcb : (cut e b).bound = b := rfl
  have h1 := (stack_iff_gen (cut e b) (by rw [hcb]; omega) (by rw [hcb, hc]; omega) (by rw [hcb]; omega)
    (by rw [hc]; exact hr) p).mp hp
  simp only [cut] at h1
  rw [stack_iff_gen e (by omega) hb1 hb2 hr]
  omega

end Ssz.X86_64.ssz_encode_value

namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference

theorem dataBytes_cut {e : Env} {b : Nat} (sub : ∀ p, stack (cut e b) p → stack e p) (w : Bool)
    (obs : List (X86.Cpu × X86.Instr)) (p : Address) (hp : p ∈ dataBytes e w obs) : p ∈ dataBytes (cut e b) w obs := by
  unfold dataBytes at hp ⊢
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp ⊢
  exact ⟨hp.1, fun s => hp.2.1 (sub p s), hp.2.2⟩

theorem stackBound_eq (m : Bytes) (a : Args) : spec.stackBound .x86_64 m a = 1728 := rfl

theorem adm_cut {e : Env} {m : Bytes} {a : Args}
    (A : Admissible ev (args a) (readable m a) (writable m a) e m) (b : Nat) (b0 : 1 ≤ b) (b1 : b ≤ e.bound)
    (b2 : e.bound < 2 ^ 64) :
    Admissible ev (args a) (readable m a) (writable m a) (cut e b) m := by
  have rf := A.stackFits
  have sub : ∀ p, stack (cut e b) p → stack e p := fun p hp => cut_stack b0 b1 rf.1 b2 rf.2 p hp
  exact {
    valid := A.valid
    loaded := A.loaded
    live := A.live
    pc := A.pc
    memory := A.memory
    argCount := A.argCount
    argFit := A.argFit
    argValues := A.argValues
    direction := A.direction
    aligned := A.aligned
    stackFits := ⟨by show b ≤ (e.cpu.regs.get .rsp).toNat + 8; omega, rf.2⟩
    returnCanonical := A.returnCanonical
    stackApart := fun p hp => A.stackApart p (sub p hp)
    dataApart := A.dataApart
    codePerm := A.codePerm
    stackPerm := fun p hp => A.stackPerm p (sub p hp)
    readPerm := A.readPerm
    writePerm := A.writePerm }

theorem shrink_at (EL : specL.Equal .x86_64 stepB machineL) (e : Env) (m : Bytes) (a : Args)
    (he : Ssz.Contract.EncodeValue.entry m a) (A : Admissible ev (args a) (readable m a) (writable m a) e m)
    (hbd : e.bound = 1728) :
    (∃ f run, Exec e f run) ∧ ∀ f run, Exec e f run →
      spec.Guarantees .x86_64 stepB (stack e) m a run ∧ Returned e f := by
  have lvle : lv m a ≤ 12 := he.2.2.2.2.2.2.2.2.2.2.2.2.2
  have lv1 := lv_pos he
  have rf := A.stackFits
  have b0 : 1 ≤ boundL m a := by unfold boundL; omega
  have b1 : boundL m a ≤ e.bound := by unfold boundL; rw [hbd]; omega
  have sub : ∀ p, stack (cut e (boundL m a)) p → stack e p :=
    fun p hp => cut_stack b0 b1 rf.1 (by rw [hbd]; omega) rf.2 p hp
  have A' : Admissible ev (args a) (readable m a) (writable m a) (cut e (boundL m a)) m :=
    adm_cut A _ b0 b1 (by rw [hbd]; omega)
  have EA := EL (cut e (boundL m a)) m a he ⟨A', rfl⟩
  have E1 : (∃ f run, Exec (cut e (boundL m a)) f run) := EA.1
  have E2 : ∀ f run, Exec (cut e (boundL m a)) f run →
      specL.Guarantees .x86_64 stepB (stack (cut e (boundL m a))) m a run ∧ Returned (cut e (boundL m a)) f := EA.2
  obtain ⟨f, run, hex⟩ := E1
  obtain ⟨T, hT⟩ := exec_uncut e _ f run hex
  refine ⟨⟨f, _, hT⟩, fun f' run' ex => ?_⟩
  obtain ⟨T', hrun', hcl', hr⟩ := ex
  obtain ⟨G, Rt⟩ := E2 f' _ (exec_cut e (boundL m a) f' T' hrun' hcl')
  rw [hr]
  refine ⟨{
    result := by rw [← pc_status e (boundL m a), ← pc_after e (boundL m a)]; exact G.result
    writes := fun p hp => G.writes p (by rw [pc_writes']; rw [pc_writes] at hp; exact dataBytes_cut sub true _ p hp)
    reads := fun p hp => G.reads p (by rw [pc_reads']; rw [pc_reads] at hp; exact dataBytes_cut sub false _ p hp)
    unchanged := fun p nw ns => by
      rw [← pc_after e (boundL m a)]; exact G.unchanged p nw (fun s => ns (sub p s))
    rollback := fun hs p hp => by
      rw [← pc_after e (boundL m a)]; exact G.rollback (by rw [pc_status]; exact hs) p hp
    calls := fun c hc => G.calls c (by rw [pc_calls]; exact hc)
    stack := by
      have gst := G.stack
      rw [pc_stack] at gst
      refine Nat.le_trans gst ?_
      show boundL m a ≤ 1728
      unfold boundL; omega
    steps := by have := G.steps; rw [pc_steps] at this; exact this }, returned_cut e _ f' Rt⟩

/-- `ssz_encode_value` meets its contract on x86-64, given the body of one call. -/
theorem equal_of_body (hB : BodyOK) : spec.Equal .x86_64 stepB machine := by
  have EL := equalL_of_body hB
  intro e m a he adm
  exact shrink_at EL e m a he adm.1 adm.2

end Ssz.X86_64.ssz_encode_value
