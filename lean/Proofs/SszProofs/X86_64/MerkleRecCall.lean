import SszProofs.X86_64.MerkleRecPiece

/-! One local call as a piece of the caller's run, for every call site of the three
recursive Merkle helpers (`ssz_subtree_root` has four, `ssz_level_leaf` two).

`call_piece` wraps `LocalCall.call`: the `call` and the whole callee form a `Piece` of the
caller at depth bound `N`, given that the callee's stack region lies in the caller's, that
every callee RSP is within `N` of the caller's entry, that the callee's readable and
writable bytes are allowed to the caller (or are caller stack bytes), and that the callee's
name and its declared callees are allowed names. It also returns the callee's
`Guarantees`, `Returned` (with the direction flag clear) and its projection. -/
namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

section
variable {Args : Type}

theorem call_piece {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop}
    {spec : Ssz.Contract.Spec Args} {stepBound : Bytes → Args → Nat} {r : Routine}
    {argsOf : Args → List Nat} {boundOf : Bytes → Args → Nat} {mc : Bytes} {a : Args}
    (eq : LocalCall.EqualAt spec .x86_64 stepBound (Machine.machine r argsOf boundOf spec.readable spec.writable) mc a)
    {s : Cpu} {i : Instr} (live : s.ms = none) (fetched : fetchLinked e.link s = some i)
    (isCallI : isCall i = true) (ce : Env) (hlink : ce.link = e.link) (hcpu : ce.cpu = X86.step i s)
    (adm : (Machine.machine r argsOf boundOf spec.readable spec.writable).admissible ce mc a)
    (notRet : ∀ t : Cpu, t.rip = ce.cpu.mem.readSize .q (ce.cpu.regs.get .rsp) → TextLoaded e.link t.mem →
      ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false)
    (callAcc : accessOf i s = [⟨true, s.regs.get .rsp - 8, 8⟩])
    (pushStack : ∀ j < 8, stack e (s.regs.get .rsp - 8 + BitVec.ofNat 64 j))
    (depS : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N)
    (cstack : ∀ p, stack ce p → stack e p)
    (hsb : spec.stackBound .x86_64 mc a ≤ ce.bound)
    (depC : ∀ y : Val, (ce.cpu.regs.get .rsp + 8 - y).toNat ≤ ce.bound → (e.cpu.regs.get .rsp + 8 - y).toNat ≤ N)
    (rd : ∀ p, spec.readable mc a p → ¬stack e p → Al false p)
    (wr : ∀ p, spec.writable mc a p → ¬stack e p → Al true p ∧ Al false p)
    (hname : ∀ c, callName e.link s i = some c → C c)
    (hcallees : ∀ c ∈ spec.callees, C c) :
    ∃ trace f run, Piece e N Al C s f ((s.rip, i) :: trace) (1 + trace.length) ∧
      run = project ce f trace ∧ Exec ce f run ∧
      spec.Guarantees .x86_64 stepBound (stack ce) mc a run ∧ Returned ce f ∧
      f.ms = none ∧ TextLoaded e.link f.mem := by
  obtain ⟨trace, f, run, full, bal, rn, hcl, hr, ex, G, R, fl, ft⟩ :=
    LocalCall.call eq live fetched isCallI ce hlink hcpu adm notRet
  have obs : observe s (((s.rip, i) :: trace).map Prod.snd) =
      (s, i) :: observe ce.cpu (trace.map Prod.snd) := by
    show (s, i) :: observe (X86.step i s) _ = _; rw [hcpu]
  refine ⟨trace, f, run, ⟨full, by simp [Nat.add_comm], bal, ?dep, ?safe, ?calls⟩, hr, ex, G, R, fl, ft⟩
  case dep =>
    intro x hx
    rw [obs] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact depS
    · apply depC
      have l := LocalCall.le_stackUse ce (observe ce.cpu (trace.map Prod.snd)) x hx
      have gs := G.stack
      rw [hr] at gs
      exact Nat.le_trans l (Nat.le_trans gs hsb)
  case safe =>
    intro w p hp
    rw [obs, show ((s, i) :: observe ce.cpu (trace.map Prod.snd)) = [(s, i)] ++ observe ce.cpu (trace.map Prod.snd)
      from rfl, dataBytes_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨⟨acc, ha, _, j, hj, rfl⟩, ns, _⟩ := mem_dataBytes hp
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, callAcc,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact absurd (pushStack j hj) ns
    · obtain ⟨⟨acc, ha, hw, j, hj, rfl⟩, ns, nc⟩ := mem_dataBytes hp
      rcases LocalCall.byte_cases ce w _ acc ha hw j hj with s1 | s1 | s1
      · exact absurd (cstack _ s1) ns
      · exact absurd (hlink ▸ s1) nc
      · cases w
        · rcases G.reads _ (by rw [hr]; exact s1) with r1 | w1
          · exact rd _ r1 ns
          · exact (wr _ w1 ns).2
        · exact (wr _ (G.writes _ (by rw [hr]; exact s1)) ns).1
  case calls =>
    intro nm hn
    rw [obs] at hn
    simp only [Machine.calls, List.filterMap_cons] at hn
    cases hc : callName e.link s i with
    | none => rw [hc] at hn; simp only at hn; exact hcallees nm (G.calls nm (by rw [hr]; show nm ∈ Machine.calls ce.link _; rw [hlink]; exact hn))
    | some c =>
      rw [hc] at hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact hname _ hc
      · exact hcallees nm (G.calls nm (by rw [hr]; show nm ∈ Machine.calls ce.link _; rw [hlink]; exact hn))

end

/-- The depth hypothesis of `call_piece` from the frame size `d` between the two return slots. -/
theorem depC_of {R R' : Val} {b d N : Nat} (hR : R'.toNat + 8 + d = R.toNat + 8) (hb : b ≤ R'.toNat + 8)
    (hN : d + b ≤ N) (fit : R.toNat + 8 ≤ 2 ^ 64) :
    ∀ y : Val, (R' + 8 - y).toNat ≤ b → (R + 8 - y).toNat ≤ N := by
  intro y hy
  have hR' := R'.isLt
  have hy' := y.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, show (8 : Val).toNat = 8 from rfl] at hy ⊢
  simp only [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at *
  omega

end Ssz.X86_64.MerkleRec
