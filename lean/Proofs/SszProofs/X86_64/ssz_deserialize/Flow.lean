import SszProofs.X86_64.ssz_deserialize.PreCall2

/-! Control flow pieces of DE_TOP and the tail, generic over the routine: a compare and a
conditional jump as one piece of two instructions, with the state after it. -/
namespace Ssz.X86_64.ssz_deserialize
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)

theorem listed_cons' {r : Routine} {j : Nat} {i : Instr} {rest : List Instr} (h : listed r j (i :: rest) = true) :
    listed r j [i] = true ∧ listed r (j + i.len) rest = true := by
  simp only [listed, Bool.and_eq_true, Bool.and_true] at h ⊢
  tauto

theorem nv_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : nv x = nv y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this
  · intro h; rw [h]

/-- A compare and a conditional jump: two instructions; the state after is the state before with
the flags `F` and the next `rip` (`j2` the offset of the jump, `j3` the offset after it). -/
theorem cmp_jcc {r : Routine} {e : Env} {m : Bytes} {a : Args} (hm : r ∈ routines) (valid : e.link.Valid)
    (j j2 j3 : Nat) (i : Instr) (c : Cc) (d : Val) (jl T : Nat) (hj2 : j + i.len = j2) (hj3 : j2 + jl = j3)
    (hT : T < r.bytes.size)
    (l1 : listed r j [i] = true) (l2 : listed r j2 [⟨.jcc c d, jl⟩] = true)
    (nr : Crypto.X86_64.isReturn i = false) (nc : isCall i = false)
    (tgt : BitVec.ofNat 64 (r.offset + j2) + BitVec.ofNat 64 jl + d = BitVec.ofNat 64 (r.offset + T))
    (s : Cpu) (pc : s.rip = pcOf r e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (F : Flags) (hs : X86.step i s = {s with rip := s.rip + BitVec.ofNat 64 i.len, flags := F})
    (hsafe : SafeAcc e (Allowed e m a) (accessOf i s)) (hd : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 4000) :
    ∃ tr, SPiece e m a s {s with rip := if c.eval F = true then pcOf r e.link T else pcOf r e.link j3, flags := F} tr 2 ∧ tr.map Prod.snd = [i, ⟨.jcc c d, jl⟩] := by
  subst hj2 hj3
  have p1 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r hm j i l1 s pc live text nr nc
    hsafe hd
  rw [hs] at p1
  generalize hs1 : ({s with rip := s.rip + BitVec.ofNat 64 i.len, flags := F} : Cpu) = s1 at p1
  have e1 : s1.ms = none := by rw [← hs1]; exact live
  have pc1 : s1.rip = pcOf r e.link (j + i.len) := by rw [← hs1]; show s.rip + _ = _; rw [pc, pcOf_next]
  have t1 : TextLoaded e.link s1.mem := by rw [← hs1]; exact text
  have rs1 : s1.regs = s.regs := by rw [← hs1]
  have p2 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r hm (j + i.len) ⟨.jcc c d, jl⟩ l2 s1 pc1 e1 t1 rfl rfl
    (by simp [accessOf_jcc, safeAcc_nil]) (by rw [rs1]; exact hd)
  have fl1 : s1.flags = F := by rw [← hs1]
  have cn : canonical (s1.rip + BitVec.ofNat 64 jl + d) = true := by
    rw [pc1, pcOf_jump r e.link (j + i.len) jl T d tgt]; exact pcOf_canonical r hm e.link valid T hT
  by_cases hc : c.eval F = true
  · have st := jcc_taken s1 e1 c d jl (by rw [fl1]; exact hc) cn
    rw [st] at p2
    refine ⟨_, (p1.append p2).congr ?_ rfl, rfl⟩
    rw [if_pos hc, pc1, pcOf_jump r e.link (j + i.len) jl T d tgt, ← hs1]
  · have hc' : c.eval F = false := by simpa using hc
    have st := jcc_not s1 e1 c d jl (by rw [fl1]; exact hc')
    rw [st] at p2
    refine ⟨_, (p1.append p2).congr ?_ rfl, rfl⟩
    rw [if_neg hc, pc1, pcOf_next, ← hs1]

end Ssz.X86_64.ssz_deserialize
