import SszProofs.X86_64.ssz_hash_pair.Run

/-! The projected trace of `ssz_hash_pair`: its data accesses, callee names, stack
use and instruction count. -/
namespace Ssz.X86_64.ssz_hash_pair
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashPair Ssz.X86_64.hash_pair
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of the own frame: ENTER's pushes, the call's push, LEAVE's pops, `ret`. -/
def frameAccess (rsp : Val) : List DataAccess :=
  [⟨true, rsp - 8, 8⟩, ⟨true, rsp - 16, 8⟩, ⟨true, rsp - 24, 8⟩, ⟨true, rsp - 32, 8⟩, ⟨true, rsp - 40, 8⟩,
   ⟨true, rsp - 48, 8⟩, ⟨true, rsp - 64, 8⟩, ⟨false, rsp - 48, 8⟩, ⟨false, rsp - 40, 8⟩, ⟨false, rsp - 32, 8⟩,
   ⟨false, rsp - 24, 8⟩, ⟨false, rsp - 16, 8⟩, ⟨false, rsp - 8, 8⟩, ⟨false, rsp, 8⟩]

/-- All data accesses of the call, in order. -/
def fullAccess (rsp ctx left right sha : Val) (shaAcc : List DataAccess) : List DataAccess :=
  frameAccess rsp |>.take 6 |>.append (bodyAccess ctx left right sha) |>.append ((frameAccess rsp).drop 6 |>.take 1)
    |>.append shaAcc |>.append ((frameAccess rsp).drop 7)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem whole_access {U : Cpu} {shaT preT postT : List (Val × Instr)}
    (sp : ShaPart e.link (T2 (e := e)) U (msg m a) shaT) (preInstr : preT.map Prod.snd = pre)
    (postInstr : postT.map Prod.snd = post) :
    accessList (observe e.cpu ((wholeTrace e.link (T1 (e := e)) (postW U) preT shaT postT).map Prod.snd)) =
      fullAccess (e.cpu.regs.get .rsp) (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.left) (BitVec.ofNat 64 a.right)
        (BitVec.ofNat 64 (sha m a)) ((Crypto.X86_64.callEvents e.link.sha (T2 (e := e)) (msg m a)).flatMap fun x => x.2.2) := by
  have cons (x : Cpu × Instr) (l : List (Cpu × Instr)) : accessList (x :: l) = accessOf x.2 x.1 ++ accessList l := rfl
  have nil : accessList [] = [] := rfl
  rw [whole_observe sp preInstr postInstr]
  simp only [accessList_append, cons, nil, List.append_nil]
  rw [show accessList (observe e.cpu pre) = _ from h.pre_access, show accessList (observe _ (shaT.map Prod.snd)) = _ from sp.accesses,
    show accessList (observe U post) = _ from h.post_access sp.result]
  rw [show accessOf (call e.link) (T1 (e := e)) = _ from accessOf_call _ _ _, h.t1_facts.2.2.2.2.1,
    show accessOf retI (postW U) = _ from accessOf_ret _ _, (h.w_facts sp.result).2.2.1]
  simp only [fullAccess, frameAccess, List.take, List.drop, List.append_assoc, List.cons_append, List.nil_append,
    BitVec.sub_sub]
  rfl

theorem stack_off (d : Nat) (hd : d ≤ 568) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
  have room := h.room
  rw [h.stack_iff, h.rsp_sub d hd, ← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]
  omega

theorem frame_stack (acc : DataAccess) (hacc : acc ∈ frameAccess (e.cpu.regs.get .rsp)) (j : Nat) (hj : j < acc.bytes) :
    stack e (acc.address + BitVec.ofNat 64 j) := by
  simp only [frameAccess, List.mem_cons, List.not_mem_nil, or_false] at hacc
  have hj' : j < 8 := by rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hj
  rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.stack_off 8 (by decide) j hj'
  · exact h.stack_off 16 (by decide) j hj'
  · exact h.stack_off 24 (by decide) j hj'
  · exact h.stack_off 32 (by decide) j hj'
  · exact h.stack_off 40 (by decide) j hj'
  · exact h.stack_off 48 (by decide) j hj'
  · exact h.stack_off 64 (by decide) j hj'
  · exact h.stack_off 48 (by decide) j hj'
  · exact h.stack_off 40 (by decide) j hj'
  · exact h.stack_off 32 (by decide) j hj'
  · exact h.stack_off 24 (by decide) j hj'
  · exact h.stack_off 16 (by decide) j hj'
  · exact h.stack_off 8 (by decide) j hj'
  · have room := h.room
    show stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j)
    rw [h.stack_iff, BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

omit h in
theorem within_of {x n y : Nat} (hfit : x + n ≤ 2 ^ 64) (lo : x ≤ y) (hi : y < x + n) :
    Within x n (BitVec.ofNat 64 y) := by
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem body_ok_access (acc : DataAccess)
    (hacc : acc ∈ bodyAccess (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.left) (BitVec.ofNat 64 a.right)
      (BitVec.ofNat 64 (sha m a))) (j : Nat) (hj : j < acc.bytes) :
    if acc.write then writable m a (acc.address + BitVec.ofNat 64 j) else readable m a (acc.address + BitVec.ofNat 64 j) := by
  have c := h.ctxFits
  have l := h.leftFits
  have r := h.rightFits
  have s := h.shaFits
  simp only [bodyAccess, List.mem_cons, List.not_mem_nil, or_false] at hacc
  rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Bool.false_eq_true, if_false, if_true, ofNat_add_lit, ← BitVec.ofNat_add] at hj ⊢
  · exact Or.inl (within_of (by omega) (by omega) (by omega))
  all_goals first
    | exact Or.inr (Or.inr (Or.inl (within_of (by omega) (by omega) (by omega))))
    | exact Or.inr (Or.inr (Or.inr (within_of (by omega) (by omega) (by omega))))
    | exact Or.inr (within_of (by omega) (by omega) (by omega))

theorem sha_ok_access (acc : DataAccess)
    (hacc : acc ∈ (Crypto.X86_64.callEvents e.link.sha (T2 (e := e)) (msg m a)).flatMap fun x => x.2.2)
    (j : Nat) (hj : j < acc.bytes) :
    stack e (acc.address + BitVec.ofNat 64 j) ∨ code e.link (acc.address + BitVec.ofNat 64 j) ∨
      (if acc.write then writable m a (acc.address + BitVec.ofNat 64 j)
       else readable m a (acc.address + BitVec.ofNat 64 j)) := by
  obtain ⟨ev, hev, hin⟩ := List.mem_flatMap.mp hacc
  have within := Crypto.X86_64.sha256_data_within h.caller_entry ev hev acc hin _ ⟨j, hj, rfl⟩
  generalize acc.address + BitVec.ofNat 64 j = p at within ⊢
  have room := h.room
  have rs := h.t2_rsp_nat
  have fb := h.frame_nat
  have sv : (BitVec.ofNat 64 (sha m a)).toNat = sha m a := toNat_ofNat_lt (by have := h.shaFits; omega)
  have ov : (BitVec.ofNat 64 a.out).toNat = a.out := toNat_ofNat_lt (by have := h.outFits; omega)
  have inStack (lo : (e.cpu.regs.get .rsp).toNat - 568 ≤ p.toNat) (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) :
      stack e p := (h.stack_iff p).mpr ⟨lo, hi⟩
  cases hw : acc.write
  · simp only [hw, Bool.false_eq_true, if_false] at within ⊢
    rcases within with ⟨⟨lo, hi⟩, -⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
    · simp only [Crypto.X86_64.inputRegion, h.t2_rdi] at lo hi
      rw [sv] at lo hi
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lo, hi⟩)))
    · refine Or.inr (Or.inl (Or.inr ?_))
      simp only [Crypto.X86_64.imageRegion] at lo hi
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
    · dsimp only at lo hi
      exact Or.inl (inStack (by rw [rs] at lo; omega) (by rw [rs] at hi; omega))
    · dsimp only at lo hi
      exact Or.inl (inStack (by rw [fb] at lo; omega) (by rw [fb] at hi; omega))
  · simp only [hw, if_true] at within ⊢
    rcases within with ⟨lo, hi⟩ | ⟨lo, hi⟩
    · simp only [Crypto.X86_64.outputRegion, h.t2_rsi] at lo hi
      rw [ov] at lo hi
      exact Or.inr (Or.inr (Or.inl ⟨lo, hi⟩))
    · dsimp only at lo hi
      exact Or.inl (inStack (by rw [fb] at lo; omega) (by rw [fb] at hi; omega))

theorem whole_calls {U : Cpu} {shaT preT postT : List (Val × Instr)}
    (sp : ShaPart e.link (T2 (e := e)) U (msg m a) shaT) (preInstr : preT.map Prod.snd = pre)
    (postInstr : postT.map Prod.snd = post) :
    calls e.link (observe e.cpu ((wholeTrace e.link (T1 (e := e)) (postW U) preT shaT postT).map Prod.snd)) =
      ["crypto_sha256"] := by
  have cons (x : Cpu × Instr) (l : List (Cpu × Instr)) :
      calls e.link (x :: l) = (callName e.link x.1 x.2).toList ++ calls e.link l := by
    simp only [calls, List.filterMap_cons]
    cases callName e.link x.1 x.2 <;> rfl
  have plainCalls (s : Cpu) (code : List Instr) (plain : ∀ x ∈ code, Crypto.X86_64.isReturn x = false ∧ isCall x = false) :
      calls e.link (observe s code) = [] := by
    apply calls_none
    intro x hx
    apply (plain x.2 _).2
    rw [← observe_instr code s]
    exact List.mem_map_of_mem hx
  rw [whole_observe sp preInstr postInstr]
  simp only [calls_append, cons, plainCalls _ _ pre_plain, plainCalls _ _ post_plain, sp.noCalls]
  have target : callName e.link (T1 (e := e)) (call e.link) = some "crypto_sha256" := by
    show some (calleeName e.link ((T1 (e := e)).rip + BitVec.ofNat 64 5 +
      (fieldValue e.link (hash_pair.offset + callOffset + 1)).signExtend 64)) = _
    rw [h.call_target]
    simp [calleeName]
  rw [target]
  rfl

theorem whole_stack {U : Cpu} {shaT preT postT : List (Val × Instr)}
    (sp : ShaPart e.link (T2 (e := e)) U (msg m a) shaT) (preInstr : preT.map Prod.snd = pre)
    (postInstr : postT.map Prod.snd = post) :
    ∀ x ∈ observe e.cpu ((wholeTrace e.link (T1 (e := e)) (postW U) preT shaT postT).map Prod.snd),
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 576 := by
  have room := h.room
  have below (k : Nat) (hk : k ≤ 568) : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - BitVec.ofNat 64 k)).toNat ≤ 576 := by
    rw [show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - BitVec.ofNat 64 k) = BitVec.ofNat 64 (8 + k) by
      rw [BitVec.ofNat_add]; bv_omega, toNat_ofNat_lt (by omega)]
    omega
  rw [whole_observe sp preInstr postInstr]
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | rfl | (hx | hx) | rfl
  · obtain ⟨k, hk, eq⟩ := h.pre_rsp x hx
    rw [eq]; exact below k (by omega)
  · show (_ - (T1 (e := e)).regs.get .rsp).toNat ≤ 576
    rw [h.t1_facts.2.2.2.2.1]; exact below 56 (by omega)
  · obtain ⟨used, hu, eq⟩ := sp.depth x hx
    rw [eq, h.t2_facts.2.2.1, BitVec.sub_sub, show (64 : Val) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add]
    exact below _ (by omega)
  · obtain ⟨k, hk, eq⟩ := h.post_rsp sp.result x hx
    rw [eq]; exact below k (by omega)
  · show (_ - (postW U).regs.get .rsp).toNat ≤ 576
    rw [(h.w_facts sp.result).2.2.1]
    rw [show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = BitVec.ofNat 64 8 by bv_omega]
    decide

omit h in
theorem whole_steps {U : Cpu} {shaT preT postT : List (Val × Instr)}
    (sp : ShaPart e.link (T2 (e := e)) U (msg m a) shaT) (preInstr : preT.map Prod.snd = pre)
    (postInstr : postT.map Prod.snd = post) :
    (wholeTrace e.link (T1 (e := e)) (postW U) preT shaT postT).length = 38 + Crypto.X86_64.callSteps 64 := by
  have l1 : preT.length = 28 := by rw [← List.length_map (f := Prod.snd), preInstr]; rfl
  have l2 : postT.length = 8 := by rw [← List.length_map (f := Prod.snd), postInstr]; rfl
  have l3 := sp.count
  rw [show (msg m a).bytes.size = 64 from pair_size m a.left a.right] at l3
  simp only [wholeTrace, List.length_append, List.length_cons, List.length_nil, l1, l2, l3]
  omega

end Setup

end Ssz.X86_64.ssz_hash_pair
