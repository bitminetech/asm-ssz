import SszProofs.ARM64.ssz_serialize_size.CallSetup2
import SszProofs.ARM64.ssz_serialize_size.CallAdm
import SszProofs.ARM64.ssz_encode_value.Equal

/-!
`ssz_serialize_size` and `ssz_serialize`: one BL to `ssz_encode_value` and the whole callee,
from its `equal` (`call_enc`). The callee runs on the stack below the frame (its contract
bound 1728 = 1872 − 144), reads the caller's inputs, the `sha` ByteList and the `Ctx` in
`scratch`, the zero table in the text, the slot and the cursor, and writes the cursor and,
in the write pass, the caller's output.
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `ssz_encode_value` meets its contract on ARM64 (`ssz_encode_value.equal`, being finished: the
proofs of `ssz_serialize_size` and `ssz_serialize` take it as a hypothesis). -/
abbrev EncEqual : Prop :=
  EncodeValue.spec.Equal .arm64 ssz_encode_value.stepBound ssz_encode_value.machine

/-- The bytes the whole run may change, besides the frame record. -/
abbrev Wall (e : Env) (W : BitVec 64 → Prop) : BitVec 64 → Prop := Wr e.state W 1872

/-- The arguments of each call of `ssz_encode_value`. -/
abbrev encA (m : Bytes) (t sc : Nat) (e : Env) : EncodeValue.Args :=
  EncodeTop.encArgs m t sc (slotN e.state) (curN e.state)

/-- The facts after one call of `ssz_encode_value`. -/
structure COut (e : Env) (R W : Address → Prop) (ob : Nat) (off : BitVec 64) (mc : Bytes) (ac : EncodeValue.Args)
    (u f : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e W) f
  pc : f.pc = e.base + BitVec.ofNat 64 (ob + 4)
  sp : f.sp = S0 e.state
  regs : ∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = u.readReg64 (.gpr j)
  good : Good e R W ["ssz_encode_value"] 1872 (mkEvent e.sha (.bl off) u :: evs)
  steps : evs.length ≤ ssz_encode_value.stepBound mc ac
  res : EncodeValue.result mc ac (f.readReg64 (.gpr 0#5)).toNat (fun p => f.mem.read8 p)
  ent : EncodeValue.entry mc ac
  adm : ssz_encode_value.machine.admissible (calleeEnv e.base e.sha (.bl off) u 1728) mc ac
  walk : DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl off) u 1728).state f evs
  kept : ∀ p, ¬EncodeValue.writable mc ac p → ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) →
    f.mem.read8 p = u.mem.read8 p

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}

/-- A byte of the frame above the slot start is in `Wall`. -/
theorem wall_frame (A : Adm o0 t v sc x3 R W e m) {c n : Nat} (h1 : 96 ≤ c) (h2 : c + n ≤ 144) {p : BitVec 64}
    (hp : Ssz.Layout.Within ((S0 e.state).toNat + c) n p) : Wall e W p := by
  have r := room A
  have S0N := S0_toNat r.1
  have hsp := e.state.sp.isLt
  right; right
  unfold Within
  unfold Ssz.Layout.Within at hp
  have e1 : (S0 e.state + 96#64).toNat = (S0 e.state).toNat + 96 := by
    rw [BitVec.toNat_add]; simp; omega
  rw [BitVec.toNat_sub, e1]
  have := p.isLt
  rw [show 2 ^ 64 - ((S0 e.state).toNat + 96) + p.toNat = 2 ^ 64 + (p.toNat - ((S0 e.state).toNat + 96)) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem enc_args {u : State} {ac : EncodeValue.Args}
    (h0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 ac.ctx) (h1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ac.node)
    (h2 : u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 ac.slot) (h3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ac.cursor) :
    ∀ i (h : i < (ssz_encode_value.argList ac).length),
      u.readReg64 (x i) = BitVec.ofNat 64 (ssz_encode_value.argList ac)[i] := by
  intro i hi
  simp only [ssz_encode_value.argList, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- One BL to `ssz_encode_value` at `ob` with the arguments of `encA` and the whole callee. -/
theorem call_enc (hEnc : EncEqual) (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m)
    (big : ¬scratchSize m sc < (rootNode m t).scratch) {u : State} {ob : Nat} {off : BitVec 64}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e W) u) (pc : u.pc = e.base + BitVec.ofNat 64 ob)
    (hob : ZPlain ob) (code : instrAt ob = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 4880)
    (usp : u.sp = S0 e.state)
    (x0 : u.readReg64 (.gpr 0#5) = cA e.state) (x1 : u.readReg64 (.gpr 1#5) = nodeA e.state)
    (x2 : u.readReg64 (.gpr 2#5) = S0 e.state + (0x060#12 : BitVec 12).zeroExtend 64)
    (x3 : u.readReg64 (.gpr 3#5) = S0 e.state + (0x080#12 : BitVec 12).zeroExtend 64)
    (ent : EncodeValue.entry (fun p => u.mem.read8 p) (encA m t sc e))
    (hz : ctxZero (fun p => u.mem.read8 p) (sc + scrCtx) = e.base.toNat + 9648)
    (rdC : ∀ p, EncodeValue.readable (fun p => u.mem.read8 p) (encA m t sc e) p →
      descriptorBytes m t p ∨ valueBytes m t v p ∨ Ssz.Layout.Within (sc + scrSha) 152 p ∨
        Ssz.Layout.Within (ctxZero (fun p => u.mem.read8 p) (sc + scrCtx)) (65 * 32) p ∨
        Ssz.Layout.Within (slotN e.state) 32 p ∨ Ssz.Layout.Within (curN e.state) 16 p)
    (wrC : ∀ p, EncodeValue.writable (fun p => u.mem.read8 p) (encA m t sc e) p →
      Ssz.Layout.Within (curN e.state) 8 p ∨ W p) :
    ∃ f evs, Seg e.base e.sha (ret e) u f (mkEvent e.sha (.bl off) u :: evs) ∧
      COut e R W ob off (fun p => u.mem.read8 p) (encA m t sc e) u f evs := by
  have r := room A
  have al := A.spAligned
  have hf := (scr_fit L).1
  have b := big_size L big
  have sN := slot_eq L A big
  have cN := cur_eq L A big
  have S0N := S0_toNat r.1
  have nd := node_in L
  have dfit := (dfacts L).2.1
  have hsp := e.state.sp.isLt
  have tb : textBytes = 11728 := rfl
  have pl := A.placed.1
  have spu : u.sp = e.state.sp - BitVec.ofNat 64 144 := by rw [usp, S0_eq]
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem u.mem := (enter_keep _).trans c.keep
  have a0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (encA m t sc e).ctx := by
    rw [x0, cA, reg2 A, show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64]; rfl
  have a1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (encA m t sc e).node := by
    rw [x1, nodeA_val L A]; rfl
  have a2 : u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (encA m t sc e).slot := by
    rw [x2]; show _ = BitVec.ofNat 64 (slotN e.state)
    unfold slotN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have a3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (encA m t sc e).cursor := by
    rw [x3]; show _ = BitVec.ofNat 64 (curN e.state)
    unfold curN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have zeroT : ∀ p, Ssz.Layout.Within (ctxZero (fun p => u.mem.read8 p) (sc + scrCtx)) (65 * 32) p →
      Ssz.Layout.Within e.base.toNat textBytes p := by
    intro p hp; rw [hz] at hp; unfold Ssz.Layout.Within at hp ⊢; omega
  have scrW : ∀ p, Ssz.Layout.Within (sc + scrSha) 152 p → W p := by
    intro p hp; apply L.wS; unfold scratchBytes; unfold scrSha at hp; unfold Ssz.Layout.Within at hp ⊢; omega
  have frameL : ∀ p, Ssz.Layout.Within (slotN e.state) 48 p →
      e.state.sp.toNat - 144 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat := by
    intro p hp; unfold Ssz.Layout.Within at hp; omega
  have admC : ssz_encode_value.machine.admissible (calleeEnv e.base e.sha (.bl off) u 1728)
      (fun p => u.mem.read8 p) (encA m t sc e) := by
    refine callee_admL (k := 144) (L := fun p => Ssz.Layout.Within (slotN e.state) 48 p) A keepT c.linked c.running
      (by omega) spu rfl (by omega) (by rw [usp]; exact S0_aligned al r.1) tgt (enc_args a0 a1 a2 a3)
      (by simp [ssz_encode_value.argList]) ?_ frameL ?_ ?_
    · intro w hw
      simp only [ssz_encode_value.argList, List.mem_cons, List.mem_nil_iff, or_false] at hw
      have e1 : (encA m t sc e).ctx = sc + 96 := rfl
      have e2 : (encA m t sc e).node = nodeN m t := rfl
      have e3 : (encA m t sc e).slot = slotN e.state := rfl
      have e4 : (encA m t sc e).cursor = curN e.state := rfl
      rcases hw with h | h | h | h <;> rw [h] <;> (try rw [e1]) <;> (try rw [e2]) <;> (try rw [e3]) <;>
        (try rw [e4]) <;> omega
    · intro p hp
      rcases rdC p hp with h | h | h | h | h | h
      · exact Or.inl (L.rD p h)
      · exact Or.inl (L.rV p h)
      · exact Or.inr (Or.inl (scrW p h))
      · exact Or.inr (Or.inr (Or.inr (zeroT p h)))
      · exact Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega)))
      · exact Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega)))
    · intro p hp
      rcases wrC p hp with h | h
      · exact Or.inr (by unfold Ssz.Layout.Within at h ⊢; omega)
      · exact Or.inl h
  have callee := equal_at hEnc ent admC
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl off) u 1728) p →
      stack e p ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp] at hp
    simp only [calleeEnv] at hp
    rw [usp] at hp
    rw [stack_iff A]; omega
  have inner : Inner (calleeEnv e.base e.sha (.bl off) u 1728) e := ⟨rfl, rfl, fun p hp => (cstack p hp).1⟩
  obtain ⟨f, evs, sg, cf, fpc, fsp, fregs, G, unch, cwalk⟩ := zstep_lcall (ret := ret e) c pc hob code
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admC callee
    (fun p hp => by
      rcases hp with h | h
      · rcases wrC p h with h' | h'
        · rw [cN] at h'; exact wall_frame A (c := 128) (n := 8) (by omega) (by omega) h'
        · exact Or.inl h'
      · obtain ⟨h1, h2⟩ := cstack p h
        right; left
        rw [stack_iff A] at h1
        exact ⟨h1.1, h2⟩)
  have hcsp : (calleeEnv e.base e.sha (.bl off) u 1728).state.sp = u.sp := callee_sp _ _ _ _ _
  have gS : stackUse (calleeEnv e.base e.sha (.bl off) u 1728) evs ≤ 1728 := G.stack
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl off) u 1728) evs, c ∈ ["ssz_encode_value"] := by
    intro c hc
    exact G.calls c hc
  have hne : u.pc + off ≠ e.sha := by rw [tgt]; exact local_ne_sha (by decide) A.placed
  refine ⟨f, evs, sg, ⟨cf, by rw [fpc], by rw [fsp, usp], fregs, ?_, G.steps, G.result, ent, admC, cwalk, ?_⟩⟩
  · have gb : Good e R W ["ssz_encode_value"] 1872 [mkEvent e.sha (.bl off) u] := by
      apply good_bl hne rfl
      · rw [spu]
        have h144 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 144)).toNat = 144 := by bv_omega
        rw [h144]; omega
      · rw [tgt, name_at 4880 _ ssz_encode_value.name0 (by rw [← tgt]; exact hne)]; simp
    have gc : Good e R W ["ssz_encode_value"] 1872 evs := by
      refine Good.of_calleeI (k := 144) (Bc := 1728) inner (fun p hp => G.reads p hp) (fun p hp => G.writes p hp)
        gC gS ?_ ?_ (fun c hc => hc) r.1 (by rw [hcsp, spu]) (by rw [hcsp, usp]; omega) (by omega)
      · intro p hp hns hni
        rcases hp with h | h
        · rcases rdC p h with h' | h' | h' | h' | h' | h'
          · exact Or.inl (L.rD p h')
          · exact Or.inl (L.rV p h')
          · exact Or.inr (scrW p h')
          · exact absurd (Or.inl (zeroT p h')) hni
          · exfalso; apply hns; rw [stack_iff A]; unfold Ssz.Layout.Within at h'; omega
          · exfalso; apply hns; rw [stack_iff A]; unfold Ssz.Layout.Within at h'; omega
        · rcases wrC p h with h' | h'
          · exfalso; apply hns; rw [stack_iff A]; unfold Ssz.Layout.Within at h'; omega
          · exact Or.inr h'
      · intro p hp hns
        rcases wrC p hp with h' | h'
        · exfalso; apply hns; rw [stack_iff A]; unfold Ssz.Layout.Within at h'; omega
        · exact h'
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · intro p hw hs
    exact unch p hw (fun h => hs (cstack p h))

end

end Ssz.ARM64.ssz_serialize_size
