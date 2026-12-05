import SszProofs.ARM64.ssz_deserialize.CallSetup2
import SszProofs.ARM64.ssz_deserialize.CallAdm
import SszProofs.ARM64.ssz_deserialize.Top2
import SszProofs.ARM64.ssz_decode_value.Paths
import SszProofs.Reference.CallSiteDecodeTop

/-!
`ssz_deserialize`: a BL of DE_TOP to `ssz_decode_value` and the whole callee, from
the hypothesis `DecodeEq` (`Equal` of `ssz_decode_value` under the stack grant by frames,
`bspec`, with its instruction bound `stB`).

The callee is entered with SP 160 bytes below the entry SP; it gets `levelStack` bytes
(`rank × 192`), at most 4224 at a top call (22 frames, `top_stack`).
-/

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeTop (topArgs)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The bytes the whole run may change, besides the frame record. -/
abbrev Wall (e : Env) (m : Bytes) (a : Args) : BitVec 64 → Prop := Wr e.state (writable m a) 4384

/-- The hypothesis on `ssz_decode_value`: `Equal` under the stack grant by frames. -/
abbrev DecodeEq : Prop :=
  Ssz.ARM64.ssz_decode_value.bspec.Equal .arm64 Ssz.ARM64.ssz_decode_value.stB Ssz.ARM64.ssz_decode_value.bmachine

/-- The decoder's arguments, with the output room derived from the write pass. -/
abbrev dArgsFor (m : Bytes) (a : Args) (s : State) (decoderRoom : Nat) : DecodeValue.Args :=
  topArgs m a.type (a.scratch + 96) (slotN s) (curN s) decoderRoom

/-- The measurement decoder call has no output room. -/
abbrev dArgs (m : Bytes) (a : Args) (s : State) : DecodeValue.Args :=
  dArgsFor m a s 0

theorem name5200 : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 5200)).map (·.name)).getD "?" =
    "ssz_decode_value" := by decide +kernel

/-- The bound of the callee's steps at a top call. -/
theorem stB_top {mc : Bytes} {ac : DecodeValue.Args} (h : Ssz.ARM64.ssz_decode_value.levelStack mc ac ≤ 4224) :
    Ssz.ARM64.ssz_decode_value.stB mc ac ≤ 2 ^ (72 * 23) := by
  rw [Ssz.ARM64.ssz_decode_value.levelStack_eq] at h
  unfold Ssz.ARM64.ssz_decode_value.stB
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The facts after a BL of DE_TOP and the whole callee. -/
structure DOutFor (e : Env) (m : Bytes) (a : Args) (decoderRoom : Nat) (t f : State) (o : Nat) (bl : Event) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f
  pc : f.pc = e.base + BitVec.ofNat 64 (o + 4)
  sp : f.sp = S0 e.state
  regs : ∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  good : Good e (readable m a) (writable m a) spec.callees 4384 (bl :: evs)
  steps : evs.length ≤ 2 ^ (72 * 23)
  res : DecodeValue.result (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom) (f.readReg64 (x 0)).toNat
    (fun p => f.mem.read8 p)
  kept : ∀ p, ¬DecodeValue.writable (fun q => t.mem.read8 q) (dArgsFor m a e.state decoderRoom) p →
    (¬stack e p ∨ (S0 e.state).toNat ≤ p.toNat) →
    f.mem.read8 p = t.mem.read8 p

/-- The older measurement interface keeps every byte outside the cursor and callee stack. -/
structure DOut (e : Env) (m : Bytes) (a : Args) (t f : State) (o : Nat) (bl : Event) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f
  pc : f.pc = e.base + BitVec.ofNat 64 (o + 4)
  sp : f.sp = S0 e.state
  regs : ∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  good : Good e (readable m a) (writable m a) spec.callees 4384 (bl :: evs)
  steps : evs.length ≤ 2 ^ (72 * 23)
  res : DecodeValue.result (fun p => t.mem.read8 p) (dArgs m a e.state) (f.readReg64 (x 0)).toNat
    (fun p => f.mem.read8 p)
  kept : ∀ p, ¬Ssz.Layout.Within (curN e.state) 16 p → (¬stack e p ∨ (S0 e.state).toNat ≤ p.toNat) →
    f.mem.read8 p = t.mem.read8 p
  callee : ∃ ec : Env, ec.base = e.base ∧ ec.sha = e.sha ∧ ec.state.sp = t.sp ∧
    DecodeValue.entry (fun p => t.mem.read8 p) (dArgs m a e.state) ∧
    Ssz.ARM64.ssz_decode_value.bmachine.admissible ec (fun p => t.mem.read8 p) (dArgs m a e.state) ∧
    DWalk ec.base ec.sha 0 ec.state f evs

section
variable {e : Env} {m : Bytes} {a : Args} {ret : BitVec 64}

theorem cur_frame (A : Adm e m a) {p : BitVec 64} (h : Ssz.Layout.Within (curN e.state) 16 p) :
    Within (S0 e.state + 96#64) 48 p := by
  have r := room A
  have cn := curN_eq A
  have S := S0_toNat r.1
  have hsp := e.state.sp.isLt
  unfold Ssz.Layout.Within at h
  unfold Within
  rw [cn] at h
  have e1 : (S0 e.state + 96#64).toNat = e.state.sp.toNat - 64 := by
    rw [BitVec.toNat_add, S]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_sub, e1]
  have := p.isLt
  rw [show 2 ^ 64 - (e.state.sp.toNat - 64) + p.toNat = 2 ^ 64 + (p.toNat - (e.state.sp.toNat - 64)) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega

theorem args_of (t : State) (v0 v1 v2 v3 : Nat) (h0 : t.readReg64 (x 0) = BitVec.ofNat 64 v0)
    (h1 : t.readReg64 (x 1) = BitVec.ofNat 64 v1) (h2 : t.readReg64 (x 2) = BitVec.ofNat 64 v2)
    (h3 : t.readReg64 (x 3) = BitVec.ofNat 64 v3) (L : List Nat) (hL : L = [v0, v1, v2, v3]) :
    ∀ i (h : i < L.length), t.readReg64 (x i) = BitVec.ofNat 64 L[i] := by
  subst hL
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

theorem call_adm_for {decoderRoom : Nat} (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u t : State} {o : Nat} {off : BitVec 64} {M : Arm64.Memory}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) (ac : AtCall e.base e.state u t o M)
    (tgt : BitVec.ofNat 64 o + off = BitVec.ofNat 64 5200)
    (rdC : ∀ p, DecodeValue.readable (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom) p →
      L0.sharedReads (fun p => t.mem.read8 p) (a.scratch + 96) a.type p ∨ Ssz.Layout.Within (slotN e.state) 32 p ∨
        Ssz.Layout.Within (curN e.state) 16 p ∨
        Ssz.Layout.Within (startN m a) (byteListCount m a.serialized) p)
    (wrC : ∀ p, DecodeValue.writable (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom) p →
      Ssz.Layout.Within (curN e.state) 16 p ∨ writable m a p)
    (shaC : ctxSha (fun p => t.mem.read8 p) (a.scratch + 96) = a.scratch + 8)
    (zeroC : ctxZero (fun p => t.mem.read8 p) (a.scratch + 96) = e.base.toNat + 8400)
    (szC : (descriptorAt (fun p => t.mem.read8 p) a.type).size = (descriptorAt m a.type).size)
    (hBc : Ssz.ARM64.ssz_decode_value.levelStack (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom) ≤ 4224) :
    Ssz.ARM64.ssz_decode_value.bmachine.admissible
      (calleeEnv e.base e.sha (.bl off) t
        (Ssz.ARM64.ssz_decode_value.levelStack (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom)))
      (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom) := by
  have r := room A
  have al := A.spAligned
  have hf := (scr_fit he).1
  have b := big_size he big
  have hsp := e.state.sp.isLt
  have df := dfacts he
  have nd := node_in he
  have sN := slotN_eq A
  have cN := curN_eq A
  have S0N := S0_toNat r.1
  have bl := bl_facts he
  have spu : t.sp = e.state.sp - BitVec.ofNat 64 160 := by rw [ac.sp, S0_eq]
  have pcT : t.pc + off = e.base + BitVec.ofNat 64 5200 := by rw [ac.pc, BitVec.add_assoc, tgt]
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem t.mem := (enter_keep _).trans c.keep
  have x0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (a.scratch + 96) := by
    rw [ac.x0, cA, reg2 A, show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64]
  have x1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (nodeN m a) := by rw [ac.x1, nodeA_val he A]
  have x2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (slotN e.state) := by
    rw [ac.x2, show ((0x060#12 : BitVec 12).zeroExtend 64) = 96#64 from rfl]
    unfold slotN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have x3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (curN e.state) := by
    rw [ac.x3, show ((0x080#12 : BitVec 12).zeroExtend 64) = 128#64 from rfl]
    unfold curN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hL : ∀ p, (Ssz.Layout.Within (slotN e.state) 32 p ∨ Ssz.Layout.Within (curN e.state) 16 p) →
      e.state.sp.toNat - 160 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat := by
    intro p hp
    rcases hp with hp | hp <;> unfold Ssz.Layout.Within at hp <;> omega
  have tb : textBytes = 10480 := rfl
  have pl := A.placed.1
  refine callee_admS (k := 160)
    (L := fun p => Ssz.Layout.Within (slotN e.state) 32 p ∨ Ssz.Layout.Within (curN e.state) 16 p)
    (spec' := Ssz.ARM64.ssz_decode_value.bspec) (d := 5200) (argsF := Ssz.ARM64.ssz_decode_value.argList)
    A keepT c.linked c.running (by omega) spu rfl (by omega) (by rw [ac.sp]; exact S0_aligned al r.1) pcT ?_
    (by simp [Ssz.ARM64.ssz_decode_value.argList]) ?_ hL ?_ ?_
  · exact args_of t _ _ _ _ x0 x1 x2 x3 _ rfl
  · intro v hv
    simp only [Ssz.ARM64.ssz_decode_value.argList, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with h' | h' | h' | h' <;> rw [h']
    · show a.scratch + 96 < 2 ^ 64; omega
    · show nodeN m a < 2 ^ 64; omega
    · show slotN e.state < 2 ^ 64; omega
    · show curN e.state < 2 ^ 64; omega
  · intro p hp
    rcases rdC p hp with h | h | h | h
    · rcases h with h | h | h | h
      · left; left
        have h' : Ssz.Layout.Within a.type (descriptorAt (fun p => t.mem.read8 p) a.type).size p := h
        rw [szC] at h'; exact h'
      · right; left; right; unfold scratchBytes; unfold Ssz.Layout.Within at h ⊢; omega
      · rw [shaC] at h
        right; left; right; unfold scratchBytes; unfold Ssz.Layout.Within at h ⊢; omega
      · rw [zeroC] at h
        right; right; right; unfold Ssz.Layout.Within at h ⊢; rw [tb]; omega
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · left; right; right; left; exact h
  · intro p hp
    exact (wrC p hp).elim (fun h => Or.inr (Or.inr h)) Or.inl

theorem call_d_for {decoderRoom : Nat} (hD : DecodeEq) (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u t : State} {o : Nat} {off : BitVec 64} {M : Arm64.Memory}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) (ac : AtCall e.base e.state u t o M)
    (ho : QPlain o) (code : instrAt o = some (.bl off)) (tgt : BitVec.ofNat 64 o + off = BitVec.ofNat 64 5200)
    (entC : DecodeValue.entry (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom))
    (rdC : ∀ p, DecodeValue.readable (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom) p →
      L0.sharedReads (fun p => t.mem.read8 p) (a.scratch + 96) a.type p ∨ Ssz.Layout.Within (slotN e.state) 32 p ∨
        Ssz.Layout.Within (curN e.state) 16 p ∨
        Ssz.Layout.Within (startN m a) (byteListCount m a.serialized) p)
    (wrC : ∀ p, DecodeValue.writable (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom) p →
      Ssz.Layout.Within (curN e.state) 16 p ∨ writable m a p)
    (shaC : ctxSha (fun p => t.mem.read8 p) (a.scratch + 96) = a.scratch + 8)
    (zeroC : ctxZero (fun p => t.mem.read8 p) (a.scratch + 96) = e.base.toNat + 8400)
    (szC : (descriptorAt (fun p => t.mem.read8 p) a.type).size = (descriptorAt m a.type).size)
    (hBc : Ssz.ARM64.ssz_decode_value.levelStack (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom) ≤ 4224) :
    ∃ f evs, Seg e.base e.sha ret t f (mkEvent e.sha (.bl off) t :: evs) ∧
      DOutFor e m a decoderRoom t f o (mkEvent e.sha (.bl off) t) evs ∧
      DWalk e.base e.sha 0
        (calleeEnv e.base e.sha (.bl off) t
          (Ssz.ARM64.ssz_decode_value.levelStack (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom))).state f evs := by
  have r := room A
  have al := A.spAligned
  have hf := (scr_fit he).1
  have b := big_size he big
  have hsp := e.state.sp.isLt
  have df := dfacts he
  have nd := node_in he
  have sN := slotN_eq A
  have cN := curN_eq A
  have S0N := S0_toNat r.1
  have bl := bl_facts he
  have spu : t.sp = e.state.sp - BitVec.ofNat 64 160 := by rw [ac.sp, S0_eq]
  have pcT : t.pc + off = e.base + BitVec.ofNat 64 5200 := by rw [ac.pc, BitVec.add_assoc, tgt]
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem t.mem := (enter_keep _).trans c.keep
  have tb : textBytes = 10480 := rfl
  have pl := A.placed.1
  have admC := call_adm_for he A big c ac tgt rdC wrC shaC zeroC szC hBc
  have callee := equal_at hD entC admC
  obtain ⟨f, evs, sg, cf, fpc, fsp, fregs, G, unch, walk⟩ := qstep_lcall_walk (ret := ret) c ac.pc ho code
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admC callee
    (fun p hp => by
      rcases hp with h | h
      · exact (wrC p h).elim (fun hc => Or.inr (Or.inr (cur_frame A hc))) Or.inl
      · right; left
        unfold stack at h
        rw [callee_sp] at h
        simp only [calleeEnv] at h
        rw [spu] at h
        have : (e.state.sp - BitVec.ofNat 64 160).toNat = e.state.sp.toNat - 160 := sp_sub_toNat r.1
        rw [this] at h
        rw [S0N]; omega)
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl off) t
      (Ssz.ARM64.ssz_decode_value.levelStack (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom))) p →
      stack e p ∧ p.toNat < e.state.sp.toNat - 160 := by
    intro p hp
    unfold stack at hp
    rw [callee_sp] at hp
    simp only [calleeEnv] at hp
    rw [spu] at hp
    have : (e.state.sp - BitVec.ofNat 64 160).toNat = e.state.sp.toNat - 160 := sp_sub_toNat r.1
    rw [this] at hp
    refine ⟨?_, by omega⟩
    rw [stack_iff A]; omega
  have inner : Inner (calleeEnv e.base e.sha (.bl off) t
      (Ssz.ARM64.ssz_decode_value.levelStack (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom))) e :=
    ⟨rfl, rfl, fun p hp => (cstack p hp).1⟩
  refine ⟨f, evs, sg, ⟨cf, fpc, by rw [fsp, ac.sp], fregs, ?_, ?_, G.result, ?_⟩, walk⟩
  · have gb : Good e (readable m a) (writable m a) spec.callees 4384 [mkEvent e.sha (.bl off) t] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h160 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 160)).toNat = 160 := by bv_omega
        rw [h160]; omega
      · rw [pcT, name_at 5200 _ name5200 (local_ne_sha (by decide) A.placed)]; simp [spec]
    have gc : Good e (readable m a) (writable m a) spec.callees 4384 evs := by
      refine good_of_calleeI (k := 160)
        (Bc := Ssz.ARM64.ssz_decode_value.levelStack (fun p => t.mem.read8 p) (dArgsFor m a e.state decoderRoom)) inner
        (fun p hp => G.reads p hp) (fun p hp => G.writes p hp) G.calls G.stack ?_ ?_ ?_ r.1
        (by rw [callee_sp, spu]) ?_ (by omega)
      · intro p hp hns hni
        rcases hp with h | h
        · rcases rdC p h with h' | h' | h' | h'
          · rcases h' with h' | h' | h' | h'
            · left; left
              have h'' : Ssz.Layout.Within a.type (descriptorAt (fun p => t.mem.read8 p) a.type).size p := h'
              rw [szC] at h''; exact h''
            · right; right; unfold scratchBytes; unfold Ssz.Layout.Within at h' ⊢; omega
            · rw [shaC] at h'
              right; right; unfold scratchBytes; unfold Ssz.Layout.Within at h' ⊢; omega
            · rw [zeroC] at h'
              exact absurd (Or.inl (by unfold Ssz.Layout.Within at h' ⊢; rw [tb]; omega)) hni
          · exfalso; apply hns; rw [stack_iff A]; unfold Ssz.Layout.Within at h'; omega
          · exfalso; apply hns; rw [stack_iff A]; unfold Ssz.Layout.Within at h'; omega
          · left; right; right; left; exact h'
        · rcases wrC p h with hl | hw
          · exfalso; apply hns; rw [stack_iff A]; unfold Ssz.Layout.Within at hl; omega
          · exact Or.inr hw
      · intro p hp hns
        rcases wrC p hp with hl | hw
        · exfalso; apply hns; rw [stack_iff A]; unfold Ssz.Layout.Within at hl; omega
        · exact hw
      · intro c hc
        simp only [Ssz.ARM64.ssz_decode_value.bspec, withStack, List.mem_singleton] at hc
        subst hc; simp [spec]
      · rw [callee_sp, spu, sp_sub_toNat r.1]
        omega
    have := gb.append gc
    simpa only [List.singleton_append] using this
  · have := G.steps
    simp only [project_steps] at this
    exact Nat.le_trans this (stB_top hBc)
  · intro p hw hs
    apply unch p hw
    intro hc
    obtain ⟨h1, h2⟩ := cstack p hc
    rcases hs with hs | hs
    · exact hs h1
    · omega

theorem call_d (hD : DecodeEq) (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u t : State} {o : Nat} {off : BitVec 64} {M : Arm64.Memory}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) (ac : AtCall e.base e.state u t o M)
    (ho : QPlain o) (code : instrAt o = some (.bl off)) (tgt : BitVec.ofNat 64 o + off = BitVec.ofNat 64 5200)
    (entC : DecodeValue.entry (fun p => t.mem.read8 p) (dArgs m a e.state))
    (rdC : ∀ p, DecodeValue.readable (fun p => t.mem.read8 p) (dArgs m a e.state) p →
      L0.sharedReads (fun p => t.mem.read8 p) (a.scratch + 96) a.type p ∨ Ssz.Layout.Within (slotN e.state) 32 p ∨
        Ssz.Layout.Within (curN e.state) 16 p ∨
        Ssz.Layout.Within (startN m a) (byteListCount m a.serialized) p)
    (wrC : ∀ p, DecodeValue.writable (fun p => t.mem.read8 p) (dArgs m a e.state) p →
      Ssz.Layout.Within (curN e.state) 16 p)
    (shaC : ctxSha (fun p => t.mem.read8 p) (a.scratch + 96) = a.scratch + 8)
    (zeroC : ctxZero (fun p => t.mem.read8 p) (a.scratch + 96) = e.base.toNat + 8400)
    (szC : (descriptorAt (fun p => t.mem.read8 p) a.type).size = (descriptorAt m a.type).size)
    (hBc : Ssz.ARM64.ssz_decode_value.levelStack (fun p => t.mem.read8 p) (dArgs m a e.state) ≤ 4224) :
    ∃ f evs, Seg e.base e.sha ret t f (mkEvent e.sha (.bl off) t :: evs) ∧
      DOut e m a t f o (mkEvent e.sha (.bl off) t) evs := by
  obtain ⟨f, evs, sg, out, walk⟩ :=
    call_d_for hD he A big c ac ho code tgt entC rdC (fun p hp => Or.inl (wrC p hp))
      shaC zeroC szC hBc
  have adm := call_adm_for he A big c ac tgt rdC (fun p hp => Or.inl (wrC p hp))
    shaC zeroC szC hBc
  let ec := calleeEnv e.base e.sha (.bl off) t
    (Ssz.ARM64.ssz_decode_value.levelStack (fun p => t.mem.read8 p) (dArgs m a e.state))
  exact ⟨f, evs, sg, ⟨out.ctx, out.pc, out.sp, out.regs, out.good, out.steps, out.res,
    (fun p hc hs => out.kept p (fun hw => hc (wrC p hw)) hs),
    ⟨ec, rfl, rfl, callee_sp _ _ _ _ _, entC, adm, walk⟩⟩⟩

end

end Ssz.ARM64.ssz_deserialize
