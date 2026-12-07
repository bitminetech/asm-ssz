import SszProofs.ARM64.ssz_serialize.Mid

/-!
`ssz_serialize`: the second (writing) call of `ssz_encode_value` at 5152 (`call2`). Its call
memory `memW` is the memory after the first call with four new words (`serialized.offset`,
`serialized.count`, `ctx.write = 1`, `cursor = serialized + 24`); `stack_setup2` gives
`EncodeTop.StackSetup` for it from `stack_setup` of the first call memory.
-/

namespace Ssz.ARM64.ssz_serialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Serialize Ssz.Proofs.Reference.CallSite
open Ssz.ARM64.ssz_serialize_size hiding argList machine stepBound equal_of_enc equal_at run_all ok_path sIn sAdm size_fit

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The second call memory, as contract bytes. -/
abbrev mW2 (e : Env) (M : Arm64.Memory) (n : Nat) : Bytes := fun p => (memW e.state M n).read8 p

section
variable {e : Env} {m : Bytes} {a : Args}

theorem rX8 (A : SAdm e m a) (k : Nat) : rX e.state + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.serialized + k) := by
  rw [reg3 A, ofNat_add64]

theorem cA16 (A : SAdm e m a) : cA e.state + 16#64 = BitVec.ofNat 64 (a.scratch + 112) := by
  rw [cA, reg2 A, show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64,
    show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add64]

theorem cur80 : S0 e.state + 0x80#64 = BitVec.ofNat 64 (curN e.state) := by
  unfold curN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A byte of the second call memory outside the four new words. -/
theorem mW_byte (he : entry m a) (A : SAdm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {M : Arm64.Memory} {n : Nat} (hs : a.serialized + 24 ≤ 2 ^ 64)
    {p : BitVec 64} (h1 : ¬Ssz.Layout.Within (a.serialized + 8) 16 p)
    (h2 : ¬Ssz.Layout.Within (a.scratch + 112) 8 p) (h3 : ¬Ssz.Layout.Within (curN e.state) 8 p) :
    (memW e.state M n).read8 p = M.read8 p := by
  have r := room A
  have hsp := e.state.sp.isLt
  have L := sIn he
  have b := (scr_fit L).1
  have h8 := (scr_fit L).2.1
  have bg := big_size L big
  have cN : curN e.state + 8 ≤ 2 ^ 64 := by rw [curN_eq A]; omega
  unfold memW
  rw [read8_write64_out _ _ _ _ (by rw [cur80, within_nat_iff cN]; exact h3),
    read8_write64_out _ _ _ _ (by rw [cA16 A, within_nat_iff (by omega)]; exact h2),
    read8_write64_out _ _ _ _ (by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, rX8 A, within_nat_iff (by omega)]
      intro h; apply h1; unfold Ssz.Layout.Within at h ⊢; omega),
    read8_write64_out _ _ _ _ (by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, rX8 A, within_nat_iff (by omega)]
      intro h; apply h1; unfold Ssz.Layout.Within at h ⊢; omega)]

/-- A stack byte is in none of the caller's buffers. -/
theorem stack_nW (A : SAdm e m a) {p : BitVec 64} (hs : stack e p) : ¬writable m a p :=
  (A.stackApart p hs).2.2

/-- A byte of the second call memory outside the four new words and the callee's stack is the
byte of the first call memory. -/
theorem mW_mB (he : entry m a) (A : SAdm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {f : State} {n : Nat} (hs : a.serialized + 24 ≤ 2 ^ 64)
    (kept : ∀ p, ¬Ssz.Layout.Within (curN e.state) 8 p → ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) →
      f.mem.read8 p = (memF e.base e.state).read8 p)
    {p : BitVec 64} (h1 : ¬Ssz.Layout.Within (a.serialized + 8) 16 p)
    (h2 : ¬Ssz.Layout.Within (a.scratch + 112) 8 p) (h3 : ¬Ssz.Layout.Within (curN e.state) 8 p)
    (h4 : ¬(stack e p ∧ p.toNat < (S0 e.state).toNat)) :
    mW2 e f.mem n p = mB e p := by
  show (memW e.state f.mem n).read8 p = _
  rw [mW_byte he A big hs h1 h2 h3, kept p h3 h4]

theorem same_word {M M' : Bytes} {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (h : ∀ p : BitVec 64, Ssz.Layout.Within x 8 p → M' p = M p) : u64At M' x = u64At M x :=
  Ssz.Proofs.Reference.Frame.u64At_same fun i hi => h _ (by
    unfold Ssz.Layout.Within addr; rw [toNat_ofNat_lt (by omega)]; omega)

variable (he : entry m a) (A : SAdm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
  {f : State} {n : Nat} (hs : 24 ≤ outSize m a)
  (kept : ∀ p, ¬Ssz.Layout.Within (curN e.state) 8 p → ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) →
      f.mem.read8 p = (memF e.base e.state).read8 p)
include he A big hs kept

/-- A scratch word other than `ctx.write` is the first call memory's. -/
theorem scr_word {k : Nat} (hk : k + 8 ≤ 144) (hk2 : k + 8 ≤ 112 ∨ 120 ≤ k) :
    u64At (mW2 e f.mem n) (a.scratch + k) = u64At (mB e) (a.scratch + k) := by
  have L := sIn he
  have hf := (scr_fit L).1
  have b := big_size L big
  have ho := out_fit he
  have os := out_scr he
  have r := room A
  apply same_word (by omega)
  intro p hp
  have hW : writable m a p := Or.inr (by unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega)
  have hns : ¬stack e p := notStack A (Or.inr hW)
  apply mW_mB he A big (by omega) kept
  · intro h; unfold Ssz.Layout.Within at h hp; unfold Ssz.Layout.Apart at os; omega
  · intro h; unfold Ssz.Layout.Within at h hp; omega
  · intro h; apply hns; rw [stack_iff A]; rw [curN_eq A] at h; unfold Ssz.Layout.Within at h; omega
  · exact fun h => hns h.1

/-- A byte of the frame between the slot and the cursor is the first call memory's. -/
theorem slot_byte {p : BitVec 64} (hp : Ssz.Layout.Within (slotN e.state) 32 p) : mW2 e f.mem n p = mB e p := by
  have r := room A
  have sN := slotN_eq A
  have cN := curN_eq A
  have S0N := S0_toNat r.1
  have hst : stack e p := by rw [stack_iff A]; unfold Ssz.Layout.Within at hp; omega
  have nW := stack_nW A hst
  have ho := out_fit he
  apply mW_mB he A big (by omega) kept
  · intro h; apply nW; left; unfold Ssz.Layout.Within at h ⊢; omega
  · intro h; apply nW; right; have L := sIn he; have hf := (scr_fit L).1; have b := big_size L big
    unfold scratchBytes; unfold Ssz.Layout.Within at h ⊢; omega
  · intro h; unfold Ssz.Layout.Within at h hp; omega
  · intro h; unfold Ssz.Layout.Within at hp; omega

/-- An image byte is the first call memory's. -/
theorem img_byte {p : BitVec 64} (hp : image e p) : mW2 e f.mem n p = mB e p := by
  have ho := out_fit he
  have L := sIn he
  have hf := (scr_fit L).1
  have b := big_size L big
  have nW : ¬writable m a p := fun w => A.dataApart p w hp
  have hns : ¬stack e p := fun h => (A.stackApart p h).1 hp
  apply mW_mB he A big (by omega) kept
  · intro h; apply nW; left; unfold Ssz.Layout.Within at h ⊢; omega
  · intro h; apply nW; right; unfold scratchBytes; unfold Ssz.Layout.Within at h ⊢; omega
  · intro h; apply hns; rw [stack_iff A]; rw [curN_eq A] at h; unfold Ssz.Layout.Within at h; have := room A; omega
  · exact fun h => hns h.1

theorem ctxZero_w : ctxZero (mW2 e f.mem n) (a.scratch + 96) = e.base.toNat + 8400 := by
  have L := sIn he
  show u64At _ (a.scratch + 96 + 40) = _
  rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, scr_word he A big hs kept (k := 136) (by omega) (by omega)]
  have := ctxZero_b L A big
  unfold ctxZero at this; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega] at this; exact this

theorem in_w : ∀ p, (descriptorBytes m a.type p ∨ valueBytes m a.type a.value p) → mW2 e f.mem n p = m p := by
  have L := sIn he
  have hf := (scr_fit L).1
  have b := big_size L big
  have ho := out_fit he
  intro p hp
  have hr : readable m a p := by rcases hp with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  have nW : ¬writable m a p := by rcases hp with h | h; exact L.dW p h; exact L.vW p h
  have hns := notStack A (Or.inl hr)
  rw [mW_mB he A big (by omega) kept ?_ ?_ ?_ (fun h => hns h.1)]
  · rcases hp with h | h
    · exact mB_desc L A big h
    · exact mB_val L A big h
  · intro h; apply nW; left; unfold Ssz.Layout.Within at h ⊢; omega
  · intro h; apply nW; right; unfold scratchBytes; unfold Ssz.Layout.Within at h ⊢; omega
  · intro h; apply hns; rw [stack_iff A]; rw [curN_eq A] at h; unfold Ssz.Layout.Within at h; have := room A; omega

theorem ctx_w (hw1 : u64At (mW2 e f.mem n) (a.scratch + 112) = 1) : CtxFor (mW2 e f.mem n) (a.scratch + 96) a.type := by
  have L := sIn he
  have hf := (scr_fit L).1
  have b := big_size L big
  obtain ⟨c8, cf, hN, hF, hS, _, _⟩ := ctx_b L A big
  unfold ctxNodes at hN
  unfold ctxFields at hF
  have sha := ctxSha_b L A big
  have hD1 := Ssz.Proofs.Reference.Frame.descSame_of_agree L.tv.1 (fun p hp => mB_desc L A big hp)
  have hD2 : Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m a.type) (descriptorAt (mW2 e f.mem n) a.type) :=
    Ssz.Proofs.Reference.Frame.descSame_of_agree L.tv.1 (fun p hp => in_w he A big hs kept (n := n) p (Or.inl hp))
  have l : Linked e.base e.sha e.state.mem := A.linked
  have tb : textBytes = 10480 := rfl
  have pl := A.placed.1
  refine ⟨c8, cf, ?_, ?_, ?_, ?_, Or.inr ?_⟩
  · show u64At _ (a.scratch + 96) = _
    rw [scr_word he A big hs kept (k := 96) (by omega) (by omega), hN, hD1.nodesOffset, hD2.nodesOffset]
  · show u64At _ (a.scratch + 96 + 8) = _
    rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, scr_word he A big hs kept (k := 104) (by omega) (by omega)]
    rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega] at hF
    rw [hF, hD1.fieldsOffset, hD2.fieldsOffset]
  · have e1 : ctxSha (mW2 e f.mem n) (a.scratch + 96) = a.scratch + 8 := by
      show u64At _ (a.scratch + 96 + 32) = _
      rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega, scr_word he A big hs kept (k := 128) (by omega) (by omega)]
      unfold ctxSha at sha; rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega] at sha; exact sha
    rw [e1]; rw [sha] at hS
    obtain ⟨s1, s2, s3, s4, s5⟩ := hS
    refine ⟨s1, s2, ?_, ?_, ?_⟩
    · rw [scr_word he A big hs kept (k := 8) (by omega) (by omega)]; exact s3
    · rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega, scr_word he A big hs kept (k := 16) (by omega) (by omega)]
      rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega] at s4; exact s4
    · rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega, scr_word he A big hs kept (k := 24) (by omega) (by omega)]
      rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega] at s5; exact s5
  · rw [ctxZero_w he A big hs kept]
    apply Ssz.ARM64.ssz_hash_tree_root.zero_table l.library (by rw [tb] at pl ⊢; omega)
    intro k hk
    have hi : image e (e.base + BitVec.ofNat 64 (8400 + k)) := by
      left
      unfold Ssz.Layout.Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8400 + k < 2 ^ 64)]
      rw [Nat.mod_eq_of_lt (by rw [tb] at pl; omega)]; rw [tb]; omega
    rw [img_byte he A big hs kept hi, mB_image L A big hi]
  · show u64At _ (a.scratch + 96 + 16) = 1
    rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact hw1

/-- The second call memory meets `StackSetup` for `serialized`. -/
theorem stack_setup2 (hw1 : u64At (mW2 e f.mem n) (a.scratch + 112) = 1) :
    EncodeTop.StackSetup m (mW2 e f.mem n) a.type a.value a.scratch a.serialized (outSize m a)
      (slotN e.state) (curN e.state) := by
  have L := sIn he
  have ho := out_fit he
  have S1 := stack_setup L A big (out := a.serialized) (outN := outSize m a) (by omega) (by have := out_ge he; omega)
    (fun p hp => Or.inl hp)
  have hz : ctxZero (mW2 e f.mem n) (a.scratch + 96) = ctxZero (mB e) (a.scratch + 96) := by
    rw [ctxZero_w he A big hs kept, ctxZero_b L A big]
  have hf := (scr_fit L).1
  have b := big_size L big
  have os := out_scr he
  have agreeIn : ∀ p, (descriptorBytes m a.type p ∨ valueBytes m a.type a.value p) → mW2 e f.mem n p = m p :=
    in_w he A big hs kept (n := n)
  have hslot : slotAt (mW2 e f.mem n) (slotN e.state) = slotAt (mB e) (slotN e.state) := by
    have sN := slotN_eq A
    have r := room A
    have hsp := e.state.sp.isLt
    unfold slotAt slotP slotB slotForm
    rw [same_word (M := mB e) (by omega) (fun p hp => slot_byte he A big hs kept (by unfold Ssz.Layout.Within at hp ⊢; omega)),
      same_word (M := mB e) (by omega) (fun p hp => slot_byte he A big hs kept (by unfold Ssz.Layout.Within at hp ⊢; omega)),
      same_word (M := mB e) (by omega) (fun p hp => slot_byte he A big hs kept (by unfold Ssz.Layout.Within at hp ⊢; omega))]
  refine ⟨fun p hp => agreeIn p (Or.inl hp), fun p hp => agreeIn p (Or.inr hp), ctx_w he A big hs kept hw1, ?_, ?_, S1.sl8, S1.slFits,
    S1.c8, S1.cFits, S1.cSl, S1.cDesc, S1.cScratch, ?_, S1.cValue, S1.slOut, S1.cOut, ?_⟩
  · show u64At _ (a.scratch + 96 + 32) = _
    rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega, scr_word he A big hs kept (k := 128) (by omega) (by omega)]
    have := S1.sha; unfold ctxSha at this; rw [show a.scratch + scrCtx + 32 = a.scratch + 128 from rfl] at this
    exact this
  · rw [hslot]; exact S1.slot
  · rw [show a.scratch + scrCtx = a.scratch + 96 from rfl, hz]; exact S1.cZero
  · rw [show a.scratch + scrCtx = a.scratch + 96 from rfl, hz]; exact S1.zeroOut

end

section
variable {e : Env} {m : Bytes} {a : Args}

theorem w1_mW (he : entry m a) (A : SAdm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {M : Arm64.Memory} {n : Nat} : u64At (mW2 e M n) (a.scratch + 112) = 1 := by
  have L := sIn he
  have hf := (scr_fit L).1
  have b := big_size L big
  have r := room A
  have hsp := e.state.sp.isLt
  have ss := scr_stack L A
  have cN := curN_eq A
  rw [u64At_read64 _ (memW e.state M n) (fun _ => rfl)]
  unfold memW
  rw [read64_write64_sep _ _ _ _ (by
      rw [cur80]
      apply sep_of_toNat <;> rw [toNat_ofNat_lt (by omega)] <;> (try rw [toNat_ofNat_lt (by omega)]) <;> omega),
    ← cA16 A, read64_write64_same]
  rfl

theorem cur_mW (A : SAdm e m a) {M : Arm64.Memory} {n : Nat} (hs : a.serialized + 24 < 2 ^ 64) :
    HoldsU64 (mW2 e M n) (curN e.state) (a.serialized + 24) := by
  refine ⟨hs, ?_⟩
  rw [u64At_read64 _ (memW e.state M n) (fun _ => rfl), ← cur80]
  unfold memW
  rw [read64_write64_same, show ((0x018#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 24 from rfl, rX8 A,
    toNat_ofNat_lt hs]

/-- The second call of `ssz_encode_value`: the write pass. -/
theorem call2 (hEnc : EncEqual) (he : entry m a) (A : SAdm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {f t : State} {bytes : ByteArray}
    (hb : Ssz.Reference.encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = .ok bytes)
    (hwalk : Ssz.Reference.encodeWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = bytes) (hlt : bytes.size ≤ 2 ^ 56)
    (fits : 24 + bytes.size ≤ outSize m a)
    (kept : ∀ p, ¬Ssz.Layout.Within (curN e.state) 8 p → ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) →
      f.mem.read8 p = (memF e.base e.state).read8 p)
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e (writable m a)) t)
    (so : SetOut2 e.base e.state t f.mem bytes.size) :
    ∃ f2 evs, Seg e.base e.sha (ret e) t f2 (mkEvent e.sha (.bl 0xfffffffffffffa10#64) t :: evs) ∧
      COut e (readable m a) (writable m a) 5152 0xfffffffffffffa10#64 (mW2 e f.mem bytes.size)
        (encA m a.type a.scratch e) t f2 evs ∧
      evs.length ≤ encSteps bytes.size ∧
      HoldsBytes (fun p => f2.mem.read8 p) (a.serialized + 24) bytes ∧
      (∀ p, ¬Ssz.Layout.Within (curN e.state) 8 p → ¬Ssz.Layout.Within (a.serialized + 24) bytes.size p →
        ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) → f2.mem.read8 p = (memW e.state f.mem bytes.size).read8 p) := by
  have L := sIn he
  have ho := out_fit he
  have hmc : (fun p => t.mem.read8 p) = mW2 e f.mem bytes.size := by funext p; rw [so.mem]
  have hs : 24 ≤ outSize m a := by omega
  have hw1 := w1_mW he A big (M := f.mem) (n := bytes.size)
  have S2 := stack_setup2 he A big hs kept hw1
  have T := EncodeTop.topCall_of L.tv.1 L.tv.2 L.sb.1 big S2
  obtain ⟨_, _, _, _, _, _, ⟨hI1, hI2⟩, _, _, _⟩ := id he
  have hwa := EncodeTop.write_apart L.tv.1 L.sb.1 big S2 (o := a.serialized + 24) (len := bytes.size)
    (by omega) (by omega) hI1 (out_scr he) hI2
  have hwr : ctxWrite (mW2 e f.mem bytes.size) (a.scratch + scrCtx) = 1 := hw1
  obtain ⟨e1, e2, e3, e4⟩ := EncodeTop.encodeTop_call T (ok := true) hb hwalk (cur_mW A (by omega)) (by omega) (fun _ => rfl) (fun _ => hwa)
  rw [← hmc] at e1 e2 e3 e4 hwr
  have hz : ctxZero (fun p => t.mem.read8 p) (a.scratch + scrCtx) = e.base.toNat + 8400 := by
    rw [hmc]; exact ctxZero_w he A big hs kept
  have tgt : t.pc + 0xfffffffffffffa10#64 = e.base + BitVec.ofNat 64 3632 := by rw [so.pc, BitVec.add_assoc]; rfl
  obtain ⟨f2, evs, sg, co⟩ := call_enc hEnc L A big c so.pc (by decide) i5152 tgt so.sp so.x0 so.x1 so.x2 so.x3 e1 hz e3
    (fun p hp => by
      rcases e4 p hp with h' | ⟨_, h'⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl (by unfold Ssz.Layout.Within at h' ⊢; omega)))
  have rs := co.res
  have hby := ((e2 _ _ rs).1 rfl).2.2
  have hl : EncodeValue.encodedLength (fun p => t.mem.read8 p) (encA m a.type a.scratch e) = bytes.size := by
    rw [hmc]; exact len_top T hwalk
  have steps := callee_steps e1 hl co.steps
  have hwt : EncodeValue.writes (fun p => t.mem.read8 p) (encA m a.type a.scratch e) = true := by
    unfold EncodeValue.writes; rw [show (encA m a.type a.scratch e).ctx = a.scratch + scrCtx from rfl, hwr]; rfl
  have hoc : EncodeValue.out (fun p => t.mem.read8 p) (encA m a.type a.scratch e) = a.serialized + 24 := by
    rw [hmc]; exact (cur_mW A (by omega)).2
  refine ⟨f2, evs, sg, by rw [hmc] at co; exact co, steps, hby hwr, fun p h1 h2 h3 => ?_⟩
  rw [co.kept p (fun hw => ?_) h3, so.mem]
  rcases hw with hw | ⟨_, hw⟩
  · exact h1 hw
  · rw [hoc, hl] at hw; exact h2 hw

end

end Ssz.ARM64.ssz_serialize
