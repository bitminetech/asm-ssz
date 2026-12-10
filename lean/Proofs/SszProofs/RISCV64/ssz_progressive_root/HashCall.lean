import SszProofs.RISCV64.ssz_progressive_root.CallS

/-! `ssz_progressive_root` loop 2: the call of `ssz_hash_pair` (`out := hash(t, out)`), from the
state after the sub call (`AtR`, offset 0x702) to the branch (`AtB`, offset 0x70e), through the
callee's `equal`. Also the memory facts that the two calls keep. -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Reference (subtreeWith hashPair)
open Ssz.RISCV64 (localAt routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_progressive_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.Frame (AgreeOn ctx_fields_frame within_addr)
open Ssz.Proofs.Reference.CallSite.ProgressiveCall (HashSetup hpArgs hashPair_call)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The memory facts after a call, from the bytes that the call keeps. -/
theorem memOk_fr (adm : Adm b e m a) (hb : 144 ≤ b) {M M' : Memory} (h : MemOk b e m a M)
    (au : Auth e.cpu.mem M') (chg : Chg b e (writable m a) m M')
    (sl : ∀ k, k < 11 → ∀ i, i < 8 → M'.read8 (slot (e.cpu.reg 2) k + ofN i) = M.read8 (slot (e.cpu.reg 2) k + ofN i))
    (walk : Ssz.Contract.L0.WalkOf m (Ssz.Reference.valueLevel (D m a) m a.node a.slot) (levelAt (fun p => M'.read8 p) a.level))
    (wsz : u64At (fun p => M'.read8 p) a.work = u64At m a.work) : MemOk b e m a M' := by
  refine ⟨au, chg, ?_, walk, wsz⟩
  intro k hk
  rw [← h.slots k hk]
  exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => sl k hk i hi)

/-- A call that keeps the slots, the walk bytes of `level` and the size word of `work`. -/
theorem memOk_keep (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {M M' : Memory} (h : MemOk b e m a M)
    (au : Auth e.cpu.mem M') (chg : Chg b e (writable m a) m M')
    (sl : ∀ k, k < 11 → ∀ i, i < 8 → M'.read8 (slot (e.cpu.reg 2) k + ofN i) = M.read8 (slot (e.cpu.reg 2) k + ofN i))
    (lv : ∀ p, Within a.level 96 p → M'.read8 p = M.read8 p)
    (wk : ∀ i, i < 8 → M'.read8 (ofN a.work + ofN i) = M.read8 (ofN a.work + ofN i)) : MemOk b e m a M' := by
  have F := facts ent adm
  refine memOk_fr adm hb h au chg sl ?_ ?_
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => M.read8 p) (fun i hi => ?_)]
    · exact h.walk
    · exact lv _ (within_addr _ _ _ (by omega) (by have := F.lF; omega))
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ M' (fun _ => rfl),
      Ssz.RISCV64.Bytes.read64_eq M _ _ wk,
      ← Ssz.RISCV64.ContractBridge.u64At_read64 _ M (fun _ => rfl)]
    exact h.wsize

/-- A slot byte is not a byte of the sub call's result buffer `t`. -/
theorem slot_not_t (adm : Adm b e m a) (hb : 144 ≤ b) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    ¬Within ((sp1 e).toNat + 16) 32 (slot (e.cpu.reg 2) k + ofN i) := by
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have h3 := sp1_toNat (e := e) big
  unfold Within slot
  rw [h3]
  generalize e.cpu.reg 2 = S at big h3 ⊢
  intro h
  bv_omega

/-- No byte of a buffer that is apart from `out` and the `sha` ByteList is hash-writable. -/
theorem hash_nw {mc : Bytes} {t : Nat} (hsha : ctxSha mc a.ctx = ctxSha m a.ctx) {X k : Nat} {p : Address}
    (hX : Within X k p) (ho : Apart a.out 32 X k) (hs : Apart X k (ctxSha m a.ctx) 88) :
    ¬Ssz.Contract.HashPair.writable mc (hpArgs a t) p := by
  intro hw
  rcases hw with hw | hw
  · exact nw ho hw hX
  · have hw' : Within (ctxSha m a.ctx + 24) 64 p := by rw [← hsha]; exact hw
    exact nw hs hX (shaIn_in hw')

theorem work_in (ent : entry m a) (adm : Adm b e m a) {i : Nat} (hi : i < 8) :
    Within a.work (workSize m a.work) (ofN a.work + ofN i) := by
  have F := facts ent adm
  unfold Within
  rw [← BitVec.ofNat_add, toNat_of (by have := F.wend; have := F.szGe; unfold sz at *; omega)]
  have := F.szGe; unfold sz at *; omega

/-- No byte of `out` is a byte the sub call may write. -/
theorem sub_nw_out (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {M : Memory} (hM : MemOk b e m a M)
    {p : Address} (hp : Within a.out 32 p) :
    ¬Ssz.Contract.SubtreeRoot.writable (fun q => M.read8 q) (subArgs e a) p := by
  have hsha : ctxSha (fun q => M.read8 q) a.ctx = ctxSha m a.ctx :=
    (ctx_fields_frame (l0agree ent adm hM.chg).ctx).2.2.2.2.1
  have sf := sp_facts ent adm hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13, -, -, h16, h17, h18, -, -, -, h22, -, -, -, -, -, -⟩ := ent
  obtain ⟨-, -, o3, -⟩ := h17
  intro hw
  rcases hw with hw | hw | hw | hw
  · exact wr_notStack adm (Or.inl hp) (stkT adm hb (T := (sp1 e).toNat + 16) (n := 32) (by omega) (by omega) hw)
  · have e1 : workSize (fun q => M.read8 q) a.work = workSize m a.work := hM.wsize
    have hw' : Within a.work (workSize (fun q => M.read8 q) a.work) p := hw
    rw [e1] at hw'
    exact nw h11 hw' hp
  · exact nw h13 hp (walk_in hw)
  · have hw' : Within (ctxSha m a.ctx + 24) 64 p := by rw [← hsha]; exact hw
    exact nw o3 hp (shaIn_in hw')

/-- The state after the sub call returns (offset 0x702): `t` holds the subtree root of the range. -/
structure AtR (b : Nat) (e : Env) (m : Bytes) (a : Args) (lo d : Nat) (acc : ByteArray) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x702
  regs : Regs8 e m a u
  s3 : u.reg 19 = ofN lo
  s4 : u.reg 20 = ofN d
  mem : MemOk b e m a u.mem
  t : rootAt (fun p => u.mem.read8 p) ((sp1 e).toNat + 16) = subtreeWith (leafF m a) (cnt m a) lo d
  out : rootAt (fun p => u.mem.read8 p) a.out = acc

/-- The state at the branch after the hash (offset 0x70e). -/
structure AtB (b : Nat) (e : Env) (m : Bytes) (a : Args) (lo d : Nat) (acc : ByteArray) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x70e
  regs : Regs8 e m a u
  s3 : u.reg 19 = ofN lo
  s4 : u.reg 20 = ofN d
  mem : MemOk b e m a u.mem
  out : rootAt (fun p => u.mem.read8 p) a.out = acc

/-- The view at the hash call. -/
def vH (e : Env) (m : Bytes) (a : Args) (lo d : Nat) : Regs :=
  regsOf (cv e m a ++ [(19, ofN lo), (20, ofN d), (10, ofN a.ctx), (11, sp1 e + 0x10), (12, ofN a.out), (13, ofN a.out)])

theorem argRegs4 {t : CPU} {x0 x1 x2 x3 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) (h3 : t.reg 13 = ofN x3) :
    ∀ i (h : i < [x0, x1, x2, x3].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2, x3][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

/-- The four moves before the call. -/
theorem hashMoves (adm : Adm b e m a) (hb : 144 ≤ b) {lo d : Nat} :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x702 [] (vF e m a lo d) 0x70a [] (vH e m a lo d) A 4 := by
  have B0 : RQ Tr e.base u (Q b e m a) 0x702 [] (vF e m a lo d) 0x702 [] (vF e m a lo d) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C := (((B0.trans (q1 hf' (mvR at_82 (by imgP) (by decide) rfl (by decide) rfl))).trans
    (q1 hf' (addiR at_84 (by imgP) (by decide) rfl (by decide) rfl))).trans
    (q1 hf' (mvR at_86 (by imgP) (by decide) rfl (by decide) rfl))).trans
    (q1 hf' (mvR at_88 (by imgP) (by decide) rfl (by decide) rfl))
  exact ⟨_, RQ.weaken C (by unfold vH vF cv; wkr)⟩

set_option maxHeartbeats 3200000 in
/-- **The call of `ssz_hash_pair`** from `AtR`, through its `equal`. -/
theorem hashStep (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) (hbh : ssz_hash_pair.bound + 144 ≤ b)
    {lo d : Nat} {acc : ByteArray} {u : CPU} (h : AtR b e m a lo d acc u) :
    ∃ v A n cs, Seg e.base e.cpu.mem u 0 v 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 5 + ssz_hash_pair.steps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
      AtB b e m a lo d (hashPair (subtreeWith (leafF m a) (cnt m a) lo d) acc) v := by
  have F := facts ent adm
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨sf1, sf2, sf3⟩ := sp_facts ent adm hb
  obtain ⟨A1, R⟩ := hashMoves (u := u) (lo := lo) (d := d) adm hb
  have pl := placed_of_chg adm h.mem.auth h.mem.chg
  obtain ⟨s3, g3, st3⟩ := R.1 pl u (stOf h.pc (vF_holds h.regs h.s3 h.s4))
  have e3 : s3.mem = u.mem := by rw [st3.mem]; rfl
  have hm' : (fun p => s3.mem.read8 p) = fun p => u.mem.read8 p := by rw [e3]
  have L0 := l0agree ent adm h.mem.chg
  have hsha : ctxSha (fun p => u.mem.read8 p) a.ctx = ctxSha m a.ctx := (ctx_fields_frame L0.ctx).2.2.2.2.1
  have shF := ent.1.2.2.2.2.2.1.2.1
  unfold Fits at shF
  have HS : HashSetup m (fun p => s3.mem.read8 p) a ((sp1 e).toNat + 16) := by
    rw [hm']
    refine ⟨L0.ctx, L0.sha, ⟨by omega, by unfold Fits; omega⟩, ?_⟩
    exact rd_apartT adm hb (T := (sp1 e).toNat + 16) (n := 32) (X := ctxSha m a.ctx) (k := 88) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun p hp => Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hp)))))
  obtain ⟨hE2, hres2, hRd2, hWr2⟩ := hashPair_call ent HS
  have eqH : EqualAt Ssz.Contract.HashPair.spec .riscv64 ssz_hash_pair.stepBound
      (MachineL.machine Image.ssz_hash_pair ssz_hash_pair.args ssz_hash_pair.bound
        Ssz.Contract.HashPair.spec.readable Ssz.Contract.HashPair.spec.writable)
      (fun p => s3.mem.read8 p) (hpArgs a ((sp1 e).toNat + 16)) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_hash_pair.equal _ _ hE2
  have k10 : s3.reg 10 = ofN a.ctx := st3.known 10 _ rfl
  have k11 : s3.reg 11 = sp1 e + 0x10 := st3.known 11 _ rfl
  have k12 : s3.reg 12 = ofN a.out := st3.known 12 _ rfl
  have k13 : s3.reg 13 = ofN a.out := st3.known 13 _ rfl
  have k2 : s3.reg 2 = sp1 e := st3.known 2 _ rfl
  have e16 : ofN ((sp1 e).toNat + 16) = sp1 e + 0x10 := by rw [BitVec.ofNat_add, sp1_v]; rfl
  have cF := F.cF
  have oF := F.oF
  obtain ⟨out2, A, n, cs, seg, ok, hn, hc, P2⟩ := callStep eqH adm (LocalCallL.Auth.trans h.mem.auth st3.auth)
    st3.pc at_8a (by imgP) (by decide) (by decide) (fun _ => rfl)
    (by rw [e3]; exact h.mem.chg) (by rw [k2]; exact sp1_eq) hbh (by decide)
    (argRegs4 k10 (k11.trans e16.symm) k12 k13)
    (by
      intro y hy
      simp only [ssz_hash_pair.args, hpArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h' | h' | h' | h' <;> rw [h'] <;> omega)
    (by simp only [ssz_hash_pair.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd2 p hp with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (frameT adm hb (T := (sp1 e).toNat + 16) (n := 32) (by omega) (by omega) h')))
    hWr2
  have ent0 := ent
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13, -, -, h16, h17, h18, -, -, -, h22, -, -, -, -, -, -⟩ := ent
  obtain ⟨-, -, w3, -⟩ := h16
  obtain ⟨-, -, l3, -⟩ := h18
  have hsha' : ctxSha (fun p => s3.mem.read8 p) a.ctx = ctxSha m a.ctx := by rw [hm']; exact hsha
  have nsK : ∀ p, ¬Machine.stack b e p → ¬CStack e 144 ssz_hash_pair.bound p := fun p ns hcs =>
    ns (cstack_stack hbh hcs)
  have kp : ∀ p, ¬Ssz.Contract.HashPair.writable (fun p => s3.mem.read8 p) (hpArgs a ((sp1 e).toNat + 16)) p →
      ¬Machine.stack b e p → out2.mem.read8 p = u.mem.read8 p := by
    intro p hw hs
    rw [P2.keep p hw (nsK p hs)]
    show s3.mem.read8 p = _
    rw [e3]
  refine ⟨out2, _, 4 + n, [] ++ cs, (Seg.lift h.mem.auth g3).trans seg,
    fun y hy => (List.mem_append.mp hy).elim (R.2 y) (ok y), ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have : ssz_hash_pair.stepBound (fun p => s3.mem.read8 p) (hpArgs a ((sp1 e).toNat + 16)) = ssz_hash_pair.steps := rfl
    omega
  · intro c hcs
    rw [List.nil_append] at hcs
    rcases hc c hcs with h' | h'
    · rw [h', name_hash]; exact (by decide : "ssz_hash_pair" ∈ spec.callees)
    · exact (by decide : ∀ c ∈ Ssz.Contract.HashPair.spec.callees, c ∈ spec.callees) c h'
  · rw [P2.pc, st3.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · exact Regs8.post (u := s3) (Regs8.ofSt (l := [(19, ofN lo), (20, ofN d), (10, ofN a.ctx), (11, sp1 e + 0x10),
      (12, ofN a.out), (13, ofN a.out)]) st3 (by decide) (by decide) h.regs) P2.sp P2.saved
  · rw [P2.saved 19 (by decide)]; exact st3.known 19 _ rfl
  · rw [P2.saved 20 (by decide)]; exact st3.known 20 _ rfl
  · refine memOk_keep ent0 adm hb h.mem P2.auth P2.chg ?_ ?_ ?_
    · intro k hk i hi
      refine (P2.fkeep _ (slot_frame big hk hi)).trans ?_
      show s3.mem.read8 _ = _
      rw [e3]
    · intro p hp
      exact kp p (hash_nw hsha' hp h13 l3) (rd_notStack adm (Or.inr (Or.inl hp)))
    · intro i hi
      have hw := work_in ent0 adm hi
      exact kp _ (hash_nw hsha' hw (apart_symm h11) w3) (wr_notStack adm (Or.inr (Or.inl hw)))
  · rw [(hres2 _ _ P2.res).2, hm', h.t, h.out]

end

end Ssz.RISCV64.ssz_progressive_root
