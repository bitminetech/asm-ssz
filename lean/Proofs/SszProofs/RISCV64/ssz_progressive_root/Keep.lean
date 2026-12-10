import SszProofs.RISCV64.ssz_progressive_root.Base

/-! `ssz_progressive_root`: which bytes keep their entry value (`keepR`, `l0agree`, `spanAgree`), the
frame's local words, and the memory state of the loops (`MemOk`) with the registers they keep
(`Regs8`). -/

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (subtreeOwnBytes subtreeSlotAt subtreeNodeAt subtreeLeafWorkAt subtreeLeafWorkSize subtreeLeaves
  valueLevel)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.Frame (AgreeOn sameBytes_of_agree)
open Ssz.Proofs.Reference.CallSite (L0Agree)

local notation "ofN" => BitVec.ofNat 64

/-- A byte within `F ≤ b` bytes below the entry `sp` is a stack byte. -/
theorem stack_below {b : Nat} {e : Env} {p : Address} (j : Nat) (hj0 : 0 < j) (hj : j ≤ b)
    (big : b ≤ (e.cpu.reg 2).toNat) (hp : p = e.cpu.reg 2 - ofN j) : Machine.stack b e p := by
  subst hp; unfold Machine.stack
  generalize e.cpu.reg 2 = S at big
  have : j < 2 ^ 64 := by have := S.isLt; omega
  constructor <;> bv_omega

/-- A write of 8 stack bytes passes the footprint check. -/
theorem ok_write_stack {b : Nat} {e : Env} {R W : Address → Prop} {ad : Addr} (j : Nat) (hj : 8 ≤ j) (hjb : j ≤ b)
    (big : b ≤ (e.cpu.reg 2).toNat) (had : ad = e.cpu.reg 2 - ofN j) : Footprint.Ok b e R W (.write ad .double) := by
  apply Footprint.ok_write
  intro i hi hs
  exfalso; apply hs
  have hi' : i < 8 := hi
  apply stack_below (j - i) (by omega) (by omega) big
  subst had
  generalize e.cpu.reg 2 = S at big
  have : j < 2 ^ 64 := by have := S.isLt; omega
  bv_omega

theorem ok_read_stack {b : Nat} {e : Env} {R W : Address → Prop} {ad : Addr} (j : Nat) (hj : 8 ≤ j) (hjb : j ≤ b)
    (big : b ≤ (e.cpu.reg 2).toNat) (had : ad = e.cpu.reg 2 - ofN j) : Footprint.Ok b e R W (.read ad .double) := by
  apply Footprint.ok_read
  intro i hi hs
  exfalso; apply hs
  have hi' : i < 8 := hi
  apply stack_below (j - i) (by omega) (by omega) big
  subst had
  generalize e.cpu.reg 2 = S at big
  have : j < 2 ^ 64 := by have := S.isLt; omega
  bv_omega

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-! ## The frame -/

theorem sp1_toNat (big : 144 ≤ (e.cpu.reg 2).toNat) : (sp1 e).toNat = (e.cpu.reg 2).toNat - 144 := by
  unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega

theorem sp1_eq : sp1 e = e.cpu.reg 2 - ofN 144 := by unfold sp1; bv_omega

/-- A byte of a local word is a frame byte. -/
theorem loc_frame (big : 144 ≤ (e.cpu.reg 2).toNat) (o : Addr) (ho : o.toNat + 8 ≤ 144) {i : Nat} (hi : i < 8) :
    Frame e 144 (sp1 e + o + ofN i) := by
  unfold Frame sp1
  generalize e.cpu.reg 2 = S at big
  constructor <;> bv_omega

theorem slot_frame (big : 144 ≤ (e.cpu.reg 2).toNat) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    Frame e 144 (slot (e.cpu.reg 2) k + ofN i) := by
  unfold Frame slot
  generalize e.cpu.reg 2 = S at big
  constructor <;> bv_omega

theorem frame_stack' (hb : 144 ≤ b) {p : Address} (h : Frame e 144 p) : Machine.stack b e p :=
  frame_stack hb h

theorem loc_stack (hb : 144 ≤ b) (big : 144 ≤ (e.cpu.reg 2).toNat) (o : Addr) (ho : o.toNat + 8 ≤ 144) {i : Nat}
    (hi : i < 8) : Machine.stack b e (sp1 e + o + ofN i) :=
  frame_stack hb (loc_frame big o ho hi)

theorem loc_al (spA : (e.cpu.reg 2).toNat % 16 = 0) (big : 144 ≤ (e.cpu.reg 2).toNat) (o : Addr)
    (ho : o.toNat + 8 ≤ 144) (h8 : o.toNat % 8 = 0) : (sp1 e + o).toNat % 8 = 0 := by
  have : (sp1 e + o).toNat = (e.cpu.reg 2).toNat - 144 + o.toNat := by
    unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega
  omega

theorem loc_q (adm : Adm b e m a) (hb : 144 ≤ b) (o : Addr) (ho : o.toNat + 8 ≤ 144) :
    Q b e m a (.read (sp1 e + o) .double) ∧ Q b e m a (.write (sp1 e + o) .double) := by
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  constructor
  · apply Footprint.ok_read
    intro i hi hs; exact absurd (loc_stack hb big o ho hi) hs
  · apply Footprint.ok_write
    intro i hi hs; exact absurd (loc_stack hb big o ho hi) hs

theorem loc_perm (adm : Adm b e m a) (hb : 144 ≤ b) {M : Memory} (au : Auth e.cpu.mem M) (o : Addr)
    (ho : o.toNat + 8 ≤ 144) : M.canRead (sp1 e + o) 8 = true ∧ M.canWrite (sp1 e + o) 8 = true := by
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  constructor
  · apply au.read
    apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    exact (adm.stackPerm _ (loc_stack hb big o ho hi)).1
  · rw [Ssz.RISCV64.Bytes.canWrite_of_auth au]
    apply Ssz.RISCV64.Mem.canWrite_from
    intro i hi
    exact (adm.stackPerm _ (loc_stack hb big o ho hi)).2

/-! ## Bytes that keep their entry value -/

theorem rd_notStack (adm : Adm b e m a) {p : Address} (h : readable m a p) : ¬Machine.stack b e p :=
  fun hs => (adm.stackApart p hs).2.1 h

theorem wr_notStack (adm : Adm b e m a) {p : Address} (h : writable m a p) : ¬Machine.stack b e p :=
  fun hs => (adm.stackApart p hs).2.2 h

theorem keepR (adm : Adm b e m a) {M : Memory} (chg : Chg b e (writable m a) m M) {p : Address}
    (hr : readable m a p) (hw : ¬writable m a p) : M.read8 p = m p := by
  by_contra hne
  rcases chg p hne with h | h
  · exact rd_notStack adm hr h
  · exact hw h

theorem agreeOf (adm : Adm b e m a) {M : Memory} (chg : Chg b e (writable m a) m M) (R : Address → Prop)
    (h1 : ∀ p, R p → readable m a p) (h2 : ∀ p, R p → ¬writable m a p) : AgreeOn R m (fun p => M.read8 p) :=
  fun p hp => keepR adm chg (h1 p hp) (h2 p hp)

theorem nw {x n y k : Nat} {p : Address} (h : Apart x n y k) (h1 : Within x n p) (h2 : Within y k p) : False := by
  unfold Apart Within at *; omega

theorem walk_in {lv : Nat} {p : Address} (h : Within (lv + 64) 16 p) : Within lv 96 p := by
  unfold Within at *; omega

theorem lv64_in {lv : Nat} {p : Address} (h : Within lv 64 p) : Within lv 96 p := by
  unfold Within at *; omega

theorem sha24_in {s : Nat} {p : Address} (h : Within s 24 p) : Within s 88 p := by
  unfold Within at *; omega

theorem shaIn_in {s : Nat} {p : Address} (h : Within (s + 24) 64 p) : Within s 88 p := by
  unfold Within at *; omega

theorem sha24_shaIn {s : Nat} {p : Address} (h : Within s 24 p) (h' : Within (s + 24) 64 p) : False := by
  unfold Within at *; omega

theorem lv64_walk {lv : Nat} {p : Address} (h : Within lv 64 p) (h' : Within (lv + 64) 16 p) : False := by
  unfold Within at *; omega

/-- The shared bytes and the first 64 bytes of `level` are not writable. -/
theorem notW (ent : entry m a) {p : Address}
    (h : descriptorBytes m a.desc p ∨ Within a.ctx 64 p ∨ Within (ctxSha m a.ctx) 24 p ∨
      Within (ctxZero m a.ctx) (65 * 32) p ∨ Within a.level 64 p) : ¬writable m a p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, h13, -, -, h16, h17, h18, -, -, -, h22, -, h24, -, h26, -, -⟩ := ent
  obtain ⟨a1, a2, a3, a4⟩ := h16
  obtain ⟨b1, b2, b3, b4⟩ := h17
  obtain ⟨c1, c2, c3, c4⟩ := h18
  have h26' : Apart a.desc (descriptorAt m a.desc).size (ctxSha m a.ctx) 88 := h26
  intro hw
  unfold writable walkBytes shaInput at hw
  unfold descriptorBytes at h
  rcases h with h | h | h | h | h <;> rcases hw with hw | hw | hw | hw
  · exact nw b1 hw h
  · exact nw a1 hw h
  · exact nw c1 (walk_in hw) h
  · exact nw h26' h (shaIn_in hw)
  · exact nw b2 hw h
  · exact nw a2 hw h
  · exact nw c2 (walk_in hw) h
  · exact nw h22 h (shaIn_in hw)
  · exact nw b3 hw (sha24_in h)
  · exact nw a3 hw (sha24_in h)
  · exact nw c3 (walk_in hw) (sha24_in h)
  · exact sha24_shaIn h hw
  · exact nw b4 hw h
  · exact nw a4 hw h
  · exact nw c4 (walk_in hw) h
  · exact nw h24 h (shaIn_in hw)
  · exact nw h13 hw (lv64_in h)
  · exact nw h12 hw (lv64_in h)
  · exact lv64_walk h hw
  · exact nw c3 (lv64_in h) (shaIn_in hw)

theorem notW_span (ent : entry m a) {p : Address} (h : slotSpan (D m a) m a.node a.slot p) : ¬writable m a p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h19, h20, h21, -, -, -, -, -, h27, -⟩ := ent
  intro hw
  unfold writable walkBytes shaInput at hw
  rcases hw with hw | hw | hw | hw
  · exact h20 p h hw
  · exact h19 p h hw
  · exact h21 p h (walk_in hw)
  · exact h27 p h (shaIn_in hw)

theorem l0agree (ent : entry m a) (adm : Adm b e m a) {M : Memory} (chg : Chg b e (writable m a) m M) :
    L0Agree m (fun p => M.read8 p) a.ctx a.desc := by
  have hx := ent.1
  have cF : a.ctx + 64 ≤ 2 ^ 64 := hx.2.2.1
  have sF : ctxSha m a.ctx + 88 ≤ 2 ^ 64 := hx.2.2.2.2.2.1.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact agreeOf adm chg _ (fun p hp => Or.inl (Or.inl hp)) (fun p hp => notW ent (Or.inl hp))
  · exact sameBytes_of_agree (agreeOf adm chg _ (fun p hp => Or.inl (Or.inr (Or.inl hp)))
      (fun p hp => notW ent (Or.inr (Or.inl hp)))) cF
  · exact sameBytes_of_agree (agreeOf adm chg _
      (fun p hp => Or.inl (Or.inr (Or.inr (Or.inl (by unfold Within at hp ⊢; omega)))))
      (fun p hp => notW ent (Or.inr (Or.inr (Or.inl hp))))) (by omega)
  · exact agreeOf adm chg _ (fun p hp => Or.inl (Or.inr (Or.inr (Or.inr hp))))
      (fun p hp => notW ent (Or.inr (Or.inr (Or.inr (Or.inl hp)))))

theorem spanAgree (ent : entry m a) (adm : Adm b e m a) {M : Memory} (chg : Chg b e (writable m a) m M) :
    AgreeOn (slotSpan (D m a) m a.node a.slot) m (fun p => M.read8 p) :=
  agreeOf adm chg _ (fun p hp => Or.inr (Or.inr (Or.inr hp))) (fun p hp => notW_span ent hp)

theorem level64 (ent : entry m a) (adm : Adm b e m a) {M : Memory} (chg : Chg b e (writable m a) m M) :
    SameBytes m (fun p => M.read8 p) a.level 64 := by
  have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  exact Ssz.Proofs.Reference.Frame.sb_sub (sameBytes_of_agree (agreeOf adm chg (Within a.level 64)
    (fun p hp => Or.inr (Or.inl (by unfold Within levelSize at *; omega)))
    (fun p hp => notW ent (Or.inr (Or.inr (Or.inr (Or.inr hp)))))) (by omega)) (Nat.le_refl _) (by omega)

/-! ## The memory state of the loops -/

/-- Memory facts that hold from the first loop to the end. -/
structure MemOk (b : Nat) (e : Env) (m : Bytes) (a : Args) (M : Memory) : Prop where
  auth : Auth e.cpu.mem M
  chg : Chg b e (writable m a) m M
  slots : ∀ k, k < 11 → M.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)
  walk : WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt (fun p => M.read8 p) a.level)
  wsize : u64At (fun p => M.read8 p) a.work = u64At m a.work

/-- The registers the loops keep. -/
structure Regs8 (e : Env) (m : Bytes) (a : Args) (u : CPU) : Prop where
  sp : u.reg 2 = sp1 e
  r8 : u.reg 8 = e.cpu.reg 8
  r27 : u.reg 27 = e.cpu.reg 27
  s1 : u.reg 9 = ofN a.ctx
  s2 : u.reg 18 = ofN a.level
  s5 : u.reg 21 = ofN a.work
  s6 : u.reg 22 = ofN a.out
  s7 : u.reg 23 = ofN (dp m a)

/-- The registers after a call: s0 to s11 and `sp` as before it. -/
theorem Regs8.post {u v : CPU} (h : Regs8 e m a u) (sp : v.reg 2 = u.reg 2)
    (sv : ∀ x ∈ calleeSaved, v.reg x = u.reg x) : Regs8 e m a v :=
  ⟨sp.trans h.sp, (sv 8 (by decide)).trans h.r8, (sv 27 (by decide)).trans h.r27, (sv 9 (by decide)).trans h.s1,
    (sv 18 (by decide)).trans h.s2, (sv 21 (by decide)).trans h.s5, (sv 22 (by decide)).trans h.s6,
    (sv 23 (by decide)).trans h.s7⟩

/-- The view list of the kept registers. -/
def cv (e : Env) (m : Bytes) (a : Args) : List (Nat × Addr) :=
  [(0, 0), (2, sp1 e), (9, ofN a.ctx), (18, ofN a.level), (21, ofN a.work), (22, ofN a.out), (23, ofN (dp m a))]

theorem reg0 (u : CPU) : u.reg 0 = 0 := by simp [CPU.reg]

/-- A state whose registers hold a view list is a `VL.St` of a run that starts there. -/
theorem stOf {Tr : Reg → Bool} {base : Addr} {u : CPU} {N : Nat} {l : List (Nat × Addr)}
    (pc : u.pc = base + ofN N) (h : ∀ p ∈ l, p.1 < 32 ∧ u.reg (BitVec.ofNat 5 p.1) = p.2) :
    VL.St Tr base u N [] (regsOf l) u := by
  refine ⟨pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v hx
  have := regsOf_weaken (R := fun x => some (u.reg x)) (l := l) (by
    intro p hp
    obtain ⟨h1, h2⟩ := h p hp
    exact ⟨h1, congrArg some h2⟩) x v hx
  simpa using this

/-- The kept registers after a run whose end view contains `cv`. -/
theorem Regs8.ofSt {Tr : Reg → Bool} {base : Addr} {c0 t : CPU} {N : Nat} {W : List (Addr × Addr)}
    {l : List (Nat × Addr)} (st : VL.St Tr base c0 N W (regsOf (cv e m a ++ l)) t) (t8 : Tr 8 = false)
    (t27 : Tr 27 = false) (h0 : Regs8 e m a c0) : Regs8 e m a t :=
  ⟨st.known 2 _ rfl, (st.frame 8 t8).trans h0.r8, (st.frame 27 t27).trans h0.r27, st.known 9 _ rfl,
    st.known 18 _ rfl, st.known 21 _ rfl, st.known 22 _ rfl, st.known 23 _ rfl⟩

theorem cv_holds {u : CPU} (h : Regs8 e m a u) : ∀ p ∈ cv e m a, p.1 < 32 ∧ u.reg (BitVec.ofNat 5 p.1) = p.2 := by
  intro p hp
  simp only [cv, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by dsimp only; omega, reg0 u⟩
  · exact ⟨by dsimp only; omega, h.sp⟩
  · exact ⟨by dsimp only; omega, h.s1⟩
  · exact ⟨by dsimp only; omega, h.s2⟩
  · exact ⟨by dsimp only; omega, h.s5⟩
  · exact ⟨by dsimp only; omega, h.s6⟩
  · exact ⟨by dsimp only; omega, h.s7⟩

/-- The kept registers and the loop variables `s3`, `s4` as a view. -/
theorem cvk_holds {u : CPU} (h : Regs8 e m a u) {x y : Nat} (hx : u.reg 19 = ofN x) (hy : u.reg 20 = ofN y) :
    ∀ p ∈ cv e m a ++ [(19, ofN x), (20, ofN y)], p.1 < 32 ∧ u.reg (BitVec.ofNat 5 p.1) = p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact cv_holds h p hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by dsimp only; omega, hx⟩
    · exact ⟨by dsimp only; omega, hy⟩

end

end Ssz.RISCV64.ssz_progressive_root
