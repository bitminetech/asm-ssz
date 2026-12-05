import SszProofs.X86_64.ssz_decode_value.PathE7

/-! Group (e) on x86-64: a store to a cursor word, and `ROUND8`.

- `Setup.advCur`: `mov %R, 0(%r13)` or `mov %R, 8(%r13)`: the walk state with `pos` (resp. `next`)
  replaced; the facts of the label survive.
- `round8`: `(x + 7) & -8` on a register is `roundUp8` of the number. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)

set_option maxRecDepth 100000

theorem and_m8 (x : Nat) (hx : x < 2 ^ 64) : x &&& (2 ^ 64 - 8) = x / 8 * 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : (2 ^ 64 - 8 : Nat) = 2 ^ 3 * (2 ^ 61 - 1) := by decide
  have e2 : x / 8 * 8 = 2 ^ 3 * (x / 2 ^ 3) := by rw [show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
  rw [Nat.testBit_and, e1, e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h3 : 3 ≤ i
  · by_cases h64 : i < 64
    · simp [h3, show i - 3 < 61 by omega, show i - 3 + 3 = i by omega]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h3, show ¬ (i - 3 < 61) by omega, show i - 3 + 3 = i by omega, this]
  · simp [h3]

/-- `ROUND8` of `x` (the register holds the walk's number modulo 2^64). -/
theorem round8 (x : Nat) : (nv x + 0x7#64 &&& 0xfffffffffffffff8#64) = nv (roundUp8 x) := by
  apply BitVec.eq_of_toNat_eq
  have e : nv x + 0x7#64 = nv (x + 7) := (BitVec.ofNat_add _ _).symm
  have hy : (x + 7) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  rw [e, BitVec.toNat_and, BitVec.toNat_ofNat, show (0xfffffffffffffff8#64).toNat = 2 ^ 64 - 8 from rfl,
    and_m8 _ hy]
  unfold roundUp8
  rw [BitVec.toNat_ofNat]
  omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- A store of a register holding `nv x` to the cursor word `d` (0 or 8). -/
theorem advCur {s : Cpu} {n j : Nat} {st st' : DState} (g : Gd e m a s n j st) {i : Instr}
    (ok : listed dv j [i] = true) (nr : Crypto.X86_64.isReturn i = false) (nc : isCall i = false)
    (d x : Nat) (hd : d = 0 ∨ d = 8) (hx : d = 0 → x < 2 ^ 64) {A w : Val} (hA : A = nv (a.cursor + d)) (hw : w = nv x)
    (hacc : ∀ acc ∈ accessOf i s, acc.address = A ∧ acc.bytes = 8 ∧ acc.write = true) {F : Flags}
    (hst : X86.step i s = {s with rip := s.rip + BitVec.ofNat 64 i.len, flags := F, mem := s.mem.writeSize .q A w})
    (hdf : F.df = s.flags.df)
    (hst' : (d = 8 ∧ st' = {st with next := x}) ∨ (d = 0 ∧ st' = {st with pos := x})) :
    ∃ s', Gd e m a s' (n + 1) (j + i.len) st' ∧ s'.regs = s.regs ∧
      (∀ c, c + 8 ≤ 176 → lw e s' c = lw e s c) := by
  have hc := g.core
  have cf := h.cursor_fits
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have hwr : ∀ k, k < 8 → writableW m a (nv (a.cursor + d) + BitVec.ofNat 64 k) := by
    intro k hk
    left
    rw [← BitVec.ofNat_add]
    unfold Within; rw [toNat_ofNat_lt (by rcases hd with rfl | rfl <;> omega)]
    rcases hd with rfl | rfl <;> omega
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i ok s g.rip hc.fr.live
    hc.fr.text nr nc (by
      intro acc hacc' k hk
      obtain ⟨ha, hb, hwt⟩ := hacc acc hacc'
      have hk8 : k < 8 := by omega
      right; right
      rw [ha, hA, hwt]
      exact allowed_wr (hwr k hk8)) (by rw [hc.fr.rsp]; exact h.dsp)
  rw [hst] at p
  have R1 := g.reach.append p
  subst hA hw
  generalize hs' : ({s with rip := s.rip + BitVec.ofNat 64 i.len, flags := F, mem := s.mem.writeSize .q (nv (a.cursor + d)) (nv x)} : Cpu) = s' at R1
  have hm' : s'.mem = s.mem.writeSize .q (nv (a.cursor + d)) (nv x) := by rw [← hs']
  have ta := h.cur_textApart d (by rcases hd with rfl | rfl <;> omega)
  have tx : TextLoaded e.link s'.mem := by
    rw [hm']; exact (textLoaded_store ta).mpr hc.fr.text
  have df : s'.flags.df = false := by rw [← hs']; show F.df = false; rw [hdf]; exact hc.fr.df
  have out : ∀ q : Address, ¬Within (a.cursor + d) 8 q → s'.mem.read q = s.mem.read q := by
    intro q hq
    rw [hm']
    apply store_nat_outside _ _ (by rcases hd with rfl | rfl <;> omega)
    unfold Within at hq; omega
  have stk : ∀ q : Address, stack e q → ¬Within (a.cursor + d) 8 q := by
    intro q hq hw
    apply h.cursor_not_stack q _ hq
    unfold Within at hw ⊢; rcases hd with rfl | rfl <;> omega
  have core : Core e m a s' := by
    refine h.core_keep hc (by rw [← hs']; exact hc.fr.live) df (by rw [← hs']) (by rw [← hs']) (by rw [← hs'])
      (by rw [← hs']) tx ?_ ?_
    · intro c hc'
      apply load_congr
      intro k hk
      apply out
      intro hw
      apply stk _ _ hw
      have : nv (rE e - 168 + c) + BitVec.ofNat 64 k = nv (rE e - 168 + c + k) := by rw [← BitVec.ofNat_add]
      rw [this]
      exact h.stack_nat _ (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
        (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
    · intro q lo hi
      apply out
      intro hw
      apply stk _ _ hw
      have : q = nv q.toNat := by simp
      rw [this]; exact h.stack_nat _ (by omega) hi
  -- the word just stored
  have back : u64At s'.mem.read (a.cursor + d) = x % 2 ^ 64 := by
    have h1 := u64_read s'.mem.read s'.mem (fun _ => rfl) (a.cursor + d)
    have h2 : s'.mem.readSize .q (nv (a.cursor + d)) = nv x := by rw [hm', load_store]
    rw [h2] at h1
    have heq := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)] at heq
    exact heq.symm
  have oth : ∀ d', (d' = 0 ∨ d' = 8) → d' ≠ d →
      u64At s'.mem.read (a.cursor + d') = u64At s.mem.read (a.cursor + d') := by
    intro d' hd' hne
    apply u64At_congr'
    intro j hj
    apply out
    unfold Within addr; rw [toNat_ofNat_lt (by rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> omega)]
    rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> omega
  have hst'' : st'.writes = st.writes := by rcases hst' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have cur : CurAt e m a s' st' := by
    refine ⟨?_, ?_, fun hw' => ?_, fun q nsq ncq hin => ?_, ?_⟩
    · rcases hst' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := oth 0 (Or.inl rfl) (by omega); simp only [Nat.add_zero] at this; rw [this]; exact g.cur.pos
      · simpa only [Nat.add_zero, Nat.mod_eq_of_lt (hx rfl)] using back
    · rcases hst' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact back
      · rw [oth 8 (Or.inr rfl) (by omega)]; exact g.cur.next
    · intro p y hp
      rw [hst''] at hp
      obtain ⟨hp64, hreg⟩ := g.cur.inR hw' p y hp
      have hnc := (region_apart' h.entry hw' (addr p) ((inRegion_iff m a _).mpr hreg)).1
      have := g.cur.stores hw' p y hp
      unfold byteAt at this ⊢
      rw [out (addr p) (fun hw => hnc (by unfold Within at hw ⊢; rcases hd with rfl | rfl <;> omega))]
      exact this
    · rw [out q (fun hw => ncq (by unfold Within at hw ⊢; rcases hd with rfl | rfl <;> omega))]
      exact g.cur.keep q nsq ncq (fun hw2 hin2 => hin hw2 (by rw [hst'']; exact hin2))
    · intro hw' p y hp; rw [hst''] at hp; exact g.cur.inR hw' p y hp
  refine ⟨s', ⟨R1, core, cur, ?_⟩, by rw [← hs'], fun c hc1 => ?_⟩
  · rw [← hs']; show s.rip + BitVec.ofNat 64 i.len = _
    rw [g.rip, pcOf_next]
  · show s'.mem.readSize .q _ = s.mem.readSize .q _
    apply load_congr
    intro k hk
    apply out
    intro hw
    apply stk _ _ hw
    have : nv (rE e - 168 + c) + BitVec.ofNat 64 k = nv (rE e - 168 + c + k) := by rw [← BitVec.ofNat_add]
    rw [this]
    exact h.stack_nat _ (by omega) (by omega)

end Setup

end Ssz.X86_64.ssz_decode_value
