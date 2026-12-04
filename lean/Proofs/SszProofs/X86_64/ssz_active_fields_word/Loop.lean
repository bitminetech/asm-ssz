import SszProofs.X86_64.ssz_active_fields_word.Body
import SszProofs.X86_64.Bridge

/-! The loop of `ssz_active_fields_word` by induction on the number of field records left,
and the whole run from the entry. -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine
open Crypto.ARM64.Imported (DataAccess)

abbrev nv (x : Nat) : Val := BitVec.ofNat 64 x

/-- The memory after `n` turns from the record at `A`: each turn reads the flags word of the
record from the current memory and sets its position's bit. -/
def loopMem (M : Mem) (out A : Val) : Nat → Mem
  | 0 => M
  | n + 1 => loopMem (orBit M out (M.readSize .q (A + 0x18) >>> 8)) out (A + 0x20) n

/-- The accesses of `n` turns, in order. -/
def accLoop (out A : Val) (M : Mem) : Nat → List DataAccess
  | 0 => []
  | n + 1 =>
    [⟨false, A + 0x18, 8⟩, ⟨false, out + (M.readSize .q (A + 0x18) >>> 8 >>> 3), 1⟩,
     ⟨true, out + (M.readSize .q (A + 0x18) >>> 8 >>> 3), 1⟩] ++
      accLoop out (A + 0x20) (orBit M out (M.readSize .q (A + 0x18) >>> 8)) n

/-- Every turn's byte index is below 32. -/
def Good (out A : Val) (M : Mem) : Nat → Prop
  | 0 => True
  | n + 1 => (M.readSize .q (A + 0x18) >>> 8 >>> 3).toNat < 32 ∧
      Good out (A + 0x20) (orBit M out (M.readSize .q (A + 0x18) >>> 8)) n

/-- Label 90 from offset 92: `xor %eax, %eax; ret`. -/
theorem at92 {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 92)
    (can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    Fin link s 2 [⟨false, s.regs.get .rsp, 8⟩] s.mem := by
  have st := zeroD_step s ok.live .rax 2
  have sv := set_saved s.regs .rax 0 (by simp)
  have h := Fin.cons 92 (zeroD .rax) l92 pc ok.live ok.text rfl rfl (by rw [zeroD, st]; exact sv.1)
    (by rw [zeroD, st]; exact sv.2)
    (by
      rw [zeroD, st]
      exact Fin.ret (by rw [pc, pc_next]) ok.live ok.text (by simpa [sv.1] using can) (by simp))
  simpa [zeroD, accessOf_binRegReg, sv.1] using h

theorem nv_pred (n : Nat) (hn : n + 1 < 2 ^ 64) : nv (n + 1) - 1 = nv n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hn, toNat_ofNat_lt (show n < 2 ^ 64 by omega)]
  simp
  omega

theorem loop {link : Link} : ∀ (n : Nat) (t : Cpu) (R : Regs) (M : Mem), n < 2 ^ 64 → To link t 47 R M →
    R.get .r8 = nv n → Good (R.get .rdx) (R.get .rax) M n →
    canonical ((loopMem M (R.get .rdx) (R.get .rax) n).readSize .q (R.get .rsp)) = true →
    Fin link t (13 * n + 4) (accLoop (R.get .rdx) (R.get .rax) M n ++ [⟨false, R.get .rsp, 8⟩])
      (loopMem M (R.get .rdx) (R.get .rax) n) := by
  intro n
  induction n with
  | zero =>
    intro t R M hn tt h8 good can
    obtain ⟨u1, k1, t1, z1⟩ := tt.test .r8 l47
    obtain ⟨u2, k2, t2⟩ := t1.taken .e 0x28 2 l50 92 (by decide) (by decide)
      (by simp [Cc.eval, z1, h8, nv])
    have f := at92 t2.ok t2.pc (by rw [t2.mem, t2.regs]; exact can)
    rw [t2.mem, t2.regs] at f
    exact ((k1.trans k2).fin f).congr rfl (by simp [accLoop])
  | succ n ih =>
    intro t R M hn tt h8 good can
    obtain ⟨hp, good'⟩ := good
    have nz : R.get .r8 ≠ 0 := by
      rw [h8]; intro c
      have := congrArg BitVec.toNat c
      rw [toNat_ofNat_lt hn] at this
      simp at this
    obtain ⟨u, R', k, tu, rax, r8, same⟩ := turn tt nz hp
    have e1 : R'.get .rdx = R.get .rdx := same _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have e2 : R'.get .rsp = R.get .rsp := same _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have f := ih u R' _ (by omega) tu (by rw [r8, h8]; exact nv_pred n hn)
      (by rw [e1, rax]; exact good') (by rw [e1, rax, e2]; exact can)
    rw [e1, rax, e2] at f
    exact (k.fin f).congr (by omega) (by simp [accLoop, accTurn, fl])

/-- The whole run from the entry: `out` := zero, the field count, the loop, `ret`. `n` is the field
count, `el` the first field record, `fp` the `fields` pointer of the `Ctx`; the reads are of the memory
after the four zero stores. -/
theorem run {link : Link} {s : Cpu} (ok : Ok link s) (pc : s.rip = pcAt link 0) (n el fp : Nat) (hn : n < 2 ^ 64)
    (h8 : (MZ s.regs s.mem).readSize .q (s.regs.get .rsi + 8) = nv n)
    (h10 : (MZ s.regs s.mem).readSize .q (s.regs.get .rsi + 0x10) = nv el)
    (hfp : (MZ s.regs s.mem).readSize .q (s.regs.get .rdi + 8) = nv fp)
    (good : Good (s.regs.get .rdx) (nv el <<< 5 + nv fp) (MZ s.regs s.mem) n)
    (can : canonical ((loopMem (MZ s.regs s.mem) (s.regs.get .rdx) (nv el <<< 5 + nv fp) n).readSize .q
      (s.regs.get .rsp)) = true) :
    Fin link s (13 * n + 12)
      ([⟨true, s.regs.get .rdx + 0, 8⟩, ⟨true, s.regs.get .rdx + 8, 8⟩, ⟨true, s.regs.get .rdx + 0x10, 8⟩,
        ⟨true, s.regs.get .rdx + 0x18, 8⟩, ⟨false, s.regs.get .rsi + 8, 8⟩, ⟨false, s.regs.get .rsi + 0x10, 8⟩,
        ⟨false, s.regs.get .rdi + 8, 8⟩] ++
        accLoop (s.regs.get .rdx) (nv el <<< 5 + nv fp) (MZ s.regs s.mem) n ++ [⟨false, s.regs.get .rsp, 8⟩])
      (loopMem (MZ s.regs s.mem) (s.regs.get .rdx) (nv el <<< 5 + nv fp) n) := by
  have t0 : To link s 0 s.regs s.mem := ⟨ok, pc, rfl, rfl⟩
  obtain ⟨u1, k1, t1⟩ := zero4 t0
  obtain ⟨u2, k2, t2⟩ := start t1
  have e8 : (RS s.regs (MZ s.regs s.mem)).get .r8 = nv n := by
    simp only [RS, Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .r8 by decide), Regs.get_set_same]; exact h8
  have eA : (RS s.regs (MZ s.regs s.mem)).get .rax = nv el <<< 5 + nv fp := by
    simp only [RS, Regs.get_set_same]; rw [h10, hfp]
  have eD : (RS s.regs (MZ s.regs s.mem)).get .rdx = s.regs.get .rdx := by
    simp [RS, Regs.get_set_ne]
  have eS : (RS s.regs (MZ s.regs s.mem)).get .rsp = s.regs.get .rsp := by
    simp [RS, Regs.get_set_ne]
  have f := loop n u2 _ _ hn t2 e8 (by rw [eD, eA]; exact good) (by rw [eD, eA, eS]; exact can)
  rw [eD, eA, eS] at f
  exact ((k1.trans k2).fin f).congr (by omega) (by simp)

end Ssz.X86_64.ssz_active_fields_word
