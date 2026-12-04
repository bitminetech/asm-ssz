import SszProofs.X86_64.ssz_build_proof.Tree

/-! The arithmetic of one turn of the tree loop and the state after `turnB` (`Cr1`: `Cr` with
`r14 = used + 1`, node `used` not yet written). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

/-- The in-level state after `inc r14` of a turn: node `used` is next. -/
structure Cr1 (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  rbp : u.regs.get .rbp = nv (dOf m a)
  r15 : u.regs.get .r15 = nv (index m a)
  r12 : u.regs.get .r12 = nv lv
  r13 : u.regs.get .r13 = nv w
  r14 : u.regs.get .r14 = nv (used + 1)
  inv : Inv e m a u.mem
  pass : u.mem.readSize .q (SP e + 0x38) = nv P
  head : P = 1 → u.mem.readSize .q (nv (a.branch + 8)) = nv 24 ∧
    u.mem.readSize .q (nv (a.branch + 16)) = nv (dOf m a)
  st : LevelState m (fun p => u.mem.read p) a lv w i s
  usedLt : used < dOf m a
  len : P = 1 → acc.length = used
  nodes : P = 1 → Written m a u.mem acc

theorem Cr1.of {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {x g : Cpu} (c : Cr e m a P lv w i s used acc x) (l : g.ms = none)
    (d : g.flags.df = false) (rg : ∀ r, CrReg r → r ≠ .r14 → g.regs.get r = x.regs.get r)
    (r14 : g.regs.get .r14 = nv (used + 1)) (mm : g.mem = x.mem) (ul : used < dOf m a) :
    Cr1 e m a P lv w i s used acc g :=
  ⟨l, d, by rw [rg _ (by unfold CrReg; simp) (by decide)]; exact c.rsp,
    by rw [rg _ (by unfold CrReg; simp) (by decide)]; exact c.rbx,
    by rw [rg _ (by unfold CrReg; simp) (by decide)]; exact c.rbp,
    by rw [rg _ (by unfold CrReg; simp) (by decide)]; exact c.r15,
    by rw [rg _ (by unfold CrReg; simp) (by decide)]; exact c.r12,
    by rw [rg _ (by unfold CrReg; simp) (by decide)]; exact c.r13, r14,
    by rw [mm]; exact c.inv, by rw [mm]; exact c.pass, by rw [mm]; exact c.head, by rw [mm]; exact c.st, ul,
    c.len, by rw [mm]; exact c.nodes⟩

theorem Cr1.same {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {u v : Cpu} (h : Cr1 e m a P lv w i s used acc u) (l : v.ms = none)
    (d : v.flags.df = false) (rg : v.regs = u.regs) (mm : v.mem = u.mem) : Cr1 e m a P lv w i s used acc v :=
  ⟨l, d, by rw [rg]; exact h.rsp, by rw [rg]; exact h.rbx, by rw [rg]; exact h.rbp, by rw [rg]; exact h.r15,
    by rw [rg]; exact h.r12, by rw [rg]; exact h.r13, by rw [rg]; exact h.r14, by rw [mm]; exact h.inv,
    by rw [mm]; exact h.pass, by rw [mm]; exact h.head, by rw [mm]; exact h.st, h.usedLt, h.len,
    by rw [mm]; exact h.nodes⟩

theorem Cr1.cr0 {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {u : Cpu} (h : Cr1 e m a P lv w i s used acc u) (hP : P = 0) (acc' : List ByteArray) :
    Cr e m a P lv w i s (used + 1) acc' u :=
  ⟨h.live, h.df, h.rsp, h.rbx, h.rbp, h.r15, h.r12, h.r13, h.r14, h.inv, h.pass, h.head, h.st, h.usedLt,
    fun h1 => absurd (hP.symm.trans h1) (by decide), fun h1 => absurd (hP.symm.trans h1) (by decide)⟩

theorem Cr1.at {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {u : Cpu} (h : Setup e m a) (c : Cr1 e m a P lv w i s used acc u) {j : Nat}
    (rip : u.rip = pcAt e.link j) : At e j u :=
  ⟨c.live, h.inv_text c.inv, c.df, rip, c.rsp, c.inv.saved⟩

/-- `and $1, %edx` keeps the low bit. -/
theorem and1_val (x : Val) :
    x &&& Size.d.mask &&& ((1 : Val) &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask = nv (x.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ofNat_lt (by omega)]
  have m : (Size.d.mask : Val) = 0xFFFFFFFF#64 := rfl
  rw [m]
  simp only [BitVec.toNat_and]
  rw [show (0xFFFFFFFF#64 : Val).toNat = 4294967295 from rfl, show (1 : Val).toNat = 1 from rfl,
    show (1 : Nat) &&& 4294967295 = 1 from rfl, Nat.and_assoc x.toNat, show (4294967295 : Nat) &&& 1 = 1 from rfl,
    Nat.and_assoc, show (4294967295 : Nat) &&& 4294967295 = 4294967295 from rfl, Nat.and_assoc,
    show (1 : Nat) &&& 4294967295 = 1 from rfl, Nat.and_one_is_mod]

theorem xor1_val (x : Nat) (hx : x < 2 ^ 64) : nv x ^^^ 0x1 = nv (x ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, toNat_ofNat_lt hx, toNat_ofNat_lt (Nat.xor_lt_two_pow hx (by decide)),
    show (0x1 : Val).toNat = 1 from rfl]

theorem shl_val (y k : Nat) (hy : y < 2 ^ 64) (hk : y <<< k < 2 ^ 64) : nv y <<< k = nv (y <<< k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt hy, toNat_ofNat_lt hk, Nat.mod_eq_of_lt hk]

theorem sub_val (x y : Nat) (hy : y ≤ x) (hx : x < 2 ^ 64) : nv x - nv y = nv (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hx, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

theorem q_val (b q : Nat) (hq : 2 * q + b < 2 ^ 64) : nv b + nv q * 2 + 0 = nv (2 * q + b) := by
  rw [show (nv b + nv q * 2 + 0 : Val) = nv b + nv q * 2 from BitVec.add_zero _]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    toNat_ofNat_lt hq, show (2 : Val).toNat = 2 from rfl]
  omega

theorem shl_mod (y k : Nat) : (y <<< k) % 2 ^ k = 0 := by
  rw [Nat.shiftLeft_eq]; exact Nat.mul_mod_left _ _

end Ssz.X86_64.ssz_build_proof
