import SszProofs.RISCV64.ssz_serialize.CallStep

/-! Between the two calls (linked 0x1128 to 0x1154, or to 0x115c when `serialized` is too
small): the measured length, the size check against `serialized.size`, the header stores,
`ctx.write = 1`, the cursor `serialized + 24` and the arguments of the second call. The run
starts from the CPU after the first call (`c0`). -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_serialize.Listed
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken Away toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- x0 and the registers that the code writes between the calls. -/
def Tr2 (x : Reg) : Bool := [0, 5, 6, 10, 11, 12, 13, 22].contains x.toNat

/-- A run that also checks the footprint of its accesses. -/
def RQ2 (base : Addr) (e : Env) (m : Bytes) (a : Args) (c0 : CPU) (N : Nat) (W : List (Addr × Addr)) (R : Regs)
    (N' : Nat) (W' : List (Addr × Addr)) (R' : Regs) (A : List Access) (n : Nat) : Prop :=
  Run Tr2 base c0 N W R N' W' R' A n ∧ ∀ x ∈ A, Q e m a x

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {c0 : CPU}

theorem RQ2.trans {N N1 N2 : Nat} {W W1 W2 : List (Addr × Addr)} {R R1 R2 : Regs} {A1 A2 : List Access}
    {n1 n2 : Nat} (h1 : RQ2 base e m a c0 N W R N1 W1 R1 A1 n1) (h2 : RQ2 base e m a c0 N1 W1 R1 N2 W2 R2 A2 n2) :
    RQ2 base e m a c0 N W R N2 W2 R2 (A1 ++ A2) (n1 + n2) :=
  ⟨h1.1.trans h2.1, fun x hx => (List.mem_append.mp hx).elim (h1.2 x) (h2.2 x)⟩

theorem RQ2.weaken {N N' : Nat} {W W' : List (Addr × Addr)} {R R1 R2 : Regs} {A : List Access} {n : Nat}
    (h : RQ2 base e m a c0 N W R N' W' R1 A n) (hw : ∀ x v, R2 x = some v → R1 x = some v) :
    RQ2 base e m a c0 N W R N' W' R2 A n := ⟨h.1.weaken hw, h.2⟩

theorem p1 {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {ad : Addr} {k : Nat}
    (h : Run Tr2 base c0 N W R N' W' R' [.fetch ad k] 1) : RQ2 base e m a c0 N W R N' W' R' [.fetch ad k] 1 :=
  ⟨h, fun x hx => by simp at hx; subst hx; exact Footprint.ok_fetch _ _⟩

theorem p2 {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {ad : Addr} {k : Nat} {y : Access}
    (h : Run Tr2 base c0 N W R N' W' R' [.fetch ad k, y] 1) (hy : Q e m a y) :
    RQ2 base e m a c0 N W R N' W' R' [.fetch ad k, y] 1 :=
  ⟨h, fun x hx => by
    simp at hx; rcases hx with rfl | rfl
    · exact Footprint.ok_fetch _ _
    · exact hy⟩

end

/-- What the code needs of the CPU after the first call. -/
structure MidPre (e : Env) (m : Bytes) (a : Args) (P : Pub) (len osz : Nat) (c0 : CPU) : Prop where
  auth : Auth e.cpu.mem c0.mem
  cur : c0.mem.read64 (spc P + 0x20) = ofN len
  sz : c0.mem.read64 (ofN a.serialized + 0x0) = ofN osz
  oszEq : outSize m a = osz

/-- The registers after the first call. -/
def viewM (a : Args) (P : Pub) : Regs :=
  regsOf [(0, 0), (2, spc P), (9, ofN (a.scratch + 96)), (18, ofN (ndP a P)), (19, ofN a.value),
    (20, ofN a.serialized), (21, ofN a.scratch)]

/-- At the second call. -/
def viewJ2 (a : Args) (P : Pub) (len : Nat) : Regs :=
  regsOf [(0, 0), (2, spc P), (9, ofN (a.scratch + 96)), (18, ofN (ndP a P)), (19, ofN a.value),
    (20, ofN a.serialized), (21, ofN a.scratch), (22, ofN len), (10, ofN (a.scratch + 96)), (11, ofN (ndP a P)),
    (12, spc P), (13, spc P + 0x20)]

/-- The stores between the calls. -/
def W2 (a : Args) (P : Pub) (len : Nat) : List (Addr × Addr) :=
  [(ofN a.serialized + 0x8, 0x18), (ofN a.serialized + 0x10, ofN len), (ofN (a.scratch + 96) + 0x10, 1),
   (spc P + 0x20, ofN a.serialized + 0x18)]

/-- A block between the calls whose accesses and count depend only on `base`, `a`, `P`
and the measured length. -/
def RunM (base : Addr) (a : Args) (P : Pub) (len osz : Nat) (N : Nat) (W : List (Addr × Addr)) (R : Regs) (N' : Nat)
    (W' : List (Addr × Addr)) (R' : Regs) (c : Nat) : Prop :=
  ∃ A n, n ≤ c ∧ ∀ e m c0, Good base e m a P → P.nScr ≤ P.scr → MidPre e m a P len osz c0 →
    RQ2 base e m a c0 N W R N' W' R' A n

theorem RunM.ofQ {base : Addr} {a : Args} {P : Pub} {len osz N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs}
    {A : List Access} {n c : Nat}
    (h : ∀ e m c0, Good base e m a P → P.nScr ≤ P.scr → MidPre e m a P len osz c0 →
      RQ2 base e m a c0 N W R N' W' R' A n) (hn : n ≤ c) :
    RunM base a P len osz N W R N' W' R' c := ⟨A, n, hn, h⟩

theorem RunM.trans {base : Addr} {a : Args} {P : Pub} {len osz N N1 N2 : Nat} {W W1 W2 : List (Addr × Addr)}
    {R R1 R2 : Regs} {c1 c2 : Nat} (h1 : RunM base a P len osz N W R N1 W1 R1 c1)
    (h2 : RunM base a P len osz N1 W1 R1 N2 W2 R2 c2) : RunM base a P len osz N W R N2 W2 R2 (c1 + c2) := by
  obtain ⟨A1, n1, l1, r1⟩ := h1
  obtain ⟨A2, n2, l2, r2⟩ := h2
  exact ⟨A1 ++ A2, n1 + n2, by omega, fun e m c0 g hp M => (r1 e m c0 g hp M).trans (r2 e m c0 g hp M)⟩

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {len osz : Nat} {c0 : CPU}
  (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (M : MidPre e m a P len osz c0)
include g hp M

/-- The two loads. -/
theorem mid_loads :
    ((spc P + 0x20).toNat % 8 = 0 ∧ c0.mem.canRead (spc P + 0x20) 8 = true ∧ Q e m a (.read (spc P + 0x20) .double)) ∧
    ((ofN a.serialized + 0x0).toNat % 8 = 0 ∧ c0.mem.canRead (ofN a.serialized + 0x0) 8 = true ∧
      Q e m a (.read (ofN a.serialized + 0x0) .double)) := by
  have F := facts g.ent g.adm
  have V := pubv g
  have W := wordFacts g hp
  have big := spBig W
  have spA := W.C.spA
  have stk : ∀ i < 8, Machine.stack bound e (spc P + 0x20 + ofN i) := by
    intro i hi
    rw [stk_iff g W]; unfold spc; generalize P.sp = sp at *; bv_omega
  have rd : ∀ i < 8, readable m a (ofN a.serialized + 0x0 + ofN i) := by
    intro i hi
    right; right; right
    unfold Within; rw [add0, ← BitVec.ofNat_add, toNat_of (by have := F.zF; omega)]; omega
  refine ⟨⟨by unfold spc; generalize P.sp = sp at *; bv_omega, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => M.auth.read _ _ (g.adm.stackPerm _ (stk i hi)).1
  · exact Footprint.ok_read _ _ fun i hi hs _ => absurd (stk i hi) hs
  · rw [add0, toNat_of (by have := F.zF; omega)]; exact F.zA
  · exact Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => M.auth.read _ _ (g.adm.readPerm _ (rd i hi))
  · exact Footprint.ok_read _ _ fun i hi _ _ => Or.inl (rd i hi)

/-- The header stores. -/
theorem mid_hdr {k : Nat} (hk : k + 8 ≤ 24) (hk8 : k % 8 = 0) (hfit : len + 24 ≤ osz) {ad : Addr}
    (had : ad = ofN a.serialized + ofN k) :
    ad.toNat % 8 = 0 ∧ c0.mem.canWrite ad 8 = true ∧ Q e m a (.write ad .double) := by
  subst had
  have F := facts g.ent g.adm
  have o := M.oszEq
  have oF := F.oF
  have wr : ∀ i < 8, writable m a (ofN a.serialized + ofN k + ofN i) := by
    intro i hi
    left
    unfold Within; rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  refine ⟨by rw [← BitVec.ofNat_add, toNat_of (by omega)]; have := F.zA; omega, ?_, ?_⟩
  · rw [Ssz.RISCV64.Bytes.canWrite_of_auth M.auth]
    exact Ssz.RISCV64.Mem.canWrite_from _ _ _ fun i hi => (g.adm.writePerm _ (wr i hi)).2
  · exact Footprint.ok_write _ _ fun i hi _ _ => wr i hi

/-- The store of `ctx.write` and of the cursor. -/
theorem mid_cw :
    ((ofN (a.scratch + 96) + 0x10).toNat % 8 = 0 ∧ c0.mem.canWrite (ofN (a.scratch + 96) + 0x10) 8 = true ∧
      Q e m a (.write (ofN (a.scratch + 96) + 0x10) .double)) ∧
    ((spc P + 0x20).toNat % 8 = 0 ∧ c0.mem.canWrite (spc P + 0x20) 8 = true ∧ Q e m a (.write (spc P + 0x20) .double)) := by
  have V := pubv g
  have op : OnPath m a := ⟨by rw [V.2.2.2.2.2.1, V.2.2.2.2.1]; exact hp⟩
  obtain ⟨a1, c1, q1'⟩ := st_scr g op (j := 112) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x10) (by addrEqT)
  obtain ⟨a2, c2, q2'⟩ := st_loc g (k := 32) (by omega) (by omega) (ad := spc P + 0x20) rfl
  exact ⟨⟨a1, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth M.auth]; exact c1, q1'⟩,
    ⟨a2, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth M.auth]; exact c2, q2'⟩⟩

end

theorem len_add {len : Nat} (h : len ≤ 2 ^ 56) : ofN len + 0x18 = ofN (len + 24) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega

/-- The loads and the size check, to the branch. -/
theorem midHead (base : Addr) (a : Args) (P : Pub) (len osz : Nat) (hl : len ≤ 2 ^ 56) :
    RunM base a P len osz 0x1128 [] (viewM a P) 0x1132 []
      (regsOf ([(5, ofN osz), (6, ofN (len + 24)), (22, ofN len)] ++
        [(0, 0), (2, spc P), (9, ofN (a.scratch + 96)), (18, ofN (ndP a P)), (19, ofN a.value),
          (20, ofN a.serialized), (21, ofN a.scratch)])) 3 := by
  exact RunM.ofQ (fun e m c0 g hp M => by
  obtain ⟨⟨l1, c1, q1'⟩, ⟨l2, c2, q2'⟩⟩ := mid_loads g hp M
  have B := ((p2 (base := base) (e := e) (m := m) (a := a) (load (Tr := Tr2) (c0 := c0) (W := []) (R := viewM a P) at_a8 (by imgT)
      (by decide) rfl (by decide) rfl l1 c1 M.cur) q1').trans
    (p2 (load at_aa (by imgT) (by decide) rfl (by decide) rfl l2 c2 M.sz) q2')).trans
    (p1 (addiRv at_ae (by imgT) (by decide) rfl (by decide) rfl (len_add hl)))
  exact B.weaken (by unfold viewM; wk)) (le_refl _)

end Ssz.RISCV64.ssz_serialize
