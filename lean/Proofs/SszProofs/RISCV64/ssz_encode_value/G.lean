import SszProofs.RISCV64.ssz_encode_value.Acc

/-! One instruction as a `RunG` block: the register values may depend on the entry, the
addresses of the accesses may not. Each lemma takes the footprint check of its data
access. -/

namespace Ssz.RISCV64.ssz_encode_value.G

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value (Call Good Q RunG qFetch)

local notation "ofN" => BitVec.ofNat 64

abbrev V := Env → Bytes → E.Regs
abbrev Mp := Env → Bytes → Memory → Prop

/-- The view after one register write. -/
def upd (R : V) (dst : Reg) (val : Env → Bytes → Addr) : V := fun e m' => Function.update (R e m') dst (some (val e m'))

variable {C : Call} {N k : Nat} {R : V} {M : Mp}

theorem one {N' : Nat} {R' : V} {M' : Mp} {a : List Access}
    (h : ∀ e m', Good C e m' → E.Run C.base e.cpu.mem N (R e m') (M e m') N' (R' e m') (M' e m') a 1 [])
    (hq : ∀ e m', Good C e m' → ∀ x ∈ a, Q C e m' x) : RunG C N R M N' R' M' 1 :=
  RunG.ofRun (fun e m' g => ⟨h e m' g, hq e m' g⟩) (le_refl 1)

theorem qf {e : Env} {m' : Bytes} (a : Addr) (k : Nat) : ∀ x ∈ [Access.fetch a k], Q C e m' x := by
  intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact qFetch _ _

theorem qf2 {e : Env} {m' : Bytes} (a : Addr) (k : Nat) {y : Access} (hy : Q C e m' y) :
    ∀ x ∈ [Access.fetch a k, y], Q C e m' x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact qFetch _ _
  · exact hy

theorem addi {N' : Nat} {dst src : Reg} {imm : Addr} {v val : Env → Bytes → Addr}
    (listed : localAt N = some (.base (.scalar ⟨.addi dst src imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hv : ∀ e m', Good C e m' → R e m' src = some (v e m'))
    (he : ∀ e m', Good C e m' → v e m' + imm = val e m') (hN' : N + k = N' := by omega) :
    RunG C N R M N' (upd R dst val) M 1 := by
  subst hN'; exact one (fun e m' g => E.addi listed hN even hd0 (hv e m' g) (he e m' g)) fun _ _ _ => qf _ _

theorem li {N' : Nat} {dst : Reg} {imm : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.addi dst 0 imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hN' : N + k = N' := by omega) :
    RunG C N R M N' (upd R dst fun _ _ => imm) M 1 := by
  subst hN'; exact one (fun _ _ _ => E.li listed hN even hd0) fun _ _ _ => qf _ _

theorem add {N' : Nat} {dst x y : Reg} {vx vy val : Env → Bytes → Addr}
    (listed : localAt N = some (.base (.scalar ⟨.add dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : ∀ e m', Good C e m' → R e m' x = some (vx e m'))
    (hy : ∀ e m', Good C e m' → R e m' y = some (vy e m'))
    (he : ∀ e m', Good C e m' → vx e m' + vy e m' = val e m') (hN' : N + k = N' := by omega) :
    RunG C N R M N' (upd R dst val) M 1 := by
  subst hN'; exact one (fun e m' g => E.add listed hN even hd0 (hx e m' g) (hy e m' g) (he e m' g)) fun _ _ _ => qf _ _

theorem mv {N' : Nat} {dst y : Reg} {vy : Env → Bytes → Addr}
    (listed : localAt N = some (.base (.scalar ⟨.add dst 0 y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hy : ∀ e m', Good C e m' → R e m' y = some (vy e m')) (hN' : N + k = N' := by omega) :
    RunG C N R M N' (upd R dst vy) M 1 := by
  subst hN'; exact one (fun e m' g => E.mv listed hN even hd0 (hy e m' g)) fun _ _ _ => qf _ _

theorem sub {N' : Nat} {dst x y : Reg} {vx vy val : Env → Bytes → Addr}
    (listed : localAt N = some (.base (.sub dst x y))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : ∀ e m', Good C e m' → R e m' x = some (vx e m'))
    (hy : ∀ e m', Good C e m' → R e m' y = some (vy e m'))
    (he : ∀ e m', Good C e m' → vx e m' - vy e m' = val e m') (hN' : N + 4 = N' := by omega) :
    RunG C N R M N' (upd R dst val) M 1 := by
  subst hN'; exact one (fun e m' g => E.sub listed hN even hd0 (hx e m' g) (hy e m' g) (he e m' g)) fun _ _ _ => qf _ _

theorem orR {N' : Nat} {dst x y : Reg} {vx vy val : Env → Bytes → Addr}
    (listed : localAt N = some (.base (.scalar ⟨.or dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : ∀ e m', Good C e m' → R e m' x = some (vx e m'))
    (hy : ∀ e m', Good C e m' → R e m' y = some (vy e m'))
    (he : ∀ e m', Good C e m' → (vx e m' ||| vy e m') = val e m') (hN' : N + k = N' := by omega) :
    RunG C N R M N' (upd R dst val) M 1 := by
  subst hN'; exact one (fun e m' g => E.orR listed hN even hd0 (hx e m' g) (hy e m' g) (he e m' g)) fun _ _ _ => qf _ _

theorem andi {N' : Nat} {dst x : Reg} {imm : Addr} {vx val : Env → Bytes → Addr}
    (listed : localAt N = some (.base (.scalar ⟨.andi dst x imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : ∀ e m', Good C e m' → R e m' x = some (vx e m'))
    (he : ∀ e m', Good C e m' → (vx e m' &&& imm) = val e m') (hN' : N + k = N' := by omega) :
    RunG C N R M N' (upd R dst val) M 1 := by
  subst hN'; exact one (fun e m' g => E.andi listed hN even hd0 (hx e m' g) (he e m' g)) fun _ _ _ => qf _ _

theorem slli {N' : Nat} {dst x : Reg} {c : BitVec 6} {vx val : Env → Bytes → Addr}
    (listed : localAt N = some (.base (.scalar ⟨.slli dst x c, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : ∀ e m', Good C e m' → R e m' x = some (vx e m'))
    (he : ∀ e m', Good C e m' → vx e m' <<< c.toNat = val e m') (hN' : N + k = N' := by omega) :
    RunG C N R M N' (upd R dst val) M 1 := by
  subst hN'; exact one (fun e m' g => E.slli listed hN even hd0 (hx e m' g) (he e m' g)) fun _ _ _ => qf _ _

theorem srli {N' : Nat} {dst x : Reg} {c : BitVec 6} {vx val : Env → Bytes → Addr}
    (listed : localAt N = some (.base (.scalar ⟨.srli dst x c, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : ∀ e m', Good C e m' → R e m' x = some (vx e m'))
    (he : ∀ e m', Good C e m' → vx e m' >>> c.toNat = val e m') (hN' : N + k = N' := by omega) :
    RunG C N R M N' (upd R dst val) M 1 := by
  subst hN'; exact one (fun e m' g => E.srli listed hN even hd0 (hx e m' g) (he e m' g)) fun _ _ _ => qf _ _

theorem sll {N' : Nat} {dst x y : Reg} {vx vy val : Env → Bytes → Addr}
    (listed : localAt N = some (.alu .sll dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : ∀ e m', Good C e m' → R e m' x = some (vx e m'))
    (hy : ∀ e m', Good C e m' → R e m' y = some (vy e m'))
    (he : ∀ e m', Good C e m' → vx e m' <<< ((vy e m').setWidth 6).toNat = val e m') (hN' : N + 4 = N' := by omega) :
    RunG C N R M N' (upd R dst val) M 1 := by
  subst hN'; exact one (fun e m' g => E.sll listed hN even hd0 (hx e m' g) (hy e m' g) (he e m' g)) fun _ _ _ => qf _ _

theorem mul {N' : Nat} {dst x y : Reg} {vx vy val : Env → Bytes → Addr}
    (listed : localAt N = some (.mul false dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : ∀ e m', Good C e m' → R e m' x = some (vx e m'))
    (hy : ∀ e m', Good C e m' → R e m' y = some (vy e m'))
    (he : ∀ e m', Good C e m' → ofN ((vx e m').toNat * (vy e m').toNat) = val e m') (hN' : N + 4 = N' := by omega) :
    RunG C N R M N' (upd R dst val) M 1 := by
  subst hN'; exact one (fun e m' g => E.mul listed hN even hd0 (hx e m' g) (hy e m' g) (he e m' g)) fun _ _ _ => qf _ _

theorem brT {c : Branch} {x y : Reg} {imm : Addr} {vx vy : Env → Bytes → Addr} {T : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.branch c x y imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hx : ∀ e m', Good C e m' → R e m' x = some (vx e m'))
    (hy : ∀ e m', Good C e m' → R e m' y = some (vy e m'))
    (taken : ∀ e m', Good C e m' → c.taken (vx e m') (vy e m') = true) (ht : ofN N + imm = ofN T) :
    RunG C N R M T R M 1 :=
  one (fun e m' g => E.brT listed hN even (hx e m' g) (hy e m' g) (taken e m' g) ht) fun _ _ _ => qf _ _

theorem brF {N' : Nat} {c : Branch} {x y : Reg} {imm : Addr} {vx vy : Env → Bytes → Addr}
    (listed : localAt N = some (.base (.scalar ⟨.branch c x y imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hx : ∀ e m', Good C e m' → R e m' x = some (vx e m'))
    (hy : ∀ e m', Good C e m' → R e m' y = some (vy e m'))
    (nt : ∀ e m', Good C e m' → c.taken (vx e m') (vy e m') = false) (hN' : N + k = N' := by omega) :
    RunG C N R M N' R M 1 := by
  subst hN'; exact one (fun e m' g => E.brF listed hN even (hx e m' g) (hy e m' g) (nt e m' g)) fun _ _ _ => qf _ _

theorem jump {imm : Addr} {T : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.jump imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (ht : ofN N + imm = ofN T) : RunG C N R M T R M 1 :=
  one (fun _ _ _ => E.jump listed hN even ht) fun _ _ _ => qf _ _

theorem ld {N' : Nat} {dst b : Reg} {imm vb : Addr} {val : Env → Bytes → Addr}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hb : ∀ e m', Good C e m' → R e m' b = some vb)
    (al : ∀ e m', Good C e m' → (vb + imm).toNat % 8 = 0) (cr : ∀ e m', Good C e m' → e.cpu.mem.canRead (vb + imm) 8 = true)
    (rv : ∀ e m', Good C e m' → ∀ mem, M e m' mem → mem.read64 (vb + imm) = val e m')
    (hq : ∀ e m', Good C e m' → Q C e m' (.read (vb + imm) .double)) (hN' : N + k = N' := by omega) :
    RunG C N R M N' (upd R dst val) M 1 := by
  subst hN'; exact one (fun e m' g => E.ld listed hN even hd0 (hb e m' g) (al e m' g) (cr e m' g) (rv e m' g))
    fun e m' g => qf2 _ _ (hq e m' g)

theorem lbu {N' : Nat} {dst b : Reg} {imm vb : Addr} {val : Env → Bytes → Addr}
    (listed : localAt N = some (.base (.scalar ⟨.load .byte dst b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hb : ∀ e m', Good C e m' → R e m' b = some vb)
    (cr : ∀ e m', Good C e m' → e.cpu.mem.canRead (vb + imm) 1 = true)
    (rv : ∀ e m', Good C e m' → ∀ mem, M e m' mem → (mem.read8 (vb + imm)).zeroExtend 64 = val e m')
    (hq : ∀ e m', Good C e m' → Q C e m' (.read (vb + imm) .byte)) (hN' : N + k = N' := by omega) :
    RunG C N R M N' (upd R dst val) M 1 := by
  subst hN'; exact one (fun e m' g => E.lbu listed hN even hd0 (hb e m' g) (cr e m' g) (rv e m' g))
    fun e m' g => qf2 _ _ (hq e m' g)

theorem sd {N' : Nat} {r b : Reg} {imm vb : Addr} {vr : Env → Bytes → Addr} {M' : Mp}
    (listed : localAt N = some (.base (.scalar ⟨.store .double r b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hb : ∀ e m', Good C e m' → R e m' b = some vb)
    (hr : ∀ e m', Good C e m' → R e m' r = some (vr e m'))
    (al : ∀ e m', Good C e m' → (vb + imm).toNat % 8 = 0) (cw : ∀ e m', Good C e m' → e.cpu.mem.canWrite (vb + imm) 8 = true)
    (hm : ∀ e m', Good C e m' → ∀ mem, M e m' mem → M' e m' (mem.write64 (vb + imm) (vr e m')))
    (hq : ∀ e m', Good C e m' → Q C e m' (.write (vb + imm) .double)) (hN' : N + k = N' := by omega) :
    RunG C N R M N' R M' 1 := by
  subst hN'; exact one (fun e m' g => E.sd listed hN even (hb e m' g) (hr e m' g) (al e m' g) (cw e m' g) (hm e m' g))
    fun e m' g => qf2 _ _ (hq e m' g)

theorem sdZ {N' : Nat} {b : Reg} {imm vb : Addr} {M' : Mp}
    (listed : localAt N = some (.base (.scalar ⟨.store .double 0 b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hb : ∀ e m', Good C e m' → R e m' b = some vb)
    (al : ∀ e m', Good C e m' → (vb + imm).toNat % 8 = 0) (cw : ∀ e m', Good C e m' → e.cpu.mem.canWrite (vb + imm) 8 = true)
    (hm : ∀ e m', Good C e m' → ∀ mem, M e m' mem → M' e m' (mem.write64 (vb + imm) 0))
    (hq : ∀ e m', Good C e m' → Q C e m' (.write (vb + imm) .double)) (hN' : N + k = N' := by omega) :
    RunG C N R M N' R M' 1 := by
  subst hN'; exact one (fun e m' g => E.sdZ listed hN even (hb e m' g) (al e m' g) (cw e m' g) (hm e m' g))
    fun e m' g => qf2 _ _ (hq e m' g)

theorem sb {N' : Nat} {r b : Reg} {imm vb : Addr} {vr : Env → Bytes → Addr} {M' : Mp}
    (listed : localAt N = some (.base (.scalar ⟨.store .byte r b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hb : ∀ e m', Good C e m' → R e m' b = some vb)
    (hr : ∀ e m', Good C e m' → R e m' r = some (vr e m'))
    (cw : ∀ e m', Good C e m' → e.cpu.mem.canWrite (vb + imm) 1 = true)
    (hm : ∀ e m', Good C e m' → ∀ mem, M e m' mem → M' e m' (mem.write8 (vb + imm) ((vr e m').setWidth 8)))
    (hq : ∀ e m', Good C e m' → Q C e m' (.write (vb + imm) .byte)) (hN' : N + k = N' := by omega) :
    RunG C N R M N' R M' 1 := by
  subst hN'; exact one (fun e m' g => E.sb listed hN even (hb e m' g) (hr e m' g) (cw e m' g) (hm e m' g))
    fun e m' g => qf2 _ _ (hq e m' g)

end Ssz.RISCV64.ssz_encode_value.G
