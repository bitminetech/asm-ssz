import SszProofs.RISCV64.ssz_deserialize.Measure
import SszProofs.RISCV64.ssz_deserialize.ZeroFacts

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed)
open Ssz.RISCV64.ssz_child_level (Away toNat_of u64_lt)
open Ssz.RISCV64.ssz_encode_value.E (Run)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.VL

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def zeroStart (a : Args) (P : Pub) : Nat := if P.nSsz = 0 then a.value + 8 else a.value

abbrev keepRegs (e : Env) : Addr × Addr := (e.cpu.reg 8, e.cpu.reg 27)

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable {xn : List (Addr × Addr)} {J : Nat} {ca : Env} {out : CPU} {tr : List Event}

theorem valueView_known (O : Out base e m a P xn J out tr ca) {u : CPU} {size : Nat}
    (st : St Tr2 base out 0x1ba2 [] (viewG a P (ofN size)) u)
    (h19 : u.reg 19 = ofN a.serialized) :
    ∀ x w, valueView (keepRegs e) a P size x = some w → u.reg x = w := by
  intro x w h
  unfold valueView at h
  by_cases h27 : x = 27
  · subst x
    have heq : (keepRegs e).2 = w := Option.some.inj (by simpa [Function.update] using h)
    exact (st.frame 27 (by decide)).trans (O.r27.trans heq)
  rw [Function.update_of_ne h27] at h
  by_cases h8 : x = 8
  · subst x
    have heq : (keepRegs e).1 = w := Option.some.inj (by simpa [Function.update] using h)
    exact (st.frame 8 (by decide)).trans (O.r8.trans heq)
  rw [Function.update_of_ne h8] at h
  by_cases h19' : x = 19
  · subst x
    have heq : ofN a.serialized = w := Option.some.inj (by simpa [Function.update] using h)
    exact h19.trans heq
  rw [Function.update_of_ne h19'] at h
  exact st.known _ _ h

theorem clearFromGateExact (g : Good base e m a P) (O : Out base e m a P xn J out tr ca)
    {s : CPU} {size : Nat} (hs : Ssz.RISCV64.ssz_encode_value.E.St base out.mem 0x1ba2
      (valueView (keepRegs e) a P size) (GateMem out.mem) s)
    {st : DState} (hmeas : measureWalk m a = .ok (st, size))
    (room : (root m a).sszSize = 0 → size ≤ u64At m a.value)
    {A : List Access} {n : Nat} (qa : ∀ x ∈ A, Q e m a x)
    (setup : Run base out.mem 0x1ba2 (valueView (keepRegs e) a P size) (GateMem out.mem)
        0x1bbe (zeroView (valueView (keepRegs e) a P size) (zeroStart a P) (a.value + size)) (GateMem out.mem) A n []) :
    let lo := zeroStart a P
    let gap := a.value + size - lo
    let k := 5 * (gap / 8) + 4 * (gap % 8) + 3
    ∃ t, (∀ x ∈ A ++ zeroWordTrace base lo gap, Q e m a x) ∧
      Seg base e.cpu.mem s 0 t 0 (A ++ zeroWordTrace base lo gap) (n + k) [] ∧
      Ssz.RISCV64.ssz_encode_value.E.St base out.mem 0x1bda
        (zeroView (valueView (keepRegs e) a P size) (a.value + size) (a.value + size))
        (ZeroPrefix out.mem (zeroStart a P) (a.value + size)) t := by
  obtain ⟨hw, hhi⟩ := measuredIsWritable g hmeas room
  have lo : a.value ≤ zeroStart a P := by unfold zeroStart; split <;> omega
  have hi : zeroStart a P ≤ a.value + size := by
    unfold zeroStart
    by_cases h0 : P.nSsz = 0
    · rw [if_pos h0]
      have := measuredSize_min g h0 hmeas
      omega
    · rw [if_neg h0]
      omega
  have hal : zeroStart a P % 8 = 0 := by
    have := g.ent.2.2.2.1
    unfold zeroStart
    split <;> omega
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have canW : ∀ p : Addr, zeroStart a P ≤ p.toNat → p.toNat < a.value + size → out.mem.canWrite p 1 = true := by
    intro p hp hl
    rw [Ssz.RISCV64.Bytes.canWrite_of_auth O.auth]
    exact (g.adm.writePerm p (hw p (by omega) hl)).2
  have allowed : ∀ cur (w : Width), zeroStart a P ≤ cur → cur + w.bytes ≤ a.value + size →
      Q e m a (.write (ofN cur + 0) w) := by
    intro cur w hcur hbound
    apply Footprint.ok_write
    intro i hI _ _
    have hcur' : cur + i < 2 ^ 64 := by omega
    rw [show (0 : Addr) = 0#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_add]
    exact hw _ (by rw [toNat_of hcur']; omega) (by rw [toNat_of hcur']; omega)
  obtain ⟨u, ps, us⟩ := setup O.placed s hs
  have us' : Ssz.RISCV64.ssz_encode_value.E.St base out.mem 0x1bbe
      (zeroView (valueView (keepRegs e) a P size) (zeroStart a P) (a.value + size))
      (ZeroPrefix out.mem (zeroStart a P) (zeroStart a P)) u :=
    ⟨us.pc, us.auth, us.known, us.mem.symm ▸ zeroPrefix_begin out.mem _⟩
  obtain ⟨qb, clear⟩ := zeroWordsExact (base := base) (anchor := out.mem) (initial := out.mem)
    (valueView (keepRegs e) a P size) rfl hhi hf canW allowed (zeroStart a P) le_rfl hi hal
  obtain ⟨t, zs, ts⟩ := clear O.placed u us'
  have c := ps.trans zs
  refine ⟨t, fun x h => (List.mem_append.mp h).elim (qa x) (qb x), ?_, ts⟩
  exact ssz_deserialize.Seg.reauth c (ssz_deserialize.Auth.trans' O.auth ts.auth)

theorem clearFromGate (g : Good base e m a P) (O : Out base e m a P xn J out tr ca)
    {s : CPU} {size : Nat} (hs : Ssz.RISCV64.ssz_encode_value.E.St base out.mem 0x1ba2
      (valueView (keepRegs e) a P size) (GateMem out.mem) s)
    {st : DState} (hmeas : measureWalk m a = .ok (st, size))
    (room : (root m a).sszSize = 0 → size ≤ u64At m a.value)
    (gate : ∃ A n, n ≤ 8 ∧ (∀ x ∈ A, Q e m a x) ∧
      Run base out.mem 0x1ba2 (valueView (keepRegs e) a P size) (GateMem out.mem)
        0x1bbe (zeroView (valueView (keepRegs e) a P size) (zeroStart a P) (a.value + size)) (GateMem out.mem) A n []) :
    ∃ t A n, n ≤ 11 + 5 * size ∧ (∀ x ∈ A, Q e m a x) ∧
      Seg base e.cpu.mem s 0 t 0 A n [] ∧
      Ssz.RISCV64.ssz_encode_value.E.St base out.mem 0x1bda
        (zeroView (valueView (keepRegs e) a P size) (a.value + size) (a.value + size))
        (ZeroPrefix out.mem (zeroStart a P) (a.value + size)) t := by
  obtain ⟨A, n, hn, qa, setup⟩ := gate
  obtain ⟨t, q, seg, cleared⟩ := clearFromGateExact g O hs hmeas room qa setup
  have lo : a.value ≤ zeroStart a P := by unfold zeroStart; split <;> omega
  exact ⟨t, _, _, by omega, q, seg, cleared⟩

end

end Ssz.RISCV64.ssz_deserialize
