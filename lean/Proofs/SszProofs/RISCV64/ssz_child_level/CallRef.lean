import SszProofs.RISCV64.ssz_child_level.CallMem
import SszProofs.RISCV64.ssz_value_level.Main

/-! The callee's view at the call: the slot words, the callee's entry and result
(`Frame.calleeFrame`), and the callee's public values (`ssz_value_level.pubOf` at the call
memory is `P.vp`). -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.Contract.ChildLevel
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot enterWrites)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 1000000

/-- The call's slot address. -/
def slAt (P : Pub) : Nat := (P.sp + -(ofN 128)).toNat

/-- The callee's arguments. -/
def calleeB (a : Args) (P : Pub) : Ssz.Contract.ValueLevel.Args :=
  Ssz.Proofs.Reference.Frame.calleeArgs a P.node (slAt P)

theorem ofN_sl (P : Pub) : ofN (slAt P) = P.sp + -(ofN 128) := by
  unfold slAt; apply BitVec.eq_of_toNat_eq; rw [toNat_of (BitVec.isLt _)]

theorem sl_facts {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    slAt P = (e.cpu.reg 2).toNat - 128 ∧ 0x80000000 ≤ slAt P ∧ slAt P + 128 ≤ 0x100000000 ∧ slAt P % 16 = 0 := by
  have F := facts g.ent g.adm
  have V := pubv g
  have big := F.sp
  have spA := F.spA
  unfold slAt; rw [V.1]
  generalize e.cpu.reg 2 = sp at big spA
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

/-- The three slot words at the call. -/
theorem slot_words {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    u64At (mcOf e a P m) (slAt P) = P.sp0 % 2 ^ 64 ∧ u64At (mcOf e a P m) (slAt P + 8) = P.sb % 2 ^ 64 ∧
      u64At (mcOf e a P m) (slAt P + 16) = P.sform % 2 ^ 64 := by
  have hr : ∀ x, u64At (mcOf e a P m) x = ((writes e.cpu.mem (Wmid a P e m)).read64 (ofN x)).toNat :=
    fun x => Ssz.RISCV64.ContractBridge.u64At_read64 _ _ (fun _ => rfl) x
  have h0 : ofN (slAt P) = P.sp + -(ofN 128) + 0x0 := by rw [ofN_sl, add0]
  have h8 : ofN (slAt P + 8) = P.sp + -(ofN 128) + 0x8 := by rw [← ofN_add, ofN_sl]; rfl
  have h16 : ofN (slAt P + 16) = P.sp + -(ofN 128) + 0x10 := by rw [← ofN_add, ofN_sl]; rfl
  have ap : ∀ (j k : Nat), j ≤ 16 → k ≤ 16 → j ≠ k → j % 8 = 0 → k % 8 = 0 → ∀ i < 8,
      8 ≤ (P.sp + -(ofN 128) + ofN j + ofN i - (P.sp + -(ofN 128) + ofN k)).toNat := by
    intro j k hj hk hjk hj8 hk8 i hi; bv_omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hr, h0]
    show ((writes e.cpu.mem ((enterWrites e.cpu ++ walkW a P) ++ (P.sp + -(ofN 128) + 0x0, ofN P.sp0) ::
      [(P.sp + -(ofN 128) + 0x8, ofN P.sb), (P.sp + -(ofN 128) + 0x10, ofN P.sform)])).read64 _).toNat = _
    rw [Ssz.RISCV64.Mem.writes_read64_at, BitVec.toNat_ofNat]
    intro w hw i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ap 0 8 (by omega) (by omega) (by omega) rfl rfl i hi
    · exact ap 0 16 (by omega) (by omega) (by omega) rfl rfl i hi
  · have hW : Wmid a P e m = ((enterWrites e.cpu ++ walkW a P) ++ [(P.sp + -(ofN 128) + 0x0, ofN P.sp0)]) ++
        (P.sp + -(ofN 128) + 0x8, ofN P.sb) :: [(P.sp + -(ofN 128) + 0x10, ofN P.sform)] := by
      simp only [Wmid, slotW, List.append_assoc, List.cons_append, List.nil_append]
    rw [hr, h8, hW, Ssz.RISCV64.Mem.writes_read64_at, BitVec.toNat_ofNat]
    intro w hw i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact ap 8 16 (by omega) (by omega) (by omega) rfl rfl i hi
  · have hW : Wmid a P e m = (((enterWrites e.cpu ++ walkW a P) ++ [(P.sp + -(ofN 128) + 0x0, ofN P.sp0)]) ++
        [(P.sp + -(ofN 128) + 0x8, ofN P.sb)]) ++ (P.sp + -(ofN 128) + 0x10, ofN P.sform) :: [] := by
      simp only [Wmid, slotW, List.append_assoc, List.cons_append, List.nil_append]
    rw [hr, h16, hW, Ssz.RISCV64.Mem.writes_read64_at, BitVec.toNat_ofNat]
    intro w hw; simp at hw

/-- The call's slot holds the child slot of the reference. -/
theorem slot_child {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (ng : ¬IsGap m a) :
    slotAt (mcOf e a P m) (slAt P) = (csOf (D m a) m (L m a) (idx m a)).2 ∧
      P.node = (D m a).nodeAddr (csOf (D m a) m (L m a) (idx m a)).1 := by
  obtain ⟨w0, w8, w16⟩ := slot_words g
  obtain ⟨hn, hp, hb, hf, hpl, hbl, -⟩ := slot_ref g.ent ng
  have hP := g.pub
  subst hP
  refine ⟨?_, hn⟩
  have hfl : (csOf (D m a) m (L m a) (idx m a)).2.form < 2 ^ 64 := by
    rw [← hf]; unfold sformOf; split <;> decide
  have e1 : (pubOf e m a).sp0 = sp0Of m a := rfl
  have e2 : (pubOf e m a).sb = sbOf m a := rfl
  have e3 : (pubOf e m a).sform = sformOf m a := rfl
  unfold slotAt slotP slotB slotForm
  rw [w0, w8, w16, e1, e2, e3, hp, hb, hf, Nat.mod_eq_of_lt hpl, Nat.mod_eq_of_lt hbl, Nat.mod_eq_of_lt hfl]

/-- The slot is in the stack region. -/
theorem slot_chg {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    {p : Crypto.Baseline.Address} (hp : Within (slAt P) 32 p) : Chg e a p := by
  obtain ⟨h1, -, -, -⟩ := sl_facts g
  have F := facts g.ent g.adm
  have big := F.sp
  left; unfold Machine.stack bound
  unfold Within at hp
  rw [h1] at hp
  generalize e.cpu.reg 2 = sp at big hp
  bv_omega

/-- `Frame.calleeFrame` at the call: the callee's entry, its result is the child level,
and its readable bytes are the caller's or the slot. -/
theorem callee_frame {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (ng : ¬IsGap m a) :
    Ssz.Contract.ValueLevel.entry (mcOf e a P m) (calleeB a P) ∧
      valueLevel (Ssz.Contract.ValueLevel.D (mcOf e a P m) (calleeB a P)) (mcOf e a P m)
          (Ssz.Contract.ValueLevel.nodeIndex (mcOf e a P m) (calleeB a P))
          (Ssz.Contract.ValueLevel.slotRef (mcOf e a P m) (calleeB a P)) =
        (childLevel (D m a) m (L m a) (idx m a)).1 ∧
      ∀ p, Ssz.Contract.ValueLevel.readable (mcOf e a P m) (calleeB a P) p →
        readable m a p ∨ Within (slAt P) 32 p := by
  obtain ⟨hs, hn⟩ := slot_child g ng
  obtain ⟨-, -, -, hA⟩ := sl_facts g
  obtain ⟨-, h2, h3, -⟩ := sl_facts g
  have hgap : childGap (D m a) (L m a) (idx m a) = false := by
    cases h : childGap (D m a) (L m a) (idx m a)
    · rfl
    · exact absurd ((childGap_iff g.ent).mp h) ng
  have CF := calleeFrameC m (mcOf e a P m) a (slAt P) (Chg e a) g.ent hgap
    (fun p hp => chg_apart g hp) (fun p hp => mc_out g hp) (fun p hp => slot_chg g hp) (by omega)
    (by unfold Fits; omega) hs
  unfold calleeB
  rw [hn]
  exact CF

end Ssz.RISCV64.ssz_child_level
