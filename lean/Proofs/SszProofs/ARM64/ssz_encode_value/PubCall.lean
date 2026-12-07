import SszProofs.ARM64.ssz_encode_value.PubTwo2
import SszProofs.ARM64.ssz_encode_value.CallAny

/-! The accepted-child specialization of the native call and walk. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.ARM64.ssz_verify_merkle_proof (Keep pc_next pc_jump)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.MerkleRec (keep_of_permInv linked_keep callee_reg callee_sp callee_mem)
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.Layout (u64At HoldsU64 HoldsBytes SlotRef slotAt descriptorAt)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure encStack)
open Ssz.Proofs.Reference.CallSite.EncodeChild (ParentCall CallFacts ChildOk)
open Ssz.Proofs.Reference.CallSite.EncodeCall (childArgs ChildSetup)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem call_x (he : entry m a) (A : Adm e m a) (ih : IHyp m a) {u : State} {o : Nat} {off : BitVec 64}
    {j : Nat} {t : SlotRef} {pre : ByteArray}
    (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) u) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 3632)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = slA e) (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (hslot : slotAt (fun p => u.mem.read8 p) (slA e).toNat = t)
    (hcur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + pre.size))
    (hc : ParentCall m a j t pre)
    (accepts : ∃ bytes, Ssz.Reference.encodeValue (D m a) m j t = .ok bytes) :
    ∃ f evs cb, Seg e.base e.sha (ret e) u f (mkEvent e.sha (.bl off) u :: evs) ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) f ∧ CallRes e.base o u f ∧
      GoodE e m a (mkEvent e.sha (.bl off) u :: evs) ∧
      evs.length ≤ 128 * (2 * (encMeasure m a - 1) * cb.size + 1) ∧
      Ssz.Reference.encodeValue (descriptorAt m a.desc) m j t = .ok cb ∧
      cw m a j t pre = pre ++ cb ∧ pre.size + cb.size ≤ encodedLength m a ∧
      HoldsU64 (fun p => f.mem.read8 p) a.cursor (out m a + pre.size + cb.size) ∧
      (writes m a = true → HoldsBytes (fun p => f.mem.read8 p) (out m a + pre.size) cb) ∧
      (∀ p, ¬Ssz.Layout.Within a.cursor 8 p →
        ¬(writes m a = true ∧ Ssz.Layout.Within (out m a + pre.size) cb.size p) →
        ¬(Contract.stack e p ∧ p.toNat < (T0 e).sp.toNat) → f.mem.read8 p = u.mem.read8 p) ∧
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl off) u
        (levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat))).state f evs ∧
      entry (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) ∧
      Adm (calleeEnv e.base e.sha (.bl off) u (levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat)))
        (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) ∧
      encMeasure (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) < encMeasure m a := by
  obtain ⟨f, evs, cb, ok, sg, ctx, ret, good, len, hok, walkBytes, room, status, output, kept,
      run, hent, adm, measure⟩ :=
    call_any_x he A ih c pc ho code tgt x0 x1 x2 x3 hslot hcur hc
  obtain ⟨bytes, hbytes⟩ := accepts
  have acc : ok = true :=
    (Ssz.Proofs.Reference.EncodeComposes.verdict_ok_inj (hok.1.symm.trans hbytes)).1
  subst ok
  exact ⟨f, evs, cb, sg, ctx, ⟨ret, status⟩, good, len, hok.1, walkBytes, room,
    (output rfl).1, (output rfl).2, kept, run, hent, adm, measure⟩

end

end Ssz.ARM64.ssz_encode_value
