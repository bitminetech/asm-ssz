import SszProofs.ARM64.ssz_deserialize.PubLocal
import SszProofs.ARM64.ssz_deserialize.WriteTop
import SszProofs.Reference.CallSiteDecodeTop2

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.MerkleRec Ssz.ARM64.Bridge
open Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeTop (topRoom)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

structure WritePublic (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  nodeAddr : nodeN m₁ a = nodeN m₂ a
  root : rootNode m₁ a.type = rootNode m₂ a.type
  start : startN m₁ a = startN m₂ a
  count : byteListCount m₁ a.serialized = byteListCount m₂ a.serialized
  sp : S0 e₁.state = S0 e₂.state
  startReg : stA e₁.state = stA e₂.state
  countReg : cnt e₁.state = cnt e₂.state
  output : rZ e₁.state = rZ e₂.state
  serialized : rB e₁.state = rB e₂.state
  scratch : rS e₁.state = rS e₂.state
  context : cA e₁.state = cA e₂.state
  node : nodeA e₁.state = nodeA e₂.state
  kind : kindW e₁.state = kindW e₂.state
  memSize : msW e₁.state = msW e₂.state

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem writePublic_of (h₁ : entry m₁ a) (h₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (pub : SamePublic e₁ e₂) (agree : AgreeOn (readable m₁ a) m₁ m₂) : WritePublic e₁ e₂ m₁ m₂ a := by
  obtain ⟨root, _, offset, count⟩ := publicWords_same h₁ agree
  have start : startN m₁ a = startN m₂ a := congrArg (a.serialized + ·) offset.symm
  have sp : S0 e₁.state = S0 e₂.state := by rw [S0_eq, S0_eq, pub.2.2.2.2.1]
  have out : rZ e₁.state = rZ e₂.state := (reg3 A₁).trans (reg3 A₂).symm
  have ser : rB e₁.state = rB e₂.state := (reg1 A₁).trans (reg1 A₂).symm
  have scr : rS e₁.state = rS e₂.state := (reg2 A₁).trans (reg2 A₂).symm
  have ctx : cA e₁.state = cA e₂.state := congrArg (fun p => p + 96#64) scr
  have desc := descSame_of_agree h₁.1 (agree.mono (fun _ hp => Or.inl hp))
  have nodeAddr : nodeN m₁ a = nodeN m₂ a := by
    unfold nodeN
    rw [desc.root, nodeAddr_same desc]
  have node : nodeA e₁.state = nodeA e₂.state := by
    rw [nodeA_val h₁ A₁, nodeA_val h₂ A₂, nodeAddr]
  refine ⟨nodeAddr, root.symm, start, count.symm, sp, ?_, ?_, out, ser, scr, ctx, node, ?_, ?_⟩
  · rw [stA_val h₁ A₁, stA_val h₂ A₂, start]
  · rw [cnt_val h₁ A₁, cnt_val h₂ A₂, count]
  · rw [kindW_val h₁ A₁, kindW_val h₂ A₂, root]
  · unfold msW
    rw [memSize_val h₁ A₁, memSize_val h₂ A₂, root]

theorem writeRoom_same (w : WritePublic e₁ e₂ m₁ m₂ a) (h₁ : entry m₁ a) (h₂ : entry m₂ a) (size : Nat) :
    topRoom (DD m₁ a) size = topRoom (DD m₂ a) size := by
  unfold topRoom
  rw [rootNode_rec h₁, rootNode_rec h₂, w.root]

theorem writeArgs_same (w : WritePublic e₁ e₂ m₁ m₂ a) (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (size : Nat) (pub : SamePublic e₁ e₂) :
    dArgsFor m₁ a e₁.state (topRoom (DD m₁ a) size) = dArgsFor m₂ a e₂.state (topRoom (DD m₂ a) size) := by
  have sl : slotN e₁.state = slotN e₂.state := by rw [slotN_eq A₁, slotN_eq A₂, pub.2.2.2.2.1]
  have cu : curN e₁.state = curN e₂.state := by rw [curN_eq A₁, curN_eq A₂, pub.2.2.2.2.1]
  change (⟨a.scratch + 96, nodeN m₁ a, slotN e₁.state, curN e₁.state, a.type, topRoom (DD m₁ a) size⟩ :
      Ssz.Contract.DecodeValue.Args) =
    ⟨a.scratch + 96, nodeN m₂ a, slotN e₂.state, curN e₂.state, a.type, topRoom (DD m₂ a) size⟩
  rw [writeRoom_same w h₁ h₂ size, sl, cu, w.nodeAddr]

end
end Ssz.ARM64.ssz_deserialize
