import SszProofs.RISCV64.ssz_hash_tree_root.Mid
import SszProofs.RISCV64.ssz_hash_tree_root.Tight

/-! `ssz_hash_tree_root`: the memory of the second call (`mc2`) meets the call-site lemma's
`Setup`, holds the `Level` and the work's size field; the call of `ssz_level_root` at 0x16a0 as
one segment (`call2`), from the tight joint induction. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeName calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.HashTreeRootCall (Setup ctxOf vlArgs lrArgs topLevel levelRoot_call)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

local notation "ofN" => BitVec.ofNat 64

/-- The memory of the second call. -/
def mc2 (m : Bytes) (a : Args) (out : CPU) : Bytes := fun p => (writes out.mem (W2 m a)).read8 p

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

theorem u64_congr {m1 m2 : Bytes} {x : Nat} (h : ∀ i < 8, m2 (addr (x + i)) = m1 (addr (x + i))) :
    u64At m2 x = u64At m1 x :=
  Ssz.Proofs.Reference.Frame.u64At_same (fun i hi => h i hi)

/-- The work's size word. -/
def InWork (a : Args) (p : Address) : Prop := Within (a.scratch + 256) 8 p

theorem w2_keep (hF : a.scratch + 264 ≤ 2 ^ 64) {p : Address} (hp : ¬InWork a p) :
    mc2 m a out p = out.mem.read8 p := by
  unfold mc2 W2
  rw [writes_read8_keep]
  intro w hw i hi he
  simp only [List.mem_singleton] at hw
  subst hw
  apply hp
  rw [he]; unfold InWork Within
  rw [add0, ← BitVec.ofNat_add, toNat_of (by omega)]; omega

/-- Facts of the second call memory. -/
structure Mem2 (b : Nat) (e : Env) (m : Bytes) (a : Args) (out : CPU) : Prop where
  readable : ∀ p, readable m a p → mc2 m a out p = m p
  image : ∀ p, Machine.image e p → mc2 m a out p = m p
  scr : ∀ p, InScr a p → mc2 m a out p = mc1 e m a p

theorem mem2 (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : After1 b e m a s out) : Mem2 b e m a out := by
  have F := facts ent adm
  have sF := F.sF
  have hs := big_scr2 ent.1.1 hbig
  unfold scr at sF hs
  have hF : a.scratch + 264 ≤ 2 ^ 64 := by omega
  have hwW : ∀ p, InWork a p → writable m a p := fun p hp => by
    right; unfold scratchBytes Within scratchSize; unfold InWork Within at hp; omega
  have hlW : ∀ p, Within (a.scratch + 160) levelSize p → writable m a p := fun p hp => by
    right; unfold scratchBytes Within scratchSize; unfold Within levelSize at hp; omega
  have keepOut : ∀ p, ¬InWork a p → ¬Within (a.scratch + 160) levelSize p → ¬Machine.stack b e p → ¬InScr a p →
      mc2 m a out p = m p := fun p h1 h2 h3 h4 => by
    rw [w2_keep hF h1]; exact out_keep adm hb (by omega) h h2 h3 h4
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have ns : ¬Machine.stack b e p := fun hs' => (adm.stackApart p hs').2.1 hp
    rcases hp with hp | hp | hp
    · have nw := input_notW ent (Or.inl hp)
      exact keepOut p (fun h' => nw (hwW p h')) (fun h' => nw (hlW p h')) ns
        (fun h' => nw (inScr_w (by unfold scr; omega) h'))
    · have nw := input_notW ent (Or.inr hp)
      exact keepOut p (fun h' => nw (hwW p h')) (fun h' => nw (hlW p h')) ns
        (fun h' => nw (inScr_w (by unfold scr; omega) h'))
    · unfold Within at hp
      exact keepOut p (fun h' => by unfold InWork Within at h'; omega)
        (fun h' => by unfold Within levelSize at h'; omega) ns (fun h' => by unfold InScr Within at h'; omega)
  · have ns : ¬Machine.stack b e p := fun hs' => (adm.stackApart p hs').1 hp
    have nw : ¬writable m a p := fun hw => adm.dataApart p hw hp
    exact keepOut p (fun h' => nw (hwW p h')) (fun h' => nw (hlW p h')) ns
      (fun h' => nw (inScr_w (by unfold scr; omega) h'))
  · rw [w2_keep hF (fun h' => by unfold InWork Within at h'; unfold InScr Within at hp; omega)]
    exact h.post.keep p (fun hl => by
      have hl' : Within (a.scratch + 160) levelSize p := hl
      unfold Within levelSize at hl'; unfold InScr Within at hp; omega) not_cstack0


theorem word2 (M : Mem2 b e m a out) (hF : a.scratch + 144 ≤ 2 ^ 64) {x : Nat} (h8 : a.scratch + 8 ≤ x)
    (hx : x + 8 ≤ a.scratch + 144) : u64At (mc2 m a out) x = u64At (mc1 e m a) x :=
  u64_congr fun i hi => M.scr _ (by unfold InScr Within addr; rw [toNat_of (by omega)]; omega)

/-- The second call memory meets `Setup`. -/
theorem setup2 (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : After1 b e m a s out) : Setup m (mc2 m a out) a (sp1 e).toNat := by
  have F := facts ent adm
  have hv := ent.1.1
  have M := mem2 ent adm hb hbig h
  obtain ⟨S1, -⟩ := setup1 ent adm hb hbig
  have hs := big_scr2 hv hbig
  have sF := F.sF
  unfold scr at sF hs
  have hF : a.scratch + 144 ≤ 2 ^ 64 := by omega
  have W := words1 adm hb (by unfold scr; omega) hF
  have dAg1 : AgreeOn (descriptorBytes m a.type) m (mc1 e m a) :=
    fun p hp => mc1_readable ent adm hb (by unfold scr; omega) (Or.inl hp)
  have dAg2 : AgreeOn (descriptorBytes m a.type) m (mc2 m a out) := fun p hp => M.readable p (Or.inl hp)
  have hS1 := Ssz.Proofs.Reference.Frame.descSame_of_agree hv dAg1
  have hS2 := Ssz.Proofs.Reference.Frame.descSame_of_agree hv dAg2
  have wd : ∀ k, 8 ≤ k → k + 8 ≤ 144 → u64At (mc2 m a out) (a.scratch + k) = u64At (mc1 e m a) (a.scratch + k) :=
    fun k h1 h2 => word2 M hF (by omega) (by omega)
  have hz : ctxZero (mc2 m a out) (ctxOf a) = (zv e.base).toNat := by
    unfold ctxZero ctxOf scrCtx; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, wd 136 (by omega) (by omega)]
    exact W.zero
  have hsha : ctxSha (mc2 m a out) (ctxOf a) = a.scratch + scrSha := by
    unfold ctxSha ctxOf scrCtx scrSha; rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega, wd 128 (by omega) (by omega)]
    exact W.sha
  obtain ⟨c1, c2, c3, c4, -, -, -⟩ := ctx1 ent adm hb hbig
  refine ⟨fun p hp => M.readable p hp, ?_, hsha, ?_, ?_, S1.slot8, S1.slotFits, S1.slotScratch⟩
  · refine ⟨c1, c2, ?_, ?_, ?_, ?_, ?_⟩
    · show ctxNodes (mc2 m a out) (ctxOf a) = a.type + (descriptorAt (mc2 m a out) a.type).nodesOffset
      have e1 : ctxNodes (mc2 m a out) (ctxOf a) = ctxNodes (mc1 e m a) (ctxOf a) := by
        unfold ctxNodes ctxOf scrCtx; exact wd 96 (by omega) (by omega)
      rw [e1, hS2.nodesOffset, ← hS1.nodesOffset]; exact c3
    · show ctxFields (mc2 m a out) (ctxOf a) = a.type + (descriptorAt (mc2 m a out) a.type).fieldsOffset
      have e1 : ctxFields (mc2 m a out) (ctxOf a) = ctxFields (mc1 e m a) (ctxOf a) := by
        unfold ctxFields ctxOf scrCtx; rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega]
        exact wd 104 (by omega) (by omega)
      rw [e1, hS2.fieldsOffset, ← hS1.fieldsOffset]; exact c4
    · rw [hsha]; unfold scrSha
      refine ⟨by have := F.sA; omega, by unfold Fits; omega, ?_, ?_, ?_⟩
      · rw [wd 8 (by omega) (by omega)]; exact W.sha0
      · rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega, wd 16 (by omega) (by omega)]; exact W.sha1
      · rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega, wd 24 (by omega) (by omega)]; exact W.sha2
    · rw [hz]; exact zt_holds adm M.image
    · left; unfold ctxWrite ctxOf scrCtx
      rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega, wd 112 (by omega) (by omega)]; exact W.write
  · rw [hz]; exact zt_apart adm (x := a.scratch) (n := scratchSize m a.scratch) (by unfold scratchSize; omega)
      (by unfold scratchSize; omega) (fun p hp => Or.inr hp)
  · rw [hz]; exact zt_apart adm (x := a.root) (n := 32) (by omega) F.rF (fun p hp => Or.inl hp)

/-- The `Level` of the first call is in the second call memory. -/
theorem lev2 (ent : entry m a) (adm : Adm b e m a) (hbig : ¬scr m a < nScr m a) (h : After1 b e m a s out) :
    HoldsLevel (mc2 m a out) (Ssz.Reference.scrLevelAt a.scratch) (topLevel m a) := by
  have F := facts ent adm
  have hs := big_scr2 ent.1.1 hbig
  have sF := F.sF
  unfold scr at sF hs
  refine holdsLevel_same h.lev (fun i hi => ?_)
  have hi' : i < 80 := hi
  rw [w2_keep (by omega) (fun h' => by
    unfold InWork Within addr Ssz.Reference.scrLevelAt scrLevel at h'
    rw [toNat_of (by omega)] at h'; omega)]

/-- The work's size field in the second call memory. -/
theorem work2 (ent : entry m a) (adm : Adm b e m a) (hbig : ¬scr m a < nScr m a) :
    HoldsU64 (mc2 m a out) (Ssz.Reference.scrWorkAt a.scratch) (Ssz.Reference.scrWorkSize (scratchSize m a.scratch)) := by
  have F := facts ent adm
  have hs := big_scr2 ent.1.1 hbig
  have sF := F.sF
  unfold scr at sF hs
  have hlt : scratchSize m a.scratch - 256 < 2 ^ 64 := by unfold scratchSize; omega
  refine ⟨by unfold Ssz.Reference.scrWorkSize scrWork; exact hlt, ?_⟩
  rw [Ssz.RISCV64.ContractBridge.u64At_read64 (mc2 m a out) (writes out.mem (W2 m a)) (fun _ => rfl)]
  have e1 : ofN (Ssz.Reference.scrWorkAt a.scratch) = ofN (a.scratch + 256) + 0x0 := by
    unfold Ssz.Reference.scrWorkAt scrWork; rw [add0]
  rw [e1]
  rw [show W2 m a = [] ++ (ofN (a.scratch + 256) + 0x0, ofN (scr m a - 256)) :: [] from rfl,
    Ssz.RISCV64.Mem.writes_read64_at out.mem [] [] _ _ (fun w hw => absurd hw List.not_mem_nil)]
  unfold Ssz.Reference.scrWorkSize scrWork scr
  rw [toNat_of (by unfold scratchSize at hlt; omega)]; rfl

/-- The zero table address of the second call is 8-aligned (the load address is a multiple of 16). -/
theorem zal2 (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : After1 b e m a s out) : ctxZero (mc2 m a out) (ctxOf a) % 8 = 0 := by
  have F := facts ent adm
  have hs := big_scr2 ent.1.1 hbig
  have sF := F.sF
  unfold scr at sF hs
  have hF : a.scratch + 144 ≤ 2 ^ 64 := by omega
  have M := mem2 ent adm hb hbig h
  unfold ctxZero ctxOf scrCtx
  rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, word2 M hF (by omega) (by omega),
    (words1 adm hb (by unfold scr; omega) hF).zero]
  exact zv_al adm

end

end Ssz.RISCV64.ssz_hash_tree_root
