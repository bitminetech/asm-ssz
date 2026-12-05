import SszProofs.RISCV64.ssz_serialize.Ok2

/-! The run when the measuring call refuses (`RANGE`): the branch after the call jumps to
LEAVE (linked 0x115e) and the function returns the status with the memory as the call left it. -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- A first-call memory byte outside the stack and the scratch words holds its entry value. -/
theorem mc_keep {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
    (p : Crypto.Baseline.Address) (hw : ¬writable m a p) (hs : ¬Machine.stack bound e p) : mcOf base e a P p = m p := by
  have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
  refine mc_eq g W p hs fun hc => hw (scr_w g W ?_)
  unfold Within scratchSize; omega

/-- Through the first call that the reference refuses, the branch and LEAVE. -/
theorem toRefuse (hEq : EncEq) {base : Addr} {a : Args} {P : Pub} {A1 : List Access} {n1 : Nat}
    (H1 : ∀ e m, Good base e m a P → RQ base e m a 0x1080 [] (view0 a e.cpu) 0x1122 (WL base e a P) (viewJ a P) A1 n1)
    {e : Env} {m : Bytes} (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {bytes : ByteArray}
    {ok : Bool} (CF : CalleeFacts m a P (mcOf base e a P) bytes ok) (hok : ok = false) :
    ∃ (e1 : Env) (c0 t : CPU) (tr : List Event),
      Done base e.cpu t
        (((A1 ++ Access.fetch (base + ofN 0x1122) 4 :: Machine.accesses tr) ++ [Access.fetch (base + ofN 0x1126) 2]) ++
          leaveAcc base 0x115e P.sp)
        (n1 + (1 + tr.length) + 1 + 13) ((([] ++ "ssz_encode_value" :: Machine.calls base tr) ++ []) ++ []) ∧
      (∀ x ∈ ((A1 ++ Access.fetch (base + ofN 0x1122) 4 :: Machine.accesses tr) ++
          [Access.fetch (base + ofN 0x1126) 2]) ++ leaveAcc base 0x115e P.sp, Q e m a x) ∧
      tr.length ≤ ssz_encode_value.stepsFor bytes.size (lvTop m a) ∧
      (∀ c ∈ Machine.calls base tr, c = "ssz_encode_value") ∧
      e1.base = base ∧ e1.cpu.reg 2 = spc P ∧
      ssz_encode_value.AdmB ssz_encode_value.bound e1 (mcOf base e a P) (calleeA m a P) ∧
      runCall base e1.cpu 0 tr.length = some (c0, tr) ∧
      Ends e t ∧ (t.reg 10).toNat = Status.RANGE ∧
      (∀ p, ¬writable m a p → ¬Machine.stack bound e p → t.mem.read8 p = m p) := by
  have W := wordFacts g hp
  have F := facts g.ent g.adm
  have V := pubv g
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  obtain ⟨R1, Q1⟩ := H1 e m g
  obtain ⟨s, seg1, stJ⟩ := R1 placed e.cpu (st0 g)
  have hfoot : CalleeFoot base m a P (mcOf base e a P) := by
    refine ⟨CF.entry, fun p hp => ?_, fun p hp => Or.inl (CF.writes p hp)⟩
    rcases CF.reads p hp with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · rw [zero_eq g W] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have J : AtJal base e m a P (mcOf base e a P) 0x1122 s :=
    ⟨stJ.auth, fun p => by rw [stJ.mem]; rfl, stJ.pc, stJ.known 2 _ rfl, stJ.known 10 _ rfl, stJ.known 11 _ rfl,
      stJ.known 12 _ rfl, stJ.known 13 _ rfl,
      fun p hi => mc_eq g W p (fun hs => (adm.stackApart p hs).1 hi) (fun hc =>
        adm.dataApart p (show writable m a p from scr_w g W (by
          have := W.C.sF; have := W.C.big; unfold scr at *; unfold Within scratchSize; omega)) hi)⟩
  obtain ⟨lvE, lvL⟩ := lv_of g W (setup g W hp).desc
  obtain ⟨e1, out, tr, he1c, he1b, adm1, hrun, segC, Qc, hlen, hcalls, hres, opc, osp, osaved, opl, ounch⟩ :=
    callStep g W hEq (N := 0x1122) (rel := 0xfffffffffffffb2e) (by decide) (by decide) (by decide) Listed.at_a2
      hfoot J (by rw [lvE]; exact lvL)
  have big := spBig W
  have sl := slN_eq g W
  have K1 : ∀ p, ¬Within (slN P + 32) 8 p → ¬Deep P p → out.mem.read8 p = mcOf base e a P p :=
    fun p h1 h2 => ounch p (fun hw => h1 (CF.writes p hw)) h2
  have slotOut : ∀ k, k < 11 → out.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
    intro k hk
    rw [← mc_slot g W hk]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    rw [K1 _ ?_ ?_]
    · rfl
    · unfold Within slot; rw [sl]; generalize P.sp = sp at *; bv_omega
    · unfold Deep slot; generalize P.sp = sp at *; bv_omega
  have hpc : out.pc = base + ofN 0x1126 := opc
  have hs0 : (out.reg 10).toNat = Status.RANGE := (CF.result _ _ hres).2 hok
  have h10 : out.reg 10 ≠ 0 := fun h => by rw [h] at hs0; exact absurd hs0 (by decide)
  obtain ⟨u, gB, upc, ur, um⟩ := bneTaken placed segC.auth hpc h10
  have V := pubv g
  have spA : P.sp.toNat % 16 = 0 := W.C.spA
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 1872 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g W]; exact ⟨h1, h2⟩
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (stkN _ (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega))).1
  have hsp2 : u.reg 2 = P.sp + -(ofN 144) := by rw [ur, osp]; rfl
  obtain ⟨t, dT, tpc, t2, tk, t10, tx, tm⟩ := finLeave placed gB.auth upc P.sp hsp2 (by omega) spA canR
  rw [um] at tm tk tpc
  have hsb : ssz_encode_value.stepBound (mcOf base e a P) (calleeA m a P) =
      ssz_encode_value.stepsFor bytes.size (lvTop m a) := by
    unfold ssz_encode_value.stepBound; rw [CF.len, lvE]
  refine ⟨e1, out, t, tr, ((seg1.trans segC).trans gB).done dT, ?_, by rw [← hsb]; exact hlen, hcalls, he1b,
    ?_, adm1, by rw [he1c]; exact hrun, ⟨?_, by rw [t2, V.1], ?_⟩, by rw [t10, ur]; exact hs0, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact Q1 x h
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact Footprint.ok_fetch _ _
          · exact Qc x h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact Footprint.ok_fetch _ _
    · exact fin_q g W 0x115e [] (by intro x hx; cases hx) x (by simpa using h)
  · rw [he1c, jalR_reg' _ s (by decide) (by decide)]; exact stJ.known 2 _ rfl
  · rw [tpc, slotOut 0 (by omega)]; exact aligned_ret _ adm.raEven
  · refine saved_regs (by have := F.sp; unfold bound at this; omega) (fun k hk => by rw [tk k hk, V.1])
      (fun k hk => by rw [← V.1]; exact slotOut k hk) ?_ ?_
    · rw [tx 8 (by decide) (by decide), ur, osaved 8 (by decide), stJ.frame 8 rfl]
    · rw [tx 27 (by decide) (by decide), ur, osaved 27 (by decide), stJ.frame 27 rfl]
  · intro p hw hs
    rw [tm, K1 p (fun h => hs (loc_stack g W (within_sub g W (by omega) (by omega) h)))
      (fun h => hs (stkN p (by unfold Deep at h; omega) h.2))]
    exact mc_keep g W p hw hs

end Ssz.RISCV64.ssz_serialize
