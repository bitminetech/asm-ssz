import SszProofs.ARM64.ssz_deserialize_size.Code
import SszProofs.ARM64.ssz_deserialize_size.Zero

/-!
Callee entries whose readable bytes reach into the loaded text (the zero table):
`callee_admI` is `MerkleRec.callee_adm` with one more case for a callee readable
byte, a byte of the asm-ssz text, which is readable because the text is loaded
read-execute. `Good.of_calleeI` is `Good.of_callee` with the same case: loads from
image bytes drop out of `Run.reads`.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (Keep)

set_option maxRecDepth 100000

/-- A byte of the loaded text is readable. -/
theorem text_canRead {base sha : BitVec 64} {M : Arm64.Memory} (l : Linked base sha M)
    (fits : base.toNat + textBytes ≤ 2 ^ 64) {p : BitVec 64} (hp : Ssz.Layout.Within base.toNat textBytes p) :
    M.canRead p 1 = true := by
  have L := l.library
  rw [codeLoaded_iff] at L
  have hi : p.toNat - base.toNat < (program base sha).code.length := by
    rw [lib_length]; unfold Ssz.Layout.Within at hp; omega
  obtain ⟨_, rx, lz⟩ := L.2.2 _ hi
  have e : (program base sha).base + BitVec.ofNat 64 (p.toNat - base.toNat) = p := by
    show base + _ = p
    unfold Ssz.Layout.Within at hp
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [e] at rx lz
  simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, rx, lz, Perm.rx]

theorem text_image {e : Env} {p : BitVec 64} (hp : Ssz.Layout.Within e.base.toNat textBytes p) : image e p :=
  Or.inl hp

/-- `callee_adm` where a callee readable byte may also be a byte of the text. -/
theorem callee_admI {offC : Nat} {argsC : List Nat} {B : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
    {Args' : Type} {spec' : Ssz.Contract.Spec Args'} {d : Nat} {argsF : Args' → List Nat} {ac : Args'}
    {t : State} {off : BitVec 64} {k Bc : Nat} {L : Address → Prop}
    (A : Admissible offC argsC B R W e m) (keepT : Keep e.state.mem t.mem) (linked : Linked e.base e.sha t.mem)
    (run : t.status = .Running) (hk : k ≤ B) (hsp : t.sp = e.state.sp - BitVec.ofNat 64 k)
    (hBcEq : spec'.stackBound .arm64 (fun p => t.mem.read8 p) ac = Bc) (hBc : k + Bc ≤ B) (al : t.sp.toNat % 16 = 0)
    (pcT : t.pc + off = e.base + BitVec.ofNat 64 d)
    (args : ∀ i (h : i < (argsF ac).length), t.readReg64 (x i) = BitVec.ofNat 64 (argsF ac)[i])
    (hi30 : (argsF ac).length ≤ 30)
    (fit : ∀ v ∈ argsF ac, v < 2 ^ 64)
    (hL : ∀ p, L p → e.state.sp.toNat - k ≤ p.toNat ∧ p.toNat < e.state.sp.toNat)
    (hR : ∀ p, spec'.readable (fun p => t.mem.read8 p) ac p → R p ∨ W p ∨ L p ∨
      Ssz.Layout.Within e.base.toNat textBytes p)
    (hW : ∀ p, spec'.writable (fun p => t.mem.read8 p) ac p → W p) :
    (machine spec' d argsF).admissible (calleeEnv e.base e.sha (.bl off) t Bc) (fun p => t.mem.read8 p) ac := by
  have room := A.stackRoom
  have hB := A.stackBytes
  have kS : k ≤ e.state.sp.toNat := by omega
  have tS : t.sp.toNat = e.state.sp.toNat - k := by rw [hsp]; exact sp_sub_toNat kS
  have inStack : ∀ p, e.state.sp.toNat - B ≤ p.toNat → p.toNat < e.state.sp.toNat → stack e p := by
    intro p h1 h2; unfold stack; rw [hB]; exact ⟨h1, h2⟩
  have Lstack : ∀ p, L p → stack e p := fun p hp => inStack p (by have := hL p hp; omega) (hL p hp).2
  have perm : ∀ p, stack e p → t.mem.canRead p 1 = true ∧ t.mem.canWrite p 1 = true := fun p hp =>
    ⟨(keepT p).1 (A.stackPerm p hp).1, by rw [(keepT p).2]; exact (A.stackPerm p hp).2⟩
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl off) t Bc) p → stack e p ∧ p.toNat < e.state.sp.toNat - k := by
    intro p hp
    unfold stack at hp
    rw [callee_sp] at hp
    simp only [calleeEnv] at hp
    rw [tS] at hp
    exact ⟨inStack p (by omega) (by omega), by omega⟩
  show Admissible d (argsF ac) (spec'.stackBound .arm64 (fun p => t.mem.read8 p) ac)
    (spec'.readable (fun p => t.mem.read8 p) ac) (spec'.writable (fun p => t.mem.read8 p) ac) _ _
  rw [hBcEq]
  exact
    { linked := by simp only [calleeEnv]; rw [exec_bl, setPC_mem, mem_writeReg64]; exact linked
      placed := A.placed
      running := by simp only [calleeEnv]; rw [exec_bl, setPC_status, status_writeReg64]; exact run
      pc := by simp only [calleeEnv]; rw [exec_bl, setPC_pc]; exact pcT
      memory := fun p => by rw [callee_mem]
      argRegs := fun i h => by
        have hne : BitVec.ofNat 5 i ≠ 30#5 := by
          intro e30
          have := congrArg BitVec.toNat e30
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
        rw [x, callee_reg _ _ _ _ _ _ hne]; exact args i h
      argFit := fit
      spAligned := by rw [callee_sp]; exact al
      stackBytes := rfl
      stackRoom := by rw [callee_sp, tS]; omega
      stackApart := fun p hp => by
        obtain ⟨hs, lt⟩ := cstack p hp
        obtain ⟨n1, n2, n3⟩ := A.stackApart p hs
        refine ⟨n1, fun r => ?_, fun w => n3 (hW p w)⟩
        rcases hR p r with h | h | h | h
        · exact n2 h
        · exact n3 h
        · have := hL p h; omega
        · exact n1 (text_image h)
      dataApart := fun p hp => A.dataApart p (hW p hp)
      stackPerm := fun p hp => by
        rw [callee_mem]; exact perm p (cstack p hp).1
      readPerm := fun p hp => by
        rw [callee_mem]
        rcases hR p hp with h | h | h | h
        · exact (keepT p).1 (A.readPerm p h)
        · exact (keepT p).1 (A.writePerm p h).1
        · exact (perm p (Lstack p h)).1
        · exact text_canRead linked A.placed.1 h
      writePerm := fun p hp => by
        rw [callee_mem]
        have w := A.writePerm p (hW p hp)
        exact ⟨(keepT p).1 w.1, by rw [(keepT p).2]; exact w.2⟩ }

/-- `Good.of_callee` where a callee read may also be of an image byte (which `Run.reads` drops). -/
theorem good_of_calleeI {e ec : Env} {evs : List Event} {R W Rc Wc : Address → Prop} {names namesc : List String}
    {k Bc B : Nat} (hin : Inner ec e)
    (reads : ∀ p ∈ dataBytes ec false evs, Rc p ∨ Wc p) (writes : ∀ p ∈ dataBytes ec true evs, Wc p)
    (callsOk : ∀ c ∈ calls ec evs, c ∈ namesc) (stackOk : stackUse ec evs ≤ Bc)
    (hr : ∀ p, Rc p ∨ Wc p → ¬stack e p → ¬image e p → R p ∨ W p) (hw : ∀ p, Wc p → ¬stack e p → W p)
    (hn : ∀ c ∈ namesc, c ∈ names)
    (hk : k ≤ e.state.sp.toNat) (hsp : ec.state.sp = e.state.sp - BitVec.ofNat 64 k)
    (hroom : Bc ≤ ec.state.sp.toNat) (hB : k + Bc ≤ B) : Ssz.ARM64.Contract.Good e R W names B evs where
  rd p hp := by
    obtain ⟨h1, h2⟩ := (mem_dataBytes_inner hin).mp hp
    have him : ¬image e p := by
      intro hi
      simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
      exact hp.2.2 hi
    exact hr p (reads p h1) h2 him
  wr p hp := by
    obtain ⟨h1, h2⟩ := (mem_dataBytes_inner hin).mp hp
    exact hw p (writes p h1) h2
  cl c hc := by
    rw [calls_inner hin] at hc
    exact hn c (callsOk c hc)
  st ev hev ho := Nat.le_trans (stack_callee hin hk hsp hroom stackOk ev hev ho) hB

end Ssz.ARM64.ssz_deserialize_size
