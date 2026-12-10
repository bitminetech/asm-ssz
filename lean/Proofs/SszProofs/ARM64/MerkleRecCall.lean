import SszProofs.ARM64.MerkleRecBase
import SszProofs.ARM64.MerkleRecStep

/-!
A local call inside a stretch of `Ctx`: the BL at a word of the three Merkle
functions and the whole callee, from the callee's `EqualAt` and `Admissible`.

The callee's guarantees say nothing of permissions or of the images; `PermInv`
(every walk keeps it, `DWalk.permInv`) gives the permissions, and the callee's
`unchanged` guarantee with `Admissible` (the images are neither its writable
bytes nor its stack) gives the image bytes, so the images stay linked.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.ARM64.ssz_verify_merkle_proof (Keep pc_next pc_jump)

set_option maxRecDepth 100000

theorem keep_of_permInv {m m' : Arm64.Memory} (h : PermInv m m') : Keep m m' := by
  intro p
  obtain ⟨hp, hl⟩ := h p
  refine ⟨fun r => ?_, ?_⟩
  · simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Bool.and_true,
      Bool.and_eq_true, Bool.not_eq_true'] at r ⊢
    exact ⟨by rw [hp]; exact r.1, hl r.2⟩
  · simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, hp]

theorem codeLoaded_keep {prog : Program} {m m' : Arm64.Memory} (l : prog.CodeLoaded m) (h : PermInv m m')
    (same : ∀ i, i < prog.code.length → m'.read8 (prog.base + BitVec.ofNat 64 i) = m.read8 (prog.base + BitVec.ofNat 64 i)) :
    prog.CodeLoaded m' := by
  rw [codeLoaded_iff] at l ⊢
  refine ⟨l.1, l.2.1, fun i hi => ?_⟩
  obtain ⟨a, b, c⟩ := l.2.2 i hi
  exact ⟨by rw [same i hi]; exact a, by rw [(h _).1]; exact b, (h _).2 c⟩

theorem lib_length (base sha : BitVec 64) : (program base sha).code.length = textBytes := by
  simp only [program, Program.ofWords, List.length_flatMap, Program.wordToBytesLE, List.length_cons,
    List.length_nil]
  have sum4 : ∀ l : List (BitVec 32), (l.map fun _ => 4).sum = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons w l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
  rw [sum4, linkedWords_length, textWords_size]; rfl

theorem within_add {a : BitVec 64} {n i : Nat} (fits : a.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    Ssz.Layout.Within a.toNat n (a + BitVec.ofNat 64 i) := by
  unfold Ssz.Layout.Within
  have : i < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The images stay linked across a change that keeps permissions and the image bytes. -/
theorem linked_keep {base sha : BitVec 64} {m m' : Arm64.Memory} (l : Linked base sha m) (h : PermInv m m')
    (fitB : base.toNat + textBytes ≤ 2 ^ 64) (fitS : sha.toNat + 896 ≤ 2 ^ 64)
    (same : ∀ p, (Ssz.Layout.Within base.toNat textBytes p ∨ Ssz.Layout.Within sha.toNat 896 p) →
      m'.read8 p = m.read8 p) : Linked base sha m' :=
  ⟨codeLoaded_keep l.library h fun i hi => same _ (Or.inl (within_add fitB (by rw [lib_length] at hi; exact hi))),
   codeLoaded_keep l.crypto h fun i hi => same _ (Or.inr (within_add fitS (by
     rw [show (shaProgram sha).code.length = 896 from program_code_length sha] at hi; exact hi))),
   l.reach⟩

theorem callee_reg (base sha : BitVec 64) (off : BitVec 64) (t : State) (bytes : Nat) (j : BitVec 5) (hj : j ≠ 30#5) :
    (calleeEnv base sha (.bl off) t bytes).state.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
  simp only [calleeEnv]
  rw [exec_bl, setPC_read]
  exact read_write_ne _ 30#5 j _ (by decide) hj

theorem callee_sp (base sha : BitVec 64) (off : BitVec 64) (t : State) (bytes : Nat) :
    (calleeEnv base sha (.bl off) t bytes).state.sp = t.sp := by
  simp only [calleeEnv]
  rw [exec_bl, setPC_sp, sp_writeReg64_gpr]

theorem callee_mem (base sha : BitVec 64) (off : BitVec 64) (t : State) (bytes : Nat) :
    (calleeEnv base sha (.bl off) t bytes).state.mem = t.mem := by
  simp only [calleeEnv]
  rw [exec_bl, setPC_mem, mem_writeReg64]

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The registers a callee keeps: X18 and X19 to X29. -/
def Kept (j : BitVec 5) : Prop := j.toNat = 18 ∨ (19 ≤ j.toNat ∧ j.toNat ≤ 29)

/-- A BL to a local function at a plain word and the whole callee, as one segment. -/
theorem step_lcall {Args : Type} {spec : Ssz.Contract.Spec Args} {stB : Bytes → Args → Nat} {d : Nat}
    {args : Args → List Nat} {t : State} {o : Nat} {off : BitVec 64} {bytes : Nat} {mc : Bytes} {ac : Args}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off))
    (hF : ∀ j : BitVec 5, F j.toNat = true → Kept j)
    (adm : (machine spec d args).admissible (calleeEnv base sha (.bl off) t bytes) mc ac)
    (callee : EqualAt spec stB (machine spec d args) (calleeEnv base sha (.bl off) t bytes) mc ac)
    (hW : ∀ p, spec.writable mc ac p ∨ stack (calleeEnv base sha (.bl off) t bytes) p → W p) :
    ∃ f evs, Seg base sha ret t f (mkEvent sha (.bl off) t :: evs) ∧ Ctx base sha s F W f ∧
      f.pc = base + BitVec.ofNat 64 (o + 4) ∧ f.sp = t.sp ∧
      (∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧
      spec.Guarantees .arm64 stB (stack (calleeEnv base sha (.bl off) t bytes)) mc ac
        (project (calleeEnv base sha (.bl off) t bytes) f evs) ∧
      (∀ p, ¬spec.writable mc ac p → ¬stack (calleeEnv base sha (.bl off) t bytes) p → f.mem.read8 p = t.mem.read8 p) := by
  have A : Admissible d (args ac) (spec.stackBound .arm64 mc ac) (spec.readable mc ac) (spec.writable mc ac)
      (calleeEnv base sha (.bl off) t bytes) mc := adm
  obtain ⟨f, evs, sg, walk, g, r⟩ := local_call_walk (ret := ret) c.running (fetch_at c pc ho code) rfl callee
  have pinv : PermInv t.mem f.mem := by
    have h := Contract.DWalk.permInv walk
    rwa [callee_mem] at h
  have unch : ∀ p, ¬spec.writable mc ac p → ¬stack (calleeEnv base sha (.bl off) t bytes) p →
      f.mem.read8 p = t.mem.read8 p := by
    intro p hw hs
    have h := g.unchanged p hw hs
    simp only [project_after] at h
    rw [h, ← A.memory p, callee_mem]
  have regs : ∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j hj
    have hne : j ≠ 30#5 := by intro h; subst h; simp [Kept] at hj
    rw [← callee_reg base sha off t bytes j hne]
    rcases hj with h18 | ⟨h1, h2⟩
    · have e : j = BitVec.ofNat 5 18 := by apply BitVec.eq_of_toNat_eq; simp [h18]
      rw [e]; exact r.2.2.2
    · have e : j = BitVec.ofNat 5 j.toNat := by apply BitVec.eq_of_toNat_eq; simp
      rw [e]; exact r.2.2.1 j.toNat h1 h2
  have fsp : f.sp = t.sp := by rw [r.2.1, callee_sp]
  have fpc : f.pc = base + BitVec.ofNat 64 (o + 4) := by
    rw [r.1, local_call_ret, pc, pc_next]
  refine ⟨f, evs, sg, ?_, fpc, fsp, regs, g, unch⟩
  refine ⟨?_, walk.alive, by rw [fsp]; exact c.sp, fun j hj => by rw [regs j (hF j hj)]; exact c.regs j hj,
    c.keep.trans (keep_of_permInv pinv), fun p hp => ?_⟩
  · apply linked_keep c.linked pinv A.placed.1 A.placed.2.1
    intro p hp
    apply unch p
    · intro hw; exact A.dataApart p hw hp
    · intro hs; exact (A.stackApart p hs).1 hp
  · rw [unch p (fun hw => hp (hW p (Or.inl hw))) (fun hs => hp (hW p (Or.inr hs)))]
    exact c.same p hp

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.ARM64.ssz_verify_merkle_proof (Keep)

theorem sp_sub_toNat {S : BitVec 64} {k : Nat} (hk : k ≤ S.toNat) :
    (S - BitVec.ofNat 64 k).toNat = S.toNat - k := by
  have : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk S.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega

/-- The admissible entry of a local callee at a BL, from the caller's: its stack is
the caller's below the caller's own `k` bytes, its readable bytes are the caller's
readable or writable bytes or locals `L` of the caller's frame, its writable bytes
the caller's writable bytes. -/
theorem callee_adm {offC : Nat} {argsC : List Nat} {B : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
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
    (hR : ∀ p, spec'.readable (fun p => t.mem.read8 p) ac p → R p ∨ W p ∨ L p)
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
        rcases hR p r with h | h | h
        · exact n2 h
        · exact n3 h
        · have := hL p h; omega
      dataApart := fun p hp => A.dataApart p (hW p hp)
      stackPerm := fun p hp => by
        rw [callee_mem]; exact perm p (cstack p hp).1
      readPerm := fun p hp => by
        rw [callee_mem]
        rcases hR p hp with h | h | h
        · exact (keepT p).1 (A.readPerm p h)
        · exact (keepT p).1 (A.writePerm p h).1
        · exact (perm p (Lstack p h)).1
      writePerm := fun p hp => by
        rw [callee_mem]
        have w := A.writePerm p (hW p hp)
        exact ⟨(keepT p).1 w.1, by rw [(keepT p).2]; exact w.2⟩ }

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract

theorem Ctx.widen {base sha : BitVec 64} {s t : State} {F : Nat → Bool} {W W' : BitVec 64 → Prop}
    (c : Ctx base sha s F W t) (h : ∀ p, W p → W' p) : Ctx base sha s F W' t :=
  ⟨c.linked, c.running, c.sp, c.regs, c.keep, fun p hp => c.same p (fun w => hp (h p w))⟩

/-- A local function's address is not `crypto_sha256`'s. -/
theorem local_ne_sha {e : Env} {d : Nat} (hd : d < textBytes)
    (placed : e.base.toNat + textBytes ≤ 2 ^ 64 ∧ e.sha.toNat + 896 ≤ 2 ^ 64 ∧
      (e.base.toNat + textBytes ≤ e.sha.toNat ∨ e.sha.toNat + 896 ≤ e.base.toNat)) :
    e.base + BitVec.ofNat 64 d ≠ e.sha := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem calleeName_at (e : Env) (d : Nat) (hs : e.base + BitVec.ofNat 64 d ≠ e.sha) :
    calleeName e (e.base + BitVec.ofNat 64 d) =
      ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 d)).map (·.name)).getD "?" := by
  unfold calleeName
  rw [if_neg hs]
  congr 3
  funext f
  apply decide_eq_decide.mpr
  constructor
  · intro h; bv_omega
  · intro h; rw [h]

/-- The BL event to a local function, towards a caller: no access, one call. -/
theorem good_bl {e : Env} {R W : Address → Prop} {names : List String} {B : Nat} {t : State} {off : BitVec 64}
    (hs : t.pc + off ≠ e.sha) (hsha : e.sha = sha) (hlow : (e.state.sp - t.sp).toNat ≤ B)
    (hn : calleeName e (t.pc + off) ∈ names) :
    Good e R W names B [mkEvent sha (.bl off) t] := by
  subst hsha
  have ev : mkEvent e.sha (.bl off) t = ⟨t.pc, t.sp, [], some (t.pc + off)⟩ := by
    simp only [mkEvent, lowOf, accessesOf, targetOf, if_neg hs]
  rw [ev]
  refine ⟨fun p hp => by simp [dataBytes] at hp, fun p hp => by simp [dataBytes] at hp, fun c hc => ?_,
    fun ev hev _ => by simp at hev; subst hev; exact hlow⟩
  simp only [calls, List.filter_cons, List.filter_nil] at hc
  split at hc
  · simp at hc; rw [hc]; exact hn
  · simp at hc

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.MerkleRec

theorem name_at (d : Nat) (n : String)
    (h : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 d)).map (·.name)).getD "?" = n)
    {e : Ssz.ARM64.Contract.Env} (hs : e.base + BitVec.ofNat 64 d ≠ e.sha) :
    Ssz.ARM64.Contract.calleeName e (e.base + BitVec.ofNat 64 d) = n := by
  rw [calleeName_at e d hs, h]

theorem name1424 : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 1424)).map (·.name)).getD "?" =
    "ssz_subtree_root" := by decide +kernel
theorem name1216 : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 1216)).map (·.name)).getD "?" =
    "ssz_level_root" := by decide +kernel
theorem name976 : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 976)).map (·.name)).getD "?" =
    "ssz_level_leaf" := by decide +kernel
theorem name0 : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 0)).map (·.name)).getD "?" =
    "ssz_hash_pair" := by decide +kernel
theorem name624 : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 624)).map (·.name)).getD "?" =
    "ssz_child_level" := by decide +kernel
theorem name1920 : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 1920)).map (·.name)).getD "?" =
    "ssz_progressive_root" := by decide +kernel
theorem name2160 : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 2160)).map (·.name)).getD "?" =
    "ssz_active_fields_word" := by decide +kernel
theorem name2256 : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 2256)).map (·.name)).getD "?" =
    "ssz_hash_tree_root" := by decide +kernel

end Ssz.ARM64.MerkleRec
