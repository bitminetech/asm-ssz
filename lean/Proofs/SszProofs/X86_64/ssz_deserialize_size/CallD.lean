import SszProofs.X86_64.ssz_deserialize_size.CallDSetup
import SszProofs.X86_64.ssz_hash_pair.Witness
import SszProofs.X86_64.ssz_child_level.CallEntry
import SszProofs.Reference.CallSiteEncodeLevels

/-! The call of `ssz_decode_value` at a DE_TOP site as a piece, in measure mode (`ctx.write` 0,
value start 0): `call_run`.

Generic over the routine and the site: any routine `r` with a `DecSite r j` (the `call` at
offset `j` and the instruction after it), any `X` and any state `AtCall r e m a 0 X 0 j form w`
(the arguments set, the slot and cursor words stored, `ctx.write` 0). The callee's
hypothesis is `DecodeFrame SB` (`Hyp.lean`): `ssz_decode_value` meets its contract at every entry
with the stack grant `boundW` (frames of 176 bytes), in at most `SB` steps. The grant of this call
is `boundW mc ca ≤ 3872` (`l2Frame` 128 + 22 frames of 176 = 4000).

`AfterCall`: the state after the call. The status is the verdict of the walk `mwalk m a`
(`MVerdict`); on acceptance the cursor words (`pos`, `next`) are the walk's. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.DeserializeSize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same apart_of zero_table zero_end)
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup deSlot topArgs Verdict deState)
open Ssz.Reference (decWalk DState)

/-- The walk the callee's status is the verdict of (value start 0). -/
abbrev mwalk (m : Bytes) (a : Args) : Except Nat DState :=
  decWalk (descriptorAt m a.type) m (startOf m a + countOf m a) (valueFuel (descriptorAt m a.type))
    (descriptorAt m a.type).root (deSlot (descriptorAt m a.type) 0) (countOf m a)
    (deState (descriptorAt m a.type) 0 (startOf m a))

/-- The callee's status and cursor words against the walk. -/
@[irreducible] def MVerdict (W : Except Nat DState) (status : Nat) (m'' : Bytes) (c : Nat) : Prop :=
  match W with
  | .error e => status = e
  | .ok st => status = Status.OK ∧ HoldsU64 m'' c st.pos ∧ HoldsU64 m'' (c + 8) st.next

theorem mverdict_of {W : Except Nat DState} {status : Nat} {m'' : Bytes} {c : Nat} {wr : Prop}
    {R : Except Nat Ssz.Reference.Decoded} (h : Verdict W status m'' c wr R) : MVerdict W status m'' c := by
  unfold Verdict at h; unfold MVerdict
  cases W with
  | error e => exact h
  | ok st => exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem read_of_holds (M : Mem) (x v : Nat) (hv : HoldsU64 (fun p => M.read p) x v) :
    M.readSize .q (nv x) = nv v := by
  rw [u64_read_local M.read M x (fun _ _ => rfl)]; exact congrArg nv hv.2

theorem calleeName_dvd (link : Link) (valid : link.Valid) :
    calleeName link (pcOf Ssz.X86_64.ssz_decode_value.dv link 0) = "ssz_decode_value" := by
  unfold calleeName
  have ne : pcOf Ssz.X86_64.ssz_decode_value.dv link 0 ≠ link.sha := by
    intro c
    have ap := valid.apart
    have t := valid.text
    unfold pcOf at c
    rw [Ssz.X86_64.ssz_decode_value.offset_eq] at c
    have h0 := congrArg BitVec.toNat c
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 (0x1480 + 0)).toNat = 0x1480 from rfl] at h0
    have ts : textSize = 0x2990 := rfl
    have is : Crypto.X86_64.image.size = 1200 := ssz_hash_pair.Witness.image_size
    have := (link.base).isLt
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega
  rw [if_neg ne]
  have hf : (fun r : Routine => link.base + BitVec.ofNat 64 r.offset == pcOf Ssz.X86_64.ssz_decode_value.dv link 0) =
      (fun r : Routine => BitVec.ofNat 64 r.offset == BitVec.ofNat 64 Ssz.X86_64.ssz_decode_value.dv.offset) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, pcOf, Nat.add_zero]
    exact ⟨fun h => by have := congrArg (· - link.base) h; simpa using this, fun h => by rw [h]⟩
  rw [hf]
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- The callee's facts at a measure call: its entry, its status as the walk's verdict, its reads
and writes in the caller's terms, and its stack grant (at most 3872). -/
theorem calleeM {m mc : Bytes} {d ctx sl c start count nx : Nat}
    (S : TopSetup m mc d ctx sl c start count 0 nx) (hw0 : ctxWrite mc ctx = 0) :
    Ssz.Contract.DecodeValue.entry mc (topArgs m d ctx sl c 0) ∧
    (∀ status m'', Ssz.Contract.DecodeValue.result mc (topArgs m d ctx sl c 0) status m'' →
      MVerdict (decWalk (descriptorAt m d) m (start + count) (valueFuel (descriptorAt m d)) (descriptorAt m d).root
        (deSlot (descriptorAt m d) 0) count (deState (descriptorAt m d) 0 start)) status m'' c) ∧
    (∀ p, Ssz.Contract.DecodeValue.readable mc (topArgs m d ctx sl c 0) p →
      Ssz.Contract.L0.sharedReads mc ctx d p ∨ Within sl 32 p ∨ Within c 16 p ∨ Within start count p) ∧
    (∀ p, Ssz.Contract.DecodeValue.writable mc (topArgs m d ctx sl c 0) p → Within c 16 p) ∧
    Ssz.X86_64.ssz_decode_value.boundW mc (topArgs m d ctx sl c 0) ≤ 3872 := by
  obtain ⟨he, hr, hrd, hwr⟩ := Ssz.Proofs.Reference.CallSite.DecodeTop.top_measure S hw0 0
  refine ⟨he, fun status m'' hres => mverdict_of (hr status m'' hres), hrd, hwr, ?_⟩
  obtain ⟨hS, hi, hsl, -⟩ := Ssz.Proofs.Reference.CallSite.DecodeTop.top_nums (room := 0) S
  have hl : Ssz.Proofs.Reference.CallSite.Measure.levelsOf (Ssz.Contract.DecodeValue.D mc (topArgs m d ctx sl c 0))
      (Ssz.Contract.DecodeValue.nodeIndex mc (topArgs m d ctx sl c 0)) ≤ Builder.maxLevels :=
    (Ssz.Proofs.Reference.CallSite.EncodeLevels.dec_levels he).2
  have hj : (descriptorAt m d).root < (descriptorAt m d).nodesCount := S.valid.2.2.2.2.2.2.2.1
  have hnr : Ssz.Reference.nodeRec (Ssz.Contract.DecodeValue.D mc (topArgs m d ctx sl c 0))
      (Ssz.Contract.DecodeValue.nodeIndex mc (topArgs m d ctx sl c 0)) =
      Ssz.Reference.nodeRec (descriptorAt m d) (descriptorAt m d).root := by
    have h1 : (Ssz.Contract.DecodeValue.D mc (topArgs m d ctx sl c 0)).node?
        (Ssz.Contract.DecodeValue.nodeIndex mc (topArgs m d ctx sl c 0)) =
        some (Ssz.Reference.nodeRec (descriptorAt m d) (descriptorAt m d).root) := by
      rw [hi]
      show (descriptorAt mc d).node? _ = _
      rw [hS.node, Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hj]
    have h2 := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt
      (D := Ssz.Contract.DecodeValue.D mc (topArgs m d ctx sl c 0))
      (i := Ssz.Contract.DecodeValue.nodeIndex mc (topArgs m d ctx sl c 0)) (by
        rw [hi]
        show (descriptorAt m d).root < (descriptorAt mc d).nodesCount
        rw [hS.nodesCount]; exact hj)
    rw [h1] at h2
    exact (Option.some.inj h2).symm
  have hx : Ssz.Proofs.Reference.CallSite.DecodeBounds.extra (Ssz.Contract.DecodeValue.D mc (topArgs m d ctx sl c 0))
      (Ssz.Contract.DecodeValue.nodeIndex mc (topArgs m d ctx sl c 0))
      (Ssz.Contract.DecodeValue.slotRef mc (topArgs m d ctx sl c 0)) = 0 := by
    unfold Ssz.Proofs.Reference.CallSite.DecodeBounds.extra
    rw [if_neg]
    intro ⟨h1, h2, _⟩
    rw [hnr] at h2
    rw [hsl] at h1
    unfold deSlot at h1
    rw [if_neg (by intro h; exact h h2)] at h1
    exact absurd h1 (by decide)
  have ts := Ssz.Proofs.Reference.CallSite.DecodeBounds.top_stack .x86_64 hl
  have f1 : Ssz.Proofs.Reference.CallSite.DecodeBounds.l2Frame .x86_64 = 128 := rfl
  have f2 : Ssz.Contract.L2.deserializeStack .x86_64 = 4000 := rfl
  unfold Ssz.X86_64.ssz_decode_value.boundW
  rw [hx]
  omega

set_option linter.constructorNameAsVariable false in
/-- The state after the call: registers (callee-saved kept), memory (the cursor words changed,
nothing else of the frame or off the stack), the `ctx.end` word, and the status as the verdict of
the walk with the cursor words. -/
structure AfterCall (r : Routine) (e : Env) (m : Bytes) (a : Args) (wr : Nat) (X : Address → Prop) (j : Nat)
    (w f : Cpu) : Prop where
  live : f.ms = none
  df : f.flags.df = false
  rip : f.rip = pcOf r e.link (j + 5)
  rsp : f.regs.get .rsp = SP e
  regs : ∀ g ∈ calleeSaved, f.regs.get g = w.regs.get g
  mm : Mm e m a wr X f.mem
  fin : f.mem.readSize .q (nv (a.scratch + 120)) = nv (startOf m a + countOf m a)
  same : ∀ p, ((e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat ∨ ¬stack e p) → ¬Within (curN e) 16 p →
    f.mem.read p = w.mem.read p
  ver : MVerdict (mwalk m a) (f.regs.get .rax).toNat (fun p => f.mem.read p) (curN e)

/-- The measurement call's exact callee run and admissible entry. -/
def MeasureCall (e : Env) (m : Bytes) (a : Args) (dc : Val) (w f : Cpu)
    (tr : List (Val × Instr)) : Prop :=
  ∃ B trace,
    tr = (w.rip, callI dc) :: trace ∧ B ≤ 3872 ∧
    Ssz.Contract.DecodeValue.entry (mcD dc w) (cargs m a e) ∧
    bmachine.admissible (cenvD e dc w B) (mcD dc w) (cargs m a e) ∧
    Exec (cenvD e dc w B) f (project (cenvD e dc w B) f trace)

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
set_option linter.constructorNameAsVariable false in
/-- Admission, decoder verdict and address permissions for the measurement call. -/
theorem measure_entry {X : Address → Prop} {j form : Nat}
    (S : DecSite r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a 0 X 0 j form w)
    (hform : form = (deSlot (descriptorAt m a.type) 0).form) :
    ∃ B, B = ssz_decode_value.boundW (mcD S.dc w) (cargs m a e) ∧ B ≤ 3872 ∧
      Ssz.Contract.DecodeValue.entry (mcD S.dc w) (cargs m a e) ∧
      bmachine.admissible (cenvD e S.dc w B) (mcD S.dc w) (cargs m a e) ∧
      (∀ status m'', Ssz.Contract.DecodeValue.result (mcD S.dc w) (cargs m a e) status m'' →
        MVerdict (mwalk m a) status m'' (curN e)) ∧
      (∀ p, Ssz.Contract.DecodeValue.readable (mcD S.dc w) (cargs m a e) p →
        readable m a p ∨ writable m a p ∨ Within (slN e) 32 p ∨ Within (curN e) 16 p ∨ code e.link p) ∧
      (∀ p, Ssz.Contract.DecodeValue.writable (mcD S.dc w) (cargs m a e) p → Within (curN e) 16 p) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have al := h.aligned
  have t := h.adm.valid.text
  have ze := zero_end
  have dsp := h.dsp
  have st := h.call_step_eq S w c
  have cN : curN e = (e.cpu.regs.get .rsp).toNat - 88 := rfl
  have sN : slN e = (e.cpu.regs.get .rsp).toNat - 120 := rfl
  have hs := h.topSetup S hb w c (Or.inl rfl) (by decide) hform (fun _ => by
    rw [Nat.zero_add, h.rootNode_eq]
    exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (rootAddr m a + 32))
  have cw := h.mc_ctx S hb w c
  have hwc : ctxWrite (mcD S.dc w) (a.scratch + 96) = 0 := by
    unfold ctxWrite
    exact u64_of_read _ _ _ (by omega) (by decide) (by
      rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact cw.write)
  obtain ⟨ent, res, rdb, wrb, bnd⟩ := calleeM hs hwc
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree h.desc_valid hs.desc
  have hzero : ctxZero (mcD S.dc w) (a.scratch + 96) = e.link.base.toNat + zeroHashesOffset := by
    unfold ctxZero
    exact u64_of_read _ _ _ (by omega) (by omega) (by
      rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact cw.zero)
  have hsha : ctxSha (mcD S.dc w) (a.scratch + 96) = a.scratch + 8 := by
    unfold ctxSha
    exact u64_of_read _ _ _ (by omega) (by omega) (by
      rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega]; exact cw.sha)
  obtain ⟨B, hBd⟩ : ∃ B, B = Ssz.X86_64.ssz_decode_value.boundW (mcD S.dc w) (cargs m a e) := ⟨_, rfl⟩
  have bnd' : Ssz.X86_64.ssz_decode_value.boundW (mcD S.dc w) (cargs m a e) ≤ 3872 := bnd
  -- the callee's readable and writable bytes, from the caller's
  have zc : ∀ p, Within (ctxZero (mcD S.dc w) (a.scratch + 96)) (65 * 32) p → code e.link p := by
    intro p hp
    rw [hzero] at hp
    unfold Within at hp
    left
    rw [BitVec.toNat_sub]
    have bl := e.link.base.isLt
    rw [show 2 ^ 64 - e.link.base.toNat + p.toNat = (p.toNat - e.link.base.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have rdOk : ∀ p, Ssz.Contract.DecodeValue.readable (mcD S.dc w) (cargs m a e) p →
      readable m a p ∨ writable m a p ∨ Within (slN e) 32 p ∨ Within (curN e) 16 p ∨ code e.link p := by
    intro p hp
    rcases rdb p hp with ⟨q | q | q | q⟩ | q | q | q
    · left; left; unfold descriptorBytes at q ⊢; rw [hS.size] at q; exact q
    · right; left; right; show Within a.scratch (scratchSize m a.scratch) p
      unfold Within at q ⊢; omega
    · right; left; right; show Within a.scratch (scratchSize m a.scratch) p
      rw [hsha] at q; unfold Within at q ⊢; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (zc p q))))
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr (Or.inl q)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl q)))
  have slotStack : ∀ p, Within (slN e) 32 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have curStack : ∀ p, Within (curN e) 16 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have g (q : GPR) (hq : q ≠ .rsp) : (cenvD e S.dc w B).cpu.regs.get q = w.regs.get q := by
    show (X86.step (callI S.dc) w).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
  have code_same : ∀ p, code e.link p → (X86.step (callI S.dc) w).mem.read p = e.cpu.mem.read p :=
    fun p hc => h.mc_code S w c p hc
  have B3872 : B ≤ 3872 := by rw [hBd]; exact bnd'
  have rspc := h.cenv_rsp S w c B
  have cs := h.cstack_sub S w c B3872
  have adm : Admissible Ssz.X86_64.ssz_decode_value.dv (Ssz.X86_64.ssz_decode_value.args (cargs m a e))
      (Ssz.Contract.DecodeValue.readable (mcD S.dc w) (cargs m a e))
      (Ssz.Contract.DecodeValue.writable (mcD S.dc w) (cargs m a e)) (cenvD e S.dc w B) (mcD S.dc w) := {
      valid := h.adm.valid
      loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
      live := by show (X86.step (callI S.dc) w).ms = none; rw [st]; exact c.live
      pc := by
        show (X86.step (callI S.dc) w).rip = _
        rw [st]; show pcOf Ssz.X86_64.ssz_decode_value.dv e.link 0 = _; unfold pcOf; rw [Nat.add_zero]; rfl
      memory := fun _ => rfl
      argCount := by simp [Ssz.X86_64.ssz_decode_value.args]
      argFit := by
        have rl : rootAddr m a < 2 ^ 64 := by omega
        intro x hx
        simp only [Ssz.X86_64.ssz_decode_value.args, cargs, topArgs, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with e1 | e1 | e1 | e1 <;> rw [e1] <;> omega
      argValues := by
        intro i hi
        match i, hi with
        | 0, _ => show (cenvD e S.dc w B).cpu.regs.get .rdi = nv (a.scratch + 96); rw [g _ (by decide), c.rdi]
        | 1, _ => show (cenvD e S.dc w B).cpu.regs.get .rsi = nv (rootAddr m a); rw [g _ (by decide), c.rsi]
        | 2, _ => show (cenvD e S.dc w B).cpu.regs.get .rdx = nv (slN e); rw [g _ (by decide), c.rdx]; rfl
        | 3, _ => show (cenvD e S.dc w B).cpu.regs.get .rcx = nv (curN e); rw [g _ (by decide), c.rcx]; rfl
      direction := by show (X86.step (callI S.dc) w).flags.df = false; rw [st]; exact c.df
      aligned := by rw [rspc, toNat_ofNat_lt (by omega)]; omega
      stackFits := by
        rw [rspc, toNat_ofNat_lt (by omega)]; show B ≤ _ ∧ _; omega
      returnCanonical := by
        show canonical ((X86.step (callI S.dc) w).mem.readSize .q ((X86.step (callI S.dc) w).regs.get .rsp)) = true
        rw [st]; simp only [Regs.get_set_same]; rw [load_store]
        exact pcOf_canonical r S.member e.link h.adm.valid _ S.lt
      stackApart := by
        intro p hp
        have cs' := cs p hp
        have pr := (h.cstack_iff S w c B3872 p).mp hp
        refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => ?_⟩
        · rcases rdOk p rd with q | q | q | q | q
          · exact h.readable_not_stack q cs'
          · exact h.writable_not_stack q cs'
          · unfold Within at q; omega
          · unfold Within at q; omega
          · exact h.code_not_stack q cs'
        · have := wrb p wr
          unfold Within at this; omega
      dataApart := fun p wr hc => h.code_not_stack hc (curStack p (wrb p wr))
      codePerm := h.adm.codePerm
      stackPerm := fun p hp => h.adm.stackPerm p (cs p hp)
      readPerm := fun p rd => by
        rcases rdOk p rd with q | q | q | q | q
        · exact h.adm.readPerm p q
        · exact (h.adm.writePerm p q).1
        · exact (h.adm.stackPerm p (slotStack p q)).1
        · exact (h.adm.stackPerm p (curStack p q)).1
        · exact (h.adm.codePerm p q).1
      writePerm := fun p hp => h.adm.stackPerm p (curStack p (wrb p hp)) }
  exact ⟨B, hBd, B3872, ent, decode_frame_admissible adm hBd, res, rdOk, wrb⟩

set_option maxHeartbeats 8000000 in
set_option linter.constructorNameAsVariable false in
/-- The measure call at `j` as a piece, and the state after it. -/
theorem call_run_observed {X : Address → Prop} {j form : Nat} {SB : Bytes → Ssz.Contract.DecodeValue.Args → Nat}
    (S : DecSite r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a 0 X 0 j form w)
    (hform : form = (deSlot (descriptorAt m a.type) 0).form)
    (hE : DecodeFrame SB) (hSB : ∀ m a, Ssz.X86_64.ssz_decode_value.rank m a ≤ 22 → SB m a ≤ 2 ^ (72 * 23)) :
    ∃ tr f k, k ≤ 2 ^ (72 * 23) ∧ SPiece e m a w f tr (1 + k) ∧ AfterCall r e m a 0 X j w f ∧
      MeasureCall e m a S.dc w f tr := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have dsp := h.dsp
  have st := h.call_step_eq S w c
  have cN : curN e = (e.cpu.regs.get .rsp).toNat - 88 := rfl
  have sN : slN e = (e.cpu.regs.get .rsp).toNat - 120 := rfl
  obtain ⟨B, hBd, B3872, ent, adm', res, rdOk, wrb⟩ := h.measure_entry S hb w c hform
  have rank22 : ssz_decode_value.rank (mcD S.dc w) (cargs m a e) ≤ 22 := by
    have size := ssz_decode_value.boundW_eq (mcD S.dc w) (cargs m a e)
    omega
  have slotStack : ∀ p, Within (slN e) 32 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have curStack : ∀ p, Within (curN e) 16 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have g (q : GPR) (hq : q ≠ .rsp) : (cenvD e S.dc w B).cpu.regs.get q = w.regs.get q := by
    show (X86.step (callI S.dc) w).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
  have rspc := h.cenv_rsp S w c B
  have cs := h.cstack_sub S w c B3872
  have eq := hE.at_entry (m := mcD S.dc w) (a := cargs m a e) ent
  have text0 : TextLoaded e.link w.mem := h.mm_text c.mm
  have fetched := fetch_listed r S.member e.link j (callI S.dc) S.l_call w c.rip c.live text0
  have ra : (cenvD e S.dc w B).cpu.mem.readSize .q ((cenvD e S.dc w B).cpu.regs.get .rsp) = pcOf r e.link (j + 5) := by
    show (X86.step (callI S.dc) w).mem.readSize .q ((X86.step (callI S.dc) w).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvD e S.dc w B).cpu.mem.readSize .q ((cenvD e S.dc w B).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ i, fetchLinked e.link t = some i → Crypto.X86_64.isReturn i = false := by
    intro t tr tt i fj
    have f2 := fetch_listed r S.member e.link (j + 5) S.nxt S.l_nxt {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; exact S.nr
  have sp128 : SP e - 8 = nv ((e.cpu.regs.get .rsp).toNat - 128) := by
    unfold SP; rw [← h.rsp_sub 120 (by omega), ← h.rsp_sub 128 (by omega)]; bv_omega
  have hR : ((cenvD e S.dc w B).cpu.regs.get .rsp).toNat + 8 + 128 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [rspc, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link w (callI S.dc) = some "ssz_decode_value" := by
    simp only [callName, callI]
    rw [c.rip, call_target S]; exact congrArg some (calleeName_dvd e.link h.adm.valid)
  obtain ⟨trace, f, run, P, hr, ex, G, Rt, fl', _ft⟩ := call_piece (N := 4000) (Al := Allowed e m a) (C := CallOk)
    (spec := bspec) (stepBound := SB) (r := ssz_decode_value.dv) (argsOf := ssz_decode_value.args)
    (boundOf := ssz_decode_value.boundW) (mc := mcD S.dc w) (a := cargs m a e)
    eq c.live fetched rfl (cenvD e S.dc w B) rfl rfl adm' notRet
    (by rw [callI, accessOf_call])
    (fun i hi => by
      rw [c.rsp, sp128, nv_add, toNat_ofNat_lt (by omega)]
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [c.rsp]; exact dsp)
    cs (le_of_eq hBd.symm)
    (depC_of hR (by rw [rspc, toNat_ofNat_lt (by omega)]; show B ≤ _; omega)
      (by show 128 + B ≤ 4000; omega) rm.2)
    (fun p hp ns => by
      show readable m a p ∨ writable m a p ∨ code e.link p
      rcases rdOk p hp with q | q | q | q | q
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · exact absurd (slotStack p q) ns
      · exact absurd (curStack p q) ns
      · exact Or.inr (Or.inr q))
    (fun p hp ns => absurd (curStack p (wrb p hp)) ns)
    (fun c' hc => by rw [hcn] at hc; cases hc; rfl)
    (fun c' hc => by simp [bspec, Ssz.Contract.DecodeValue.spec] at hc; exact hc)
  have gres := G.result
  rw [hr] at gres
  have hver := res _ _ gres
  have stepsle : trace.length ≤ 2 ^ (72 * 23) := by
    have := G.steps; rw [hr] at this
    exact Nat.le_trans this (hSB _ _ rank22)
  have after_eq : ∀ p, ¬Ssz.Contract.DecodeValue.writable (mcD S.dc w) (cargs m a e) p →
      ¬stack (cenvD e S.dc w B) p → f.mem.read p = mcD S.dc w p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have same : ∀ p, ((e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat ∨ ¬stack e p) → ¬Within (curN e) 16 p →
      f.mem.read p = w.mem.read p := by
    intro p hp nc
    have ns' : ¬stack (cenvD e S.dc w B) p := fun cs' => by
      rw [h.cstack_iff S w c B3872] at cs'
      rcases hp with hp | hp
      · omega
      · exact hp (cs p ((h.cstack_iff S w c B3872 p).mpr cs'))
    have nw : ¬Ssz.Contract.DecodeValue.writable (mcD S.dc w) (cargs m a e) p := fun q => nc (wrb p q)
    rw [after_eq p nw ns']
    have : p.toNat < (e.cpu.regs.get .rsp).toNat - 128 ∨ (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat := by
      rcases hp with hp | hp
      · exact Or.inr hp
      · have := (h.stack_iff p).not.mp hp; omega
    exact h.mc_eq S w c p this
  have nocur (p : Val) (ns : ¬stack e p) : ¬Within (curN e) 16 p := fun q => ns (curStack p q)
  refine ⟨_, f, trace.length, stepsle, P, ⟨fl', Rt.2.2.2, by rw [Rt.1, ra], ?_, ?_, ?_, ?_, same, ?_⟩, ?_⟩
  · rw [Rt.2.1, rspc]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 128 + 8 = _; omega)
  · intro q hq
    rw [Rt.2.2.1 q hq]
    have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    exact g q this
  · -- the memory facts
    refine ⟨c.mm.xw, c.mm.hX, fun p ns nx => ?_, fun p lo hi => ?_, ?_⟩
    · rw [same p (Or.inr ns) (nocur p ns)]; exact c.mm.keep p ns nx
    · rw [same p (Or.inl (by omega)) (by unfold Within; omega)]; exact c.mm.saved p lo hi
    · apply c.mm.ctx.transfer (by omega)
      intro p cb
      have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_w hb p cb) s'
      exact same p (Or.inr ns) (nocur p ns)
  · have o : a.scratch + 120 + 8 ≤ 2 ^ 64 := by omega
    rw [← c.words.fin]
    apply read_same _ o
    intro k hk
    have ns : ¬stack e (nv (a.scratch + 120 + k)) := fun s' =>
      h.writable_not_stack (h.scr_w _ (by omega) (by omega)) s'
    exact same _ (Or.inr ns) (nocur _ ns)
  · exact hver
  · exact ⟨B, trace, rfl, B3872, ent, adm', hr ▸ ex⟩

/-- The measurement call and its result, without exposing the callee trace. -/
theorem call_run {X : Address → Prop} {j form : Nat} {SB : Bytes → Ssz.Contract.DecodeValue.Args → Nat}
    (S : DecSite r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a 0 X 0 j form w)
    (hform : form = (deSlot (descriptorAt m a.type) 0).form)
    (hE : DecodeFrame SB) (hSB : ∀ m a, Ssz.X86_64.ssz_decode_value.rank m a ≤ 22 → SB m a ≤ 2 ^ (72 * 23)) :
    ∃ tr f k, k ≤ 2 ^ (72 * 23) ∧ SPiece e m a w f tr (1 + k) ∧ AfterCall r e m a 0 X j w f := by
  obtain ⟨tr, f, k, hk, P, after, _⟩ := h.call_run_observed S hb w c hform hE hSB
  exact ⟨tr, f, k, hk, P, after⟩

end Setup

end Ssz.X86_64.DeSer
