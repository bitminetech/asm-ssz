import SszProofs.X86_64.ssz_decode_value.PathF1
import SszProofs.X86_64.ssz_value_level.Steps
import SszProofs.X86_64.ssz_child_level.Steps
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps
import SszProofs.X86_64.ssz_get_generalized_index.Steps
import SszProofs.X86_64.MerkleSteps

/-! Group (f) on x86-64: the machine tools of the container passes.

- `LocF d`: the frame words the passes use: the child slot (0, 8, 0x10, 0x18) and the locals
  0x48 to 0x68. `FSt e m a u V st`: `Core`, `CurAt st` and the words of those locals as `V`.
- `Setup.pf_op` (registers and flags), `Setup.pf_stLoc` (a store to such a local),
  `Setup.pf_stCur` (the store of `cursor.pos`): one instruction, the facts of every label kept.
- the step and access lemmas of the forms the passes use that no other file has
  (`movLoadD_step`, `testMI_step`, `addMI_step`, `subRM_step`). -/
namespace Ssz.X86_64.ssz_decode_value.PF
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000

/-! ## Step and access lemmas -/

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem movLoadD_step (dst base : GPR) (disp : Val) (len : Nat) :
    X86.step ⟨.mov .d (.reg dst) (.mem {base := some base, disp := disp}), len⟩ s = {s with
      regs := s.regs.set dst (s.mem.readSize .d (s.regs.get base + disp) &&& Size.d.mask),
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc, Op.lockIllegal]

theorem testMI_step (b : GPR) (d imm : Val) (len : Nat) :
    X86.step ⟨.bin .test .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .q (s.mem.readSize .q (s.regs.get b + d) &&& imm) (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q, Cpu.undefBit]

theorem addMI_step (b : GPR) (d imm : Val) (len : Nat) :
    X86.step ⟨.bin .add .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.add .q (s.mem.readSize .q (s.regs.get b + d)) imm s.flags,
      mem := s.mem.writeSize .q (s.regs.get b + d) (s.mem.readSize .q (s.regs.get b + d) + imm)} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, wellFormed2, Operand.isMem, Ea.addr,
    Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q,
    Flags.addResult]

theorem subRM_step (a b : GPR) (d : Val) (len : Nat) :
    X86.step ⟨.bin .sub .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a - s.mem.readSize .q (s.regs.get b + d)), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get a) (s.mem.readSize .q (s.regs.get b + d)) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, Flags.subResult, and_mask_q]

end

theorem accessOf_loadD (s : Cpu) (len : Nat) (dst base : GPR) (disp : Val) :
    accessOf ⟨.mov .d (.reg dst) (.mem {base := some base, disp := disp}), len⟩ s =
      [⟨false, s.regs.get base + disp, 4⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_testMI (s : Cpu) (len : Nat) (b : GPR) (d imm : Val) :
    accessOf ⟨.bin .test .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_addMI (s : Cpu) (len : Nat) (b : GPR) (d imm : Val) :
    accessOf ⟨.bin .add .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩, ⟨true, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes]

theorem accessOf_binRM (s : Cpu) (len : Nat) (k : BinKind) (a b : GPR) (d : Val) :
    accessOf ⟨.bin k .q (.reg a) (.mem {base := some b, disp := d}), len⟩ s = [⟨false, s.regs.get b + d, 8⟩] := by
  cases k <;> simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
    Size.bytes]

/-! ## Branch conditions -/

theorem b_sub (a b : Val) (f : Flags) : Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp only [Cc.eval, ssz_value_level.sub_cf]

theorem ae_sub (a b : Val) (f : Flags) : Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp only [Cc.eval, ssz_value_level.sub_cf]
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

/-! ## The state of the passes -/

/-- The frame words the container passes use. -/
abbrev LocF (d : Nat) : Prop :=
  d = 0 ∨ d = 8 ∨ d = 0x10 ∨ d = 0x18 ∨ d = 0x48 ∨ d = 0x50 ∨ d = 0x58 ∨ d = 0x60 ∨ d = 0x68

theorem safe_nil {e : Env} {m : Bytes} {a : Args} {u : Cpu} {i : Instr} (h : accessOf i u = []) :
    SafeAcc e (Allowed m a) (accessOf i u) := by rw [h]; exact safeAcc_nil _ _

/-- A register the passes never write. -/
abbrev NotKeep (g : GPR) : Prop := g ≠ .rsp ∧ g ≠ .r13 ∧ g ≠ .rbx ∧ g ≠ .r12


/-- Local `d` set to `w`. -/
def upd (V : Nat → Val) (d : Nat) (w : Val) : Nat → Val := fun d' => if d' = d then w else V d'

theorem upd_same (V : Nat → Val) (d : Nat) (w : Val) : upd V d w d = w := by simp [upd]

theorem upd_ne (V : Nat → Val) (d : Nat) (w : Val) {d' : Nat} (h : d' ≠ d) : upd V d w d' = V d' := by
  simp [upd, h]

/-- A state of the passes: the facts of every label, the cursor words, the frame words `V`. -/
structure FSt (e : Env) (m : Bytes) (a : Args) (u : Cpu) (V : Nat → Val) (st : DState) : Prop where
  core : Core e m a u
  cur : CurAt e m a u st
  loc : ∀ d, LocF d → u.mem.readSize .q (nv (rE e - 168 + d)) = V d

theorem locF_apart {d d' : Nat} (h : LocF d) (h' : LocF d') (ne : d' ≠ d) : d' + 8 ≤ d ∨ d + 8 ≤ d' := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem locF_core {d c : Nat} (h : LocF d) (hc : c = 0x20 ∨ c = 0x28 ∨ c = 0x30 ∨ c = 0x38 ∨ c = 0x40) :
    c + 8 ≤ d ∨ d + 8 ≤ c := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega

theorem locF_frame {d : Nat} (h : LocF d) : d + 8 ≤ 0x20 ∨ 0x48 ≤ d ∧ d + 8 ≤ 0x78 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem rk {R : Regs} {d : GPR} {x : Val} (hd : NotKeep d) :
    ∀ r, (r = .rsp ∨ r = .r13 ∨ r = .rbx ∨ r = .r12) → (R.set d x).get r = R.get r := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  rintro r (rfl | rfl | rfl | rfl)
  · exact Regs.get_set_ne _ _ _ _ h1
  · exact Regs.get_set_ne _ _ _ _ h2
  · exact Regs.get_set_ne _ _ _ _ h3
  · exact Regs.get_set_ne _ _ _ _ h4

theorem rk_other {R : Regs} {d : GPR} {x : Val} {g : GPR} (hg : g ≠ d) : (R.set d x).get g = R.get g :=
  Regs.get_set_ne _ _ _ _ (Ne.symm hg)

end Ssz.X86_64.ssz_decode_value.PF

namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000

/-- Registers and flags: the state of the passes survives a step that changes only these. -/
theorem PF.FSt.fin {e : Env} {m : Bytes} {a : Args} {u s1 : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st)
    {tr : List (Val × Instr)} {n : Nat} (p : DPiece e m a u s1 tr n)
    (hm : s1.mem = u.mem) (live : s1.ms = none)
    (g : ∀ r, (r = .rsp ∨ r = .r13 ∨ r = .rbx ∨ r = .r12) → s1.regs.get r = u.regs.get r) :
    FSt e m a s1 V st :=
  ⟨Core.same hs.core hm live (by rw [p.run.df]; exact hs.core.fr.df) (g _ (Or.inl rfl))
    (g _ (Or.inr (Or.inl rfl))) (g _ (Or.inr (Or.inr (Or.inl rfl)))) (g _ (Or.inr (Or.inr (Or.inr rfl)))),
   CurAt.same hs.cur hm, fun d hd => by rw [hm]; exact hs.loc d hd⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem pf_piece {u : Cpu} (hc : Core e m a u) {j : Nat} {i : Instr} (hl : listed dv j [i] = true)
    (pc : u.rip = pcOf dv e.link j) (hr : Crypto.X86_64.isReturn i = false) (hcl : isCall i = false)
    (safe : SafeAcc e (Allowed m a) (accessOf i u)) :
    DPiece e m a u (X86.step i u) [(u.rip, i)] 1 :=
  one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i hl u pc hc.fr.live hc.fr.text hr hcl
    safe (by rw [hc.fr.rsp]; exact h.dsp)

theorem pf_addr {u : Cpu} (hc : Core e m a u) (d : Nat) :
    u.regs.get .rsp + BitVec.ofNat 64 d = nv (rE e - 168 + d) := by
  rw [hc.fr.rsp]; exact h.sp_add d

/-- A word of the frame (`d + 8 ≤ 168`) is stack bytes. -/
theorem pf_safeLoc {u : Cpu} (hc : Core e m a u) (d : Nat) (hd : d + 8 ≤ 168) (w : Bool) :
    ∀ k < 8, stack e (nv (rE e - 168 + d) + BitVec.ofNat 64 k) ∨ Allowed m a w (nv (rE e - 168 + d) + BitVec.ofNat 64 k) := by
  intro k hk
  left
  rw [← h.sp_add d]
  exact h.stack_local d hd k hk

theorem pf_safe_of {u : Cpu} {i : Instr} {ad : Val} {n : Nat} {w : Bool} (hacc : accessOf i u = [⟨w, ad, n⟩])
    (hs : ∀ k < n, stack e (ad + BitVec.ofNat 64 k) ∨ Allowed m a w (ad + BitVec.ofNat 64 k)) :
    SafeAcc e (Allowed m a) (accessOf i u) := by
  rw [hacc]
  intro acc hacc' j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc'
  subst hacc'
  rcases hs j hj with s | l
  · exact Or.inl s
  · exact Or.inr (Or.inr l)

/-- One instruction that changes registers and flags only. -/
theorem pf_op {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st) {j len : Nat} {i : Instr}
    {R : Regs} {F : Flags} {O : Oracle}
    (hl : listed dv j [i] = true) (pc : u.rip = pcOf dv e.link j) (hr : Crypto.X86_64.isReturn i = false)
    (hc : isCall i = false) (acc : SafeAcc e (Allowed m a) (accessOf i u))
    (L : X86.step i u = {u with regs := R, flags := F, oracle := O, rip := u.rip + BitVec.ofNat 64 len})
    (g : ∀ r, (r = .rsp ∨ r = .r13 ∨ r = .rbx ∨ r = .r12) → R.get r = u.regs.get r) :
    ∃ tr s1, DPiece e m a u s1 tr 1 ∧ FSt e m a s1 V st ∧ s1.rip = pcOf dv e.link (j + len) ∧
      s1.regs = R ∧ s1.flags = F ∧ s1.mem = u.mem := by
  have p := h.pf_piece hs.core hl pc hr hc acc
  rw [L] at p
  refine ⟨_, _, p, hs.fin p rfl hs.core.fr.live g, ?_, rfl, rfl, rfl⟩
  show u.rip + _ = _
  rw [pc, pcOf_next]

/-- One store to a frame word `d` of `LocF`. -/
theorem pf_stLoc (rs : RegionOffStack e m a) {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st)
    {j len d : Nat} (hd : LocF d) {i : Instr} {w : Val} {F : Flags} {O : Oracle}
    (hl : listed dv j [i] = true) (pc : u.rip = pcOf dv e.link j) (hr : Crypto.X86_64.isReturn i = false)
    (hc : isCall i = false) (acc : SafeAcc e (Allowed m a) (accessOf i u))
    (L : X86.step i u = {u with mem := u.mem.writeSize .q (nv (rE e - 168 + d)) w, flags := F, oracle := O, rip := u.rip + BitVec.ofNat 64 len}) :
    ∃ tr s1, DPiece e m a u s1 tr 1 ∧ FSt e m a s1 (fun d' => if d' = d then w else V d') st ∧
      s1.rip = pcOf dv e.link (j + len) ∧ s1.regs = u.regs ∧ s1.flags = F ∧
      s1.mem = u.mem.writeSize .q (nv (rE e - 168 + d)) w := by
  have p := h.pf_piece hs.core hl pc hr hc acc
  rw [L] at p
  have hdr := locF_frame hd
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have F := h.frame_store d hdr w (v := {u with mem := u.mem.writeSize .q (nv (rE e - 168 + d)) w, flags := F, oracle := O, rip := u.rip + BitVec.ofNat 64 len}) rfl
  refine ⟨_, _, p, ⟨?_, ?_, ?_⟩, ?_, rfl, rfl, rfl⟩
  · refine h.core_keep hs.core hs.core.fr.live (by rw [p.run.df]; exact hs.core.fr.df) rfl rfl rfl rfl ?_ ?_ ?_
    · show TextLoaded e.link (u.mem.writeSize .q (nv (rE e - 168 + d)) w)
      exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr hs.core.fr.text
    · intro c hc'
      show (u.mem.writeSize .q (nv (rE e - 168 + d)) w).readSize .q (nv (rE e - 168 + c)) = _
      rw [F.2.1 c (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega) (locF_core hd hc')]
    · intro q hq _; exact F.2.2.2 q hq
  · exact h.curAt_stack rs hs.cur (fun q ns => F.1 q ns)
  · intro d' hd'
    show (u.mem.writeSize .q (nv (rE e - 168 + d)) w).readSize .q (nv (rE e - 168 + d')) = _
    by_cases hdd : d' = d
    · subst hdd; simp only [if_true]; exact F.2.2.1
    · simp only [if_neg hdd]
      have ap := locF_apart hd hd' hdd
      rw [F.2.1 d' (by rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) ap]
      exact hs.loc d' hd'
  · show u.rip + _ = _
    rw [pc, pcOf_next]


/-- `mov d(%rsp), dst`: a load of a frame word. -/
theorem pf_ldL {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st) {j len d : Nat} (hd : LocF d)
    {dst : GPR} (hdn : NotKeep dst)
    (hl : listed dv j [⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ tr s1, DPiece e m a u s1 tr 1 ∧ FSt e m a s1 V st ∧ s1.rip = pcOf dv e.link (j + len) ∧
      s1.regs.get dst = V d ∧ (∀ g, g ≠ dst → s1.regs.get g = u.regs.get g) ∧ s1.flags = u.flags ∧
      s1.mem = u.mem := by
  have ha := h.pf_addr hs.core d
  have hd8 : d + 8 ≤ 168 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨tr, s1, p, F, rp, rg, fl, mm⟩ := h.pf_op hs hl pc rfl rfl
    (h.pf_safe_of (accessOf_load u len dst .rsp (BitVec.ofNat 64 d))
      (fun k hk => by rw [ha]; exact h.pf_safeLoc hs.core d hd8 false k hk))
    (movLoad_step u hs.core.fr.live dst .rsp (BitVec.ofNat 64 d) len) (rk (R := u.regs) hdn)
  refine ⟨tr, s1, p, F, rp, ?_, fun g hg => by rw [rg]; exact rk_other hg, fl, mm⟩
  rw [rg, Regs.get_set_same, ha]; exact hs.loc d hd

/-- `mov src, d(%rsp)`: a store of a register to a frame word. -/
theorem pf_stR (rs : RegionOffStack e m a) {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st)
    {j len d : Nat} (hd : LocF d) {src : GPR}
    (hl : listed dv j [⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}) (.reg src), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ tr s1, DPiece e m a u s1 tr 1 ∧ FSt e m a s1 (upd V d (u.regs.get src)) st ∧
      s1.rip = pcOf dv e.link (j + len) ∧ s1.regs = u.regs ∧ s1.flags = u.flags ∧
      s1.mem = u.mem.writeSize .q (nv (rE e - 168 + d)) (u.regs.get src) := by
  have ha := h.pf_addr hs.core d
  have hd8 : d + 8 ≤ 168 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact h.pf_stLoc rs hs hd hl pc rfl rfl
    (h.pf_safe_of (accessOf_store u len .rsp src (BitVec.ofNat 64 d))
      (fun k hk => by rw [ha]; exact h.pf_safeLoc hs.core d hd8 true k hk))
    (by rw [movStore_step u hs.core.fr.live src .rsp (BitVec.ofNat 64 d) len, ha])

/-- `movq $imm, d(%rsp)`: a store of an immediate to a frame word. -/
theorem pf_stI (rs : RegionOffStack e m a) {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st)
    {j len d : Nat} (hd : LocF d) {w : Val}
    (hl : listed dv j [⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}) (.imm w), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ tr s1, DPiece e m a u s1 tr 1 ∧ FSt e m a s1 (upd V d w) st ∧
      s1.rip = pcOf dv e.link (j + len) ∧ s1.regs = u.regs ∧ s1.flags = u.flags ∧
      s1.mem = u.mem.writeSize .q (nv (rE e - 168 + d)) w := by
  have ha := h.pf_addr hs.core d
  have hd8 : d + 8 ≤ 168 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact h.pf_stLoc rs hs hd hl pc rfl rfl
    (h.pf_safe_of (accessOf_stImm u len .rsp (BitVec.ofNat 64 d) w)
      (fun k hk => by rw [ha]; exact h.pf_safeLoc hs.core d hd8 true k hk))
    (by rw [stImm_step u hs.core.fr.live .rsp (BitVec.ofNat 64 d) w len, ha])

/-- `addq $imm, d(%rsp)`: a read-modify-write of a frame word. -/
theorem pf_addL (rs : RegionOffStack e m a) {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st)
    {j len d : Nat} (hd : LocF d) {w : Val}
    (hl : listed dv j [⟨.bin .add .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}) (.imm w), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ tr s1, DPiece e m a u s1 tr 1 ∧ FSt e m a s1 (upd V d (V d + w)) st ∧
      s1.rip = pcOf dv e.link (j + len) ∧ s1.regs = u.regs ∧ s1.flags = Flags.add .q (V d) w u.flags ∧
      s1.mem = u.mem.writeSize .q (nv (rE e - 168 + d)) (V d + w) := by
  have ha := h.pf_addr hs.core d
  have hd8 : d + 8 ≤ 168 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hv := hs.loc d hd
  refine h.pf_stLoc (O := u.oracle) rs hs hd hl pc rfl rfl ?_ ?_
  · rw [accessOf_addMI]
    intro acc hacc k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;>
    · left
      show stack e (u.regs.get .rsp + BitVec.ofNat 64 d + BitVec.ofNat 64 k)
      rw [hs.core.fr.rsp]; exact h.stack_local d hd8 k hk
  · rw [addMI_step u hs.core.fr.live .rsp (BitVec.ofNat 64 d) w len, ha, hv]

end Setup

end Ssz.X86_64.ssz_decode_value
