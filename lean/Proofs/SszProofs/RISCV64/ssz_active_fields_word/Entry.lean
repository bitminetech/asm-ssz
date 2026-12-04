import SszProofs.RISCV64.ssz_active_fields_word.Loop
import SszProofs.RISCV64.MachineL
import SszProofs.RISCV64.Footprint
import SszProofs.RISCV64.ContractBridge
import SszReference.Contract.ssz_active_fields_word

/-! The machine view of `ssz_active_fields_word` and the entry facts: from an admissible entry
that meets the contract's entry conditions, the loop's hypotheses `Hyp` hold, and the positions
the loop reads are the contract's `positions`. -/

namespace Ssz.RISCV64.ssz_active_fields_word

open Crypto.RISCV64
open Ssz.Contract.ActiveFieldsWord
open Ssz.Layout
open Ssz.RISCV64.Machine (Env)

local notation "ofN" => BitVec.ofNat 64

abbrev Bytes := Crypto.Baseline.Memory

/-- The contract's argument list. -/
def args (a : Args) : List Nat := [a.ctx, a.node, a.out]

/-- The RISC-V stack bound of the contract: a leaf without a frame. -/
def bound : Nat := 0

abbrev Adm (e : Env) (m : Bytes) (a : Args) : Prop :=
  MachineL.Admissible Image.ssz_active_fields_word (args a) bound (readable m a) (writable m a) e m

/-- The footprint check of one access. -/
abbrev Q (e : Env) (m : Bytes) (a : Args) : Access → Prop :=
  Footprint.Ok bound e (readable m a) (writable m a)

theorem readLE_lt' (m : Bytes) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have h := readLE_lt' m (a + 1) w
    have h2 : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64_lt (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 := by
  have := readLE_lt' m x 8
  unfold u64At; simpa using this

/-- A contract u64 is the 64-bit load at its address. -/
theorem read64_u64 {mem : Memory} {m : Bytes} (h : ∀ p, mem.read8 p = m p) (x : Nat) :
    mem.read64 (ofN x) = ofN (u64At m x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Ssz.RISCV64.ContractBridge.u64At_read64 m mem h x, Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem perm_some (mem : Crypto.RISCV64.Memory) (p : Crypto.RISCV64.Addr) (hc : mem.canRead p 1 = true) :
    (mem.perm p).isSome = true := by
  cases hp : mem.perm p with
  | none =>
    have : mem.allPerm (·.r) p 1 = true := (Bool.and_eq_true _ _).mp hc |>.1
    simp [Arm64.Memory.allPerm, hp] at this
  | some _ => rfl

/-- Every readable byte lies in the board's RAM window. -/
theorem ram_of_read {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) {p : Crypto.Baseline.Address}
    (h : readable m a p) : p.toNat < 0x100000000 := by
  have h1 := adm.readPerm p h
  have h2 := perm_some _ _ h1
  exact (adm.placed.ram p h2).2

/-! ## The entry -/

/-- The descriptor facts of the entry, in natural-number form. -/
structure DF (m : Bytes) (a : Args) (i : Nat) : Prop where
  dA : a.desc % 8 = 0
  dF : a.desc + (D m a).size ≤ 2 ^ 64
  noA : (D m a).nodesOffset % 8 = 0
  nodesEnd : (D m a).nodesOffset + 72 * (D m a).nodesCount ≤ (D m a).size
  foA : (D m a).fieldsOffset % 8 = 0
  fieldsEnd : (D m a).fieldsOffset + 32 * (D m a).fieldsCount ≤ (D m a).size
  hi : i < (D m a).nodesCount
  node : a.node = (D m a).nodeAddr i
  valid : (D m a).NodeValid i
  ctxA : a.ctx % 8 = 0
  ctxF : a.ctx + 64 ≤ 2 ^ 64
  fields : ctxFields m a.ctx = a.desc + (D m a).fieldsOffset
  outA : a.out % 8 = 0
  outF : a.out + 32 ≤ 2 ^ 64
  apC : a.out + 32 ≤ a.ctx ∨ a.ctx + 64 ≤ a.out
  apD : a.out + 32 ≤ a.desc ∨ a.desc + (D m a).size ≤ a.out

theorem dfacts {m : Bytes} {a : Args} (ent : entry m a) : ∃ i, DF m a i := by
  obtain ⟨⟨hv, hc⟩, ⟨i, hi, hn⟩, -, -, ⟨oA, oF⟩, apC, apD⟩ := ent
  obtain ⟨dA, dF, -, noA, h1, foA, h2, -, hN, -⟩ := hv
  obtain ⟨cA, cF, -, cFl, -⟩ := hc
  simp only [nodeStride, fieldStride] at h1 h2
  exact ⟨i, dA, dF, noA, by unfold D; omega, foA, by unfold D; omega, hi, hn, hN i hi, cA, cF, cFl, oA, oF, apC,
    apD⟩

theorem node_eq {m : Bytes} {a : Args} {i : Nat} (F : DF m a i) : (D m a).node? i = some (nodeAt m a.node) := by
  unfold Descriptor.node?; rw [if_pos F.hi, F.node]; rfl

/-- The container node: it has fields, and they lie in the field table. -/
theorem fields_of {m : Bytes} {a : Args} {i : Nat} (ent : entry m a) (F : DF m a i) :
    0 < (nodeAt m a.node).length ∧ (nodeAt m a.node).element + (nodeAt m a.node).length ≤ (D m a).fieldsCount := by
  have hk : (nodeAt m a.node).kind = kindContainer := ent.2.2.1
  exact F.valid.container_fields (node_eq F) hk

/-- The descriptor lies in the RAM window. -/
theorem desc_ram {e : Env} {m : Bytes} {a : Args} {i : Nat} (adm : Adm e m a) (F : DF m a i) :
    a.desc + (D m a).size ≤ 0x100000000 := by
  have hs : 0 < (D m a).size := by have := F.nodesEnd; have := F.hi; omega
  have hx : a.desc + (D m a).size - 1 < 2 ^ 64 := by have := F.dF; omega
  have hr : readable m a (ofN (a.desc + (D m a).size - 1)) := by
    right
    show a.desc ≤ (ofN (a.desc + (D m a).size - 1)).toNat ∧
      (ofN (a.desc + (D m a).size - 1)).toNat < a.desc + (D m a).size
    rw [toNat_ofN hx]; omega
  have := ram_of_read adm hr
  rw [toNat_ofN hx] at this
  omega

theorem ofN_addL (x k : Nat) (c : Addr) (hc : c = ofN k) : ofN x + c = ofN (x + k) := by
  subst hc; exact ofN_add x k

/-- A u64 inside the descriptor lies apart from `out`; its bytes are readable. -/
theorem word_hyp {e : Env} {m : Bytes} {a : Args} {i : Nat} (adm : Adm e m a) (F : DF m a i) {x : Nat} {c : Addr}
    (hc : c = ofN x) (hlo : a.desc ≤ x) (hhi : x + 8 ≤ a.desc + (D m a).size) (hal : x % 8 = 0) :
    c.toNat % 8 = 0 ∧ e.cpu.mem.canRead c 8 = true ∧
      ∀ j, j < 8 → ∀ k, k < 32 → c + ofN j ≠ (ofN (a.out + k) : Addr) := by
  have hr := desc_ram adm F
  have hx : x < 2 ^ 64 := by omega
  subst hc
  refine ⟨by rw [toNat_ofN hx]; exact hal, ?_, ?_⟩
  · apply Ssz.RISCV64.Mem.canRead_from
    intro j hj
    rw [ofN_add]
    refine adm.readPerm _ (Or.inr ?_)
    show a.desc ≤ (ofN (x + j)).toNat ∧ (ofN (x + j)).toNat < a.desc + (D m a).size
    rw [toNat_ofN (by omega)]; omega
  · intro j hj k hk h
    rw [ofN_add] at h
    have := ofN_inj (by omega) (by have := F.outF; omega) h
    rcases F.apD with h1 | h1 <;> omega

/-- The same for a word of the `Ctx`. -/
theorem word_ctx {e : Env} {m : Bytes} {a : Args} {i : Nat} (adm : Adm e m a) (F : DF m a i) {c : Addr}
    (hc : c = ofN (a.ctx + 8)) :
    c.toNat % 8 = 0 ∧ e.cpu.mem.canRead c 8 = true ∧
      ∀ j, j < 8 → ∀ k, k < 32 → c + ofN j ≠ (ofN (a.out + k) : Addr) := by
  have hx : a.ctx + 8 < 2 ^ 64 := by have := F.ctxF; omega
  subst hc
  refine ⟨by rw [toNat_ofN hx]; have := F.ctxA; omega, ?_, ?_⟩
  · apply Ssz.RISCV64.Mem.canRead_from
    intro j hj
    rw [ofN_add]
    refine adm.readPerm _ (Or.inl ?_)
    show a.ctx + 8 ≤ (ofN (a.ctx + 8 + j)).toNat ∧ (ofN (a.ctx + 8 + j)).toNat < a.ctx + 8 + 8
    rw [toNat_ofN (by have := F.ctxF; omega)]; omega
  · intro j hj k hk h
    rw [ofN_add] at h
    have := ofN_inj (by have := F.ctxF; omega) (by have := F.outF; omega) h
    rcases F.apC with h1 | h1 <;> omega

/-- A byte of `out` is writable and readable. -/
theorem out_byte {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) {x : Nat} (hlo : a.out ≤ x) (hhi : x < a.out + 32)
    (hf : x < 2 ^ 64) : e.cpu.mem.canRead (ofN x) 1 = true ∧ e.cpu.mem.canWrite (ofN x) 1 = true := by
  have hw : writable m a (ofN x) := by
    show a.out ≤ (ofN x).toNat ∧ (ofN x).toNat < a.out + 32
    rw [toNat_ofN hf]; omega
  exact adm.writePerm _ hw

/-- A word of `out` can be written. -/
theorem out_word {e : Env} {m : Bytes} {a : Args} {i : Nat} (adm : Adm e m a) (F : DF m a i) {x : Nat} {c : Addr}
    (hc : c = ofN x) (hlo : a.out ≤ x) (hhi : x + 8 ≤ a.out + 32) : e.cpu.mem.canWrite c 8 = true := by
  have hf : a.out + 32 ≤ 2 ^ 64 := F.outF
  subst hc
  apply Ssz.RISCV64.Mem.canWrite_from
  intro j hj
  rw [ofN_add]
  exact (out_byte adm (by omega) (by omega) (by omega)).2

/-! ## The loaded words -/

section
variable {e : Env} {m : Bytes} {a : Args} {i : Nat}

theorem vals (adm : Adm e m a) :
    elemW e.cpu.mem a.node = ofN (nodeAt m a.node).element ∧ lenW e.cpu.mem a.node = ofN (nodeAt m a.node).length ∧
      fldsW e.cpu.mem a.ctx = ofN (ctxFields m a.ctx) := by
  have hm := adm.memory
  refine ⟨?_, ?_, ?_⟩
  · unfold elemW; rw [show ofN a.node + 0x10 = ofN (a.node + 16) from ofN_addL _ _ _ rfl]; exact read64_u64 hm _
  · unfold lenW; rw [show ofN a.node + 0x8 = ofN (a.node + 8) from ofN_addL _ _ _ rfl]; exact read64_u64 hm _
  · unfold fldsW; rw [show ofN a.ctx + 0x8 = ofN (a.ctx + 8) from ofN_addL _ _ _ rfl]; exact read64_u64 hm _

theorem Bw_eq (adm : Adm e m a) :
    Bw e.cpu.mem a.ctx a.node = ofN (32 * (nodeAt m a.node).element + ctxFields m a.ctx) := by
  obtain ⟨h1, -, h3⟩ := vals adm
  unfold Bw
  rw [h1, h3, show (5 : BitVec 6).toNat = 5 from rfl, shl_ofN (nodeAt m a.node).element 5 (u64_lt m (a.node + 16)), ofN_add]
  generalize (nodeAt m a.node).element = E
  generalize ctxFields m a.ctx = F
  congr 1; omega

theorem nrec_eq (adm : Adm e m a) : nrec e.cpu.mem a.node = (nodeAt m a.node).length := by
  obtain ⟨-, h2, -⟩ := vals adm
  unfold nrec; rw [h2]; exact toNat_ofN (x := (nodeAt m a.node).length) (u64_lt m (a.node + 8))

end

/-! ## The positions -/

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := mapM_some f g l (fun y hy => h y (by simp [hy]))
    simp [List.mapM_cons, h1, h2]

section
variable {e : Env} {m : Bytes} {a : Args} {i : Nat}

theorem shr8_toNat (f : Nat) (hf : f < 2 ^ 64) : (ofN f >>> (8 : BitVec 6).toNat).toNat = f / 256 := by
  rw [BitVec.toNat_ushiftRight, toNat_ofN hf, Nat.shiftRight_eq_div_pow]
  rfl

theorem ofN_add18 (x : Nat) : ofN x + 0x18 = ofN (x + 24) := ofN_add x 24

/-- The `flags` word of record `k` as the code loads it, and its position. -/
theorem posOf_eq (adm : Adm e m a) (F : DF m a i) {k : Nat} :
    posOf e.cpu.mem a.ctx a.node k =
      u64At m (a.desc + (D m a).fieldsOffset + 32 * ((nodeAt m a.node).element + k) + 24) / 256 := by
  have hBw := Bw_eq adm
  have hm := adm.memory
  have hfl := F.fields
  unfold posOf flagsAt
  rw [hBw, ofN_add, ofN_add18, read64_u64 hm, shr8_toNat _ (u64_lt m _)]
  have : 32 * (nodeAt m a.node).element + ctxFields m a.ctx + 32 * k + 24 =
      a.desc + (D m a).fieldsOffset + 32 * ((nodeAt m a.node).element + k) + 24 := by omega
  rw [this]

theorem fieldsOf_eq (F : DF m a i)
    (hend : (nodeAt m a.node).element + (nodeAt m a.node).length ≤ (D m a).fieldsCount) :
    (D m a).fieldsOf (nodeAt m a.node) =
      some ((List.range (nodeAt m a.node).length).map fun k =>
        fieldAt (D m a).mem ((D m a).fieldAddr ((nodeAt m a.node).element + k))) :=
  mapM_some _ _ _ fun k hk => by
    have hk' := List.mem_range.mp hk
    unfold Descriptor.field?; rw [if_pos (by omega)]

/-- The positions the loop reads are the contract's. -/
theorem plist_eq (ent : entry m a) (adm : Adm e m a) (F : DF m a i) :
    plist e.cpu.mem a.ctx a.node = positions m a := by
  obtain ⟨hlen, hend⟩ := fields_of ent F
  have hn := nrec_eq adm
  unfold plist positions Descriptor.positionsOf
  rw [hn, fieldsOf_eq F hend]
  simp only [Option.getD_some, List.map_map]
  apply List.map_congr_left
  intro k hk
  rw [posOf_eq adm F]
  simp only [Function.comp, TypeField.position, fieldAt, Descriptor.fieldAddr, fieldStride, fieldPositionShift]
  show _ = u64At m (_ + 24) / 2 ^ 8
  rfl

end

/-! ## The hypotheses of the loop -/

theorem hyp_of {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    Hyp e.cpu.mem a.ctx a.node a.out := by
  obtain ⟨i, F⟩ := dfacts ent
  obtain ⟨hlen, hend⟩ := fields_of ent F
  have hr := desc_ram adm F
  have hBw := Bw_eq adm
  have hn := nrec_eq adm
  have hfl := F.fields
  have hnd : a.node = a.desc + (D m a).nodesOffset + 72 * i := by rw [F.node]; rfl
  have hk : (nodeAt m a.node).kind = kindContainer := ent.2.2.1
  have hs : (nodeAt m a.node).chunks = chunksSpine := ent.2.2.2.1
  have dA := F.dA
  have noA := F.noA
  have foA := F.foA
  have nodesEnd := F.nodesEnd
  have fieldsEnd := F.fieldsEnd
  have hi := F.hi
  have outF := F.outF
  have hfit : 32 * (nodeAt m a.node).element + ctxFields m a.ctx + 32 * (nodeAt m a.node).length < 2 ^ 64 := by
    omega
  have flh : ∀ k, k < (nodeAt m a.node).length →
      ((Bw e.cpu.mem a.ctx a.node + ofN (32 * k) + 0x18).toNat % 8 = 0 ∧
        e.cpu.mem.canRead (Bw e.cpu.mem a.ctx a.node + ofN (32 * k) + 0x18) 8 = true ∧
        ∀ j, j < 8 → ∀ k', k' < 32 →
          Bw e.cpu.mem a.ctx a.node + ofN (32 * k) + 0x18 + ofN j ≠ (ofN (a.out + k') : Addr)) := by
    intro k hk'
    refine word_hyp adm F (x := 32 * (nodeAt m a.node).element + ctxFields m a.ctx + 32 * k + 24) ?_ ?_ ?_ ?_
    · rw [hBw, ofN_add, ofN_add18]
    · omega
    · omega
    · omega
  obtain ⟨fs, hfs⟩ : ∃ fs, (D m a).fieldsOf (nodeAt m a.node) = some fs := ⟨_, fieldsOf_eq F hend⟩
  refine ⟨F.outA, F.outF, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact out_word adm F (ofN_addL a.out 0 0x0 rfl) (by omega) (by omega)
  · exact out_word adm F (ofN_addL a.out 8 0x8 rfl) (by omega) (by omega)
  · exact out_word adm F (ofN_addL a.out 16 0x10 rfl) (by omega) (by omega)
  · exact out_word adm F (ofN_addL a.out 24 0x18 rfl) (by omega) (by omega)
  · intro b hb
    rw [add0]
    exact (out_byte adm (by omega) (by omega) (by omega)).2
  · intro b hb
    rw [add0]
    exact (out_byte adm (by omega) (by omega) (by omega)).1
  · exact word_hyp adm F (x := a.node + 16) (ofN_addL a.node 16 0x10 rfl) (by omega) (by omega) (by omega)
  · exact word_hyp adm F (x := a.node + 8) (ofN_addL a.node 8 0x8 rfl) (by omega) (by omega) (by omega)
  · exact word_ctx adm F (ofN_addL a.ctx 8 0x8 rfl)
  · rw [hBw, hn, toNat_ofN (by omega)]; omega
  · intro k hk'; rw [hn] at hk'; exact (flh k hk').1
  · intro k hk'; rw [hn] at hk'; exact (flh k hk').2.1
  · intro k hk'; rw [hn] at hk'; exact (flh k hk').2.2
  · intro k hk'
    rw [hn] at hk'
    have hpl := plist_eq ent adm F
    have hmem : posOf e.cpu.mem a.ctx a.node k ∈ positions m a := by
      rw [← hpl]; unfold plist
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by rw [hn]; exact hk'), rfl⟩
    have hv := F.valid.positions (node_eq F) hk hs hfs
    have hpos : positions m a = fs.map TypeField.position := by
      unfold positions Descriptor.positionsOf; rw [hfs]; rfl
    rw [hpos] at hmem
    exact hv.2 _ hmem

end Ssz.RISCV64.ssz_active_fields_word
