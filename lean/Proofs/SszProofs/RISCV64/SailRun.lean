import SszProofs.RISCV64.SailRunBase
import Models.RISCV64SailWindow

/-! A whole symbolic run of the linked image is a whole Sail run.

`sailCall` is the pinned Sail hart loop: fetch, decode and retire through
`stepSsz` (asm-crypto's scalar step plus `divu` and `remu`), counting call
depth from the decoded instruction (`jal ra` enters a call, a return leaves
one), until the return at depth zero.

`sail_of_runCall` is the one theorem every function proof uses: if the
symbolic evaluator `runCall` finishes from a state whose memory holds the placed
image, then `sailCall` with the same fuel and depth finishes on every Sail
machine that agrees with that state on a scalar board, and the final Sail
state agrees with the final symbolic state. -/

noncomputable section

namespace Ssz.RISCV64.SailRun

open Crypto.RISCV64 Crypto.RISCV64.SailPort Ssz.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Ssz.RISCV64 (Op Routine linked localAt routineBase shaBase Loaded Kind nextDepth sszInstruction
  SszDecodeAt runCall runWith)
open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct)

/-! ## The Sail loop -/

/-- What a decoded Sail instruction does to the call depth. -/
def sailKind (ast : instruction) : Kind :=
  match ast with
  | .Make_instruction_J (.JAL (_, .Regidx r)) => if r.toNat = 1 then .call else .plain
  | _ => if scalarOp ast = some .ret then .ret else .plain

def sailCall (depth : Nat) : Nat → SailM Bool
  | 0 => pure false
  | fuel + 1 => do
    match ← stepSsz with
    | none => pure false
    | some ast =>
      match nextDepth depth (sailKind ast) with
      | none => pure true
      | some d => sailCall d fuel

/-! ## One fetched, decoded and retired instruction -/

theorem stepSsz_of_fetch {m out : Machine} {bits : FetchResult} {bytes : Nat} {ast : instruction}
    (fetched : (fetch ()).run m = .ok bits m)
    (decode : decodeFetched m bits = some (bytes, .ok ast m))
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (retired : (retireSsz bytes ast).run m = .ok true out) :
    stepSsz.run m = .ok (some ast) out := by
  cases bits with
  | F_RVC low =>
    simp only [decodeFetched, Option.some.injEq, Prod.mk.injEq] at decode
    obtain ⟨rfl, dec⟩ := decode
    simp [stepSsz, run_map, fetched, enabled, ext_decode_compressed, dec, retired]
  | F_Base full =>
    simp only [decodeFetched, Option.some.injEq, Prod.mk.injEq] at decode
    obtain ⟨rfl, dec⟩ := decode
    simp [stepSsz, run_map, fetched, ext_decode, dec, retired]
  | F_Error | F_Ext_Error => cases decode

theorem decodeResult_bounds {s : Machine} {read : Nat → BitVec 8} {off limit n : Nat}
    {r : DecodeResult} (h : decodeResult s read off limit = some (n, r)) :
    off % 2 = 0 ∧ off + n ≤ limit ∧ 2 ≤ n := by
  unfold decodeResult at h
  by_cases fits : off % 2 = 0 ∧ off + 2 ≤ limit
  · by_cases long : (read (off + 1) ++ read off).setWidth 2 = 3#2
    · by_cases word : off + 4 ≤ limit
      · simp [fits, long, word] at h
        exact ⟨fits.1, h.1 ▸ word, by omega⟩
      · simp [fits, long, word] at h
    · simp [fits, long] at h
      exact ⟨fits.1, h.1 ▸ fits.2, by omega⟩
  · simp [fits] at h

private theorem ram_byte {base : Addr} {mem : Memory} (h : Placed base mem) {p : Addr}
    (some : (mem.perm p).isSome) : RAMWindow p 1 := by
  obtain ⟨lo, hi⟩ := h.ram p some
  exact ⟨lo, by omega⟩

/-- A permitted data access lies in ordinary RAM. -/
theorem placement_of_permitted {base : Addr} {mem : Memory} (h : Placed base mem) (a : Access)
    (data : a.isData = true) (allowed : a.permitted mem = true) : DataPlacement a := by
  cases a with
  | fetch => simp [Access.isData] at data
  | read address w =>
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at allowed
    refine ⟨RAMWindow.of_bytes fun j hj => ram_byte h ?_, allowed.1⟩
    have readable : mem.allPerm (·.r) address w.bytes = true := by
      have := allowed.2
      simp only [Arm64.Memory.canRead, Bool.and_eq_true] at this
      exact this.1
    have := (allPerm_true_iff mem (·.r) address w.bytes).mp readable j hj
    cases hp : mem.perm (address + BitVec.ofNat 64 j) <;> simp_all
  | write address w =>
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at allowed
    refine ⟨RAMWindow.of_bytes fun j hj => ram_byte h ?_, allowed.1⟩
    have := (allPerm_true_iff mem (fun p => p.w && !p.x) address w.bytes).mp allowed.2 j hj
    cases hp : mem.perm (address + BitVec.ofNat 64 j) <;> simp_all

/-! ## Kinds agree -/

theorem scalarOp_jal_ne_ret (imm : BitVec 21) (d : regidx) : scalarOp (.Make_instruction_J (.JAL (imm, d))) ≠ some .ret := by
  simp only [scalarOp, expanded]
  unfold scalar
  split <;> simp_all

theorem scalarOp_jal_ra (imm : BitVec 21) : scalarOp (.Make_instruction_J (.JAL (imm, .Regidx 1))) = none := by
  simp only [scalarOp, expanded]
  unfold scalar
  split <;> simp_all

theorem sailKind_of_scalar {ast : instruction} {o : Crypto.RISCV64.Op} (h : scalarOp ast = some o) :
    sailKind ast = if o = .ret then .ret else .plain := by
  unfold sailKind
  split
  · next imm r =>
    have notRet : o ≠ .ret := by
      intro same; subst same; exact scalarOp_jal_ne_ret imm _ h
    by_cases r1 : r.toNat = 1
    · have : r = 1#5 := BitVec.eq_of_toNat_eq r1
      subst this
      change scalarOp (.Make_instruction_J (.JAL (imm, .Regidx 1))) = some o at h
      rw [scalarOp_jal_ra] at h; cases h
    · simp only [notRet, if_false]
      split <;> rename_i hA
      · exact absurd hA r1
      · rfl
  · rw [h]
    by_cases ret : o = .ret <;> simp [ret]

theorem flow_jal (r : Reg) (d : Addr) :
    (Op.base (.jal r d)).kind = if r.toNat = 1 then .call else .plain := by
  by_cases h : r = 1
  · subst h; rfl
  · have : r.toNat ≠ 1 := fun e => h (BitVec.eq_of_toNat_eq e)
    simp only [Op.kind, Op.flow]
    rw [if_neg this]
    split
    · rename_i heq; split at heq
      · rename_i hr; exact (h hr).elim
      · cases heq
    · rename_i heq; split at heq
      · rename_i hr; exact (h hr).elim
      · cases heq
    · rfl

theorem hmac_kind {bytes : Nat} {ast : instruction} {b : Crypto.HMACSHA256.RISCV64.Op}
    (known : hmacInstruction (bytes, ast) = some b) : sailKind ast = (Op.base b).kind := by
  unfold Crypto.RISCV64.SailPort.hmacInstruction at known
  dsimp only at known
  split at known
  · obtain rfl := Option.some.inj known
    simp [sailKind, scalarOp, expanded, scalar, Op.kind, Op.flow]
  · obtain rfl := Option.some.inj known
    simp [sailKind, scalarOp, expanded, scalar, Op.kind, Op.flow]
  · obtain rfl := Option.some.inj known
    rename_i imm d
    cases d with | Regidx r =>
    rw [flow_jal]
    rfl
  · split at known
    · obtain rfl := Option.some.inj known
      simp [sailKind, scalarOp, expanded, scalar, Op.kind, Op.flow]
    · cases known
  · cases sha : shaInstruction (bytes, ast) with
    | none => simp [sha] at known
    | some ref =>
      rw [sha] at known
      obtain rfl := Option.some.inj known
      have form : scalarOp ast = some ref.op := by
        cases hs : scalarOp ast with
        | none => simp [shaInstruction, hs] at sha
        | some o =>
          have : (⟨o, bytes⟩ : Instruction) = ref := Option.some.inj (by simpa [shaInstruction, hs] using sha)
          subst this; rfl
      rw [sailKind_of_scalar form]
      rcases ref with ⟨o, w⟩
      cases o <;> simp [Op.kind, Op.flow]

theorem kind_of_projection {bytes : Nat} {ast : instruction} {op : Op}
    (h : sszInstruction (bytes, ast) = some op) : sailKind ast = op.kind := by
  unfold sszInstruction at h
  dsimp only at h
  split at h
  all_goals first
    | (obtain rfl := Option.some.inj h
       simp [sailKind, scalarOp, expanded, scalar, Op.kind, Op.flow])
    | skip
  obtain ⟨base, known, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hmac_kind known

/-- When asm-crypto's SHA projection also accepts the instruction, the
listed instruction is that scalar instruction. -/
theorem shared_of_projection {bytes : Nat} {ast : instruction} {op : Op} {ref : Instruction}
    (h : sszInstruction (bytes, ast) = some op) (valid : Op.valid op = true)
    (sha : shaInstruction (bytes, ast) = some ref) : op = .base (.scalar ref) := by
  unfold sszInstruction at h
  dsimp only at h
  split at h
  all_goals first
    | (obtain rfl := Option.some.inj h
       simp [shaInstruction, scalarOp, expanded, scalar] at sha)
    | skip
  obtain ⟨base, known, rfl⟩ := Option.map_eq_some_iff.mp h
  have noZero : ∀ d imm, base = .jal d imm → d ≠ 0 := by
    intro d imm same
    subst same
    simp only [Op.valid, Bool.and_eq_true, beq_iff_eq] at valid
    rw [valid.1]; decide
  rw [Crypto.HMACSHA256.RISCV64.hmac_projection_shared bytes ast base ref known noZero sha]

/-! ## Local instructions -/

theorem read16_routine {base : Addr} {mem : Memory} (h : Placed base mem) {r : Routine}
    (hr : r ∈ Image.routines) {j : Nat} (hj : j + 2 ≤ r.image.size) :
    mem.read16 (routineBase base r + BitVec.ofNat 64 j) = (r.read (j + 1)).append (r.read j) := by
  unfold Arm64.Memory.read16
  rw [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h.loaded.1 r hr (j + 1) (by omega), h.loaded.1 r hr j (by omega)]
  rfl

theorem read32_routine {base : Addr} {mem : Memory} (h : Placed base mem) {r : Routine}
    (hr : r ∈ Image.routines) {j : Nat} (hj : j + 4 ≤ r.image.size) :
    mem.read32 (routineBase base r + BitVec.ofNat 64 j) = littleWord r.read j := by
  have read (i : Nat) (hi : i < 4) :
      mem.read8 (routineBase base r + BitVec.ofNat 64 j + BitVec.ofNat 64 i) = r.read (j + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.loaded.1 r hr _ (by omega)
  unfold Arm64.Memory.read32 littleWord
  exact congrArg₂ BitVec.append
    (congrArg₂ BitVec.append (congrArg₂ BitVec.append (read 3 (by decide)) (read 2 (by decide)))
      (read 1 (by decide))) (read 0 (by decide))

theorem pc_toNat {base : Addr} {off : Nat} (window : RAMWindow base imageSpan) (hoff : off < imageSpan) :
    (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
  have := window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetch_in_image {base : Addr} {mem : Memory} (h : Placed base mem) {off : Nat}
    (even : off % 2 = 0) (fits : off + 4 ≤ imageSpan) :
    FetchPlacement mem (base + BitVec.ofNat 64 off) := by
  refine ⟨?_, h.window.offset fits (by decide), ?_⟩
  · rw [pc_toNat h.window (by omega)]
    have := h.aligned
    omega
  · apply (allPerm_true_iff mem (·.x) (base + BitVec.ofNat 64 off) 4).mpr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff mem (·.x) base imageSpan).mp h.exec _ (by omega)

set_option maxRecDepth 100000 in
theorem local_sail_step {base : Addr} {s : CPU} {op : Op} (placed : Placed base s.mem)
    (listed : localAt (s.pc - base).toNat = some op)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ ast out, stepSsz.run m = .ok (some ast) out ∧ sailKind ast = op.kind ∧
      StateAgrees out (op.step s) ∧ SystemRegistersAgree m out := by
  obtain ⟨⟨r, program⟩, mem, lo, hi, entry⟩ := localAt_spec listed
  simp only at lo hi entry
  have hr := linked_routines _ mem
  simp only at hr
  have valid := linked_valid _ mem _ entry
  simp only at valid
  obtain ⟨bytes, ast, cert, proj, width⟩ := (linked_decodes _ mem).2 m board.decode _ entry
  simp only at cert proj width
  set off := (s.pc - base).toNat with hoff
  set j := off - r.offset
  obtain ⟨jeven, jfits, wide⟩ := decodeResult_bounds cert
  obtain ⟨reven, rinside⟩ := routines_inside r hr
  have atPC : s.pc = routineBase base r + BitVec.ofNat 64 j := by
    rw [routine_address, show r.offset + j = off by omega, hoff, address_reconstruct]
  have fetchPlace : FetchPlacement s.mem s.pc := by
    have := fetch_in_image placed (off := off) (by omega)
      (by unfold imageSpan; have : Crypto.RISCV64.image.size = 0x540 := rfl; omega)
    rwa [hoff, address_reconstruct] at this
  have even := fetchPlace.1
  have fetched := board.fetch view.regs.pc view.ram fetchPlace
  have low : s.mem.read16 s.pc = (r.read (j + 1)).append (r.read j) := by
    rw [atPC]; exact read16_routine placed hr (by omega)
  have full : bytes = 4 → s.mem.read32 s.pc = littleWord r.read j := by
    intro four; rw [atPC]; exact read32_routine placed hr (by omega)
  have decoded := decodeFetched_of_image_prefix low full cert
  have dataOk : ∀ a ∈ op.dataAccesses s, DataPlacement a ∧ a.permitted s.mem = true := by
    intro a ha
    have hit : a ∈ op.accesses s := List.mem_cons_of_mem _ ha
    have ok := List.all_eq_true.mp allowed a hit
    refine ⟨placement_of_permitted placed a ?_ ok, ok⟩
    cases op with
    | base b =>
      cases b with
      | scalar i =>
        rcases i with ⟨o, w⟩
        cases o <;> simp_all [Op.dataAccesses, Crypto.RISCV64.Op.accesses, Access.isData]
      | _ => simp [Op.dataAccesses] at ha
    | lwu => simp_all [Op.dataAccesses, Access.isData]
    | _ => simp [Op.dataAccesses] at ha
  have retired := ssz_retires m s view board even bytes ast op proj width
    (by
      intro d disp same
      subst same
      simp only [Op.valid, Bool.and_eq_true, beq_iff_eq] at valid
      apply halfwordAddress
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
      omega)
    (by
      intro x y disp same
      subst same
      simp only [Op.valid, beq_iff_eq] at valid
      apply halfwordAddress
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
      omega)
    (by
      intro d b imm same
      subst same
      obtain ⟨place, ok⟩ := dataOk (.read (s.reg b + imm) .word) (by simp [Op.dataAccesses])
      simp only [Access.permitted, Bool.and_eq_true] at ok
      exact ⟨place, by simpa only [Width.bytes] using ok.2⟩)
    (by
      intro ref sha
      have same := shared_of_projection proj valid sha
      subst same
      simp only [Op.valid] at valid
      refine ⟨valid, fun a ha => (dataOk a ha).1, fun a ha => (dataOk a ha).2⟩)
  obtain ⟨out, ran, agree, system⟩ := retired
  exact ⟨ast, out, stepSsz_of_fetch fetched decoded board.compressed ran,
    kind_of_projection proj, agree, system⟩

/-! ## `crypto_sha256` instructions -/

set_option maxRecDepth 100000 in
theorem sha_sail_step {base : Addr} {s after : CPU} {trace : List Access} {returned : Bool}
    (placed : Placed base s.mem)
    (start : (s.pc - shaBase base).toNat ∈ shaStarts)
    (checked : checkedStep (shaBase base) s = some (after, trace, returned))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ ast out, stepSsz.run m = .ok (some ast) out ∧
      sailKind ast = (if returned then .ret else .plain) ∧
      StateAgrees out after ∧ SystemRegistersAgree m out := by
  have loaded := placed.loaded.2
  cases fetchedI : fetched (shaBase base) s with
  | none => simp [checkedStep, fetchedI] at checked
  | some i =>
    by_cases grants : (i.observations s).all (Access.permitted s.mem) = true
    · simp only [checkedStep, fetchedI, grants, if_true, Option.some.injEq, Prod.mk.injEq] at checked
      obtain ⟨rfl, -, rfl⟩ := checked
      have decoded : decodeAt (s.pc - shaBase base).toNat = some i :=
        (fetch_loaded _ s loaded).symm.trans fetchedI
      have site := sha_site start decoded
      have shaWindow : RAMWindow (shaBase base) Crypto.RISCV64.image.size := by
        have := placed.window.offset (k := Image.shaOffset) (size := Crypto.RISCV64.image.size)
          (by unfold imageSpan; omega) (by decide)
        simpa [shaBase] using this
      have shaAligned : (shaBase base).toNat % 8 = 0 := by
        have := pc_toNat (off := Image.shaOffset) placed.window (by unfold imageSpan; decide)
        rw [shaBase, this]
        have := placed.aligned
        have : Image.shaOffset = 0x2820 := rfl
        omega
      have shaExec : s.mem.canExec (shaBase base) (codeEnd + 2) = true := by
        apply (allPerm_true_iff s.mem (·.x) _ _).mpr
        intro j hj
        rw [sha_address]
        have : codeEnd = 0x416 := rfl
        exact (allPerm_true_iff s.mem (·.x) base imageSpan).mp placed.exec _
          (by unfold imageSpan; have : Crypto.RISCV64.image.size = 0x540 := rfl
              have : Image.shaOffset = 0x2820 := rfl; omega)
      have fetchPlace := decoded_fetch_placement decoded shaWindow shaAligned shaExec
      have data (a : Access) (ha : a ∈ i.op.accesses s) : DataPlacement a := by
        apply placement_of_permitted placed a
        · rcases i with ⟨o, w⟩
          cases o <;> simp_all [Crypto.RISCV64.Op.accesses, Access.isData]
        · exact List.all_eq_true.mp grants a (List.mem_cons_of_mem _ ha)
      obtain ⟨width, ast, legacy, parsed, projected, localDecoded⟩ :=
        sha_certificate m board.decode _ start
      rw [decoded] at localDecoded
      obtain rfl := Option.some.inj localDecoded
      have form : scalarOp ast = some i.op ∧ width = i.bytes := by
        cases hs : scalarOp ast with
        | none => simp [shaInstruction, hs] at projected
        | some o =>
          have : (⟨o, width⟩ : Instruction) = i :=
            Option.some.inj (by simpa [shaInstruction, hs] using projected)
          subst this; exact ⟨rfl, rfl⟩
      obtain ⟨form, rfl⟩ := form
      obtain ⟨out, retired, agree, system⟩ := projected_retires (bytes := i.bytes) board view
        fetchPlace.1 site.1 form data (fun a ha => List.all_eq_true.mp grants a (List.mem_cons_of_mem _ ha))
      let off := (s.pc - shaBase base).toNat
      have bound : off + 4 ≤ Crypto.RISCV64.image.size := by
        have limit := (decodeAt_range decoded).2
        have space : codeEnd + 4 ≤ Crypto.RISCV64.image.size := by decide +kernel
        change off + i.bytes ≤ codeEnd at limit
        omega
      have atPC := address_reconstruct (shaBase base) s.pc
      have low := loaded_half (shaBase base) s.mem loaded off (by omega)
      have word := loaded_word (shaBase base) s.mem loaded off bound
      change shaBase base + BitVec.ofNat 64 off = s.pc at atPC
      rw [atPC] at low word
      have fetched := board.fetch view.regs.pc view.ram fetchPlace
      have dec := decodeFetched_of_image (off := off)
        (read := fun n => Crypto.RISCV64.image[n]!.toBitVec) low word parsed
      refine ⟨ast, out, stepSsz_of_fetch fetched dec board.compressed
        (retireSsz_of_retireScalar retired), ?_, agree, system⟩
      rw [sailKind_of_scalar form]
      by_cases r : i.op = .ret <;> simp [r]
    · simp [checkedStep, fetchedI, grants] at checked

/-! ## Placement along a run -/

theorem instruction_mem (i : Instruction) (s : CPU)
    (allowed : (i.op.accesses s).all (Access.permitted s.mem) = true) :
    (i.step s).mem = s.mem ∨ ∃ (w : Width) (a v : Addr), s.mem.canWrite a w.bytes = true ∧ (i.step s).mem = w.store s.mem a v := by
  rcases i with ⟨o, n⟩
  cases o with
  | store w r b imm =>
    right
    refine ⟨w, s.reg b + imm, s.reg r, ?_, rfl⟩
    have := List.all_eq_true.mp allowed (.write (s.reg b + imm) w) (by simp [Crypto.RISCV64.Op.accesses])
    simp only [Access.permitted, Bool.and_eq_true] at this
    exact this.2
  | branch => left; simp only [Instruction.step]; split <;> rfl
  | _ => left; rfl

theorem op_mem (op : Op) (s : CPU) (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    (op.step s).mem = s.mem ∨ ∃ (w : Width) (a v : Addr), s.mem.canWrite a w.bytes = true ∧ (op.step s).mem = w.store s.mem a v := by
  cases op with
  | base b =>
    cases b with
    | scalar i =>
      exact instruction_mem i s (List.all_eq_true.mpr fun a ha =>
        List.all_eq_true.mp allowed a (List.mem_cons_of_mem _ ha))
    | _ => left; rfl
  | bge => left; simp only [Op.step]; split <;> rfl
  | _ => left; rfl

theorem Placed.after {base : Addr} {mem mem' : Memory} (h : Placed base mem)
    (change : mem' = mem ∨ ∃ (w : Width) (a v : Addr), mem.canWrite a w.bytes = true ∧ mem' = w.store mem a v) :
    Placed base mem' := by
  rcases change with rfl | ⟨w, a, v, write, rfl⟩
  · exact h
  · exact h.store w a v write

/-- One symbolic step is one Sail step. -/
theorem step_sail {base : Addr} {s after : CPU} {trace : List Access} {kind : Kind}
    (placed : Placed base s.mem) (stepped : Ssz.RISCV64.step base s = some (after, trace, kind))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ ast out, stepSsz.run m = .ok (some ast) out ∧ sailKind ast = kind ∧
      StateAgrees out after ∧ SystemRegistersAgree m out ∧ Placed base after.mem := by
  unfold Ssz.RISCV64.step at stepped
  cases listed : localAt (s.pc - base).toNat with
  | some op =>
    rw [listed] at stepped
    by_cases allowed : (op.accesses s).all (Access.permitted s.mem) = true
    · simp only [allowed, if_true, Option.some.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, -, rfl⟩ := stepped
      obtain ⟨ast, out, ran, kind, agree, system⟩ := local_sail_step placed listed allowed board view
      exact ⟨ast, out, ran, kind, agree, system, placed.after (op_mem op s allowed)⟩
    · simp [allowed] at stepped
  | none =>
    rw [listed] at stepped
    simp only at stepped
    split at stepped
    · next start =>
      cases checked : checkedStep (shaBase base) s with
      | none => simp [checked] at stepped
      | some v =>
        obtain ⟨next, tr, returned⟩ := v
        simp only [checked, Option.some.injEq, Prod.mk.injEq] at stepped
        obtain ⟨rfl, -, rfl⟩ := stepped
        obtain ⟨ast, out, ran, kind, agree, system⟩ := sha_sail_step placed start checked board view
        refine ⟨ast, out, ran, kind, agree, system, ?_⟩
        cases fetchedI : fetched (shaBase base) s with
        | none => simp [checkedStep, fetchedI] at checked
        | some i =>
          by_cases grants : (i.observations s).all (Access.permitted s.mem) = true
          · simp only [checkedStep, fetchedI, grants, if_true, Option.some.injEq, Prod.mk.injEq] at checked
            obtain ⟨rfl, -, -⟩ := checked
            exact placed.after (instruction_mem i s (List.all_eq_true.mpr fun a ha =>
              List.all_eq_true.mp grants a (List.mem_cons_of_mem _ ha)))
          · simp [checkedStep, fetchedI, grants] at checked
    · cases stepped

/-- **Whole-run correspondence.** A finished symbolic run of the linked image is
a finished run of the pinned Sail hart loop, on every scalar-board Sail machine
that agrees with the symbolic start state, and the final states agree. -/
theorem sail_of_runCall {base : Addr} {s out : CPU} {depth fuel : Nat} {trace : List Ssz.RISCV64.Event}
    (run : runCall base s depth fuel = some (out, trace)) (placed : Placed base s.mem)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, (sailCall depth fuel).run m = .ok true final ∧ StateAgrees final out ∧
      SystemRegistersAgree m final := by
  induction fuel generalizing s depth m trace with
  | zero => simp [runCall, runWith] at run
  | succ n ih =>
    unfold runCall runWith at run
    cases hs : Ssz.RISCV64.step base s with
    | none => simp [hs] at run
    | some v =>
      obtain ⟨after, tr, kind⟩ := v
      simp only [hs] at run
      obtain ⟨ast, next, ran, sameKind, agree, system, placedAfter⟩ := step_sail placed hs board view
      have nextBoard := board.of_system system
      cases hd : nextDepth depth kind with
      | none =>
        simp only [hd, Option.some.injEq, Prod.mk.injEq] at run
        obtain ⟨rfl, -⟩ := run
        refine ⟨next, ?_, agree, system⟩
        simp [sailCall, run_bind, ran, sameKind, hd, run_pure]
      | some d =>
        simp only [hd] at run
        obtain ⟨v, hv, hvr⟩ := Option.map_eq_some_iff.mp run
        obtain ⟨o, rest⟩ := v
        simp only [Prod.mk.injEq] at hvr
        obtain ⟨rfl, -⟩ := hvr
        obtain ⟨final, finalRun, finalView, finalSys⟩ := ih hv placedAfter nextBoard agree
        refine ⟨final, ?_, finalView, system.trans finalSys⟩
        simp [sailCall, run_bind, ran, sameKind, hd, finalRun]

end Ssz.RISCV64.SailRun
