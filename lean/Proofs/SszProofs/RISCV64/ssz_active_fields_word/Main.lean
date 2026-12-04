import SszProofs.RISCV64.ssz_active_fields_word.Entry
import SszProofs.RISCV64.ssz_active_fields_word.Word

/-! `ssz_active_fields_word` on RISC-V: the general contract machine (`MachineL`), `equal` (the
guarantees of every run) and `public_trace`. -/

namespace Ssz.RISCV64.ssz_active_fields_word

open Crypto.RISCV64
open Ssz.Contract.ActiveFieldsWord
open Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_active_fields_word.Listed

local notation "ofN" => BitVec.ofNat 64

/-- The instruction bound: 13 instructions per field record and 20 outside the loop. -/
def stepBound : Bytes → Args → Nat := fun m a => 13 * u64At m (a.node + 8) + 20

/-- The RISC-V contract machine of `ssz_active_fields_word`: the general machine (`MachineL`). -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_active_fields_word args bound readable writable

/-! ## The entry state -/

theorem entry_st {base : Addr} {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) (hb : e.base = base) :
    E.St base e.cpu.mem 0x740 (regsOf (fixR e.cpu a.ctx a.node a.out)) (ZI e.cpu.mem a.out 0) e.cpu where
  pc := by rw [adm.pc, ← hb]; rfl
  auth := Ssz.RISCV64.Bytes.Auth.refl _
  known := by
    have arg := adm.argRegs
    have h0 : e.cpu.reg 10 = ofN a.ctx := arg 0 (by simp [args])
    have h1 : e.cpu.reg 11 = ofN a.node := arg 1 (by simp [args])
    have h2 : e.cpu.reg 12 = ofN a.out := arg 2 (by simp [args])
    have key := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := fixR e.cpu a.ctx a.node a.out) (by
      simp only [fixR, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_⟩
      · rw [← h0]; rfl
      · rw [← h1]; rfl
      · rw [← h2]; rfl
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by decide, rfl⟩)
    intro x v hx
    exact Option.some.inj (key x v hx)
  mem := ⟨fun k hk => by omega, fun _ _ => rfl⟩

/-- A `ret` at the end: the registers and the memory of the returning state. -/
structure Out (e : Env) (u : CPU) : Prop where
  pc : u.pc = e.cpu.reg 1
  sp : u.reg 2 = e.cpu.reg 2
  saved : ∀ r ∈ Machine.calleeSaved, u.reg r = e.cpu.reg r
  a0 : u.reg 10 = 0

theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]

/-- The accesses of the whole run, with the `ret`. -/
def accRun (base : Addr) (m0 : Memory) (ctx node out : Nat) : List Access :=
  accAll base m0 ctx node out ++ [.fetch (base + ofN 0x794) 2]

/-- The run from an admissible entry: the accesses, the step count and the state at the return. -/
theorem run {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    ∃ u, Done e.base e.cpu u (accRun e.base e.cpu.mem a.ctx a.node a.out)
        (11 + (13 * nrec e.cpu.mem a.node + 1) + 1 + 1) [] ∧
      Out e u ∧ MI e.cpu.mem a.out (plist e.cpu.mem a.ctx a.node) u.mem := by
  have H := hyp_of ent adm
  have pl : Placed e.base e.cpu.mem := adm.placed
  obtain ⟨t, sg, st⟩ := (runAll (base := e.base) (m0 := e.cpu.mem) e.cpu H) pl e.cpu (entry_st adm rfl)
  obtain ⟨v, dn, vpc, vreg, vmem⟩ := Ssz.RISCV64.Ops.ret pl st.auth st.pc (by img) (by decide) at_54
  have k1 : t.reg 1 = e.cpu.reg 1 := st.known 1 _ rfl
  have k2 : t.reg 2 = e.cpu.reg 2 := st.known 2 _ rfl
  have k10 : t.reg 10 = 0 := st.known 10 0 rfl
  refine ⟨v, (sg.done dn).cast rfl rfl rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [vpc, k1]; exact aligned_return _ adm.raEven
  · rw [vreg, k2]
  · intro r hr
    simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [vreg]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact st.known _ _ rfl
  · rw [vreg, k10]
  · rw [vmem]; exact st.mem

/-! ## The footprint -/

section
variable {e : Env} {m : Bytes} {a : Args}

theorem q_fetch (ad : Addr) (k : Nat) : Q e m a (.fetch ad k) := Footprint.ok_fetch ad k

/-- A store of `n` bytes inside `out`. -/
theorem q_write {x : Nat} {w : Width} {n : Nat} {c : Addr} (hc : c = ofN x) (hn : w.bytes = n) (hlo : a.out ≤ x)
    (hhi : x + n ≤ a.out + 32) (hf : a.out + 32 ≤ 2 ^ 64) : Q e m a (.write c w) := by
  subst hc
  apply Footprint.ok_write
  intro i hi _ _
  rw [hn] at hi
  rw [ofN_add]
  show a.out ≤ (ofN (x + i)).toNat ∧ (ofN (x + i)).toNat < a.out + 32
  rw [toNat_ofN (by omega)]; omega

/-- A load of `n` bytes inside `out`. -/
theorem q_read_out {x : Nat} {w : Width} {n : Nat} {c : Addr} (hc : c = ofN x) (hn : w.bytes = n) (hlo : a.out ≤ x)
    (hhi : x + n ≤ a.out + 32) (hf : a.out + 32 ≤ 2 ^ 64) : Q e m a (.read c w) := by
  subst hc
  apply Footprint.ok_read
  intro i hi _ _
  rw [hn] at hi
  rw [ofN_add]
  right
  show a.out ≤ (ofN (x + i)).toNat ∧ (ofN (x + i)).toNat < a.out + 32
  rw [toNat_ofN (by omega)]; omega

/-- A 64-bit load inside the descriptor. -/
theorem q_read_desc {x : Nat} {c : Addr} (hc : c = ofN x) (hlo : a.desc ≤ x)
    (hhi : x + 8 ≤ a.desc + (D m a).size) (hf : a.desc + (D m a).size ≤ 2 ^ 64) : Q e m a (.read c .double) := by
  subst hc
  apply Footprint.ok_read
  intro i hi _ _
  have hi' : i < 8 := hi
  rw [ofN_add]
  left; right
  show a.desc ≤ (ofN (x + i)).toNat ∧ (ofN (x + i)).toNat < a.desc + (D m a).size
  rw [toNat_ofN (by omega)]; omega

/-- A 64-bit load of `ctx.fields`. -/
theorem q_read_ctx {c : Addr} (hc : c = ofN (a.ctx + 8)) (hf : a.ctx + 8 + 8 ≤ 2 ^ 64) :
    Q e m a (.read c .double) := by
  subst hc
  apply Footprint.ok_read
  intro i hi _ _
  have hi' : i < 8 := hi
  rw [ofN_add]
  left; left
  show a.ctx + 8 ≤ (ofN (a.ctx + 8 + i)).toNat ∧ (ofN (a.ctx + 8 + i)).toNat < a.ctx + 8 + 8
  rw [toNat_ofN (by omega)]; omega

end

/-! ## Every access is allowed -/

section
variable {e : Env} {m : Bytes} {a : Args}

theorem rec_bounds (ent : entry m a) (adm : Adm e m a) {i : Nat} (F : DF m a i) {k : Nat}
    (hk : k < nrec e.cpu.mem a.node) :
    a.desc ≤ 32 * (nodeAt m a.node).element + ctxFields m a.ctx + 32 * k + 24 ∧
      32 * (nodeAt m a.node).element + ctxFields m a.ctx + 32 * k + 24 + 8 ≤ a.desc + (D m a).size := by
  obtain ⟨hlen, hend⟩ := fields_of ent F
  have hn := nrec_eq adm
  have hfl := F.fields
  have fe := F.fieldsEnd
  rw [hn] at hk
  omega

theorem acc_ok (ent : entry m a) (adm : Adm e m a) : ∀ x ∈ accRun e.base e.cpu.mem a.ctx a.node a.out, Q e m a x := by
  obtain ⟨i, F⟩ := dfacts ent
  have H := hyp_of ent adm
  have hBw := Bw_eq adm
  have hr := desc_ram adm F
  have outF := F.outF
  have ctxF := F.ctxF
  have dF := F.dF
  have hn := nrec_eq adm
  have hnd : a.node = a.desc + (D m a).nodesOffset + 72 * i := by rw [F.node]; rfl
  have nodesEnd := F.nodesEnd
  have hi := F.hi
  -- the loop
  have loopOk : ∀ k i', i' + k = nrec e.cpu.mem a.node →
      ∀ x ∈ accLoop e.base (Bw e.cpu.mem a.ctx a.node) a.out i' ((plist e.cpu.mem a.ctx a.node).drop i'), Q e m a x := by
    intro k
    induction k with
    | zero =>
      intro i' hi' x hx
      have : (plist e.cpu.mem a.ctx a.node).drop i' = [] := by
        have hl : (plist e.cpu.mem a.ctx a.node).length = nrec e.cpu.mem a.node := by unfold plist; simp
        rw [List.drop_eq_nil_of_le (by omega)]
      rw [this] at hx
      simp [accLoop] at hx
      subst hx; exact q_fetch _ _
    | succ k ih =>
      intro i' hi' x hx
      have hlt : i' < nrec e.cpu.mem a.node := by omega
      have hd : (plist e.cpu.mem a.ctx a.node).drop i' =
          posOf e.cpu.mem a.ctx a.node i' :: (plist e.cpu.mem a.ctx a.node).drop (i' + 1) := by
        rw [List.drop_eq_getElem_cons (by unfold plist; simp; exact hlt)]
        unfold plist; simp
      rw [hd] at hx
      simp only [accLoop, List.mem_append] at hx
      rcases hx with hx | hx
      · have p256 := H.pos i' hlt
        have hb := rec_bounds ent adm F hlt
        have hb8 : posOf e.cpu.mem a.ctx a.node i' / 8 < 32 := by omega
        simp only [accIter, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact q_fetch _ _
          | exact q_read_desc (x := 32 * (nodeAt m a.node).element + ctxFields m a.ctx + 32 * i' + 24)
              (by rw [hBw, ofN_add, ofN_add18]) hb.1 hb.2 dF
          | exact q_read_out (x := a.out + posOf e.cpu.mem a.ctx a.node i' / 8) (n := 1) (w := .byte)
              (by rw [add0]) rfl (by omega) (by omega) outF
          | exact q_write (x := a.out + posOf e.cpu.mem a.ctx a.node i' / 8) (n := 1) (w := .byte)
              (by rw [add0]) rfl (by omega) (by omega) outF
      · exact ih (i' + 1) (by omega) x hx
  intro x hx
  simp only [accRun, accAll, List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · simp only [accHead, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact q_fetch _ _
      | exact q_write (x := a.out + 0) (n := 8) (w := .double) (ofN_addL a.out 0 0x0 rfl) rfl (by omega) (by omega) outF
      | exact q_write (x := a.out + 8) (n := 8) (w := .double) (ofN_addL a.out 8 0x8 rfl) rfl (by omega) (by omega) outF
      | exact q_write (x := a.out + 16) (n := 8) (w := .double) (ofN_addL a.out 16 0x10 rfl) rfl (by omega) (by omega) outF
      | exact q_write (x := a.out + 24) (n := 8) (w := .double) (ofN_addL a.out 24 0x18 rfl) rfl (by omega) (by omega) outF
      | exact q_read_desc (x := a.node + 16) (ofN_addL a.node 16 0x10 rfl) (by omega) (by omega) dF
      | exact q_read_desc (x := a.node + 8) (ofN_addL a.node 8 0x8 rfl) (by omega) (by omega) dF
      | exact q_read_ctx (ofN_addL a.ctx 8 0x8 rfl) (by omega)
  · have := loopOk (nrec e.cpu.mem a.node) 0 (by omega)
    exact this x hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact q_fetch _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact q_fetch _ _

end

/-! ## `equal` -/

theorem positions_lt {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    ∀ p ∈ positions m a, p < 256 := by
  obtain ⟨i, F⟩ := dfacts ent
  have H := hyp_of ent adm
  rw [← plist_eq ent adm F]
  intro p hp
  unfold plist at hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  exact H.pos k (List.mem_range.mp hk)

/-- Section 8, all groups: the modeled call terminates, returns `SSZ_OK` with `out` the active
fields word of the layout positions, writes only `out`, reads only readable or writable bytes,
changes nothing else outside its stack region, calls nothing, uses no stack, stays within
`stepBound` instructions, and returns under the LP64D ABI. -/
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  have adm' : Adm e m a := adm
  obtain ⟨u, ⟨evs, hrun, hacc, hlen, hcalls⟩, O, hmem⟩ := run ent adm'
  refine ⟨?_, ?_⟩
  · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm' hrun
    exact ⟨fn, _, ex⟩
  · intro fn r ex
    obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
    subst hr
    have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok bound e (readable m a) (writable m a) x :=
      fun x hx => acc_ok ent adm' x (by rw [← hacc]; exact hx)
    obtain ⟨i, F⟩ := dfacts ent
    have hpl := plist_eq ent adm' F
    refine ⟨⟨?_, Footprint.writes_of fp, Footprint.reads_of fp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show result m a (u.reg 10).toNat (fun p => u.mem.read8 p)
      refine ⟨by rw [O.a0]; rfl, ?_⟩
      have h1 := hmem.1
      rw [hpl] at h1
      exact rootAt_eq (positions_lt ent adm') h1
    · intro p hw hs
      show u.mem.read8 p = m p
      have hout : ∀ k, k < 32 → p ≠ ofN (a.out + k) := by
        intro k hk h
        apply hw
        subst h
        have hF : a.out + 32 ≤ 2 ^ 64 := F.outF
        show a.out ≤ (ofN (a.out + k)).toNat ∧ (ofN (a.out + k)).toNat < a.out + 32
        rw [toNat_ofN (by omega)]; omega
      rw [hmem.2 p hout, adm'.memory]
    · intro _ p hp; exact hp.elim
    · intro c hc
      have hc' : c ∈ Machine.calls e.base evs := hc
      rw [hcalls] at hc'
      simp at hc'
    · exact Machine.stackUse_le _ _ _
    · show evs.length ≤ stepBound m a
      rw [hlen]
      have h1 : nrec e.cpu.mem a.node = u64At m (a.node + 8) := nrec_eq adm'
      unfold stepBound
      omega
    · show fn.cpu.pc = _ ∧ _
      rw [hf]
      exact ⟨O.pc, O.sp, O.saved⟩

/-! ## Public trace -/

theorem u64At_agree {m₁ m₂ : Bytes} {x : Nat}
    (h : ∀ i, i < 8 → m₁ (BitVec.ofNat 64 (x + i)) = m₂ (BitVec.ofNat 64 (x + i))) : u64At m₁ x = u64At m₂ x := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [u64At, Ssz.Layout.readLE, Ssz.Layout.byteAt, Ssz.Layout.addr, Nat.add_assoc] at *
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- The words the loop reads, and so its accesses and step count, are the same in two runs whose
readable bytes agree. -/
theorem words_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a) (ent₂ : entry m₂ a)
    (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    nrec e₁.cpu.mem a.node = nrec e₂.cpu.mem a.node ∧
    Bw e₁.cpu.mem a.ctx a.node = Bw e₂.cpu.mem a.ctx a.node ∧
    plist e₁.cpu.mem a.ctx a.node = plist e₂.cpu.mem a.ctx a.node := by
  obtain ⟨i₁, F₁⟩ := dfacts ent₁
  obtain ⟨i₂, F₂⟩ := dfacts ent₂
  have hnd : a.node = a.desc + (D m₁ a).nodesOffset + 72 * i₁ := by rw [F₁.node]; rfl
  have wag : ∀ x, a.desc ≤ x → x + 8 ≤ a.desc + (D m₁ a).size → u64At m₁ x = u64At m₂ x := by
    intro x h1 h2
    apply u64At_agree
    intro j hj
    apply agree
    right
    show a.desc ≤ (ofN (x + j)).toNat ∧ (ofN (x + j)).toNat < a.desc + (D m₁ a).size
    have := F₁.dF
    rw [toNat_ofN (by omega)]; omega
  have hs0 := F₁.nodesEnd
  have hi0 := F₁.hi
  have hs : (D m₁ a).size = (D m₂ a).size := wag a.desc le_rfl (by omega)
  have hfo : (D m₁ a).fieldsOffset = (D m₂ a).fieldsOffset := wag (a.desc + 24) (by omega) (by omega)
  have hel : (nodeAt m₁ a.node).element = (nodeAt m₂ a.node).element :=
    wag (a.node + 16) (by omega) (by omega)
  have hle : (nodeAt m₁ a.node).length = (nodeAt m₂ a.node).length :=
    wag (a.node + 8) (by omega) (by omega)
  have hcf : ctxFields m₁ a.ctx = ctxFields m₂ a.ctx := by
    apply u64At_agree
    intro j hj
    apply agree
    left
    show a.ctx + 8 ≤ (ofN (a.ctx + 8 + j)).toNat ∧ (ofN (a.ctx + 8 + j)).toNat < a.ctx + 8 + 8
    have := F₁.ctxF
    rw [toNat_ofN (by omega)]; omega
  have hn : nrec e₁.cpu.mem a.node = nrec e₂.cpu.mem a.node := by
    rw [nrec_eq adm₁, nrec_eq adm₂, hle]
  refine ⟨hn, ?_, ?_⟩
  · rw [Bw_eq adm₁, Bw_eq adm₂, hel, hcf]
  · obtain ⟨hlen, hend⟩ := fields_of ent₁ F₁
    have hfe := F₁.fieldsEnd
    unfold plist
    rw [hn]
    apply List.map_congr_left
    intro k hk
    have hk' := List.mem_range.mp hk
    rw [nrec_eq adm₂, ← hle] at hk'
    rw [posOf_eq adm₁ F₁, posOf_eq adm₂ F₂, ← hfo, ← hel]
    rw [wag (a.desc + (D m₁ a).fieldsOffset + 32 * ((nodeAt m₁ a.node).element + k) + 24)
      (by omega) (by omega)]

/-- Section 8, confidentiality. -/
theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨u₁, ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, O₁, -⟩ := run ent₁ adm₁
  obtain ⟨u₂, ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, O₂, -⟩ := run ent₂ adm₂
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₁ run₁
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₂ run₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  obtain ⟨hn, hB, hp⟩ := words_agree ent₁ ent₂ adm₁ adm₂ (fun p hp => agree p hp (fun h => h))
  have hacc : Machine.accesses evs₁ = Machine.accesses evs₂ := by
    show evs₁.flatMap (·.1) = evs₂.flatMap (·.1)
    rw [acc₁, acc₂]
    unfold accRun accAll
    rw [hb, hB, hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Machine.dataBytes bound e₁ _ evs₁ = Machine.dataBytes bound e₂ _ evs₂
    exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.dataBytes bound e₁ _ evs₁ = Machine.dataBytes bound e₂ _ evs₂
    exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.calls e₁.base evs₁ = Machine.calls e₂.base evs₂
    rw [calls₁, calls₂]
  · show evs₁.length = evs₂.length
    rw [len₁, len₂, hn]

end Ssz.RISCV64.ssz_active_fields_word
