import SszProofs.X86_64.ssz_decode_value.PathB1

/-! Group (b) on x86-64: the stores of the part (write mode).

- `Setup.fin_region`: a store of the accepted walk lies in the value region.
- `Setup.bd_pr2`: `mov %rdx, (%r14)` and `mov cnt, 8(%r14)`: the `PartRef`.
- `Setup.copy_piece`, `Setup.bd_copy`: `rep movsb` of the part bytes. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_level_leaf (copyMem copyAcc movsb_step movsb_done movsb_acc movsb_acc_done byte_outside movsbI)

theorem pr_size (r c b k : Nat) : (partRefWrite r c b k).2.size = 16 := by
  show (u64Bytes _ ++ u64Bytes _).size = 16
  rw [ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size,
    Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 1000000 in
/-- A store of the accepted walk: its bytes are below 2^64 and in the value region. -/
theorem fin_region (hw : writes m a = true) {fin : DState} (hfin : walk m a = .ok fin) {w : Nat × ByteArray}
    (hm : w ∈ fin.writes) (k : Nat) (hk : k < w.2.size) : w.1 + k < 2 ^ 64 ∧ InRegion m a (addr (w.1 + k)) := by
  have inR := Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_prefix m a h.entry hw fin (walk_ok_eq hfin) fin []
    (by simp)
  have hc := lastStore_cover fin.writes (w.1 + k) ⟨w, hm, by omega, by omega⟩
  cases hl : lastStore fin.writes (w.1 + k) with
  | none => exact absurd hl hc
  | some y =>
    obtain ⟨h1, h2⟩ := inR hw _ _ hl
    exact ⟨h1, (inRegion_iff m a _).mpr h2⟩

/-- A byte of a store of the accepted walk is writable. -/
theorem fin_writable (hw : writes m a = true) {fin : DState} (hfin : walk m a = .ok fin) {w : Nat × ByteArray}
    (hm : w ∈ fin.writes) (k : Nat) (hk : k < w.2.size) : writableW m a (nv (w.1 + k)) := by
  obtain ⟨h1, _⟩ := h.fin_region hw hfin hm k hk
  right
  refine ⟨hw, fin, hfin, w, hm, ?_, ?_⟩
  · rw [toNat_ofNat_lt h1]; omega
  · rw [toNat_ofNat_lt h1]; omega

/-- `CurAt` after more stores of the accepted walk: the walk's stores are `st.writes ++ ws`. -/
theorem inR_prefix (hw : writes m a = true) {fin : DState} (hfin : walk m a = .ok fin) (st : DState)
    (ws : List (Nat × ByteArray)) (hws : fin.writes = st.writes ++ ws) :
    Ssz.Proofs.Reference.DecodeRequests.WalkStoresIn m a st :=
  Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_prefix m a h.entry hw fin (walk_ok_eq hfin) st ws hws

set_option maxHeartbeats 4000000 in
/-- `mov %rdx, (%r14)`, `mov cnt, 8(%r14)`: the `PartRef` (write mode). -/
theorem pr2_piece {u : Cpu} {s : DState} (co : Core e m a u) (cur : CurAt e m a u s) {j : Nat} {cnt : GPR}
    (ok1 : listed dv j [⟨.mov .q (.mem {base := some .r14, disp := 0#64}) (.reg .rdx), 3⟩] = true)
    (ok2 : listed dv (j + 3) [⟨.mov .q (.mem {base := some .r14, disp := 8#64}) (.reg cnt), 4⟩] = true)
    (pc : u.rip = pcOf dv e.link j) {r c bb k : Nat} (r14 : u.regs.get .r14 = nv r)
    (rdx : u.regs.get .rdx = nv (c - bb)) (hcnt : u.regs.get cnt = nv k) (hbc : bb ≤ c) (hc : c < 2 ^ 64)
    (hk : k < 2 ^ 64) (hw : writes m a = true) {fin : DState} (hfin : walk m a = .ok fin)
    (hmem : partRefWrite r c bb k ∈ fin.writes)
    (hpre : ∃ ws, fin.writes = (s.store (partRefWrite r c bb k)).writes ++ ws) :
    ∃ tr v, DPiece e m a u v tr 2 ∧ Core e m a v ∧ CurAt e m a v (s.store (partRefWrite r c bb k)) ∧
      v.rip = pcOf dv e.link (j + 7) ∧
      tr.map Prod.snd = [⟨.mov .q (.mem {base := some .r14, disp := 0#64}) (.reg .rdx), 3⟩,
        ⟨.mov .q (.mem {base := some .r14, disp := 8#64}) (.reg cnt), 4⟩] ∧
      accessList (observe u (tr.map Prod.snd)) = [⟨true, nv r + 0#64, 8⟩, ⟨true, nv r + 8#64, 8⟩] ∧
      (∀ g, v.regs.get g = u.regs.get g) ∧ (∀ q, stack e q → v.mem.read q = u.mem.read q) := by
  have ds := h.dsp
  have cf := h.cursor_fits
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have wsz := pr_size r c bb k
  have regs : ∀ i, i < 16 → r + i < 2 ^ 64 ∧ InRegion m a (addr (r + i)) := fun i hi => by
    have := h.fin_region hw hfin hmem i (by rw [wsz]; exact hi)
    exact this
  have hr16 : r + 16 ≤ 2 ^ 64 := by have := (regs 15 (by omega)).1; omega
  have wr : ∀ i, i < 16 → writableW m a (nv (r + i)) := fun i hi => h.fin_writable hw hfin hmem i (by rw [wsz]; exact hi)
  have ns : ∀ i, i < 16 → ¬stack e (nv (r + i)) := fun i hi => h.writable_not_stack (wr i hi)
  have nc : ∀ i, i < 16 → ¬code e.link (nv (r + i)) := fun i hi => h.adm.dataApart _ (wr i hi)
  -- 1: [r14] := rdx
  have st1 := movStore_step u co.fr.live .rdx .r14 0#64 3
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ ok1 u pc co.fr.live co.fr.text rfl rfl
    (by
      rw [show accessOf ⟨.mov .q (.mem {base := some .r14, disp := 0#64}) (.reg .rdx), 3⟩ u = _ from
        accessOf_store u 3 .r14 .rdx 0#64]
      intro acc hacc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_wr
      simp only at hi ⊢
      rw [r14]; simp only [BitVec.add_zero]
      rw [← BitVec.ofNat_add]
      exact wr i (by omega)) (by rw [co.fr.rsp]; exact ds)
  generalize hs1 : X86.step ⟨.mov .q (.mem {base := some .r14, disp := 0#64}) (.reg .rdx), 3⟩ u = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact co.fr.live
  have rp1 : s1.rip = pcOf dv e.link (j + 3) := by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next]
  have g1 : ∀ g, s1.regs.get g = u.regs.get g := by intro g; rw [st1]
  have m1 : s1.mem = u.mem.writeSize .q (nv r) (nv (c - bb)) := by
    rw [st1]; show u.mem.writeSize .q (u.regs.get .r14 + 0#64) (u.regs.get .rdx) = _
    rw [r14, rdx]; simp only [BitVec.add_zero]
  have tA : ∀ A, A + 8 ≤ r + 16 → r ≤ A → TextApart e.link (nv A) := by
    intro A hA1 hA2
    apply textApart_nat _ _ (by omega)
    intro q lo hi c'
    have := nc (q.toNat - r) (by omega)
    rw [show r + (q.toNat - r) = q.toNat by omega, show nv q.toNat = q by simp] at this
    exact this c'
  have t1 : TextLoaded e.link s1.mem := by
    rw [m1]; exact (textLoaded_store (tA r (by omega) (by omega))).mpr co.fr.text
  have sp1 : s1.regs.get .rsp = SP e := by rw [g1]; exact co.fr.rsp
  -- 2: [r14 + 8] := cnt
  have st2 := movStore_step s1 l1 cnt .r14 8#64 4
  have p2 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member (j + 3) _ ok2 s1 rp1 l1 t1 rfl rfl
    (by
      rw [show accessOf ⟨.mov .q (.mem {base := some .r14, disp := 8#64}) (.reg cnt), 4⟩ s1 = _ from
        accessOf_store s1 4 .r14 cnt 8#64]
      intro acc hacc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_wr
      simp only at hi ⊢
      rw [g1, r14, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      have := wr (8 + i) (by omega)
      rw [← Nat.add_assoc] at this
      exact this) (by rw [sp1]; exact ds)
  generalize hs2 : X86.step ⟨.mov .q (.mem {base := some .r14, disp := 8#64}) (.reg cnt), 4⟩ s1 = s2 at p2 st2
  have l2 : s2.ms = none := by rw [st2]; exact l1
  have rp2 : s2.rip = pcOf dv e.link (j + 7) := by
    rw [st2]; show s1.rip + _ = _; rw [rp1, pcOf_next]
  have g2 : ∀ g, s2.regs.get g = u.regs.get g := by intro g; rw [st2, g1]
  have m2 : s2.mem = (u.mem.writeSize .q (nv r) (nv (c - bb))).writeSize .q (nv (r + 8)) (nv k) := by
    rw [st2]; show s1.mem.writeSize .q (s1.regs.get .r14 + 8#64) (s1.regs.get cnt) = _
    rw [g1, g1, r14, hcnt, m1, nv_add]; rfl
  have out : ∀ q : Address, (q.toNat < r ∨ r + 16 ≤ q.toNat) → s2.mem.read q = u.mem.read q := by
    intro q hq
    rw [m2, store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
  have stk : ∀ q : Address, stack e q → q.toNat < r ∨ r + 16 ≤ q.toNat := by
    intro q hq
    by_contra c0
    have := ns (q.toNat - r) (by omega)
    rw [show r + (q.toNat - r) = q.toNat by omega, show nv q.toNat = q by simp] at this
    exact this hq
  have cod : ∀ q : Address, code e.link q → q.toNat < r ∨ r + 16 ≤ q.toNat := by
    intro q hq
    by_contra c0
    have := nc (q.toNat - r) (by omega)
    rw [show r + (q.toNat - r) = q.toNat by omega, show nv q.toNat = q by simp] at this
    exact this hq
  have curOut : ∀ q : Address, Within a.cursor 16 q → q.toNat < r ∨ r + 16 ≤ q.toNat := by
    intro q hq
    by_contra c0
    have := (regs (q.toNat - r) (by omega)).2
    rw [show r + (q.toNat - r) = q.toNat by omega, addr_toNat] at this
    exact (region_apart' h.entry hw q this).1 hq
  have hP : (s.store (partRefWrite r c bb k)).writes = s.writes ++ [(r, u64Bytes (c - bb) ++ u64Bytes k)] := rfl
  have both := p1.append p2
  have df : s2.flags.df = false := by rw [both.run.df]; exact co.fr.df
  have core : Core e m a s2 := h.core_chg_of_df co l2 df (fun g _ => g2 g) (fun q hq => by
    rcases hq with s' | c'
    · exact out q (stk q s')
    · exact out q (cod q c'))
  have reads : accessList (observe u [⟨.mov .q (.mem {base := some .r14, disp := 0#64}) (.reg .rdx), 3⟩,
      ⟨.mov .q (.mem {base := some .r14, disp := 8#64}) (.reg cnt), 4⟩]) =
      [⟨true, nv r + 0#64, 8⟩, ⟨true, nv r + 8#64, 8⟩] := by
    simp only [observe, accessList, List.flatMap_cons, List.flatMap_nil, accessOf_store, hs1, g1, r14,
      List.cons_append, List.nil_append]
  refine ⟨_, s2, both, core, ?_, rp2, rfl, reads, g2, fun q hq => out q (stk q hq)⟩
  refine ⟨?_, ?_, fun hw' => ?_, fun q nsq ncq hin => ?_, ?_⟩
  · show u64At s2.mem.read a.cursor = s.pos
    rw [u64At_congr' (M' := u.mem.read) a.cursor (fun j hj => out _ (curOut _ (by
      unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega)))]
    exact cur.pos
  · show u64At s2.mem.read (a.cursor + 8) = s.next % 2 ^ 64
    rw [u64At_congr' (M' := u.mem.read) (a.cursor + 8) (fun j hj => out _ (curOut _ (by
      unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega)))]
    exact cur.next
  · show HoldsStores s2.mem.read (s.store (partRefWrite r c bb k)).writes
    rw [hP, m2]
    exact h.store16_holds hr16 (by omega) hk (cur.stores hw') (fun x y hl => (cur.inR hw' x y hl).1)
  · show s2.mem.read q = m q
    have hq : q.toNat < r ∨ r + 16 ≤ q.toNat := by
      by_contra c0
      apply hin hw
      refine ⟨partRefWrite r c bb k, by rw [hP]; exact List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
      · show r ≤ q.toNat; omega
      · show q.toNat < r + (partRefWrite r c bb k).2.size; rw [wsz]; omega
    rw [out q hq]
    exact cur.keep q nsq ncq (fun hw2 hin2 => hin hw2 (by
      obtain ⟨w, hwm, h1, h2⟩ := hin2
      exact ⟨w, by rw [hP]; exact List.mem_append_left _ hwm, h1, h2⟩))
  · obtain ⟨ws, hws⟩ := hpre
    exact h.inR_prefix hw hfin _ ws hws

/-- The relative native stores extend a reached decoder state. -/
theorem bd_pr2 {u : Cpu} {n : Nat} {s : DState} (b : Bd e m a u n s) {j : Nat} {cnt : GPR}
    (ok1 : listed dv j [⟨.mov .q (.mem {base := some .r14, disp := 0#64}) (.reg .rdx), 3⟩] = true)
    (ok2 : listed dv (j + 3) [⟨.mov .q (.mem {base := some .r14, disp := 8#64}) (.reg cnt), 4⟩] = true)
    (pc : u.rip = pcOf dv e.link j) {r c bb k : Nat} (r14 : u.regs.get .r14 = nv r)
    (rdx : u.regs.get .rdx = nv (c - bb)) (hcnt : u.regs.get cnt = nv k) (hbc : bb ≤ c) (hc : c < 2 ^ 64)
    (hk : k < 2 ^ 64) (hw : writes m a = true) {fin : DState} (hfin : walk m a = .ok fin)
    (hmem : partRefWrite r c bb k ∈ fin.writes)
    (hpre : ∃ ws, fin.writes = (s.store (partRefWrite r c bb k)).writes ++ ws) :
    ∃ v, Bd e m a v (n + 2) (s.store (partRefWrite r c bb k)) ∧ v.rip = pcOf dv e.link (j + 7) ∧
      (∀ g, v.regs.get g = u.regs.get g) ∧ (∀ q, stack e q → v.mem.read q = u.mem.read q) := by
  obtain ⟨tr, v, P, core, cur, pc', _, _, regs, keep⟩ :=
    h.pr2_piece b.core b.cur ok1 ok2 pc r14 rdx hcnt hbc hc hk hw hfin hmem hpre
  exact ⟨v, ⟨b.reach.append P, core, cur⟩, pc', regs, keep⟩

end Setup

end Ssz.X86_64.ssz_decode_value
