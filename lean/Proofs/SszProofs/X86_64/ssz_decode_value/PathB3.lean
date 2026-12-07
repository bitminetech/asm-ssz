import SszProofs.X86_64.ssz_decode_value.PathB2

/-! Group (b) on x86-64: `rep movsb` of the part bytes (write mode).

- `Setup.copy_piece`: `r` byte moves as a piece, over ranges that do not overlap.
- `Setup.bd_copy`: from a body state at `rep movsb` (RSI = source, RDI = target, RCX = count), the
  accepted walk's store `(T, bytesAt m S k)`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_level_leaf (copyMem copyAcc movsb_step movsb_done movsb_acc movsb_acc_done byte_outside movsbI)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- `rep movsb` of `r` bytes from `S` to `T` at offset `j` as a piece. -/
theorem copy_piece (j : Nat) (ok : listed dv j [movsbI] = true) :
    ∀ (r : Nat) (u : Cpu) (S T : Nat), u.ms = none → u.rip = pcOf dv e.link j → u.flags.df = false →
      u.regs.get .rsp = SP e → TextLoaded e.link u.mem → u.regs.get .rsi = nv S → u.regs.get .rdi = nv T →
      u.regs.get .rcx = nv r → r < 2 ^ 64 → (∀ k < r, Allowed m a false (nv (S + k))) →
      (∀ k < r, writableW m a (nv (T + k))) → S + r ≤ 2 ^ 64 → T + r ≤ 2 ^ 64 →
      ∃ tr t, DPiece e m a u t tr (r + 1) ∧ t.ms = none ∧ t.rip = pcOf dv e.link (j + 2) ∧ t.flags = u.flags ∧
        t.mem = copyMem u.mem (nv S) (nv T) r ∧ t.regs.get .rcx = 0 ∧ t.regs.get .rsp = SP e ∧
        TextLoaded e.link t.mem ∧
        (∀ g, g ≠ .rsi → g ≠ .rdi → g ≠ .rcx → t.regs.get g = u.regs.get g) := by
  have ds := h.dsp
  intro r
  induction r with
  | zero =>
    intro u S T live pc df sp text si di cx _ _ _ _ _
    have z : u.regs.get .rcx = 0 := by rw [cx]; rfl
    have st : X86.step movsbI u = {u with rip := u.rip + BitVec.ofNat 64 2} := movsb_done u live 2 z
    have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j movsbI ok u pc live text rfl rfl
      (by rw [movsbI, movsb_acc_done u 2 z]; exact safeAcc_nil _ _) (by rw [sp]; exact ds)
    rw [st] at p
    exact ⟨_, _, p, live, by show u.rip + _ = _; rw [pc, pcOf_next], rfl, rfl, z, sp, text, fun _ _ _ _ => rfl⟩
  | succ r ih =>
    intro u S T live pc df sp text si di cx hr rd wr hS hT
    have nz : u.regs.get .rcx ≠ 0 := by
      rw [cx]; intro c
      have := congrArg BitVec.toNat c
      rw [toNat_ofNat_lt hr] at this; simp at this
    have st := movsb_step u live 2 nz df
    have r0 := rd 0 (by omega)
    have w0 := wr 0 (by omega)
    rw [Nat.add_zero] at r0 w0
    have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j movsbI ok u pc live text rfl rfl
      (by
        rw [movsbI, movsb_acc u 2 nz, si, di]
        intro acc hacc k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        rcases hacc with rfl | rfl <;> simp only at hk ⊢ <;>
          (have : k = 0 := by omega
           subst this)
        · right; right; simpa using r0
        · right; right; simpa [Allowed] using w0) (by rw [sp]; exact ds)
    have nc : ¬code e.link (nv T) := h.adm.dataApart _ w0
    have t1 : TextLoaded e.link (X86.step movsbI u).mem := by
      rw [movsbI, st]
      show TextLoaded e.link (u.mem.writeSize .b (u.regs.get .rdi) (u.mem.readSize .b (u.regs.get .rsi)))
      apply TextLoaded.frame _ text
      intro p hp
      rw [di]
      apply byte_outside
      intro c0
      apply nc
      rw [← c0]; exact Or.inl hp
    obtain ⟨tr, t, p2, lt, pt, ft, mt, cxt, spt, tt, others⟩ := ih (X86.step movsbI u) (S + 1) (T + 1)
      (by rw [movsbI, st]; exact live) (by rw [movsbI, st]; exact pc) (by rw [movsbI, st]; exact df)
      (by rw [movsbI, st]; simpa [Regs.get_set_ne] using sp) t1
      (by rw [movsbI, st]; simp [Regs.get_set_ne, si, nv_add]) (by rw [movsbI, st]; simp [Regs.get_set_ne, di, nv_add])
      (by rw [movsbI, st]; simp only [Regs.get_set_same, cx]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; simp; omega) (by omega)
      (fun k hk => by rw [show S + 1 + k = S + (k + 1) by omega]; exact rd _ (by omega))
      (fun k hk => by rw [show T + 1 + k = T + (k + 1) by omega]; exact wr _ (by omega))
      (by omega) (by omega)
    refine ⟨_, t, (p1.append p2).congr rfl (by omega), lt, pt, by rw [ft, movsbI, st], ?_, cxt, spt, tt, ?_⟩
    · rw [mt, movsbI, st]
      show _ = copyMem (u.mem.writeSize .b (nv T) (u.mem.readSize .b (nv S))) (nv S + 1#64) (nv T + 1#64) r
      rw [si, di, show nv S + 1#64 = nv (S + 1) by rw [nv_add]; rfl, show nv T + 1#64 = nv (T + 1) by rw [nv_add]; rfl]
    · intro g n1 n2 n3
      rw [others g n1 n2 n3, movsbI, st]
      simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
        Regs.get_set_ne _ _ _ _ (Ne.symm n3)]

set_option maxHeartbeats 4000000 in
/-- `rep movsb`: the accepted walk's store `(T, bytesAt m S k)` (write mode). -/
theorem value_copy_piece {u : Cpu} {s : DState} (co : Core e m a u) (cur : CurAt e m a u s) {j : Nat}
    (ok : listed dv j [movsbI] = true) (pc : u.rip = pcOf dv e.link j) {S T k : Nat}
    (rsi : u.regs.get .rsi = nv S) (rdi : u.regs.get .rdi = nv T) (rcx : u.regs.get .rcx = nv k)
    (hk : k < 2 ^ 64) (hS : S + k ≤ 2 ^ 64) (hT : T + k ≤ 2 ^ 64)
    (hsrc : ∀ q : Nat, S ≤ q → q < S + k → Within (pos m a) (endAddr m a - pos m a) (addr q))
    (hw : writes m a = true) {fin : DState} (hfin : walk m a = .ok fin)
    (hmem : (T, bytesAt m S k) ∈ fin.writes)
    (hpre : ∃ ws, fin.writes = (s.store (T, bytesAt m S k)).writes ++ ws) :
    ∃ tr v, DPiece e m a u v tr (k + 1) ∧ Core e m a v ∧ CurAt e m a v (s.store (T, bytesAt m S k)) ∧
      v.rip = pcOf dv e.link (j + 2) ∧
      v.regs.get .rcx = 0 ∧
      (∀ g, g ≠ .rsi → g ≠ .rdi → g ≠ .rcx → v.regs.get g = u.regs.get g) ∧
      (∀ q, stack e q → v.mem.read q = u.mem.read q) := by
  have wsz : (bytesAt m S k).size = k := bytesAt_size m S k
  have regs : ∀ i, i < k → T + i < 2 ^ 64 ∧ InRegion m a (addr (T + i)) := fun i hi =>
    h.fin_region hw hfin hmem i (by show i < (bytesAt m S k).size; rw [wsz]; exact hi)
  have wr : ∀ i, i < k → writableW m a (nv (T + i)) := fun i hi =>
    h.fin_writable hw hfin hmem i (by show i < (bytesAt m S k).size; rw [wsz]; exact hi)
  have ap := ranges_apart h.entry hw S T k hsrc (fun i hi => (regs i hi).2) hT hS
  have rd : ∀ i, i < k → Allowed m a false (nv (S + i)) := fun i hi => by
    apply allowed_rd
    left
    right; right; right
    have := hsrc (S + i) (by omega) (by omega)
    unfold Within at this ⊢
    rw [toNat_ofNat_lt (by omega)]
    unfold addr at this
    rw [toNat_ofNat_lt (by omega)] at this
    exact this
  obtain ⟨tr, t, P, lt, pt, ft, mt, cxt, spt, tt, others⟩ := h.copy_piece j ok k u S T co.fr.live pc co.fr.df co.fr.rsp
    co.fr.text rsi rdi rcx hk rd wr hS hT
  have hout : ∀ q : Address, (q.toNat < T ∨ T + k ≤ q.toNat) → t.mem.read q = u.mem.read q := by
    intro q hq
    have := copyMem_nat' k u.mem S T hS hT ap q.toNat q.isLt
    rw [show nv q.toNat = q by simp, if_neg (by omega)] at this
    rw [mt]; exact this
  have ns : ∀ i, i < k → ¬stack e (nv (T + i)) := fun i hi => h.writable_not_stack (wr i hi)
  have nc : ∀ i, i < k → ¬code e.link (nv (T + i)) := fun i hi => h.adm.dataApart _ (wr i hi)
  have inT : ∀ q : Address, T ≤ q.toNat → q.toNat < T + k → q = nv (T + (q.toNat - T)) := by
    intro q h1 h2
    rw [show T + (q.toNat - T) = q.toNat by omega]; simp
  have stk : ∀ q : Address, stack e q → q.toNat < T ∨ T + k ≤ q.toNat := by
    intro q hq
    by_contra c0
    have := ns (q.toNat - T) (by omega)
    rw [← inT q (by omega) (by omega)] at this
    exact this hq
  have cod : ∀ q : Address, code e.link q → q.toNat < T ∨ T + k ≤ q.toNat := by
    intro q hq
    by_contra c0
    have := nc (q.toNat - T) (by omega)
    rw [← inT q (by omega) (by omega)] at this
    exact this hq
  have curOut : ∀ q : Address, Within a.cursor 16 q → q.toNat < T ∨ T + k ≤ q.toNat := by
    intro q hq
    by_contra c0
    have := (regs (q.toNat - T) (by omega)).2
    rw [show T + (q.toNat - T) = q.toNat by omega, addr_toNat] at this
    exact (region_apart' h.entry hw q this).1 hq
  have hP : (s.store (T, bytesAt m S k)).writes = s.writes ++ [(T, bytesAt m S k)] := rfl
  have cf := h.cursor_fits
  have df : t.flags.df = false := by rw [ft]; exact co.fr.df
  have core : Core e m a t := h.core_chg_of_df co lt df
    (fun g hg => others g (by rintro rfl; exact hg (by decide))
      (by rintro rfl; exact hg (by decide)) (by rintro rfl; exact hg (by decide))) (fun q hq => by
      rcases hq with s' | c'
      · exact hout q (stk q s')
      · exact hout q (cod q c'))
  refine ⟨tr, t, P, core, ?_, pt, cxt, others, fun q hq => hout q (stk q hq)⟩
  · refine ⟨?_, ?_, fun hw' => ?_, fun q nsq ncq hin => ?_, ?_⟩
    · show u64At t.mem.read a.cursor = s.pos
      rw [u64At_congr' (M' := u.mem.read) a.cursor (fun j hj => hout _ (curOut _ (by
        unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega)))]
      exact cur.pos
    · show u64At t.mem.read (a.cursor + 8) = s.next % 2 ^ 64
      rw [u64At_congr' (M' := u.mem.read) (a.cursor + 8) (fun j hj => hout _ (curOut _ (by
        unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega)))]
      exact cur.next
    · show HoldsStores t.mem.read (s.store (T, bytesAt m S k)).writes
      rw [hP]
      apply holds_append' (cur.stores hw') (fun x y hl => (cur.inR hw' x y hl).1)
      · intro q hq
        apply hout
        by_contra c0
        exact hq ⟨(T, bytesAt m S k), List.mem_cons_self, show T ≤ q.toNat by omega,
          show q.toNat < T + (bytesAt m S k).size by rw [wsz]; omega⟩
      · intro x y hl
        rw [Ssz.Proofs.Reference.DecodeStores.lastStore_single] at hl
        by_cases hin : T ≤ x ∧ x < T + (bytesAt m S k).size
        · rw [if_pos hin] at hl
          simp only [Option.some.injEq] at hl
          subst hl
          rw [wsz] at hin
          have hx64 : x < 2 ^ 64 := by omega
          have hc := copyMem_nat' k u.mem S T hS hT ap x hx64
          rw [if_pos hin] at hc
          have enc := h.enc_byte cur (nv (S + (x - T))) (by
            have := hsrc (S + (x - T)) (by omega) (by omega)
            exact this)
          unfold byteAt
          rw [Ssz.Proofs.Reference.DecodeStores.bytesAt_get! (m := m) S k (x - T) (by omega)]
          unfold byteAt
          show (⟨t.mem.read (nv x)⟩ : UInt8) = ⟨m (nv (S + (x - T)))⟩
          rw [mt, hc, enc]
        · rw [if_neg hin] at hl; cases hl
    · show t.mem.read q = m q
      have hq : q.toNat < T ∨ T + k ≤ q.toNat := by
        by_contra c0
        apply hin hw
        refine ⟨(T, bytesAt m S k), by rw [hP]; exact List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
        · show T ≤ q.toNat; omega
        · show q.toNat < T + (bytesAt m S k).size; rw [wsz]; omega
      rw [hout q hq]
      exact cur.keep q nsq ncq (fun hw2 hin2 => hin hw2 (by
        obtain ⟨w, hwm, h1, h2⟩ := hin2
        exact ⟨w, by rw [hP]; exact List.mem_append_left _ hwm, h1, h2⟩))
    · obtain ⟨ws, hws⟩ := hpre
      exact h.inR_prefix hw hfin _ ws hws

/-- The relative native copy extends a reached decoder state. -/
theorem bd_copy {u : Cpu} {n : Nat} {s : DState} (b : Bd e m a u n s) {j : Nat}
    (ok : listed dv j [movsbI] = true) (pc : u.rip = pcOf dv e.link j) {S T k : Nat}
    (rsi : u.regs.get .rsi = nv S) (rdi : u.regs.get .rdi = nv T) (rcx : u.regs.get .rcx = nv k)
    (hk : k < 2 ^ 64) (hS : S + k ≤ 2 ^ 64) (hT : T + k ≤ 2 ^ 64)
    (hsrc : ∀ q : Nat, S ≤ q → q < S + k → Within (pos m a) (endAddr m a - pos m a) (addr q))
    (hw : writes m a = true) {fin : DState} (hfin : walk m a = .ok fin)
    (hmem : (T, bytesAt m S k) ∈ fin.writes)
    (hpre : ∃ ws, fin.writes = (s.store (T, bytesAt m S k)).writes ++ ws) :
    ∃ v, Bd e m a v (n + (k + 1)) (s.store (T, bytesAt m S k)) ∧ v.rip = pcOf dv e.link (j + 2) ∧
      v.regs.get .rcx = 0 ∧
      (∀ g, g ≠ .rsi → g ≠ .rdi → g ≠ .rcx → v.regs.get g = u.regs.get g) ∧
      (∀ q, stack e q → v.mem.read q = u.mem.read q) := by
  obtain ⟨tr, v, P, core, cur, pc', rcx', regs, keep⟩ :=
    h.value_copy_piece b.core b.cur ok pc rsi rdi rcx hk hS hT hsrc hw hfin hmem hpre
  exact ⟨v, ⟨b.reach.append P, core, cur⟩, pc', rcx', regs, keep⟩

end Setup

end Ssz.X86_64.ssz_decode_value
