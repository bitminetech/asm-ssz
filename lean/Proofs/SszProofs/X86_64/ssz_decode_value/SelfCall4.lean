import SszProofs.X86_64.ssz_decode_value.SelfCall3

/-! The self call of `ssz_decode_value` on x86-64, part 4: the state after the callee
returned (`Setup.after_call`: the frame from `SP` up kept, the callee-saved registers, the
callee's status and, on acceptance, `CurAt` of the caller's walk state after the call). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall ChildSetup childArgs childFuel)

theorem allowed_rd {m : Bytes} {a : Args} {p : Address} (hp : readable m a p ∨ writableW m a p) :
    Allowed m a false p := by
  unfold Allowed; rw [if_neg (by decide)]
  rcases hp with r | w
  · exact Or.inl (Or.inl r)
  · exact Or.inr w

theorem allowed_rdW {m : Bytes} {a : Args} {p : Address} (hp : readableW m a p ∨ writableW m a p) :
    Allowed m a false p := by
  unfold Allowed; rw [if_neg (by decide)]; exact hp

theorem allowed_wr {m : Bytes} {a : Args} {p : Address} (hp : writableW m a p) : Allowed m a true p := by
  unfold Allowed; rw [if_pos rfl]; exact hp

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem sp_off (d k : Nat) (hd : d + k < 176) :
    (SP e + BitVec.ofNat 64 d + BitVec.ofNat 64 k).toNat = rE e - 168 + d + k := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  rw [h.sp_add, ← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]

/-- The child leaves the caller's live registers and frame intact. -/
theorem after_call_frame {u f : Cpu} {J j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (c : CallAt e m a u J j t sc st') (b2 : 184 ≤ e.bound) {room : Nat}
    (cwr : ∀ p, writableW (mcall e u J).read (childArgs m a j (rE e - 168) room) p → writableW m a p)
    (hun : ∀ p, ¬writableW (mcall e u J).read (childArgs m a j (rE e - 168) room) p →
      (¬stack e p ∨ rE e - 168 ≤ p.toNat) → f.mem.read p = (mcall e u J).read p)
    (hres : AfterResult e m a f j t sc st')
    (live : f.ms = none) (text : TextLoaded e.link f.mem) (df : f.flags.df = false)
    (rsp : f.regs.get .rsp = SP e) (rip : f.rip = pcOf dv e.link (J + 5))
    (regs : ∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g) :
    AfterCall e m a u f J j t sc st' := by
  have fr := c.core.fr
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have frame : ∀ q : Address, rE e - 168 ≤ q.toNat → q.toNat < rE e + 8 → f.mem.read q = u.mem.read q := by
    intro q lo hi
    have sq : stack e q := by
      have : q = nv q.toNat := by simp
      rw [this]; exact h.stack_nat _ (by omega) hi
    rw [hun q (fun w => h.writable_not_stack (cwr q w) sq) (Or.inr lo), h.mcall_high b2 u J q lo]
  have loc : ∀ d, d + 8 ≤ 168 →
      f.mem.readSize .q (SP e + BitVec.ofNat 64 d) = u.mem.readSize .q (SP e + BitVec.ofNat 64 d) := by
    intro d hd
    apply load_congr
    intro k hk
    have := h.sp_off d k (by omega)
    exact frame _ (by omega) (by omega)
  have core : Core e m a f := by
    refine ⟨⟨live, text, df, rsp, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [regs .r13 (by simp [calleeSaved])]; exact fr.r13
    · intro p lo hi; rw [frame p (by omega) hi]; exact fr.saved p lo hi
    · show f.mem.readSize .q (SP e + BitVec.ofNat 64 0x20) = _; rw [loc 0x20 (by omega)]; exact fr.pos0
    · show f.mem.readSize .q (SP e + BitVec.ofNat 64 0x28) = _; rw [loc 0x28 (by omega)]; exact fr.next0
    · rw [regs .rbx (by simp [calleeSaved])]; exact c.core.rbx
    · rw [regs .r12 (by simp [calleeSaved])]; exact c.core.r12
    · show f.mem.readSize .q (SP e + BitVec.ofNat 64 0x30) = _; rw [loc 0x30 (by omega)]; exact c.core.slotP
    · show f.mem.readSize .q (SP e + BitVec.ofNat 64 0x38) = _; rw [loc 0x38 (by omega)]; exact c.core.slotForm
    · show f.mem.readSize .q (SP e + BitVec.ofNat 64 0x40) = _; rw [loc 0x40 (by omega)]; exact c.core.kind
  refine ⟨core, rip, regs, fun q hq lo => ?_, hres⟩
  rw [h.sp_toNat] at lo
  have := (h.stack_iff q).mp hq
  exact frame q lo (by omega)

/-- The state after the callee returned. -/
theorem after_call {u f : Cpu} {J j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (c : CallAt e m a u J j t sc st') (ci : ChildIn m a j t sc st') (b2 : 184 ≤ e.bound) {room : Nat}
    (hs : ChildSetup m (mcall e u J).read a (rE e - 168) t sc st')
    (hun : ∀ p, ¬writableW (mcall e u J).read (childArgs m a j (rE e - 168) room) p →
      (¬stack e p ∨ rE e - 168 ≤ p.toNat) → f.mem.read p = (mcall e u J).read p)
    (hres : resultW (mcall e u J).read (childArgs m a j (rE e - 168) room) (f.regs.get .rax).toNat f.mem.read)
    (live : f.ms = none) (text : TextLoaded e.link f.mem) (df : f.flags.df = false)
    (rsp : f.regs.get .rsp = SP e) (rip : f.rip = pcOf dv e.link (J + 5))
    (regs : ∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g) :
    AfterCall e m a u f J j t sc st' := by
  have he := h.entry
  have cwr := fun p hp => child_wr (room := room) he hs c.top ci p hp
  obtain ⟨_, _, _, _, _, _, _, hwr⟩ :=
    Ssz.Proofs.Reference.CallSite.DecodeChild.child_nums (j := j) (room := room) he.1 hs
  refine h.after_call_frame c b2 cwr hun ?_ live text df rsp rip regs
  unfold AfterResult
  have hcw := child_walk (room := room) he hs c.top
  cases hk : kid m a j t sc st' with
  | error c0 =>
    have hwk := (hcw.1 c0).mpr hk
    unfold resultW at hres
    rw [hwk] at hres
    dsimp only at hres
    have hlt : c0 < 2 ^ 64 := by rw [← hres]; exact (f.regs.get .rax).isLt
    refine ⟨?_, hlt, fun hw0 p ns nc => ?_⟩
    · apply BitVec.eq_of_toNat_eq; rw [hres, toNat_ofNat_lt hlt]
    · have nw : ¬writableW (mcall e u J).read (childArgs m a j (rE e - 168) room) p := by
        rintro (hc | ⟨hw, _⟩)
        · exact nc hc
        · rw [hwr, hw0] at hw; cases hw
      rw [hun p nw (Or.inl ns), h.mcall_other b2 u J p ns]
      exact c.cur.keep p ns nc (fun hw => by rw [hw0] at hw; cases hw)
  | ok r =>
    cases hr0 : walk (mcall e u J).read (childArgs m a j (rE e - 168) room) with
    | error c1 => rw [(hcw.1 c1).mp hr0] at hk; cases hk
    | ok r0 =>
      obtain ⟨ws, hk2, hls⟩ := hcw.2 r0 hr0
      rw [hk] at hk2
      cases hk2
      unfold resultW at hres
      rw [hr0] at hres
      dsimp only at hres
      obtain ⟨hst, hpos, hnext, hhs⟩ := hres
      have hn : r0.next < 2 ^ 64 := by rw [← hnext]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
      refine ⟨BitVec.eq_of_toNat_eq (by rw [hst]; rfl),
        ⟨hpos, hnext.trans (Nat.mod_eq_of_lt hn).symm, ?_, ?_, ?_⟩⟩
      · -- the stores
        intro hw p x hp
        change lastStore (st'.writes ++ ws) p = some x at hp
        have hw' : writes (mcall e u J).read (childArgs m a j (rE e - 168) room) = true := by rw [hwr]; exact hw
        rw [Ssz.X86_64.ssz_decode_value.lastStore_append] at hp
        cases hl : lastStore ws p with
        | some y =>
          rw [hl] at hp
          have hy : lastStore r0.writes p = some y := by rw [← hls p]; exact hl
          have := hhs hw' p y hy
          cases hp; exact this
        | none =>
          rw [hl] at hp
          obtain ⟨hp64, hreg⟩ := c.cur.inR hw p x hp
          have hx := c.cur.stores hw p x hp
          have hpa : (addr p).toNat = p := Ssz.Proofs.Reference.CallSite.DecodeChild.addr_toNat p hp64
          have ins : InStores st'.writes (addr p) := by
            obtain ⟨w, hwm, h1, h2⟩ := lastStore_some _ _ _ hp
            exact ⟨w, hwm, by rw [hpa]; exact h1, by rw [hpa]; exact h2⟩
          have ns : ¬stack e (addr p) := h.writable_not_stack (pre_writable he hw c.top ci _ ins)
          have nw : ¬writableW (mcall e u J).read (childArgs m a j (rE e - 168) room) (addr p) := by
            rintro (hc | ⟨_, r1, hr1, hin⟩)
            · exact (region_apart' he hw (addr p) ((inRegion_iff m a _).mpr hreg)).1 hc
            · rw [hr0] at hr1
              cases hr1
              obtain ⟨w, hwm, h1, h2⟩ := inStores_of_last hls hin
              have := lastStore_cover ws (addr p).toNat ⟨w, hwm, h1, h2⟩
              rw [hpa] at this
              exact this hl
          unfold byteAt at hx ⊢
          rw [hun _ nw (Or.inl ns), h.mcall_other b2 u J _ ns]
          exact hx
      · -- off the stores, the entry memory
        intro p ns nc hnin
        have nw : ¬writableW (mcall e u J).read (childArgs m a j (rE e - 168) room) p := by
          rintro (hc | ⟨hw', r1, hr1, hin⟩)
          · exact nc hc
          · rw [hr0] at hr1
            cases hr1
            have hw : writes m a = true := by rw [← hwr]; exact hw'
            apply hnin hw
            obtain ⟨w, hwm, h1, h2⟩ := inStores_of_last hls hin
            exact ⟨w, List.mem_append_right _ hwm, h1, h2⟩
        rw [hun p nw (Or.inl ns), h.mcall_other b2 u J p ns]
        exact c.cur.keep p ns nc (fun hw hin => hnin hw (by
          obtain ⟨w, hwm, h1, h2⟩ := hin
          exact ⟨w, List.mem_append_left _ hwm, h1, h2⟩))
      · -- the stores lie in the value region
        have hk' : decWalk (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st' =
            .ok ⟨r0.pos, r0.next, st'.writes ++ ws⟩ := hk
        exact Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_call he c.top hk' c.cur.inR

end Setup

end Ssz.X86_64.ssz_decode_value
