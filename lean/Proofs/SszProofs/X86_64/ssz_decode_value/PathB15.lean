import SszProofs.X86_64.ssz_decode_value.PathB14

/-! Group (b) on x86-64: the `BitList` part from 704: locals, `cursor.pos`, the `PartRef` and the copy. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt step_part)
open Crypto.ARM64.Imported (DataAccess)

theorem lastStore_cp (ws : List (Nat × ByteArray)) (c k : Nat) (B : ByteArray) (hk : k < B.size) :
    lastStore (ws ++ [(c, B)]) (c + k) = some B[k]! := by
  rw [Ssz.X86_64.ssz_decode_value.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    if_pos (by omega), Nat.add_sub_cancel_left]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
theorem bs_store {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) (j1967 : J1967 SB e m a) {r bb : Nat}
    {stp : DState} (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp)
    (hk : (nd m a).kind = kindBitList) {d : Nat} (hd8 : d < 8) {u : Cpu} {n : Nat}
    (b : Bd e m a u n stp) (pc : u.rip = pcOf dv e.link 704) (rk : Rk u r bb (scope m a))
    (hT : ¬endAddr m a < stp.pos + scope m a) (hS0 : ¬scope m a = 0) (hpos : stp.pos = pos m a)
    (hS57 : scope m a < 2 ^ 57) (rax : u.regs.get .rax = nv (d + 8 * (scope m a - 1)))
    (rsi : u.regs.get .rsi = nv stp.pos) (rdi : u.regs.get .rdi = nv (stp.pos + scope m a))
    (l60 : u.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d) (hnb : n ≤ 2 ^ 58 + 10)
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (bsSt m a r bb stp d))) : Fin SB e m a := by
  have he := h.entry
  obtain ⟨hw0, hpos', hbn⟩ := partAt_facts he hp
  have hE := e56_of_entry he
  have hPE := pe_of_entry he
  have hS := scope_lt64 m a
  have hnx0 := h.next_lt hstep
  have hnx : stp.next + roundUp8 ((d + 8 * (scope m a - 1) + 7) / 8) < 2 ^ 64 := hnx0
  have hle := le_rnd8 ((d + 8 * (scope m a - 1) + 7) / 8)
  have hc64 : stp.next < 2 ^ 64 := by omega
  generalize hbits : d + 8 * (scope m a - 1) = bits at rax hstep hnx hle
  generalize hdata : (bits + 7) / 8 = data at hstep hnx hle
  have hbits64 : bits < 2 ^ 64 := by omega
  have hdS : data ≤ scope m a := by omega
  have hd57 : data < 2 ^ 57 := by omega
  -- 704: local 0x48 := rax
  obtain ⟨v1, b1, r1, g1, hk1, l48_1, lk1⟩ := h.bd_stLocal b (j := 704) (len := 5) (src := .rax) (d := 0x48)
    ⟨by omega, by omega⟩ i704_l pc
  have l48a : v1.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv bits := by rw [l48_1, rax]
  have l60a : v1.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d := by
    rw [lk1 0x60 (by omega) (Or.inr (by omega))]; exact l60
  have rk1 : Rk v1 r bb (scope m a) := rk.same g1
  have rsi1 : v1.regs.get .rsi = nv stp.pos := by rw [g1]; exact rsi
  have rdi1 : v1.regs.get .rdi = nv (stp.pos + scope m a) := by rw [g1]; exact rdi
  -- 709: cursor.pos := rdi
  obtain ⟨v2, b2, r2, m2, g2⟩ := h.bd_stPos b1 (j := 709) (len := 4) (src := .rdi) i709_l r1
    (x := stp.pos + scope m a) (by omega) rdi1
  have hs2 := h.hstk_cur (Or.inl rfl) m2
  have l48b : v2.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv bits := by
    rw [h.loc_keep hs2 0x48 (by omega)]; exact l48a
  have l60b : v2.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d := by
    rw [h.loc_keep hs2 0x60 (by omega)]; exact l60a
  have rk2 : Rk v2 r bb (scope m a) := rk1.same g2
  have rsi2 : v2.regs.get .rsi = nv stp.pos := by rw [g2]; exact rsi1
  -- 713: rax += 7; 717: shr 3; 721: local 0x50 := rax
  obtain ⟨v3, b3, r3, m3, x3, g3⟩ := h.bd_addRI b2 (j := 713) (len := 4) (d := .rax) (imm := 7#64) (by decide) i713_l r2
  have x3' : v3.regs.get .rax = nv (bits + 7) := by rw [x3, g2, g1, rax, nv_add]; rfl
  obtain ⟨v4, b4, r4, m4, x4, g4⟩ := h.bd_shr3 b3 (j := 717) (r := .rax) (by decide) i717_l r3
  have x4' : v4.regs.get .rax = nv data := by rw [x4, x3', shr3_nv (by omega), hdata]
  obtain ⟨v5, b5, r5, g5, hk5, l50_5, lk5⟩ := h.bd_stLocal b4 (j := 721) (len := 5) (src := .rax) (d := 0x50)
    ⟨by omega, by omega⟩ i721_l r4
  have l50a : v5.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data := by rw [l50_5, x4']
  have l48c : v5.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv bits := by
    rw [lk5 0x48 (by omega) (Or.inl (by omega)), m4, m3]; exact l48b
  have l60c : v5.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d := by
    rw [lk5 0x60 (by omega) (Or.inr (by omega)), m4, m3]; exact l60b
  have rk5 : Rk v5 r bb (scope m a) := ((rk2.step g3 (by decide)).step g4 (by decide)).same g5
  have rsi5 : v5.regs.get .rsi = nv stp.pos := by
    rw [g5, g4 _ (by decide), g3 _ (by decide)]; exact rsi2
  -- 726: r8 := cursor.next; 730: r9 := local 0x48
  obtain ⟨v6, b6, r6, m6, x6, g6, _⟩ := h.bd_ld b5 (j := 726) (len := 4) (dst := .r8) (base := .r13) (disp := 8#64)
    (by decide) i726_l r5 (h.cur_safe b5.core 8 (Or.inr rfl))
  have w8 := h.cur8_word b5.core b5.cur
  have r8_6 : v6.regs.get .r8 = nv stp.next := by rw [x6]; exact w8
  obtain ⟨v7, b7, r7, m7, x7, g7, _⟩ := h.bd_ld b6 (j := 730) (len := 5) (dst := .r9) (base := .rsp) (disp := 0x48#64)
    (by decide) i730_l r6 (h.local_safe b6.core 0x48 (by omega))
  have r9_7 : v7.regs.get .r9 = nv bits := by rw [x7, h.ld_local b6.core 0x48, m6]; exact l48c
  have r8_7 : v7.regs.get .r8 = nv stp.next := by rw [g7 _ (by decide)]; exact r8_6
  have rk7 : Rk v7 r bb (scope m a) := (rk5.step g6 (by decide)).step g7 (by decide)
  have rsi7 : v7.regs.get .rsi = nv stp.pos := by rw [g7 _ (by decide), g6 _ (by decide)]; exact rsi5
  have l50_7 : v7.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data := by rw [m7, m6]; exact l50a
  have l60_7 : v7.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d := by rw [m7, m6]; exact l60c
  have l48_7 : v7.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv bits := by rw [m7, m6]; exact l48c
  -- the walk's stores
  have hbw : (bsSt m a r bb stp d).writes = ((stp.writes ++ [partRefWrite r stp.next bb bits]) ++
      [(stp.next, bytesAt m stp.pos data)]) ++ (if d = 0 then [] else [(stp.next + data - 1,
      (⟨#[byteAt m (stp.pos + data - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray))]) := by
    subst hbits; subst hdata; unfold bsSt; split <;> simp [DState.store]
  have hst : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok {(if d = 0 then ((({stp with pos := stp.pos + scope m a}.store
        (partRefWrite r stp.next bb bits)).store (stp.next, bytesAt m stp.pos data)))
        else ((({stp with pos := stp.pos + scope m a}.store (partRefWrite r stp.next bb bits)).store
          (stp.next, bytesAt m stp.pos data)).store (stp.next + data - 1,
          (⟨#[byteAt m (stp.pos + data - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray))))
        with next := stp.next + roundUp8 data}) := by
    subst hbits; subst hdata; exact hstep
  have hlast_all : d ≠ 0 → lastStore ((({stp with pos := stp.pos + scope m a}.store
      (partRefWrite r stp.next bb bits)).store (stp.next, bytesAt m stp.pos data)).writes)
      (stp.next + data - 1) = some (byteAt m (stp.pos + data - 1)) := by
    intro hd0
    have h1 : 1 ≤ data := by omega
    have hsz : data - 1 < (bytesAt m stp.pos data).size := by rw [bytesAt_size]; omega
    have := lastStore_cp ((stp.writes ++ [partRefWrite r stp.next bb bits])) stp.next (data - 1)
      (bytesAt m stp.pos data) hsz
    rw [show stp.next + data - 1 = stp.next + (data - 1) by omega]
    show lastStore ((stp.writes ++ [partRefWrite r stp.next bb bits]) ++ [(stp.next, bytesAt m stp.pos data)]) _ = _
    rw [this, Ssz.Proofs.Reference.DecodeStores.bytesAt_get! (m := m) stp.pos data (data - 1) (by omega),
      show stp.pos + (data - 1) = stp.pos + data - 1 by omega]
  have hdata1 : d ≠ 0 → 1 ≤ data := fun hd0 => by omega
  -- 755 and on, from the state after the `PartRef`
  have key : ∀ (v : Cpu) (n' : Nat) (s2 : DState), Bd e m a v n' s2 →
      s2 = ({stp with pos := stp.pos + scope m a}.store (partRefWrite r stp.next bb bits)) →
      v.rip = pcOf dv e.link 755 → Rk v r bb (scope m a) → v.regs.get .rsi = nv stp.pos →
      v.regs.get .r8 = nv stp.next →
      v.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data →
      v.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d → n' ≤ 2 ^ 58 + 100 → Fin SB e m a := by
    intro v n' s2 bv hs2 pcv rkv rsiv r8v l50v l60v hn'
    subst hs2
    obtain ⟨w1, bw1, rw1, mw1, xw1, gw1, _⟩ := h.bd_ld bv (j := 755) (len := 5) (dst := .r9) (base := .rsp)
      (disp := 0x50#64) (by decide) i755_l pcv (h.local_safe bv.core 0x50 (by omega))
    have r9w : w1.regs.get .r9 = nv data := by rw [xw1, h.ld_local bv.core 0x50]; exact l50v
    obtain ⟨w2, bw2, rw2, mw2, gw2, fw2⟩ := h.bd_cmpMI bw1 (j := 760) (len := 5) (base := .rbx) (disp := 0x10#64)
      (imm := 0#64) i760_l rw1 (h.ctx_safe bw1.core 16 (by omega))
    have wv2 := h.wr_word bw1.core bw1.cur
    have fl2 : Cc.e.eval w2.flags = decide (nv (ctxWrite m a.ctx) = 0#64) := by rw [fw2, e_sub', wv2]
    have l50w : w2.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data := by rw [mw2, mw1]; exact l50v
    have l60w : w2.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d := by rw [mw2, mw1]; exact l60v
    have r8w : w2.regs.get .r8 = nv stp.next := by rw [gw2, gw1 _ (by decide)]; exact r8v
    have rkw : Rk w2 r bb (scope m a) := (rkv.step gw1 (by decide)).same gw2
    have rsiw : w2.regs.get .rsi = nv stp.pos := by rw [gw2, gw1 _ (by decide)]; exact rsiv
    have r9w2 : w2.regs.get .r9 = nv data := by rw [gw2]; exact r9w
    rcases h.write_cases with w0 | wt
    · have hw : writes m a = false := by
        cases hw' : writes m a
        · rfl
        · rw [(writes_iff m a).mp hw'] at w0; exact absurd w0 (by decide)
      have hold : Cc.e.eval w2.flags = true := by rw [fl2, w0]; rfl
      have b3 := h.bd_jt bw2 (j := 765) (len := 2) (c := .e) (d := 0xb#64) i765_l rw2 778 (by decide)
        (by rw [offset_eq]; rfl) hold
      have b3' := b3.store_meas hw (stp.next, bytesAt m stp.pos data)
      exact h.bs_clear hSB j1967 (stp := stp) b3' rfl hd8 r8w l50w l60w hd57 hnx (by omega)
        (fun hd0 => hdata1 hd0) hc64 (by omega) hlast_all hst
    · have hw : writes m a = true := (writes_iff m a).mpr wt
      have hold : Cc.e.eval w2.flags = false := by rw [fl2, wt]; rfl
      have b3 := h.bd_jn bw2 (j := 765) (len := 2) (c := .e) (d := 0xb#64) i765_l rw2 hold
      obtain ⟨fin, hfin, ws0, hfw⟩ := h.fin_of_step hstep
      obtain ⟨x4, b4, r4, m4, xx4, g4, _⟩ := h.bd_movR b3 (j := 767) (len := 3) (dst := .rsi) (src := .rsi) (by decide)
        i767_l rfl
      obtain ⟨x5, b5, r5, m5, xx5, g5, _⟩ := h.bd_movR b4 (j := 770) (len := 3) (dst := .rdi) (src := .r8) (by decide)
        i770_l r4
      obtain ⟨x6, b6, r6, m6, xx6, g6, _⟩ := h.bd_movR b5 (j := 773) (len := 3) (dst := .rcx) (src := .r9) (by decide)
        i773_l r5
      have s6 : x6.regs.get .rsi = nv stp.pos := by rw [g6 _ (by decide), g5 _ (by decide), xx4]; exact rsiw
      have d6 : x6.regs.get .rdi = nv stp.next := by rw [g6 _ (by decide), xx5, g4 _ (by decide)]; exact r8w
      have c6 : x6.regs.get .rcx = nv data := by rw [xx6, g5 _ (by decide), g4 _ (by decide)]; exact r9w2
      have hmem : (stp.next, bytesAt m stp.pos data) ∈ fin.writes := by
        rw [hfw, hbw]; simp [hw0]
      obtain ⟨x7, b7, r7, c7, g7, hk7⟩ := h.bd_copy b6 (j := 776) i776_l r6 (S := stp.pos) (T := stp.next) (k := data)
        s6 d6 c6 (by omega) (by omega) (by omega)
        (fun q h1 h2 => by unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega) hw hfin hmem
        ⟨(if d = 0 then [] else [(stp.next + data - 1,
          (⟨#[byteAt m (stp.pos + data - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray))]) ++ ws0, by
          rw [hfw, hbw]; simp [DState.store, hw0]⟩
      have l50x : x7.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data := by
        rw [h.loc_keep hk7 0x50 (by omega), m6, m5, m4]; exact l50w
      have l60x : x7.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d := by
        rw [h.loc_keep hk7 0x60 (by omega), m6, m5, m4]; exact l60w
      have r8x : x7.regs.get .r8 = nv stp.next := by
        rw [g7 _ (by decide) (by decide) (by decide), g6 _ (by decide), g5 _ (by decide), g4 _ (by decide)]; exact r8w
      exact h.bs_clear hSB j1967 (stp := stp) b7 r7 hd8 r8x l50x l60x hd57 hnx (by omega)
        (fun hd0 => hdata1 hd0) hc64 (by omega) hlast_all hst
  -- 735: cmp ctx.write, 0; 740: je 755
  obtain ⟨v8, b8, r8', m8, g8, f8⟩ := h.bd_cmpMI b7 (j := 735) (len := 5) (base := .rbx) (disp := 0x10#64) (imm := 0#64)
    i735_l r7 (h.ctx_safe b7.core 16 (by omega))
  have wv := h.wr_word b7.core b7.cur
  have fl8 : Cc.e.eval v8.flags = decide (nv (ctxWrite m a.ctx) = 0#64) := by rw [f8, e_sub', wv]
  have r8_8 : v8.regs.get .r8 = nv stp.next := by rw [g8]; exact r8_7
  have r9_8 : v8.regs.get .r9 = nv bits := by rw [g8]; exact r9_7
  have rk8 : Rk v8 r bb (scope m a) := rk7.same g8
  have rsi8 : v8.regs.get .rsi = nv stp.pos := by rw [g8]; exact rsi7
  have l50_8 : v8.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data := by rw [m8]; exact l50_7
  have l60_8 : v8.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d := by rw [m8]; exact l60_7
  rcases h.write_cases with w0 | wt
  · have hw : writes m a = false := by
      cases hw' : writes m a
      · rfl
      · rw [(writes_iff m a).mp hw'] at w0; exact absurd w0 (by decide)
    have hold : Cc.e.eval v8.flags = true := by rw [fl8, w0]; rfl
    have b9 := h.bd_jt b8 (j := 740) (len := 2) (c := .e) (d := 0xd#64) i740_l r8' 755 (by decide)
      (by rw [offset_eq]; rfl) hold
    have b9' := b9.store_meas hw (partRefWrite r stp.next bb bits)
    exact key _ _ _ b9' rfl rfl (rk8.same (fun _ => rfl)) rsi8 r8_8 l50_8 l60_8 (by omega)
  · have hw : writes m a = true := (writes_iff m a).mpr wt
    have hold : Cc.e.eval v8.flags = false := by rw [fl8, wt]; rfl
    have b9 := h.bd_jn b8 (j := 740) (len := 2) (c := .e) (d := 0xd#64) i740_l r8' hold
    obtain ⟨fin, hfin, ws0, hfw⟩ := h.fin_of_step hstep
    obtain ⟨v10, b10, r10, m10, x10, g10, _⟩ := h.bd_movR b9 (j := 742) (len := 3) (dst := .rdx) (src := .r8)
      (by decide) i742_l rfl
    obtain ⟨v11, b11, r11, m11, x11, g11⟩ := h.bd_subRR b10 (j := 745) (len := 3) (d := .rdx) (r := .r15)
      (by decide) i745_l r10
    have rk11 : Rk v11 r bb (scope m a) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [g11 _ (by decide), g10 _ (by decide)]; exact rk8.1
      · rw [g11 _ (by decide), g10 _ (by decide)]; exact rk8.2.1
      · rw [g11 _ (by decide), g10 _ (by decide)]; exact rk8.2.2
    have rdx11 : v11.regs.get .rdx = nv (stp.next - bb) := by
      rw [x11, x10, g10 _ (by decide)]
      show v8.regs.get .r8 - v8.regs.get .r15 = _
      rw [r8_8, rk8.2.1, nv_sub hbn hc64]
    have r9_11 : v11.regs.get .r9 = nv bits := by rw [g11 _ (by decide), g10 _ (by decide)]; exact r9_8
    obtain ⟨v12, b12, r12, g12, hk12⟩ := h.bd_pr2 b11 (j := 748) (cnt := .r9) i748_l i751_l r11 rk11.1 rdx11 r9_11
      hbn hc64 hbits64 hw hfin (by rw [hfw, hbw]; simp [hw0])
      ⟨[(stp.next, bytesAt m stp.pos data)] ++ (if d = 0 then [] else [(stp.next + data - 1,
        (⟨#[byteAt m (stp.pos + data - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray))]) ++ ws0, by
        rw [hfw, hbw]; simp [DState.store, hw0]⟩
    have l50_12 : v12.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data := by
      rw [h.loc_keep hk12 0x50 (by omega), m11, m10]; exact l50_8
    have l60_12 : v12.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d := by
      rw [h.loc_keep hk12 0x60 (by omega), m11, m10]; exact l60_8
    have rk12 : Rk v12 r bb (scope m a) := rk11.same g12
    have rsi12 : v12.regs.get .rsi = nv stp.pos := by
      rw [g12, g11 _ (by decide), g10 _ (by decide)]; exact rsi8
    have r8_12 : v12.regs.get .r8 = nv stp.next := by
      rw [g12, g11 _ (by decide), g10 _ (by decide)]; exact r8_8
    exact key _ _ _ b12 rfl r12 rk12 rsi12 r8_12 l50_12 l60_12 (by omega)

end Setup

end Ssz.X86_64.ssz_decode_value
