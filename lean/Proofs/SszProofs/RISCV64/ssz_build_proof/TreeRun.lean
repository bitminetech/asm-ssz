import SszProofs.RISCV64.ssz_build_proof.NextC2

/-! `ssz_build_proof`: the whole tree loop (`treeRun`, label 36 to the first test of label 38, by
induction on `depth − step`) into the state `At38`. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Reference (idxBit treeLoop valueLevel)

local notation "ofN" => BitVec.ofNat 64

/-- The state at the first test of label 38 (0xd22): the tree loop is over. -/
structure At38 (b : Nat) (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used0 : Nat)
    (acc : List ByteArray) (base TD T step q : Nat) (nodes : List ByteArray) (u : CPU) : Prop where
  cr : Cr b e m a P lv w i s (used0 + step) (acc ++ nodes) u
  pc : u.pc = e.base + ofN 0xd22
  r5 : u.reg 5 = ofN T
  r6 : u.reg 6 = ofN TD
  qW : u.mem.read64 (sp1 e + 0x40) = ofN q
  bW : u.mem.read64 (sp1 e + 0x60) = ofN base
  hT : T = dD m a - used0
  sT : step ≤ T
  sD : step ≤ TD
  TDle : TD ≤ 64
  TDd : TD ≤ (refL m a i s).depth
  rs : Ssz.Contract.L0.RangeStart (refL m a i s).depth base TD
  b64 : base < 2 ^ 64
  qlt : q < 2 ^ step
  fin : treeLoop (sibR m a i s) base (index m a) T TD 0 0 [] = (q, nodes)
  stop : ¬(step < T ∧ step < TD)
  alen : P = 1 → (acc ++ nodes).length = used0 + step

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
  {acc : List ByteArray} {base TD T step q : Nat} {nodes : List ByteArray} {u : CPU}

/-- An `At38` state is the start of a run from itself. -/
theorem At38.st (h : At38 b e m a P lv w i s used0 acc base TD T step q nodes u) :
    St Tr e.base u 0xd22 [] (view38 m a e lv w (used0 + step) T TD) u := by
  have S := h.cr.start h.pc
  refine ⟨h.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v hx
  unfold view38 at hx
  by_cases h6 : x = 6
  · subst h6; simp at hx; rw [← hx, h.r6]
  · rw [Function.update_of_ne h6] at hx
    by_cases h5 : x = 5
    · subst h5; simp at hx; rw [← hx, h.r5]
    · rw [Function.update_of_ne h5] at hx
      exact S.known x v hx

set_option maxHeartbeats 2000000 in
/-- The end of the tree loop. -/
theorem tree_exit (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (ent : entry m a) (h : At36 b e m a P lv w i s used0 acc base TD T step q nodes u)
    (hn : ¬(step < T ∧ step < TD)) :
    ∃ t A n, Seg e.base e.cpu.mem u 0 t 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 7 ∧
      At38 b e m a P lv w i s used0 acc base TD T step q nodes t := by
  obtain ⟨A, n, R, hn7⟩ := r36exit adm hb h hn
  obtain ⟨t, g, q', st, cr⟩ := h.cr.run ent adm hb hs h.pc R (by unfold viewK; wkr)
    (fun y hy => absurd hy List.not_mem_nil)
  have hm : t.mem = writes u.mem [] := st.mem
  exact ⟨t, A, n, g, q', hn7, ⟨cr, st.pc, st.known 5 _ rfl, st.known 6 _ rfl, by rw [hm]; exact h.qW, by rw [hm]; exact h.bW, h.hT, h.sT,
    h.sD, h.TDle, h.TDd, h.rs, h.b64, h.qlt, tl_end h hn, hn, h.alen⟩⟩

set_option maxHeartbeats 2000000 in
/-- The tree loop from any turn to its end. -/
theorem treeRun (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a) :
    ∀ k step q nodes u, TD - step = k → At36 b e m a P lv w i s used0 acc base TD T step q nodes u →
      ∃ t A n cs step' q' nodes', Seg e.base e.cpu.mem u 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
        n ≤ k * (40 + sub12) + 7 ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
        At38 b e m a P lv w i s used0 acc base TD T step' q' nodes' t := by
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  intro k
  induction k with
  | zero =>
    intro step q nodes u hk h
    obtain ⟨t, A, n, g, q', hn, h38⟩ := tree_exit adm (by omega) hs ent h (by omega)
    exact ⟨t, A, n, [], step, q, nodes, g, q', by omega, fun c hc => absurd hc List.not_mem_nil, h38⟩
  | succ k ih =>
    intro step q nodes u hk h
    by_cases hc : step < T ∧ step < TD
    · have hP := h.cr.p01
      by_cases hP0 : P = 0
      · subst hP0
        obtain ⟨t, A, g, q', h'⟩ := turn0 ent adm (by omega) hs h hc.1 hc.2
        obtain ⟨t2, A2, n2, cs2, s2, q2, nd2, g2, q2', hn2, hc2, h2⟩ := ih _ _ _ t (by omega) h'
        exact ⟨t2, A ++ A2, 17 + n2, [] ++ cs2, s2, q2, nd2, g.trans g2,
          fun x hx => (List.mem_append.mp hx).elim (q' x) (q2' x),
          by rw [Nat.succ_mul]; have := Nat.zero_le sub12; omega,
          fun c hc => by rw [List.nil_append] at hc; exact hc2 c hc, h2⟩
      · have hP1 : P = 1 := by omega
        subst hP1
        obtain ⟨t, A, n, cs, g, q', hn, hcs, h'⟩ := turn1 ent adm hb hbig h hc.1 hc.2
        obtain ⟨t2, A2, n2, cs2, s2, q2, nd2, g2, q2', hn2, hc2, h2⟩ := ih _ _ _ t (by omega) h'
        exact ⟨t2, A ++ A2, n + n2, cs ++ cs2, s2, q2, nd2, g.trans g2,
          fun x hx => (List.mem_append.mp hx).elim (q' x) (q2' x),
          by rw [Nat.succ_mul]; omega,
          fun c hc => (List.mem_append.mp hc).elim (hcs c) (hc2 c), h2⟩
    · obtain ⟨t, A, n, g, q', hn, h38⟩ := tree_exit adm (by omega) hs ent h hc
      exact ⟨t, A, n, [], step, q, nodes, g, q', by omega, fun c hc => absurd hc List.not_mem_nil, h38⟩

end

end Ssz.RISCV64.ssz_build_proof
