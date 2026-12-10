import SszProofs.X86_64.ssz_child_level.Var

/-! The variable mode path of `ssz_child_level` from the mode dispatch to label 9:
the walk fields, the restart, the loop, and label 4 (walk stores and slot). -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem slot_storesK (M : Mem) (kk : Keep e a M) (sv : Saved e M) (v0 v8 v16 : Val) :
    let M' := ((M.writeSize .q (SP e + 0) v0).writeSize .q (SP e + 8) v8).writeSize .q (SP e + 0x10) v16
    Keep e a M' ∧ Saved e M' ∧
      u64At M'.read ((e.cpu.regs.get .rsp).toNat - 88) = v0.toNat ∧
      u64At M'.read ((e.cpu.regs.get .rsp).toNat - 88 + 8) = v8.toNat ∧
      u64At M'.read ((e.cpu.regs.get .rsp).toNat - 88 + 16) = v16.toNat ∧
      ∀ B, B + 8 ≤ 2 ^ 64 → (B + 8 ≤ (e.cpu.regs.get .rsp).toNat - 88 ∨ (e.cpu.regs.get .rsp).toNat - 64 ≤ B) →
        u64At M'.read B = u64At M.read B := by
  have r := h.room
  intro M'
  simp only [M', h.sp0, h.sp8, h.sp16]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.keep_store (h.keep_store (h.keep_store kk _ (by omega) (by omega) _) _ (by omega) (by omega) _) _
      (by omega) (by omega) _
  · exact h.saved_store (h.saved_store (h.saved_store sv _ (by omega) (by omega) _) _ (by omega) (by omega) _) _
      (by omega) (by omega) _
  · rw [u64_store_other _ _ _ (by omega) (by omega) (by omega), u64_store_other _ _ _ (by omega) (by omega) (by omega),
      u64_store_same _ _ (by omega)]
  · rw [u64_store_other _ _ _ (by omega) (by omega) (by omega), u64_store_same _ _ (by omega)]
  · rw [u64_store_same _ _ (by omega)]
  · intro B hB ap
    rw [u64_store_other _ _ _ (by omega) hB (by omega), u64_store_other _ _ _ (by omega) hB (by omega),
      u64_store_other _ _ _ (by omega) hB (by omega)]

theorem text_level (d : Val) (hd : 64 ≤ d.toNat ∧ d.toNat + 8 ≤ 80) : TextApart e.link (nv a.level + d) := by
  have lf := h.levelFits
  rw [nv_add]
  apply textApart_nat _ _ (by omega)
  intro p lo hi c
  exact h.adm.dataApart p (Or.inr ⟨by omega, by omega⟩) c

theorem walk_safe (d : Val) (hd : d.toNat = 64 ∨ d.toNat = 72) (j : Nat) (hj : j < 8) :
    Allowed m a true (nv a.level + d + BitVec.ofNat 64 j) := by
  have lf := h.levelFits
  simp only [Allowed, if_true]
  right
  rw [nv_add, ← BitVec.ofNat_add]
  show _ ≤ (nv _).toNat ∧ (nv _).toNat < _
  rw [toNat_ofNat_lt (by omega)]; omega

theorem variableMode (hm : (L m a).mode = modeVariable) {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e)
    (pc0 : u0.rip = pcAt e.link 0x22) (rax0 : u0.regs.get .rax = nv (L m a).mode)
    (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ n tr u, n ≤ 18 + 5 * idx m a ∧ Piece e m a u0 u tr n ∧ Ready e m a u := by
  have r := h.room
  have lf := h.levelFits
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have kM : Keep0 e (M1 e) := h.keep0_M1
  have tM : TextLoaded e.link (M1 e) := h.keep_text (keep_of0 kM)
  have ilt : idx m a < 2 ^ 64 := u64_lt m a.index
  obtain ⟨tr12, p12⟩ := h.dispatch2 (by rw [hm]; decide) hd mem0 pc0 rax0 ne0
  set u2 : Cpu := {u0 with rip := pcAt e.link 0x52, flags := Flags.sub .q (nv (L m a).mode) 2 u0.flags}
  have hne : Cc.ne.eval u2.flags = false := by
    show Cc.ne.eval (Flags.sub .q (nv (L m a).mode) 2 u0.flags) = false
    rw [ne_sub, hm]; rfl
  have p3 := jcc_piece_fall e m a 0x52 .ne 0x46 2 l82 u2 rfl hd.live (by rw [show u2.mem = M1 e from mem0]; exact tM)
    hne (by rw [show u2.regs.get .rsp = SP e from hd.rsp]; exact dsp)
  set s : Cpu := {u2 with rip := pcAt e.link (0x52 + 2)}
  have ls : s.ms = none := hd.live
  have ms : s.mem = M1 e := mem0
  have r12 : s.regs.get .r12 = nv a.level := hd.r12
  -- varA
  have safeA : SafeAcc e m a (accessList (observe s varA)) := by
    rw [varA_access s ls, r12]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> simp only at hj ⊢ <;> exact Or.inr (Or.inr (h.level_safe _ (by decide) j hj))
  obtain ⟨lA, ripA, regsA, memA, flA⟩ := varA_facts s ls
  obtain ⟨trA, pA⟩ := block_piece e m a 0x54 varA l_varA s rfl (varA_straight s ls e.link (ms ▸ tM))
    (plain_of varA (by decide)) safeA (fun x hx => by rw [varA_rsp s ls x hx, show s.regs.get .rsp = SP e from hd.rsp]; exact dsp)
  set sA := runBlock varA s
  have rI : s.mem.readSize .q (s.regs.get .r12 + 0x40) = nv (L m a).walkI := by
    rw [r12, ms, h.level_u64 kM 0x40 (by decide)]; rfl
  have rV : s.mem.readSize .q (s.regs.get .r12 + 0x48) = nv (L m a).walkV := by
    rw [r12, ms, h.level_u64 kM 0x48 (by decide)]; rfl
  have hdA : Head e m a sA := Head.of hd lA (by rw [flA, df_sub]; exact hd.df)
    (fun g n1 n2 _ _ => by rw [regsA, Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n1)])
  have pcA : sA.rip = pcAt e.link 0x61 := by rw [ripA, show s.rip = pcAt e.link 0x54 from rfl, pc_next]
  have mA : sA.mem = M1 e := by rw [memA, ms]
  have dA : (e.cpu.regs.get .rsp + 8 - sA.regs.get .rsp).toNat ≤ 104 := by rw [hdA.rsp]; exact dsp
  have wIlt : (L m a).walkI < 2 ^ 64 := u64_lt m (a.level + 64)
  have aeA : Cc.ae.eval sA.flags = !decide (idx m a < (L m a).walkI) := by
    rw [flA, show s.regs.get .r13 = nv (idx m a) from hd.r13, rI, ae_sub, toNat_ofNat_lt ilt, toNat_ofNat_lt wIlt]
  -- the start of the walk: a state at 0x6a with i0 ≤ idx
  have start : ∃ i0 tr u n0, n0 ≤ 3 ∧ Piece e m a sA u tr n0 ∧ i0 ≤ idx m a ∧ Head e m a u ∧ u.mem = M1 e ∧
      u.rip = pcAt e.link 0x6a ∧ u.regs.get .rcx = nv i0 ∧ u.regs.get .rdx = nv (walkFrom m i0 (L m a).b) := by
    by_cases c : idx m a < (L m a).walkI
    · have hae : Cc.ae.eval sA.flags = false := by rw [aeA]; simp [c]
      have pB := jcc_piece_fall e m a 0x61 .ae 7 2 l97 sA pcA lA (mA ▸ tM) hae dA
      set sB : Cpu := {sA with rip := pcAt e.link (0x61 + 2)}
      have lB : sB.ms = none := lA
      obtain ⟨lC, ripC, regsC, memC, dfC⟩ := varB_facts sB lB
      have safeB : SafeAcc e m a (accessList (observe sB varB)) := by
        rw [varB_access sB lB, show sB.regs.get .r12 = nv a.level from hdA.r12]
        intro acc hacc j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        subst hacc; simp only at hj ⊢; exact Or.inr (Or.inr (h.level_safe _ (by decide) j hj))
      obtain ⟨trC, pC⟩ := block_piece e m a 0x63 varB l_varB sB rfl (varB_straight sB lB e.link (mA ▸ tM))
        (plain_of varB (by decide)) safeB (fun x hx => by rw [varB_rsp sB lB x hx]; exact dA)
      refine ⟨0, _, runBlock varB sB, 1 + 2, by omega, pB.append pC, by omega,
        Head.of hdA lC (by rw [dfC]; exact hdA.df) (fun g n1 n2 _ _ => by
          rw [regsC, Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n1)]),
        by rw [memC]; exact mA, by rw [ripC, show sB.rip = pcAt e.link 0x63 from rfl, pc_next], ?_, ?_⟩
      · rw [regsC, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same]; rfl
      · rw [regsC, Regs.get_set_same, show sB.mem = M1 e from mA, show sB.regs.get .r12 = nv a.level from hdA.r12,
          h.level_u64 kM 0x18 (by decide)]; rfl
    · have hae : Cc.ae.eval sA.flags = true := by rw [aeA]; simp [c]
      have pB := jcc_piece_taken e m a 0x61 .ae 7 2 l97 0x6a (by decide) (by decide +kernel) sA pcA lA (mA ▸ tM) hae dA
        h.adm.valid
      refine ⟨(L m a).walkI, _, _, 1, by omega, pB, by omega, hdA.jump _, mA, rfl, ?_, ?_⟩
      · show sA.regs.get .rcx = _
        rw [regsA, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, rI]
      · show sA.regs.get .rdx = _
        rw [regsA, Regs.get_set_same, rV, h.var_start hm (by omega)]
  obtain ⟨i0, trS, uS, n0, hn0, pS, hi0, hdS, mS, pcS, rcxS, rdxS⟩ := start
  obtain ⟨trL, w, pL, hdW, mW, pcW, rcxW, rdxW⟩ := h.loop hm (idx m a - i0) i0 uS rfl hi0 hdS mS pcS rcxS rdxS
  -- label 4
  have lw : w.ms = none := hdW.live
  set V := walkFrom m (idx m a) (L m a).b
  have Vlt : V < 2 ^ 64 := ((MerkleWalkBounds.ChildLevel.child_nowrap m a h.entry).2.2 hm (idx m a) h.hk).1
  have safeC : SafeAcc e m a (accessList (observe w varC)) := by
    rw [varC_access w lw, show w.regs.get .r12 = nv a.level from hdW.r12, show w.regs.get .rsp = SP e from hdW.rsp]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · exact Or.inr (Or.inr (h.walk_safe _ (by decide) j hj))
    · exact Or.inr (Or.inr (h.walk_safe _ (by decide) j hj))
    · exact Or.inl (h.stack_sp _ (by decide) j hj)
    · exact Or.inl (h.stack_sp _ (by decide) j hj)
    · exact Or.inl (h.stack_sp _ (by decide) j hj)
    · exact Or.inr (Or.inr (h.level_safe _ (by decide) j hj))
  obtain ⟨lC, ripC, regsC, memC, flC⟩ := varC_facts w lw
  obtain ⟨trC, pC⟩ := block_piece e m a 0x77 varC l_varC w pcW
    (varC_straight w lw e.link (mW ▸ tM)
      (fun d hdm => by
        rw [show w.regs.get .r12 = nv a.level from hdW.r12]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
        rcases hdm with rfl | rfl <;> exact h.text_level _ (by decide))
      (fun d hdm => by
        rw [show w.regs.get .rsp = SP e from hdW.rsp]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
        rcases hdm with rfl | rfl | rfl <;> exact h.text_sp _ (by decide)))
    (plain_of varC (by decide)) safeC (fun x hx => by rw [varC_rsp w lw x hx, hdW.rsp]; exact dsp)
  set wC := runBlock varC w
  -- the memory of label 4
  have walkI_eq : nv a.level + 0x40 = nv (a.level + 64) := by rw [nv_add]; rfl
  have walkV_eq : nv a.level + 0x48 = nv (a.level + 72) := by rw [nv_add]; rfl
  set MW : Mem := (w.mem.writeSize .q (nv (a.level + 64)) (nv (idx m a))).writeSize .q (nv (a.level + 72)) (nv V)
  have kW : Keep e a MW := h.keep_walk (h.keep_walk (keep_of0 (mW ▸ kM)) 64 (by omega) _) 72 (by omega) _
  have sW : Saved e MW := h.saved_walk (h.saved_walk (mW ▸ h.saved_M1) 64 (by omega) _) 72 (by omega) _
  obtain ⟨kC, sC, sP, sB, sF, other⟩ := h.slot_storesK MW kW sW (nv V) (nv V) 1
  have memC' : wC.mem = ((MW.writeSize .q (SP e + 0) (nv V)).writeSize .q (SP e + 8) (nv V)).writeSize .q
      (SP e + 0x10) 1 := by
    rw [memC, varM, show w.regs.get .r12 = nv a.level from hdW.r12, show w.regs.get .rsp = SP e from hdW.rsp,
      show w.regs.get .rcx = nv (idx m a) from rcxW, show w.regs.get .rdx = nv V from rdxW, walkI_eq, walkV_eq]
  rw [← memC'] at kC sC sP sB sF other
  have pD := jmp_piece e m a 0x98 0x79 2 l152 0x113 (by decide) (by decide +kernel) {wC with rip := pcAt e.link 0x98}
    rfl lC (h.keep_text kC) (by
      show (e.cpu.regs.get .rsp + 8 - wC.regs.get .rsp).toNat ≤ 104
      rw [regsC, Regs.get_set_ne _ _ _ _ (by decide), hdW.rsp]; exact dsp) h.adm.valid
  have eC : wC = {wC with rip := pcAt e.link 0x98} := by
    rw [show pcAt e.link 0x98 = wC.rip by rw [ripC, pcW, pc_next]]
  rw [← eC] at pD
  have isn := ChildShape.child_isNodeAddr_any m a.desc a.node a.slot (L m a) (idx m a) h.hv h.hL h.hmode h.hk (h.gap_of_ne (by rw [hm]; decide))
  have cs_eq : cs m a = ((D m a).nodeIndex (L m a).a, ⟨V, V, formNested⟩) := ChildSlot.childSlot_var _ _ _ _ hm
  have cw_eq : cw m a = (idx m a, V) :=
    LevelBounds.childLevel_walkV _ _ _ _ hm (h.var_start hm)
  have G (g : GPR) (n1 : g ≠ .rsi) : wC.regs.get g = w.regs.get g := by
    rw [regsC, Regs.get_set_ne _ _ _ _ (Ne.symm n1)]
  refine ⟨_, _, {wC with rip := pcAt e.link 0x113}, ?_, (((((p12.append p3).append pA).append pS).append pL).append pC).append pD,
    ⟨lC, by show wC.flags.df = false; rw [flC]; exact hdW.df, rfl, h.gap_of_ne (by rw [hm]; decide), ?_, ?_, ?_, ?_, ?_, ?_, kC, sC,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [varA, varC, List.length_cons, List.length_nil]; omega
  · show wC.regs.get .rsp = _; rw [G _ (by decide)]; exact hdW.rsp
  · show wC.regs.get .rbx = _; rw [G _ (by decide)]; exact hdW.rbx
  · show wC.regs.get .r14 = _; rw [G _ (by decide)]; exact hdW.r14
  · show wC.regs.get .rbp = _; rw [G _ (by decide)]; exact hdW.rbp
  · show wC.regs.get .r15 = _; rw [G _ (by decide)]; exact hdW.r15
  · show wC.regs.get .rsi = _
    rw [regsC, Regs.get_set_same, ← memC, show w.regs.get .r12 = nv a.level from hdW.r12, h.level_u64' kC 0x10 (by decide)]
    exact congrArg nv (isn.2.2 (Or.inr hm))
  · show u64At wC.mem.read _ = _; rw [sP, cs_eq, toNat_ofNat_lt Vlt]
  · show u64At wC.mem.read _ = _; rw [sB, cs_eq, toNat_ofNat_lt Vlt]
  · show u64At wC.mem.read _ = _; rw [sF, cs_eq]; rfl
  · show u64At wC.mem.read _ = _
    rw [other _ (by omega) (h.level_out 64 (by omega)), u64_store_other _ _ _ (by omega) (by omega) (by omega),
      u64_store_same _ _ (by omega), toNat_ofNat_lt ilt, cw_eq]
  · show u64At wC.mem.read _ = _
    rw [other _ (by omega) (h.level_out 72 (by omega)), u64_store_same _ _ (by omega), toNat_ofNat_lt Vlt, cw_eq]

end Setup

end Ssz.X86_64.ssz_child_level
