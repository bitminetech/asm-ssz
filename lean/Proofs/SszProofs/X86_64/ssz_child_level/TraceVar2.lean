import SszProofs.X86_64.ssz_child_level.TraceVar

/-! The variable mode path of `ssz_child_level` from the mode dispatch to label 9 with its
exact access list and length, and the state there (`Ready`). -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem varStartT (hm : (L m a).mode = modeVariable) {sA : Cpu} (hdA : Head e m a sA) (mA : sA.mem = M1 e)
    (pcA : sA.rip = pcAt e.link 0x61) (aeA : Cc.ae.eval sA.flags = !decide (idx m a < (L m a).walkI))
    (rI : sA.regs.get .rcx = nv (L m a).walkI) (rV : sA.regs.get .rdx = nv (L m a).walkV) :
    ∃ tr u, PT e sA u tr (if idx m a < (L m a).walkI then 3 else 1)
      (if idx m a < (L m a).walkI then [⟨false, nv a.level + 0x18, 8⟩] else []) [] ∧
      varI0 (L m a) (idx m a) ≤ idx m a ∧ Head e m a u ∧ u.mem = M1 e ∧ u.rip = pcAt e.link 0x6a ∧
      u.regs.get .rcx = nv (varI0 (L m a) (idx m a)) ∧
      u.regs.get .rdx = nv (walkFrom m (varI0 (L m a) (idx m a)) (L m a).b) := by
  have kM : Keep0 e (M1 e) := h.keep0_M1
  have tM : TextLoaded e.link (M1 e) := h.keep_text (keep_of0 kM)
  have lA := hdA.live
  by_cases c : idx m a < (L m a).walkI
  · have hae : Cc.ae.eval sA.flags = false := by rw [aeA]; simp [c]
    have pB := jcc_pt_fall e 0x61 .ae 7 2 l97 sA pcA lA (mA ▸ tM) hae
    set sB : Cpu := {sA with rip := pcAt e.link (0x61 + 2)}
    have lB : sB.ms = none := lA
    obtain ⟨lC, ripC, regsC, memC, dfC⟩ := varB_facts sB lB
    obtain ⟨trC, pC⟩ := block_pt e 0x63 varB l_varB sB rfl (varB_straight sB lB e.link (mA ▸ tM))
      (plain_of varB (by decide))
    rw [varB_access sB lB, show sB.regs.get .r12 = nv a.level from hdA.r12] at pC
    have i0 : varI0 (L m a) (idx m a) = 0 := by unfold varI0; rw [if_pos c]
    rw [i0, if_pos c, if_pos c]
    refine ⟨_, runBlock varB sB, (pB.append pC).congr rfl rfl rfl rfl, by omega,
      Head.of hdA lC (by rw [dfC]; exact hdA.df) (fun g n1 n2 _ _ => by
        rw [regsC, Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n1)]),
      by rw [memC]; exact mA, by rw [ripC, show sB.rip = pcAt e.link 0x63 from rfl, pc_next], ?_, ?_⟩
    · rw [regsC, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same]; rfl
    · rw [regsC, Regs.get_set_same, show sB.mem = M1 e from mA, show sB.regs.get .r12 = nv a.level from hdA.r12,
        h.level_u64 kM 0x18 (by decide)]; rfl
  · have hae : Cc.ae.eval sA.flags = true := by rw [aeA]; simp [c]
    have pB := jcc_pt_taken e 0x61 .ae 7 2 l97 0x6a (by decide) (by decide +kernel) sA pcA lA (mA ▸ tM) hae
      h.adm.valid
    have i0 : varI0 (L m a) (idx m a) = (L m a).walkI := by unfold varI0; rw [if_neg c]
    rw [i0, if_neg c, if_neg c]
    refine ⟨_, _, pB, by omega, hdA.jump _, mA, rfl, rI, ?_⟩
    show sA.regs.get .rdx = _
    rw [rV, h.var_start hm (by omega)]

theorem varModeT (hm : (L m a).mode = modeVariable) {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e)
    (pc0 : u0.rip = pcAt e.link 0x22) (rax0 : u0.regs.get .rax = nv (L m a).mode)
    (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ tr u, PT e u0 u tr (nVar (L m a) (idx m a))
      (accVar (SP e) a (L m a) (idx m a) (fun j => walkFrom m j (L m a).b)) [] ∧ Ready e m a u := by
  have r := h.room
  have lf := h.levelFits
  have kM : Keep0 e (M1 e) := h.keep0_M1
  have tM : TextLoaded e.link (M1 e) := h.keep_text (keep_of0 kM)
  have ilt : idx m a < 2 ^ 64 := u64_lt m a.index
  obtain ⟨tr12, p12⟩ := h.dispatch2T (by rw [hm]; decide) hd mem0 pc0 rax0 ne0
  set u2 : Cpu := {u0 with rip := pcAt e.link 0x52, flags := Flags.sub .q (nv (L m a).mode) 2 u0.flags}
  have hne : Cc.ne.eval u2.flags = false := by
    show Cc.ne.eval (Flags.sub .q (nv (L m a).mode) 2 u0.flags) = false
    rw [ne_sub, hm]; rfl
  have p3 := jcc_pt_fall e 0x52 .ne 0x46 2 l82 u2 rfl hd.live (by rw [show u2.mem = M1 e from mem0]; exact tM) hne
  set s : Cpu := {u2 with rip := pcAt e.link (0x52 + 2)}
  have ls : s.ms = none := hd.live
  have ms : s.mem = M1 e := mem0
  have r12 : s.regs.get .r12 = nv a.level := hd.r12
  obtain ⟨lA, ripA, regsA, memA, flA⟩ := varA_facts s ls
  obtain ⟨trA, pA⟩ := block_pt e 0x54 varA l_varA s rfl (varA_straight s ls e.link (ms ▸ tM))
    (plain_of varA (by decide))
  rw [varA_access s ls, r12] at pA
  set sA := runBlock varA s
  have rI : s.mem.readSize .q (s.regs.get .r12 + 0x40) = nv (L m a).walkI := by
    rw [r12, ms, h.level_u64 kM 0x40 (by decide)]; rfl
  have rV : s.mem.readSize .q (s.regs.get .r12 + 0x48) = nv (L m a).walkV := by
    rw [r12, ms, h.level_u64 kM 0x48 (by decide)]; rfl
  have hdA : Head e m a sA := Head.of hd lA (by rw [flA, df_sub]; exact hd.df)
    (fun g n1 n2 _ _ => by rw [regsA, Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n1)])
  have pcA : sA.rip = pcAt e.link 0x61 := by rw [ripA, show s.rip = pcAt e.link 0x54 from rfl, pc_next]
  have mA : sA.mem = M1 e := by rw [memA, ms]
  have wIlt : (L m a).walkI < 2 ^ 64 := u64_lt m (a.level + 64)
  have aeA : Cc.ae.eval sA.flags = !decide (idx m a < (L m a).walkI) := by
    rw [flA, show s.regs.get .r13 = nv (idx m a) from hd.r13, rI, ae_sub, toNat_ofNat_lt ilt, toNat_ofNat_lt wIlt]
  have rcxA : sA.regs.get .rcx = nv (L m a).walkI := by
    rw [regsA, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, rI]
  have rdxA : sA.regs.get .rdx = nv (L m a).walkV := by rw [regsA, Regs.get_set_same, rV]
  obtain ⟨trS, uS, pS, hi0, hdS, mS, pcS, rcxS, rdxS⟩ := h.varStartT hm hdA mA pcA aeA rcxA rdxA
  obtain ⟨trL, w, pL, hdW, mW, pcW, rcxW, rdxW⟩ :=
    h.loopT hm (idx m a - varI0 (L m a) (idx m a)) _ uS rfl hi0 hdS mS pcS rcxS rdxS
  -- label 4
  have lw : w.ms = none := hdW.live
  set V := walkFrom m (idx m a) (L m a).b
  have Vlt : V < 2 ^ 64 := ((MerkleWalkBounds.ChildLevel.child_nowrap m a h.entry).2.2 hm (idx m a) h.hk).1
  obtain ⟨lC, ripC, regsC, memC, flC⟩ := varC_facts w lw
  obtain ⟨trC, pC⟩ := block_pt e 0x77 varC l_varC w pcW
    (varC_straight w lw e.link (mW ▸ tM)
      (fun d hdm => by
        rw [show w.regs.get .r12 = nv a.level from hdW.r12]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
        rcases hdm with rfl | rfl <;> exact h.text_level _ (by decide))
      (fun d hdm => by
        rw [show w.regs.get .rsp = SP e from hdW.rsp]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
        rcases hdm with rfl | rfl | rfl <;> exact h.text_sp _ (by decide)))
    (plain_of varC (by decide))
  rw [varC_access w lw, show w.regs.get .r12 = nv a.level from hdW.r12,
    show w.regs.get .rsp = SP e from hdW.rsp] at pC
  set wC := runBlock varC w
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
  have pD := jmp_pt e 0x98 0x79 2 l152 0x113 (by decide) (by decide +kernel) {wC with rip := pcAt e.link 0x98}
    rfl lC (h.keep_text kC) h.adm.valid
  have eC : wC = {wC with rip := pcAt e.link 0x98} := by
    rw [show pcAt e.link 0x98 = wC.rip by rw [ripC, pcW, pc_next]]
  rw [← eC] at pD
  have isn := ChildShape.child_isNodeAddr_any m a.desc a.node a.slot (L m a) (idx m a) h.hv h.hL h.hmode h.hk (h.gap_of_ne (by rw [hm]; decide))
  have cs_eq : cs m a = ((D m a).nodeIndex (L m a).a, ⟨V, V, formNested⟩) := ChildSlot.childSlot_var _ _ _ _ hm
  have cw_eq : cw m a = (idx m a, V) :=
    LevelBounds.childLevel_walkV _ _ _ _ hm (h.var_start hm)
  have G (g : GPR) (n1 : g ≠ .rsi) : wC.regs.get g = w.regs.get g := by
    rw [regsC, Regs.get_set_ne _ _ _ _ (Ne.symm n1)]
  have PT6 := (((((p12.append p3).append pA).append pS).append pL).append pC).append pD
  refine ⟨_, {wC with rip := pcAt e.link 0x113}, PT6.congr rfl ?_ ?_ rfl,
    ⟨lC, by show wC.flags.df = false; rw [flC]; exact hdW.df, rfl, h.gap_of_ne (by rw [hm]; decide), ?_, ?_, ?_, ?_, ?_, ?_, kC, sC,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [varA, varC, List.length_cons, List.length_nil, nVar]; omega
  · simp only [accVar, List.nil_append, List.append_nil, List.append_assoc, List.cons_append]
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
