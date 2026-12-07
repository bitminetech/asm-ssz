import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsBodyEntry
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsNextFacts


/-! An accepted span prepares the variable field's actual recursive call. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

structure FieldsChildReady (e : Env) (m : Bytes) (a : Args) (call nextEnd : Cpu) (V : Nat → Val) (v : Nat)
    (p s cur : DState) (f0 f : TypeField) (rest : List TypeField) (i q stop : Nat) : Prop where
  point : CallAt e m a call 1322 f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - u32At m (p.pos + f.sszOffset)) cur
  fs : FSt e m a call V cur
  allowed : ChildIn m a f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - u32At m (p.pos + f.sszOffset)) cur
  stopEq : stop = stopOf m p.pos (scope m a) (f0 :: rest) q
  stopFit : stop < 2 ^ 64
  stopReg : nextEnd.regs.get .r9 = nv stop
  last : nextEnd.regs.get .r8 = 0 ↔ q + 1 = (f0 :: rest).length
  next : ¬q + 1 = (f0 :: rest).length → ∃ j, ∃ hj : j < (fsl m a).length, i < j ∧ fieldVariable (fsl m a)[j] = true ∧
    (∀ l (hl : l < (fsl m a).length), i < l → l < j → fieldVariable (fsl m a)[l] = false) ∧
    nextEnd.regs.get .r8 = nv (fa m a j)
  prefixWalk : decBodies (kid m a) v ((varSpans m p.pos (scope m a) (f0 :: rest)).take (q + 1)) s =
    kid m a f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - u32At m (p.pos + f.sszOffset)) cur
  base : call.regs.get .r14 = nv v
  scope : call.regs.get .rbp = nv (Ssz.Contract.DecodeValue.scope m a)
  nextLocal : V 0x50 = nextEnd.regs.get .r8
  posLocal : V 0x58 = nv p.pos
  endLocal : V 0x68 = nv (fa m a (nd m a).length)

set_option maxHeartbeats 10000000 in
theorem field_body_call_run {e : Env} {m : Bytes} {a : Args} {u w : Cpu} {V : Nat → Val}
    {v i bq : Nat} {stf st1 st' : DState} {f0 f : TypeField} {rest : List TypeField}
    (h : Setup e m a) (hk : (nd m a).kind = kindContainer) (P : P491 e m a u V v stf st1 f0 rest i bq st')
    (E : NextEndResult e m a u w V stf st' i 1200) (hf : (fsl m a)[i]'P.hP.1 = f) :
    ∃ t z U stop, DPiece e m a w z t 19 ∧ FieldsChildReady e m a z w U v stf st1 st' f0 f rest i bq stop ∧
      t.map Prod.snd = [i1246, i1251, i1256, i1260, i1265, i1267, i1270, i1274, i1277, i1280,
        i1284, i1287, i1291, i1296, i1305, i1310, i1313, i1316, i1319] ∧
      accessList (observe w (t.map Prod.snd)) =
        [⟨true, SP e + 0x50#64, 8⟩, ⟨false, SP e + 0x48#64, 8⟩, ⟨false, nv (fa m a i) + 0x10#64, 8⟩,
          ⟨false, SP e + 0x58#64, 8⟩, ⟨false, nv (stf.pos + f.sszOffset) + 0#64, 4⟩, ⟨false, nv (fa m a i) + 8#64, 8⟩,
          ⟨false, nv (fa m a i) + 0#64, 8⟩, ⟨false, nv a.ctx + 0#64, 8⟩, ⟨true, SP e + 0#64, 8⟩,
          ⟨true, SP e + 8#64, 8⟩, ⟨true, SP e + 0x10#64, 8⟩, ⟨true, SP e + 0x18#64, 8⟩] := by
  have he := h.entry
  have hP := P.hP
  obtain ⟨hi, hvi, hfi⟩ := hP
  have hi2 : i < (nd m a).length := by rw [← PF.fsl_len]; exact hi
  have hq : bq < (f0 :: rest).length := posF_lt P.hP
  have hq' : bq < (varSpans m stf.pos (scope m a) (f0 :: rest)).length := by rw [vs_len]; exact hq
  obtain ⟨stop, hstop64, hr9, hstopEq, hlast, hnext⟩ := PF.nout_facts he hk P.hP E.out
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_stR h.regionOffStack E.fs (j := 1246) (len := 5) (d := 0x50) (by decide)
    i1246_l E.pc
  have e1 := vs_get m stf.pos (scope m a) (f0 :: rest) bq hq
  have hspan := PF.chk_inv _ P.hchk bq hq'
  rw [e1] at hspan
  have hoffi := P.hoff i hi hvi
  have hfa := PF.fsl_get (m := m) (a := a) hi
  have hj := (PF.ffacts he hk hi).1
  have hz := (PF.ffacts he hk hi).2.1
  have eS := posF_get P.hP hq hi
  have top := DecCall.varField (m := m) v stf st1 P.hF P.pass f0 rest P.hfl P.hfirst P.hchk bq hq' st' P.hbod
  have cin := childIn_var he P.hF P.pass P.hfl P.hfirst P.hchk hq' P.hbod
  have bs := PF.bod_succ hq' P.hbod
  rw [e1] at top cin bs
  dsimp only at top cin bs hspan
  rw [eS] at top cin bs hspan
  rw [← hstopEq] at top cin bs hspan
  rw [hf] at hfa hj hz hvi hoffi top cin bs hspan
  have hzero : (nodeRec (D m a) f.node).sszSize = 0 := of_decide_eq_true (hz.symm.trans hvi)
  have hss : u32At m (stf.pos + f.sszOffset) ≤ stop := not_lt.mp hspan
  obtain ⟨⟨tb, tf, ts⟩, tpos, hpn⟩ := Ssz.Proofs.Reference.DecodeRequests2.top_fit m a he top
  have hfit : v + f.memOffset < 2 ^ 64 ∧ v < 2 ^ 64 ∧ formPlace < 2 ^ 64 ∧ stop - u32At m (stf.pos + f.sszOffset) < 2 ^ 64 :=
    ⟨(hpn (Or.inr hzero)).1, tb, tf, ts⟩
  have r9' : s2.regs.get .r9 = nv stop := by rw [rg2]; exact hr9
  have r14' : s2.regs.get .r14 = nv v := by rw [rg2, E.regs .r14 (by decide) (by decide), P.r14]
  obtain ⟨tr3, s3, V3, p3, CA, F3, a48, a50, a58, a60, a68, rr3, code, data⟩ := h.pf_f49_setup_observed h.regionOffStack hk (f := f) (stf := stf)
    hfa hi2 hj F2 rp2 r9' r14' (by simp [upd, P.l48]) (by simp [upd, P.l58]) hoffi hss hstop64 top hfit
  have rbp' : s2.regs.get .rbp = nv (scope m a) := by rw [rg2, E.regs .rbp (by decide) (by decide), P.rbp]
  have base : s3.regs.get .r14 = nv v := (rr3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r14'
  have scopeReg : s3.regs.get .rbp = nv (scope m a) := (rr3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans rbp'
  have firstCode := PF.mapped_piece p2 E.fs.core E.pc i1246_l
  have firstAccess : accessList (observe w (tr2.map Prod.snd)) = [⟨true, SP e + 0x50#64, 8⟩] := by
    simp [firstCode, observe, accessList, accessOf_store, E.fs.core.fr.rsp]
  refine ⟨_, s3, V3, stop, p2.append p3, ⟨CA, F3, cin, hstopEq, hstop64, hr9, hlast, hnext, bs, base, scopeReg,
    by rw [a50, upd_same], by simp [a58, upd, P.l58], by simp [a68, upd, P.l68]⟩, ?_, ?_⟩
  · simp only [List.map_append, firstCode, code, List.cons_append, List.nil_append]
  · simpa only [List.cons_append, List.nil_append] using piece_access_append p2 p3 firstAccess data

end Ssz.X86_64.ssz_decode_value.DecodePub
