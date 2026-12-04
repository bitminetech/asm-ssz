import SszProofs.X86_64.ssz_hash_tree_root.CallRRun
import SszProofs.Reference.HashTreeRootWalk
import SszProofs.Reference.DescriptorEnd
import SszProofs.X86_64.ssz_hash_tree_root.Aligned

/-! `ssz_hash_tree_root` on x86-64: the whole run, its guarantees, and `equal_of_edge`.

Two facts the run needs are not in the contract entry nor in `Admissible` (`Edge`):
- `link.base % 8 = 0`: SETUP_CTX points `ctx.zero` at `link.base + 0x20f8`, and the
  `ssz_level_root` entry asks `ctxZero % 8 = 0`;
- `type + fieldsOffset < 2^64`: SETUP_CTX stores `type + fieldsOffset` as a 64-bit word,
  and `CtxFor` asks it to equal the natural sum; `DescriptorValid` allows a descriptor with
  no fields whose `fieldsOffset` is its size and which ends at 2^64.
`equal_of_edge` proves `Equal` from every admissible entry that meets them. `equal` proves
`Equal` on `alignedMachine`: its admissible assumptions give the first fact, and the
descriptor end of the contract entry gives the second. -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)

/-- The two entry facts the contract and `Admissible` leave out. -/
def Edge (e : Env) (m : Bytes) (a : Args) : Prop :=
  e.link.base.toNat % 8 = 0 ∧ a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64

/-- The step bound: 128 instructions of its own and `ssz_value_level`, and the bound
`rootS` of `ssz_level_root` at the nesting of the root type. -/
def stepBound (m : Bytes) (a : Args) : Nat := 128 + MerkleRec.rootS (lvTop m a)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `xor %eax, %eax; jmp 90f` after `ssz_level_root`. -/
theorem ok_tail {f : Cpu} (hf : AfterR e m a f) :
    ∃ tr g, HPiece e m a f g tr 2 ∧ Exit e g ∧ g.regs.get .rax = 0 ∧ g.mem = f.mem := by
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 4256 := by rw [h.depth_sp]; omega
  have p1 := one_piece (N := 4256) (Al := Allowed e m a) (C := CallOk) htr member 0xdd zeroD l_zero f hf.rip hf.live
    hf.text rfl rfl (by simp [zeroD, accessOf_binRegReg, safeAcc_nil]) (by rw [hf.rsp]; exact dsp)
  have st := zeroEax_step f hf.live 2
  rw [show X86.step zeroD f = _ from st] at p1
  generalize hz : ({f with regs := f.regs.set .rax 0, rip := f.rip + BitVec.ofNat 64 2, flags := Flags.logic .d 0 (f.oracle.bits f.oracle.cursor) f.flags, oracle := f.oracle.draw.2} : Cpu) = z at p1
  have zl : z.ms = none := by rw [← hz]; exact hf.live
  have zp : z.rip = pcAt e.link 0xdf := by rw [← hz]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have zm : z.mem = f.mem := by rw [← hz]
  have zs : z.regs.get .rsp = SP e := by
    rw [← hz]; show (f.regs.set .rax 0).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hf.rsp
  have za : z.regs.get .rax = 0 := by rw [← hz]; show (f.regs.set .rax 0).get .rax = _; rw [Regs.get_set_same]
  have zd : z.flags.df = false := by
    rw [← hz]; show (Flags.logic .d 0 _ f.flags).df = false; rw [df_logic]; exact hf.df
  have p2 := one_piece (N := 4256) (Al := Allowed e m a) (C := CallOk) htr member 0xdf jmpI l_jmp z zp zl
    (by rw [zm]; exact hf.text) rfl rfl (by simp [jmpI, accessOf_jmp, safeAcc_nil]) (by rw [zs]; exact dsp)
  have cn : canonical (z.rip + BitVec.ofNat 64 2 + 5) = true := by
    rw [zp, jmp_target]; exact pcOf_canonical htr member e.link h.adm.valid 0xe6 (by rw [size_eq]; decide)
  rw [show X86.step jmpI z = {z with rip := z.rip + BitVec.ofNat 64 2 + 5} from jmp_step z zl 5 2 cn] at p2
  refine ⟨_, _, p1.append p2, ⟨zl, by rw [zm]; exact hf.text, zd, by show z.rip + _ + _ = _; rw [zp, jmp_target], zs,
    by rw [zm]; exact hf.saved⟩, za, zm⟩

/-- The whole run up to the `ret`. -/
theorem to_ret (edge : Edge e m a) :
    ∃ tr W n, HPiece e m a e.cpu W tr n ∧ n + 1 ≤ stepBound m a ∧
      W.ms = none ∧ W.rip = pcAt e.link 0xf4 ∧ W.flags.df = false ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ Saved e W.mem ∧
      (∀ p, ¬stack e p → ¬writable m a p → W.mem.read p = m p) ∧
      result m a (W.regs.get .rax).toNat W.mem.read := by
  obtain ⟨tr0, u, p0, mu⟩ := h.head
  by_cases hs : scratchSize m a.scratch < (rootNode m a.type).scratch
  · rw [if_pos hs] at mu
    obtain ⟨tr1, g, p1, ex, ga, gm⟩ := h.err mu
    obtain ⟨tr2, W, p2, l, rp, d, sp, sv, ax, mm⟩ := h.post ex
    refine ⟨_, W, _, (p0.append p1).append p2, by unfold stepBound; omega, l, rp, d, sp, sv,
      by rw [mm]; exact ex.saved, ?_, ?_⟩
    · intro p ns _; rw [mm, gm]; rw [h.keep0_M1 p ns, h.adm.memory]
    · rw [ax, ga]
      unfold result; rw [if_pos (by unfold scratchNeed; exact hs)]; rfl
  · rw [if_neg hs] at mu
    obtain ⟨tr1, v, p1, cv⟩ := h.ctx_part mu hs
    obtain ⟨tr2, w, p2, cw⟩ := h.to_callV cv hs
    obtain ⟨tr3, f, k1, hk1, p3, cf⟩ := h.call_value hs edge.2 w cw
    obtain ⟨tr4, x, p4, cx⟩ := h.work_part hs cf
    obtain ⟨tr5, f2, k2, hk2, p5, cf2⟩ := h.call_root hs edge.2 edge.1 x cx
    obtain ⟨tr6, g, p6, ex, ga, gm⟩ := h.ok_tail cf2
    obtain ⟨tr7, W, p7, l, rp, d, sp, sv, ax, mm⟩ := h.post ex
    refine ⟨_, W, _, ((((((p0.append p1).append p2).append p3).append p4).append p5).append p6).append p7,
      by unfold stepBound; omega, l, rp, d, sp, sv, by rw [mm]; exact ex.saved, ?_, ?_⟩
    · intro p ns nw; rw [mm, gm]; exact cf2.keep p ns nw
    · rw [ax, ga, mm, gm]; exact cf2.res

end Setup

/-- One finished run with the guarantees and the return ABI from an admissible entry of the
shared machine that meets `Edge`. -/
theorem core (e : Env) (m : Bytes) (a : Args) (ent : spec.entry m a) (adm : machine.admissible e m a)
    (ed : Edge e m a) :
    ∃ fin T', Ssz.X86_64.Run e.link e.cpu T' fin ∧ closes 0 T' = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e fin T') ∧ Returned e fin := by
  obtain ⟨A, hb⟩ := adm
  have h : Setup e m a := ⟨ent, A, hb⟩
  obtain ⟨tr, W, n, P, hn, lW, pW, dW, rW, sW, svW, kW, resW⟩ := h.to_ret ed
  have room := h.room
  have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [rW, h.return_read svW]
  have stR : X86.step retI W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
  have tW : TextLoaded e.link W.mem := h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
    exact (kW p ns (fun w => h.adm.dataApart p w c)).trans (h.adm.memory p).symm)
  have run : Ssz.X86_64.Run e.link e.cpu (tr ++ [(W.rip, retI)]) (X86.step retI W) :=
    P.run.append (one_run htr member e.link 0xf4 retI l_ret W pW lW tW)
  have cl : closes 0 (tr ++ [(W.rip, retI)]) = true := by rw [P.closes 0 _]; rfl
  have finmem : (X86.step retI W).mem = W.mem := by rw [stR]
  have finrax : (X86.step retI W).regs.get .rax = W.regs.get .rax := by
    rw [stR]; simp [Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ GPR.rax by decide)]
  have finret : Returned e (X86.step retI W) := by
    refine ⟨by rw [stR]; exact ra, by rw [stR]; simp [rW], fun g hg => ?_, by rw [stR]; exact dW⟩
    have : g ≠ .rsp := by intro c; subst c; simp [calleeSaved] at hg
    rw [stR]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm this)]; exact sW g hg
  generalize X86.step retI W = fin at run finmem finrax finret
  generalize hT' : tr ++ [(W.rip, retI)] = T' at run cl
  have obs : observe e.cpu (T'.map Prod.snd) = observe e.cpu (tr.map Prod.snd) ++ [(W, retI)] := by
    rw [← hT', List.map_append, observe_append, Run.final P.run]; rfl
  have retAcc : accessList [(W, retI)] = [⟨false, W.regs.get .rsp, 8⟩] := by
    simp [accessList, retI, accessOf_ret]
  have ret_none : ∀ w p, p ∉ dataBytes e w [(W, retI)] := by
    intro w p hp
    obtain ⟨⟨acc, ha, _, j, hj, rfl⟩, ns, _⟩ := mem_dataBytes hp
    rw [retAcc] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    simp only at ns hj
    apply ns
    rw [rW, show e.cpu.regs.get .rsp = nv (e.cpu.regs.get .rsp).toNat by simp, nv_add, toNat_ofNat_lt (by omega)]
    apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega
  refine ⟨fin, T', run, cl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, finret⟩
  · show result m a (fin.regs.get .rax).toNat fin.mem.read
    rw [finrax, finmem]; exact resW
  · intro p hp
    rw [show (project e fin T').writes = dataBytes e true (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
      dataBytes_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := P.safe true p hp; simp only [Allowed, if_true] at this; exact this
    · exact absurd hp (ret_none true p)
  · intro p hp
    rw [show (project e fin T').reads = dataBytes e false (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
      dataBytes_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have nc := (mem_dataBytes hp).2.2
      have := P.safe false p hp; simp only [Allowed, Bool.false_eq_true, if_false] at this
      rcases this with q | q | q
      · exact Or.inl q
      · exact Or.inr q
      · exact absurd q (by simpa using nc)
    · exact absurd hp (ret_none false p)
  · intro p nw ns
    show fin.mem.read p = m p
    rw [finmem]; exact kW p ns nw
  · intro _ p hp; exact absurd hp id
  · intro c hc
    rw [show (project e fin T').calls = Machine.calls e.link (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
      calls_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact P.calls c hc
    · simp [Machine.calls, callName, retI] at hc
  · show stackUse e (observe e.cpu (T'.map Prod.snd)) ≤ 4256
    apply stackUse_le
    intro x hx
    rw [obs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact P.depth x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      simp only
      rw [rW, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 by bv_omega]
      show (8 : Val).toNat ≤ 4256; decide
  · show T'.length ≤ stepBound m a
    rw [← hT', List.length_append, P.len]; simp only [List.length_singleton]; exact hn
/-- `ssz_hash_tree_root` meets its contract on the shared x86-64 machine from every
admissible entry that meets `Edge`. -/
theorem equal_of_edge (edge : ∀ e m a, spec.entry m a → machine.admissible e m a → Edge e m a) :
  spec.Equal .x86_64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨fin, T', run, cl, G, R⟩ := core e m a ent adm (edge e m a ent adm)
  refine ⟨⟨fin, _, T', run, cl, rfl⟩, fun f' run' ex => ?_⟩
  obtain ⟨T'', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, R⟩

/-- The x86-64 machine of `ssz_hash_tree_root` with an 8 byte aligned load address
(`Aligned.alignedMachine`): the shared machine with `link.base % 8 = 0` added. -/
def alignedMachine : Ssz.Contract.Machine Args :=
  Aligned.alignedMachine htr args (spec.stackBound .x86_64) readable writable

/-- **`ssz_hash_tree_root` meets its contract on x86-64** on the machine with an 8 byte
aligned load address. The descriptor end of the contract entry gives
`type + fieldsOffset < 2^64` (`DescriptorEnd.HashTreeRoot.fields_nowrap`). -/
theorem equal : spec.Equal .x86_64 stepBound alignedMachine := by
  intro e m a ent adm
  obtain ⟨adm, al⟩ := adm
  obtain ⟨fin, T', run, cl, G, R⟩ :=
  core e m a ent adm ⟨al, Ssz.Proofs.Reference.DescriptorEnd.HashTreeRoot.fields_nowrap ent⟩
  refine ⟨⟨fin, _, T', run, cl, rfl⟩, fun f' run' ex => ?_⟩
  obtain ⟨T'', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, R⟩

end Ssz.X86_64.ssz_hash_tree_root
