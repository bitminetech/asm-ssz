import SszProofs.X86_64.ssz_level_leaf.CallCRun

/-! The root block of `ssz_level_leaf` (offsets 0xa9 to 0xc0): the child work size
`work.size − 104` stored at `work + 104`, the arguments of `ssz_level_root`; the state at
the `call` (`AtR`). -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LeafCall Ssz.Proofs.Reference.Frame
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved leaI)
open Crypto.ARM64.Imported (DataAccess)

theorem holdsU64_same {M M' : Bytes} {A v : Nat} (h : HoldsU64 M A v)
    (s : ∀ i < 8, M' (addr (A + i)) = M (addr (A + i))) : HoldsU64 M' A v :=
  ⟨h.1, (u64At_same s).trans h.2⟩

theorem holdsLevel_same {M M' : Bytes} {A : Nat} {l : Level} (h : HoldsLevel M A l)
    (s : ∀ i < 80, M' (addr (A + i)) = M (addr (A + i))) : HoldsLevel M' A l := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have t (k : Nat) (hk : k + 8 ≤ 80) : ∀ i < 8, M' (addr (A + k + i)) = M (addr (A + k + i)) := fun i hi => by
    rw [Nat.add_assoc]; exact s _ (by omega)
  exact ⟨holdsU64_same h0 (fun i hi => s i (by omega)), holdsU64_same h1 (t 8 (by omega)),
    holdsU64_same h2 (t 16 (by omega)), holdsU64_same h3 (t 24 (by omega)), holdsU64_same h4 (t 32 (by omega)),
    holdsU64_same h5 (t 40 (by omega)), holdsU64_same h6 (t 48 (by omega)), holdsU64_same h7 (t 56 (by omega)),
    holdsU64_same h8 (t 64 (by omega)), holdsU64_same h9 (t 72 (by omega))⟩

/-- The state at the call of `ssz_level_root` (offset 0xc0). -/
structure AtR (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  text : TextLoaded e.link u.mem
  df : u.flags.df = false
  rip : u.rip = pcAt e.link 0xc0
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  rbp : u.regs.get .rbp = nv (a.work + 8)
  r12 : u.regs.get .r12 = nv a.level
  r13 : u.regs.get .r13 = nv a.index
  r14 : u.regs.get .r14 = nv a.work
  r15 : u.regs.get .r15 = nv a.out
  rdi : u.regs.get .rdi = nv a.ctx
  rsi : u.regs.get .rsi = nv (a.work + 8)
  rdx : u.regs.get .rdx = nv (a.work + 104)
  rcx : u.regs.get .rcx = nv a.out
  saved : Saved e u.mem
  keepW : ∀ p, ¬stack e p → ¬Within (a.work + 8) 104 p → ¬walkBytes a.level p → u.mem.read p = m p
  hold : HoldsLevel u.mem.read (leafChildLevelAt a.work) (childLevel (D m a) m (L m a) (idx m a)).1
  walkI : HoldsU64 u.mem.read (a.level + 64) (childLevel (D m a) m (L m a) (idx m a)).2.1
  walkV : HoldsU64 u.mem.read (a.level + 72) (childLevel (D m a) m (L m a) (idx m a)).2.2
  cw : HoldsU64 u.mem.read (a.work + 104) (workSize m a.work - 104)
  ng : childGap (D m a) (L m a) (idx m a) = false

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem work_imp (hm : (L m a).mode ≠ modePacked) :
    WorkFor m a.work (max 8 (leafWorkNeed (D m a) a.node)) ∧
    Apart a.work (workSize m a.work) a.out 32 ∧
    Apart a.work (workSize m a.work) a.level levelSize ∧
    Apart a.work (workSize m a.work) a.index 8 ∧
    ApartFromShared m a.ctx a.desc a.work (workSize m a.work) ∧
    ApartFromValue (D m a) m a.node a.slot a.work (workSize m a.work) := h.entry.2.2.2.2.2.2.2.1 hm

theorem work_writable (hm : (L m a).mode ≠ modePacked) (p : Val) (hp : Within a.work (workSize m a.work) p) :
    writable m a p := Or.inr (Or.inl ⟨hm, hp⟩)

/-- The root block, from `AtB` at 0xa9 to `AtR` at 0xc0: 7 instructions. -/
theorem root_block {f : Cpu} (hf : AtB e m a f) (hm : (L m a).mode ≠ modePacked) :
    ∃ tr u, LPiece e m a N f u tr 7 ∧ AtR e m a u := by
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; have := h.big; omega
  obtain ⟨wr1, wr2⟩ := h.work_room hm
  have wr176 := work_big h.entry hm hf.ng
  have lf := h.levelFits
  obtain ⟨_, _, wl, _, _, _⟩ := h.work_imp hm
  unfold Apart levelSize at wl
  have wb : ∀ j < 112, Within a.work (workSize m a.work) (nv (a.work + j)) := fun j hj =>
    ⟨by rw [toNat_ofNat_lt (by omega)]; omega, by rw [toNat_ofNat_lt (by omega)]; omega⟩
  have r8 : f.regs.get .rbp + 0x60 + 0 = nv (a.work + 104) := by
    have : (0x60 : Val).toNat = 96 := rfl
    rw [hf.rbp, nv_add, this, show a.work + 8 + 96 = a.work + 104 by omega]; exact BitVec.add_zero _
  have r14 : f.regs.get .r14 + 0 = nv a.work := by rw [hf.r14]; exact BitVec.add_zero _
  have safe : SafeAcc e (Allowed m a) (accessList (observe f rootB)) := by
    rw [root_access f hf.live, r8, r14]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    right; right
    rcases hacc with rfl | rfl <;> simp only at hj ⊢
    · show readable m a _ ∨ writable m a _
      right; rw [nv_add, toNat_ofNat_lt (show j < 2 ^ 64 by omega)]; exact h.work_writable hm _ (wb j (by omega))
    · show writable m a _
      rw [nv_add, toNat_ofNat_lt (show j < 2 ^ 64 by omega), Nat.add_assoc]
      exact h.work_writable hm _ (wb _ (by omega))
  have ta0 : TextApart e.link (nv (a.work + 104)) := by
    apply textApart_nat _ _ (by omega)
    intro p lo hi c
    exact h.adm.dataApart p (h.work_writable hm p ⟨by omega, by omega⟩) c
  have ta : TextApart e.link (f.regs.get .rbp + 0x60 + 0) := by rw [r8]; exact ta0
  obtain ⟨tr, p⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0xa9 rootB l_root f hf.rip
    (root_straight f hf.live e.link hf.text ta) root_plain safe
    (fun x hx => by rw [root_rsp f hf.live x hx, hf.rsp]; exact dsp)
  obtain ⟨l, rip, mem, df, rdi, rsi, rdx, rcx, oth⟩ := root_facts f hf.live
  -- the work size word
  have ws : f.mem.readSize .q (f.regs.get .r14 + 0) = nv (workSize m a.work) := by
    rw [r14]
    exact u64_read_local m f.mem _ (fun j hj => by
      apply hf.keepW
      · exact h.writable_not_stack (h.work_writable hm _ (wb j (by omega)))
      · intro w; unfold Within at w; rw [toNat_ofNat_lt (by omega)] at w; omega
      · intro w; unfold walkBytes Within at w; rw [toNat_ofNat_lt (by omega)] at w; omega)
  have rw' : rootW f = nv (workSize m a.work - 104) := by
    unfold rootW; rw [ws]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    show (2 ^ 64 - 104 + workSize m a.work) % 2 ^ 64 = _
    omega
  have mem' : (runBlock rootB f).mem = f.mem.writeSize .q (nv (a.work + 104)) (nv (workSize m a.work - 104)) := by
    rw [mem, r8, rw']
  have out_st : ∀ p : Val, ¬Within (a.work + 104) 8 p → (runBlock rootB f).mem.read p = f.mem.read p := by
    intro p hp
    rw [mem']; exact store_nat_outside _ _ (by omega) _ _ (by unfold Within at hp; omega)
  have g (q : GPR) (h1 : q ≠ .rax) (h2 : q ≠ .rdi) (h3 : q ≠ .rsi) (h4 : q ≠ .rdx) (h5 : q ≠ .rcx) (w : Val)
      (hq : f.regs.get q = w) : (runBlock rootB f).regs.get q = w := by rw [oth q h1 h2 h3 h4 h5, hq]
  have frame_out : ∀ p : Val, stack e p → ¬Within (a.work + 104) 8 p := fun p st w =>
    h.writable_not_stack (h.work_writable hm p ⟨by unfold Within at w; omega, by unfold Within at w; omega⟩) st
  refine ⟨tr, _, p, ⟨l, ?_, by rw [df, hf.df], by rw [rip, hf.rip, pcOf_next],
    g .rsp (by decide) (by decide) (by decide) (by decide) (by decide) _ hf.rsp,
    g .rbx (by decide) (by decide) (by decide) (by decide) (by decide) _ hf.rbx,
    g .rbp (by decide) (by decide) (by decide) (by decide) (by decide) _ hf.rbp,
    g .r12 (by decide) (by decide) (by decide) (by decide) (by decide) _ hf.r12,
    g .r13 (by decide) (by decide) (by decide) (by decide) (by decide) _ hf.r13,
    g .r14 (by decide) (by decide) (by decide) (by decide) (by decide) _ hf.r14,
    g .r15 (by decide) (by decide) (by decide) (by decide) (by decide) _ hf.r15,
    by rw [rdi, hf.rbx], by rw [rsi, hf.rbp], by rw [rdx, hf.rbp, nv_add]; rfl, by rw [rcx, hf.r15],
    fun p lo hi => by rw [out_st p (frame_out p (h.stack_frame p (by omega) hi))]; exact hf.saved p lo hi, ?_,
    ?_, ?_, ?_, ?_, hf.ng⟩⟩
  · rw [mem']; exact (textLoaded_store ta0).mpr hf.text
  · intro p ns n1 n2
    rw [out_st p (fun w => n1 ⟨by unfold Within at w; omega, by unfold Within at w; omega⟩)]
    exact hf.keepW p ns (fun w => n1 ⟨by unfold Within at w; omega, by unfold Within at w; omega⟩) n2
  · exact holdsLevel_same hf.hold (fun i hi => out_st _ (by
      unfold Within leafChildLevelAt; rw [toNat_ofNat_lt (by omega)]; omega))
  · exact holdsU64_same hf.walkI (fun i hi => out_st _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  · exact holdsU64_same hf.walkV (fun i hi => out_st _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  · have wl' : workSize m a.work < 2 ^ 64 := ssz_child_level.u64_lt _ _
    refine ⟨by omega, ?_⟩
    rw [mem']
    exact ssz_level_root.u64_of_read _ _ _ (by omega) (load_store _ _ _)

end Setup

end Ssz.X86_64.ssz_level_leaf
