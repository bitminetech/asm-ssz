import SszProofs.X86_64.ssz_subtree_root.PubCallH

/-! The public numbers of two runs of `ssz_subtree_root` and the two-run form of one
`ssz_hash_pair` call of the loops.

- `PubNums m₁ m₂ a`: the `Level` (first 80 bytes), `lo` and `depth` of the two entry memories
  are equal (`pubNums`, from agreement on `RdS`); so are `count`, the leaf count `mm`, `h` and
  the leaf work `lw`.
- `hash_two`: the hash calls of the two runs at one offset with the same node arguments have
  the same observations (`ssz_hash_pair.publicTrace_ctx`: the call memories agree on
  `ctx.sha`, which keeps its entry value, `L0Agree`). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

variable {a : Args}

/-- The public numbers of two entry memories. -/
structure PubNums (m₁ m₂ : Bytes) (a : Args) : Prop where
  L : L m₂ a = L m₁ a
  lo : lo0 m₂ a = lo0 m₁ a
  dp : dp m₂ a = dp m₁ a

theorem PubNums.cnt_eq {m₁ m₂ : Bytes} (P : PubNums m₁ m₂ a) : cnt m₂ a = cnt m₁ a := by
  unfold cnt; rw [P.L]

theorem PubNums.mm_eq {m₁ m₂ : Bytes} (P : PubNums m₁ m₂ a) : mm m₂ a = mm m₁ a := by
  unfold mm; rw [P.cnt_eq, P.lo, P.dp]

theorem PubNums.hN_eq {m₁ m₂ : Bytes} (P : PubNums m₁ m₂ a) : hN m₂ a = hN m₁ a := by
  unfold hN; rw [P.dp]

theorem PubNums.lw_eq {m₁ m₂ : Bytes} (P : PubNums m₁ m₂ a) : lw m₂ a = lw m₁ a := by
  unfold lw; rw [P.dp]

theorem PubNums.hashArgs_eq {m₁ m₂ : Bytes} (P : PubNums m₁ m₂ a) (l r : Nat) :
    hashArgs m₂ a l r = hashArgs m₁ a l r := by
  unfold hashArgs; rw [show Ssz.Contract.SubtreeRoot.depth m₂ a = Ssz.Contract.SubtreeRoot.depth m₁ a from P.dp]

/-- Agreement on `RdS` gives the public numbers. -/
theorem pubNums {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdS m₁ a p → m₁ p = m₂ p) : PubNums m₁ m₂ a := by
  have lf : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  have rf : a.range + 16 ≤ 2 ^ 64 := ent.2.2.2.2.2.1
  have rg : SameBytes m₁ m₂ a.range 16 :=
    Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr (Or.inl hp)))).symm) rf
  refine ⟨Frame.levelAt_same (Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) (by omega)),
    ?_, ?_⟩
  · show rangeLo m₂ a.range = rangeLo m₁ a.range
    unfold rangeLo
    exact Frame.u64At_same (fun i hi => rg i (by omega))
  · show rangeDepth m₂ a.range = rangeDepth m₁ a.range
    unfold rangeDepth
    exact Frame.u64At_same (fun i hi => by rw [Nat.add_assoc]; exact rg (8 + i) (by omega))

/-- What one hash call of the loops gives in one run. -/
def HashPost (e : Env) (m : Bytes) (a : Args) (j left right : Nat) (u f : Cpu) : Prop :=
  Core e m a f ∧ f.rip = pcAt e.link (j + 5) ∧ (∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g) ∧
    rootAt f.mem.read (hN m a) = hashPair (rootAt u.mem.read left) (rootAt u.mem.read right) ∧
    (∀ p, ¬Within (hN m a) 32 p → ¬stack e p → ¬shaInput m a.ctx p → f.mem.read p = u.mem.read p) ∧
    (∀ k, k ≤ 112 → f.mem.readSize .q (fs e k) = u.mem.readSize .q (fs e k))

/-- One hash call of the loops in the two runs. -/
theorem hash_two {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdS m₁ a p → m₁ p = m₂ p)
    (j : Nat) (d : Val) (ok : listed st j [call d] = true)
    (tgt0 : BitVec.ofNat 64 (st.offset + j) + BitVec.ofNat 64 5 + d = BitVec.ofNat 64 hash_pair.offset)
    (ir : Instr) (okr : listed st (j + 5) [ir] = true) (irr : Crypto.X86_64.isReturn ir = false) (hj : j + 5 < 0x244)
    (left right : Nat)
    {u₁ u₂ : Cpu} (c₁ : Core e₁ m₁ a u₁) (c₂ : Core e₂ m₂ a u₂)
    (pc₁ : u₁.rip = pcAt e₁.link j) (pc₂ : u₂.rip = pcAt e₂.link j)
    (hl₁ : Node m₁ a left) (hr₁ : Node m₁ a right) (hl₂ : Node m₂ a left) (hr₂ : Node m₂ a right)
    (rdi₁ : u₁.regs.get .rdi = nv a.ctx) (rsi₁ : u₁.regs.get .rsi = nv left)
    (rdx₁ : u₁.regs.get .rdx = nv right) (rcx₁ : u₁.regs.get .rcx = nv (hN m₁ a))
    (rdi₂ : u₂.regs.get .rdi = nv a.ctx) (rsi₂ : u₂.regs.get .rsi = nv left)
    (rdx₂ : u₂.regs.get .rdx = nv right) (rcx₂ : u₂.regs.get .rcx = nv (hN m₂ a)) :
    ∃ f₁ f₂, Two e₁ e₂ m₁ m₂ a N₁ N₂ u₁ f₁ u₂ f₂ ∧ HashPost e₁ m₁ a j left right u₁ f₁ ∧
      HashPost e₂ m₂ a j left right u₂ f₂ := by
  have PN := pubNums h₁.entry ag
  obtain ⟨t₁, f₁, -, P₁, X₁, en₁, ad₁, la₁, hst₁, c1, r1, g1, o1, k1, s1⟩ :=
    h₁.hash_call_x j d ok tgt0 ir okr irr hj u₁ c₁ pc₁ left right hl₁ hr₁ rdi₁ rsi₁ rdx₁ rcx₁
  obtain ⟨t₂, f₂, -, P₂, X₂, en₂, ad₂, la₂, hst₂, c2, r2, g2, o2, k2, s2⟩ :=
    h₂.hash_call_x j d ok tgt0 ir okr irr hj u₂ c₂ pc₂ left right hl₂ hr₂ rdi₂ rsi₂ rdx₂ rcx₂
  rw [PN.hashArgs_eq] at en₂ ad₂
  have spC : SameEnv (cenvC e₁ (call d) u₁ 576) (cenvC e₂ (call d) u₂ 576) :=
    ⟨E.link, by show (X86.step (call d) u₁).regs.get .rsp = (X86.step (call d) u₂).regs.get .rsp
                rw [hst₁, hst₂, E.rsp], rfl⟩
  have cf := h₁.ctxFits
  have agc : ∀ p, Within ((hashArgs m₁ a left right).ctx + 32) 8 p →
      (X86.step (call d) u₁).mem.read p = (X86.step (call d) u₂).mem.read p := by
    intro p hp
    have hp' : Within (a.ctx + 32) 8 p := hp
    unfold Within at hp'
    have pe : p = addr (a.ctx + (p.toNat - a.ctx)) := by
      apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
    have hc₂ : a.ctx + 64 ≤ 2 ^ 64 := h₂.ctxFits
    have e1 : (X86.step (call d) u₁).mem.read (addr (a.ctx + (p.toNat - a.ctx))) = m₁ (addr (a.ctx + (p.toNat - a.ctx))) :=
      la₁.ctx _ (by omega)
    have e2 : (X86.step (call d) u₂).mem.read (addr (a.ctx + (p.toNat - a.ctx))) = m₂ (addr (a.ctx + (p.toNat - a.ctx))) :=
      la₂.ctx _ (by omega)
    rw [pe, e1, e2, ← pe]
    exact ag p (Or.inl (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by unfold Within; omega⟩)))
  have SH := ssz_hash_pair.publicTrace_ctx en₁ en₂ ad₁ ad₂ spC agc X₁ X₂
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  have S := call_same_run (s₁ := u₁) (s₂ := u₂) (i₁ := call d) (i₂ := call d) SH spC E rfl rfl
    (h₁.cstackC_sub _ u₁ 576 (by have := h₁.big; omega) hst₁) (h₂.cstackC_sub _ u₂ 576 (by have := h₂.big; omega) hst₂)
    (by simp only [call, accessOf_call]; rw [c₁.rsp, c₂.rsp, sp])
    (by simp only [callName, call]; rw [pc₁, pc₂, E.link])
  have P₂' : SPiece e₂ m₂ a N₂ u₂ f₂ ((u₂.rip, call d) :: t₂) (1 + t₁.length) := by rw [S.2]; exact P₂
  exact ⟨f₁, f₂, ⟨_, _, _, P₁, P₂', S.1⟩, ⟨c1, r1, g1, o1, k1, s1⟩, ⟨c2, r2, g2, o2, k2, s2⟩⟩

end Ssz.X86_64.ssz_subtree_root
