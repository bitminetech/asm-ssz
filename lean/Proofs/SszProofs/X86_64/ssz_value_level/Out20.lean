import SszProofs.X86_64.ssz_value_level.Out30

/-! Labels 50, 40 and the part kinds (offset 160 onward) in contract terms. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- Offset 160 onward: the kinds that keep their entries in a part. -/
def trPart (rd : Nat → Nat) (lv node ctx : Nat) (sp : Val) : Nat × List DataAccess :=
  if rd node = 9 then ((trL40 rd lv node ctx sp).1 + 2, (trL40 rd lv node ctx sp).2)
  else if rd node = 4 then (16, [wr (nv lv + 0x38), wr (nv lv + 0x30)] ++ tr50 lv sp)
  else if rd node = 6 then (19, [wr (nv lv + 0x38), wr (nv lv + 0x30)] ++ tr50 lv sp)
  else if rd node = 8 then
    ((tr30 rd lv (rd (node + 16) * 72 + rd ctx) sp).1 + 13,
      [wr (nv lv + 0x38), wr (nv lv + 0x30), rd8 (nv node + 0x10), rd8 (nv ctx + 0)] ++
        (tr30 rd lv (rd (node + 16) * 72 + rd ctx) sp).2)
  else
    ((tr30 rd lv (rd (node + 16) * 72 + rd ctx) sp).1 + 11,
      [rd8 (nv node + 0x10), rd8 (nv ctx + 0)] ++ (tr30 rd lv (rd (node + 16) * 72 + rd ctx) sp).2)

theorem nv_succ (x : Nat) : nv x + 1 = nv (x + 1) := (BitVec.ofNat_add x 1).symm

/-- The level that label 40 writes for the container node at `node` over the prologue level `L`,
the value at `b`: the positions of a progressive container (stored depth 64), else the fields. -/
def vlCont (m : Bytes) (L : Level) (node ctx b : Nat) : Level :=
  if L.depth = 64 then
    { L with mode := modePositions, a := node, b := b, mixin := mixinActiveFields, count := u64At m (flagsN (u64At m) node ctx) / 256 + 1 }
  else vlFields L node (u64At m (node + 8)) b

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Label 50 to the `ret`. -/
theorem run50 {t : Cpu} {R : Regs} {M : Mem} {L : Level} (tt : To e.link t 428 R M) (hk : Keep e a M)
    (pre : Pre M a.level L) (rcx : R.get .rcx = nv a.level) (rsp : R.get .rsp = e.cpu.regs.get .rsp)
    (st len : Nat) (r8 : R.get .r8 = nv st) (rax : R.get .rax = nv len) (hst : st < 2 ^ 64) :
    ∃ Mf, Fin e.link t 8 (tr50 a.level (e.cpu.regs.get .rsp)) Mf ∧ Keep e a Mf ∧
      (len + 31 < 2 ^ 64 → HoldsLevel Mf.read a.level (vlPacked L st len)) := by
  have rc : t.regs.get .rcx = e.cpu.regs.get .rcx := by rw [tt.regs, rcx, h.rcx]
  have kt : Keep e a t.mem := by rw [tt.mem]; exact hk
  have fin := at50 tt.ok tt.pc (by rw [tt.regs, rsp]; exact h.can (h.keep_M50 kt rc))
  refine ⟨_, fin.congr rfl ?_, h.keep_M50 kt rc, ?_⟩
  · simp only [A50, tr50, wr, rd8, tt.regs, rcx, rsp]
  · intro hlen
    unfold M50; rw [tt.mem, tt.regs, rcx, r8, rax]
    exact level50 M a.level L h.levelFits pre st len hst hlen

/-- The reference level of a container node is what label 40 writes: the positions level (stored
depth 64) or the fields level. -/
theorem vlContainer_eq (L : Level) (j : Nat) (hj : j < (D m a).nodesCount) (b : Nat)
    (prog : L.depth = 64 → 1 ≤ u64At m ((D m a).nodeAddr j + 8) ∧
      u64At m ((D m a).nodeAddr j + 16) + u64At m ((D m a).nodeAddr j + 8) ≤ (D m a).fieldsCount) :
    vlContainer (D m a) L j b = vlCont m L ((D m a).nodeAddr j) a.ctx b := by
  have hn : (D m a).node? j = some (nodeAt m ((D m a).nodeAddr j)) := by
    unfold Descriptor.node?; rw [if_pos hj]; rfl
  unfold vlContainer vlCont
  rw [hn, Option.getD_some]
  by_cases hD : L.depth = 64
  · rw [if_pos (show L.depth = depthSpine from hD), if_pos hD]
    obtain ⟨hl1, hfc⟩ := prog hD
    have hk9 : u64At m ((D m a).nodeAddr j + 16) + u64At m ((D m a).nodeAddr j + 8) - 1 < (D m a).fieldsCount := by omega
    have hfn : flagsN (u64At m) ((D m a).nodeAddr j) a.ctx =
        (D m a).fieldAddr (u64At m ((D m a).nodeAddr j + 16) + u64At m ((D m a).nodeAddr j + 8) - 1) + 24 := by
      unfold flagsN
      rw [h.ctx_fields]
      show _ = (D m a).base + (D m a).fieldsOffset + fieldStride * _ + 24
      unfold fieldStride; rw [show (D m a).base = a.desc from rfl]; omega
    rw [hfn]
    unfold vlPositions Descriptor.lastPosition
    have hf : (D m a).field? (u64At m ((D m a).nodeAddr j + 16) + u64At m ((D m a).nodeAddr j + 8) - 1) =
        some (fieldAt m ((D m a).fieldAddr (u64At m ((D m a).nodeAddr j + 16) + u64At m ((D m a).nodeAddr j + 8) - 1))) := by
      unfold Descriptor.field?; rw [if_pos hk9]; rfl
    simp only [nodeAt, hf, Option.getD_some, Descriptor.node?]
    simp only [TypeField.position, fieldAt, fieldPositionShift]
  · rw [if_neg (show ¬L.depth = depthSpine from hD), if_neg hD]
    rfl

/-- Label 40 to the `ret`: the level of the container node at `node`. The facts about a progressive
container (`prog`) are needed only when the stored depth is 64. -/
theorem run40 {t : Cpu} {R : Regs} {M : Mem} {L : Level} (tt : To e.link t 337 R M) (hk : Keep e a M)
    (pre : Pre M a.level L) (rcx : R.get .rcx = nv a.level) (rsp : R.get .rsp = e.cpu.regs.get .rsp)
    (j : Nat) (hj : j < (D m a).nodesCount) (rsi : R.get .rsi = nv ((D m a).nodeAddr j))
    (rdi : R.get .rdi = nv a.ctx) (b : Nat) (r8 : R.get .r8 = nv b) (hb : b < 2 ^ 64)
    (hdepth : L.depth = levelDepth (u64At m ((D m a).nodeAddr j + 56)))
    (prog : L.depth = 64 → 1 ≤ u64At m ((D m a).nodeAddr j + 8) ∧
      u64At m ((D m a).nodeAddr j + 16) + u64At m ((D m a).nodeAddr j + 8) ≤ (D m a).fieldsCount) :
    ∃ Mf, Fin e.link t (trL40 (u64At m) a.level ((D m a).nodeAddr j) a.ctx (e.cpu.regs.get .rsp)).1
      (trL40 (u64At m) a.level ((D m a).nodeAddr j) a.ctx (e.cpu.regs.get .rsp)).2 Mf ∧ Keep e a Mf ∧
      HoldsLevel Mf.read a.level (vlContainer (D m a) L j b) := by
  rw [h.vlContainer_eq L j hj b prog]
  have rc : t.regs.get .rcx = e.cpu.regs.get .rcx := by rw [tt.regs, rcx, h.rcx]
  have kt : Keep e a t.mem := by rw [tt.mem]; exact hk
  have f := h.nodeAddr_fit j hj
  have l := h.layout.1
  have lt64 := pre.lt
  have hdv : t.mem.readSize .q (t.regs.get .rcx + 0x28) = nv L.depth := by
    rw [tt.mem, tt.regs, rcx]; exact pre.depth
  have k1 : Keep e a (t.mem.writeSize .q (t.regs.get .rcx + 0) 4) := by
    rw [rc]; exact h.keep_store kt 0 (by decide) 4
  by_cases hD : L.depth = 64
  · -- a progressive container: the positions level
    obtain ⟨hl1, hfc⟩ := prog hD
    obtain ⟨len, hlen⟩ : ∃ len, len = u64At m ((D m a).nodeAddr j + 8) := ⟨_, rfl⟩
    obtain ⟨el, hel⟩ : ∃ el, el = u64At m ((D m a).nodeAddr j + 16) := ⟨_, rfl⟩
    obtain ⟨fp, hfp⟩ : ∃ fp, fp = u64At m (a.ctx + 8) := ⟨_, rfl⟩
    simp only [← hlen] at hl1 hfc
    simp only [← hel] at hfc
    have lenL := Ssz.X86_64.ssz_value_level.Base.u64At_lt m ((D m a).nodeAddr j + 8)
    have elL := Ssz.X86_64.ssz_value_level.Base.u64At_lt m ((D m a).nodeAddr j + 16)
    have fpL := Ssz.X86_64.ssz_value_level.Base.u64At_lt m (a.ctx + 8)
    simp only [← hlen] at lenL
    simp only [← hel] at elL
    simp only [← hfp] at fpL
    have hk9 : el + len - 1 < (D m a).fieldsCount := by omega
    have hfd : fp = a.desc + (D m a).fieldsOffset := by rw [hfp]; exact h.ctx_fields
    have hfn : flagsN (u64At m) ((D m a).nodeAddr j) a.ctx = (D m a).fieldAddr (el + len - 1) + 24 := by
      unfold flagsN
      simp only [← hlen, ← hel, ← hfp, hfd]
      show (len + el - 1) * 32 + (a.desc + (D m a).fieldsOffset) + 24 =
        (D m a).base + (D m a).fieldsOffset + fieldStride * (el + len - 1) + 24
      unfold fieldStride; rw [show (D m a).base = a.desc from rfl]; omega
    have hlen' : (t.mem.writeSize .q (t.regs.get .rcx + 0) 4).readSize .q (t.regs.get .rsi + 8) = nv len := by
      rw [tt.regs, rsi, rcx, hlen]
      have := h.load_node (h.keep_store kt 0 (by decide) 4) j hj 8 (by decide)
      rw [h.rcx] at this; exact this
    have hel' : (t.mem.writeSize .q (t.regs.get .rcx + 0) 4).readSize .q (t.regs.get .rsi + 0x10) = nv el := by
      rw [tt.regs, rsi, rcx, hel]
      have := h.load_node (h.keep_store kt 0 (by decide) 4) j hj 0x10 (by decide)
      rw [h.rcx] at this; exact this
    have hfp' : (t.mem.writeSize .q (t.regs.get .rcx + 0) 4).readSize .q (t.regs.get .rdi + 8) = nv fp := by
      rw [tt.regs, rdi, rcx, hfp]
      have := h.ctxFits
      have := h.load (h.keep_store kt 0 (by decide) 4) a.ctx 8 (by simp; omega)
        (fun k hk => by simpa [Nat.add_assoc] using h.readable_ctx (8 + k) (by omega))
      rw [h.rcx] at this; simpa using this
    obtain ⟨fl, hfl⟩ : ∃ fl, fl = u64At m (flagsN (u64At m) ((D m a).nodeAddr j) a.ctx) := ⟨_, rfl⟩
    have fa := flagsAddr_nv len el fp (by omega)
    have fa' : flagsAddr (nv len) (nv el) (nv fp) = nv (flagsN (u64At m) ((D m a).nodeAddr j) a.ctx) := by
      rw [fa]; unfold flagsN; simp only [← hlen, ← hel, ← hfp]
    have hfl' : (t.mem.writeSize .q (t.regs.get .rcx + 0) 4).readSize .q (flagsAddr (nv len) (nv el) (nv fp)) =
        nv fl := by
      rw [fa', tt.regs, rcx, hfl]
      have hf1 := h.nodeAddr_fit j hj
      have := h.read_u64 (h.keep_store kt 0 (by decide) 4) (flagsN (u64At m) ((D m a).nodeAddr j) a.ctx)
        (by rw [hfn]; have := h.fieldAddr_fit _ hk9; omega)
        (fun k hk => by
          rw [hfn, show (D m a).fieldAddr (el + len - 1) + 24 + k = (D m a).fieldAddr (el + len - 1) + (24 + k) by omega]
          exact h.readable_field _ hk9 _ (by omega))
      rw [h.rcx] at this; exact this
    have fin := at40p tt.ok tt.pc (nv len) (nv el) (nv fp) (nv fl) (by rw [hdv, hD]; first | done | rfl | decide)
      (by rw [tt.regs, rsi] at hlen' ⊢; exact hlen') (by rw [tt.regs, rsi] at hel' ⊢; exact hel')
      (by rw [tt.regs, rdi] at hfp' ⊢; exact hfp') hfl'
      (by rw [tt.regs, rsp]; exact h.can (h.keep_M41 _ kt rc))
    have tl : trL40 (u64At m) a.level ((D m a).nodeAddr j) a.ctx (e.cpu.regs.get .rsp) =
        (18, rd8 (nv a.level + 0x28) :: tr41 a.level ((D m a).nodeAddr j) a.ctx
          (flagsN (u64At m) ((D m a).nodeAddr j) a.ctx) (e.cpu.regs.get .rsp)) := by
      unfold trL40; rw [if_pos (by rw [← hdepth]; exact hD)]
    rw [tl]
    refine ⟨_, fin.congr rfl ?_, h.keep_M41 _ kt rc, ?_⟩
    · simp only [A41, tr41, wr, rd8, tt.regs, rcx, rsp, rsi, rdi, fa', List.cons.injEq, true_and]
    · unfold vlCont; rw [if_pos hD]; simp only [← hfl]
      have flL := Ssz.X86_64.ssz_value_level.Base.u64At_lt m (flagsN (u64At m) ((D m a).nodeAddr j) a.ctx)
      simp only [← hfl] at flL
      unfold M41; rw [tt.mem, tt.regs, rcx, r8, rsi, nv_shr8 _ flL, nv_succ]
      exact level41 M a.level L h.levelFits pre _ _ b (by omega) (by omega) hb
  · -- the fields level
    have hnD : ¬levelDepth (u64At m ((D m a).nodeAddr j + 56)) = 64 := by rw [← hdepth]; exact hD
    have hne : t.mem.readSize .q (t.regs.get .rcx + 0x28) ≠ 0x40 := by
      rw [hdv]; intro c
      have := congrArg BitVec.toNat c
      rw [toNat_ofNat_lt lt64.2.1] at this
      exact hD (by simpa using this)
    have hv : (t.mem.writeSize .q (t.regs.get .rcx + 0) 3).readSize .q (t.regs.get .rsi + 8) =
        nv (u64At m ((D m a).nodeAddr j + 8)) := by
      rw [tt.regs, rsi, rcx]
      have := h.load_node (h.keep_store kt 0 (by decide) 3) j hj 8 (by decide)
      rw [h.rcx] at this; exact this
    have fin := at40 tt.ok tt.pc _ hne hv (by rw [tt.regs, rsp]; exact h.can (h.keep_M40 _ kt rc))
    have tl : trL40 (u64At m) a.level ((D m a).nodeAddr j) a.ctx (e.cpu.regs.get .rsp) =
        (10, rd8 (nv a.level + 0x28) :: tr40 a.level ((D m a).nodeAddr j) (e.cpu.regs.get .rsp)) := by
      unfold trL40; rw [if_neg hnD]
    rw [tl]
    refine ⟨_, fin.congr rfl ?_, h.keep_M40 _ kt rc, ?_⟩
    · simp only [A40, tr40, wr, rd8, tt.regs, rcx, rsp, rsi, List.cons.injEq, true_and]
    · unfold vlCont; rw [if_neg hD]
      unfold M40; rw [tt.mem, tt.regs, rcx, r8, rsi]
      exact level40 M a.level L h.levelFits pre _ _ b (by omega) (Ssz.X86_64.ssz_value_level.Base.u64At_lt _ _) hb

/-- The kind of the node argument. -/
abbrev K (m : Bytes) (a : Args) : Nat := u64At m a.node

theorem vlPart_kind (L : Level) (pa cnt : Nat) :
    vlPart (D m a) L (nodeIndex m a) pa cnt =
      if K m a = 9 then vlContainer (D m a) L (nodeIndex m a) pa
      else if K m a = 4 then vlPacked { L with length := cnt, mixin := 1 } pa cnt
      else if K m a = 6 then vlPacked { L with length := cnt, mixin := 1 } pa ((cnt + 7) / 8)
      else if K m a = 8 then vlElements (D m a) { L with length := cnt, mixin := 1 } (u64At m (a.node + 16)) pa cnt
      else vlElements (D m a) L (u64At m (a.node + 16)) pa cnt := by
  unfold vlPart
  rw [h.node_eq]
  simp only [nodeAt, kindContainer, kindByteList, kindBitList, kindList, K]
  rfl

/-- The element node of a vector or list node argument, and its address as the run forms it. -/
theorem elem_facts (hk : K m a = 7 ∨ K m a = 8) :
    u64At m (a.node + 16) < (D m a).nodesCount ∧
      u64At m (a.node + 16) * 72 + u64At m a.ctx = (D m a).nodeAddr (u64At m (a.node + 16)) := by
  obtain ⟨n', info, hn', _, _, _, _, _, _, _, hvl, _⟩ := h.allValid _ h.node_index.1
  rw [h.node_some] at hn'
  cases hn'
  have := (hvl (by unfold kindVector kindList; exact hk)).2
  refine ⟨this, ?_⟩
  rw [h.ctx_nodes]
  unfold Descriptor.nodeAddr nodeStride
  have : (D m a).base = a.desc := rfl
  rw [this]
  show u64At m (a.node + 16) * 72 + (a.desc + (D m a).nodesOffset) = a.desc + (D m a).nodesOffset + 72 * u64At m (a.node + 16)
  omega

theorem elemAddr_eq {R : Regs} {M : Mem} (hk : Keep e a M) (rsi : R.get .rsi = nv a.node) (rdi : R.get .rdi = nv a.ctx)
    (hkk : K m a = 7 ∨ K m a = 8) :
    elemAddr R M = nv ((D m a).nodeAddr (u64At m (a.node + 16))) := by
  have hn := h.node_index
  have e16 := h.load_node hk _ hn.1 0x10 (by decide)
  rw [← hn.2] at e16
  have ec := h.load_ctx hk
  unfold elemAddr
  rw [rsi, rdi, e16, ec, ← (h.elem_facts hkk).2, ← h.ctx_nodes]
  show BitVec.ofNat 64 _ * BitVec.ofNat 64 72 + _ = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  rfl

/-- Offset 160 to the `ret`: the level of the part at `pa` with `cnt` entries. -/
theorem runPart {t : Cpu} {R : Regs} {M : Mem} {L : Level} (tt : To e.link t 160 R M) (hk : Keep e a M)
    (pre : Pre M a.level L) (rcx : R.get .rcx = nv a.level) (rsp : R.get .rsp = e.cpu.regs.get .rsp)
    (rsi : R.get .rsi = nv a.node) (rdi : R.get .rdi = nv a.ctx) (pa cnt : Nat) (r8 : R.get .r8 = nv pa)
    (r10 : R.get .r10 = nv cnt) (r11 : R.get .r11 = nv (K m a)) (hpa : pa < 2 ^ 64) (hcnt : cnt < 2 ^ 64)
    (hkind : K m a = 4 ∨ K m a = 6 ∨ K m a = 7 ∨ K m a = 8 ∨ K m a = 9)
    (hdepth : L.depth = levelDepth (u64At m (a.node + 56)))
    (prog : K m a = 9 → L.depth = 64 → 1 ≤ u64At m (a.node + 8) ∧
      u64At m (a.node + 16) + u64At m (a.node + 8) ≤ (D m a).fieldsCount) :
    ∃ Mf, Fin e.link t (trPart (u64At m) a.level a.node a.ctx (e.cpu.regs.get .rsp)).1
      (trPart (u64At m) a.level a.node a.ctx (e.cpu.regs.get .rsp)).2 Mf ∧ Keep e a Mf ∧
      ((K m a = 6 → cnt + 7 < 2 ^ 64) → ((vlPart (D m a) L (nodeIndex m a) pa cnt).mode = modePacked →
        (vlPart (D m a) L (nodeIndex m a) pa cnt).b + 31 < 2 ^ 64) →
        HoldsLevel Mf.read a.level (vlPart (D m a) L (nodeIndex m a) pa cnt)) := by
  have hn := h.node_index
  have Kl : K m a < 2 ^ 64 := Ssz.X86_64.ssz_value_level.Base.u64At_lt _ _
  have kne : ∀ x : Nat, x < 2 ^ 64 → K m a ≠ x → R.get .r11 ≠ nv x := by
    intro x hx hne c; rw [r11] at c
    have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt Kl, toNat_ofNat_lt hx] at this; exact hne this
  by_cases k9 : K m a = 9
  · obtain ⟨u, k, tu⟩ := at160_cont tt (by rw [r11, k9]; rfl)
    obtain ⟨Mf, fin, kf, lf⟩ := h.run40 tu hk pre rcx rsp _ hn.1 (by rw [rsi, hn.2]) (by rw [rdi]) pa r8 hpa
      (by rw [← hn.2]; exact hdepth) (fun hd => by rw [← hn.2]; exact prog k9 hd)
    refine ⟨Mf, (k.fin fin).congr (by simp [trPart, k9, ← hn.2]) (by simp [trPart, k9, ← hn.2]), kf, fun _ _ => ?_⟩
    rw [h.vlPart_kind, if_pos k9]; exact lf
  rw [h.vlPart_kind, if_neg k9]
  by_cases k4 : K m a = 4
  · obtain ⟨u, k, tu⟩ := at160_bytes tt (by rw [r11, k4]; rfl)
    rw [if_pos k4]
    have pre' := pre_length M a.level L pre cnt hcnt
    rw [rcx, r10] at tu
    have kk := h.keep_store (h.keep_store hk 0x38 (by decide) (nv cnt)) 0x30 (by decide) 1
    rw [h.rcx] at kk
    obtain ⟨Mf, fin, kf, lf⟩ := h.run50 tu kk pre' (by rw [Regs.get_set_ne _ _ _ _ (by decide), rcx])
      (by rw [Regs.get_set_ne _ _ _ _ (by decide), rsp]) pa cnt (by rw [Regs.get_set_ne _ _ _ _ (by decide), r8])
      (by rw [Regs.get_set_same]) hpa
    refine ⟨Mf, (k.fin fin).congr (by simp [trPart, k9, k4]) (by simp [trPart, k9, k4, rcx, wr, rd8]), kf, ?_⟩
    intro _ hpk
    exact lf (by simpa [vlPacked] using hpk (by simp [vlPacked, modePacked]))
  rw [if_neg k4]
  obtain ⟨u1, k1, t1⟩ := at160_other tt (kne 9 (by decide) k9) (kne 4 (by decide) k4)
  by_cases k6 : K m a = 6
  · obtain ⟨u, k, tu⟩ := at21_bits t1 (by rw [r11, k6]; rfl)
    rw [if_pos k6]
    have pre' := pre_length M a.level L pre cnt hcnt
    rw [rcx, r10] at tu
    have kk := h.keep_store (h.keep_store hk 0x38 (by decide) (nv cnt)) 0x30 (by decide) 1
    rw [h.rcx] at kk
    obtain ⟨Mf, fin, kf, lf⟩ := h.run50 tu kk pre' (by rw [Regs.get_set_ne _ _ _ _ (by decide), rcx])
      (by rw [Regs.get_set_ne _ _ _ _ (by decide), rsp]) pa ((cnt + 7) % 2 ^ 64 / 8)
      (by rw [Regs.get_set_ne _ _ _ _ (by decide), r8])
      (by
        rw [Regs.get_set_same]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, toNat_ofNat_lt hcnt, toNat_ofNat_lt (by omega),
          show (7 : Val).toNat = 7 from rfl, Nat.shiftRight_eq_div_pow]
        try rfl)
      hpa
    refine ⟨Mf, ((k1.trans k).fin fin).congr (by simp [trPart, k9, k4, k6]) (by simp [trPart, k9, k4, k6, rcx, wr, rd8]),
      kf, ?_⟩
    intro hbit hpk
    have hb := hbit k6
    rw [Nat.mod_eq_of_lt (by omega)] at lf
    exact lf (by simpa [vlPacked] using hpk (by simp [vlPacked, modePacked]))
  rw [if_neg k6]
  obtain ⟨u2, k2, t2⟩ := at21_other t1 (kne 6 (by decide) k6)
  have k78 : K m a = 7 ∨ K m a = 8 := by omega
  have ef := h.elem_facts k78
  by_cases k8 : K m a = 8
  · obtain ⟨u3, k3, t3⟩ := at22_list t2 (by rw [r11, k8]; rfl)
    rw [if_pos k8]
    have pre' := pre_length M a.level L pre cnt hcnt
    have kk := h.keep_store (h.keep_store hk 0x38 (by decide) (nv cnt)) 0x30 (by decide) 1
    rw [h.rcx] at kk
    rw [rcx, r10] at t3
    obtain ⟨u4, k4', t4⟩ := at23 t3
    rw [h.elemAddr_eq kk rsi rdi k78] at t4
    obtain ⟨Mf, fin, kf, lf⟩ := h.run30 t4 kk pre' (by rw [Regs.get_set_ne _ _ _ _ (by decide), rcx])
      (by rw [Regs.get_set_ne _ _ _ _ (by decide), rsp]) _ ef.1 (by rw [Regs.get_set_same]) cnt pa
      (by rw [Regs.get_set_ne _ _ _ _ (by decide), r10]) (by rw [Regs.get_set_ne _ _ _ _ (by decide), r8]) hcnt hpa
    refine ⟨Mf, ((((k1.trans k2).trans k3).trans k4').fin fin).congr ?_ ?_, kf, fun _ hpk => lf (fun hs hb => ?_)⟩
    · simp [trPart, k9, k4, k6, k8, ef.2]; try omega
    · simp [trPart, k9, k4, k6, k8, ef.2, rcx, rsi, rdi, wr, rd8]
    · have := hpk (by unfold vlElements; rw [if_neg hs, if_pos hb]; rfl)
      unfold vlElements at this; rw [if_neg hs, if_pos hb] at this; simpa [vlPacked] using this
  rw [if_neg k8]
  obtain ⟨u3, k3, t3⟩ := at22_other t2 (kne 8 (by decide) k8)
  obtain ⟨u4, k4', t4⟩ := at23 t3
  rw [h.elemAddr_eq hk rsi rdi k78] at t4
  obtain ⟨Mf, fin, kf, lf⟩ := h.run30 t4 hk pre (by rw [Regs.get_set_ne _ _ _ _ (by decide), rcx])
    (by rw [Regs.get_set_ne _ _ _ _ (by decide), rsp]) _ ef.1 (by rw [Regs.get_set_same]) cnt pa
    (by rw [Regs.get_set_ne _ _ _ _ (by decide), r10]) (by rw [Regs.get_set_ne _ _ _ _ (by decide), r8]) hcnt hpa
  refine ⟨Mf, ((((k1.trans k2).trans k3).trans k4').fin fin).congr ?_ ?_, kf, fun _ hpk => lf (fun hs hb => ?_)⟩
  · simp [trPart, k9, k4, k6, k8, ef.2]; try omega
  · simp [trPart, k9, k4, k6, k8, ef.2, rsi, rdi, wr, rd8]
  · have := hpk (by unfold vlElements; rw [if_neg hs, if_pos hb]; rfl)
    unfold vlElements at this; rw [if_neg hs, if_pos hb] at this; simpa [vlPacked] using this

end Setup

end Ssz.X86_64.ssz_value_level
