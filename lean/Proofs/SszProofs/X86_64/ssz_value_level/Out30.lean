import SszProofs.X86_64.ssz_value_level.Values

/-! Label 30 to the `ret`, in contract terms: the elements level of node `el`
(`vlElements`), the accesses as a function of public values (`tr30`). -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

abbrev nv (x : Nat) : Val := BitVec.ofNat 64 x
def wr (x : Val) : DataAccess := ⟨true, x, 8⟩
def rd8 (x : Val) : DataAccess := ⟨false, x, 8⟩

def tr50 (lv : Nat) (sp : Val) : List DataAccess :=
  [wr (nv lv + 0), wr (nv lv + 0x10), wr (nv lv + 0x18), wr (nv lv + 8), rd8 sp]
def tr40 (lv node : Nat) (sp : Val) : List DataAccess :=
  [wr (nv lv + 0), rd8 (nv node + 8), wr (nv lv + 8), wr (nv lv + 0x10), wr (nv lv + 0x18), rd8 sp]
def tr32 (lv ea : Nat) (sp : Val) : List DataAccess :=
  [wr (nv lv + 0), wr (nv lv + 8), wr (nv lv + 0x10), wr (nv lv + 0x18), rd8 (nv ea + 0x20), wr (nv lv + 0x20), rd8 sp]
def tr35 (lv : Nat) (sp : Val) : List DataAccess :=
  [wr (nv lv + 0), wr (nv lv + 8), wr (nv lv + 0x10), wr (nv lv + 0x18), wr (nv lv + 0x48), rd8 sp]

/-- Label 41: the positions level of the progressive container node at `node`; `fa` is the address
of the flags word of its last field record. -/
def tr41 (lv node ctx fa : Nat) (sp : Val) : List DataAccess :=
  [wr (nv lv + 0), rd8 (nv node + 8), rd8 (nv node + 0x10), rd8 (nv ctx + 8), rd8 (nv fa), wr (nv lv + 8),
   wr (nv lv + 0x10), wr (nv lv + 0x18), wr (nv lv + 0x30), rd8 sp]

/-- The address of the flags word of the last field record of the container node at `node`:
`(length + element − 1) × 32 + fields + 24`. -/
def flagsN (rd : Nat → Nat) (node ctx : Nat) : Nat := (rd (node + 8) + rd (node + 16) - 1) * 32 + rd (ctx + 8) + 24

/-- Label 40 onward: the container node at `node`. The stored depth says which level: 64 is a
progressive container (positions), another depth the fields. -/
def trL40 (rd : Nat → Nat) (lv node ctx : Nat) (sp : Val) : Nat × List DataAccess :=
  if levelDepth (rd (node + 56)) = 64 then
    (18, rd8 (nv lv + 0x28) :: tr41 lv node ctx (flagsN rd node ctx) sp)
  else (10, rd8 (nv lv + 0x28) :: tr40 lv node sp)

theorem flagsAddr_nv (l e f : Nat) (h : 1 ≤ l + e) :
    flagsAddr (nv l) (nv e) (nv f) = nv ((l + e - 1) * 32 + f + 24) := by
  unfold flagsAddr
  apply BitVec.eq_of_toNat_eq
  have h1 : (0x18 : Val).toNat = 24 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h1, Nat.shiftLeft_eq]
  show _ = ((l + e - 1) * 32 + f + 24) % 2 ^ 64
  have : (1 : Val).toNat = 1 := rfl
  simp only [this]
  omega

theorem nv_shr8 (x : Nat) (hx : x < 2 ^ 64) : nv x >>> 8 = nv (x / 256) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- Label 30 onward: the element node at `ea`. -/
def tr30 (rd : Nat → Nat) (lv ea : Nat) (sp : Val) : Nat × List DataAccess :=
  if rd (ea + 24) = 0 then (11, rd8 (nv ea + 0x18) :: tr35 lv sp)
  else if 2 < rd ea then (14, rd8 (nv ea + 0x18) :: rd8 (nv ea + 0) :: tr32 lv ea sp)
  else (15, rd8 (nv ea + 0x18) :: rd8 (nv ea + 0) :: tr50 lv sp)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem keep_M50 {s : Cpu} (hk : Keep e a s.mem) (rcx : s.regs.get .rcx = e.cpu.regs.get .rcx) :
    Keep e a (M50 s) := by
  unfold M50; rw [rcx]
  exact h.keep_store (h.keep_store (h.keep_store (h.keep_store hk _ (by decide) _) _ (by decide) _) _ (by decide) _) _
    (by decide) _

theorem keep_M35 {s : Cpu} (hk : Keep e a s.mem) (rcx : s.regs.get .rcx = e.cpu.regs.get .rcx) :
    Keep e a (M35 s) := by
  unfold M35; rw [rcx]
  exact h.keep_store (h.keep_store (h.keep_store (h.keep_store (h.keep_store hk _ (by decide) _) _ (by decide) _) _
    (by decide) _) _ (by decide) _) _ (by decide) _

theorem keep_M32a {s : Cpu} (hk : Keep e a s.mem) (rcx : s.regs.get .rcx = e.cpu.regs.get .rcx) :
    Keep e a (M32a s) := by
  unfold M32a; rw [rcx]
  exact h.keep_store (h.keep_store (h.keep_store (h.keep_store hk _ (by decide) _) _ (by decide) _) _ (by decide) _) _
    (by decide) _

theorem keep_M40 {s : Cpu} (v : Val) (hk : Keep e a s.mem) (rcx : s.regs.get .rcx = e.cpu.regs.get .rcx) :
    Keep e a (M40 s v) := by
  unfold M40; rw [rcx]
  exact h.keep_store (h.keep_store (h.keep_store (h.keep_store hk _ (by decide) _) _ (by decide) _) _ (by decide) _) _
    (by decide) _

theorem keep_M41 {s : Cpu} (v : Val) (hk : Keep e a s.mem) (rcx : s.regs.get .rcx = e.cpu.regs.get .rcx) :
    Keep e a (M41 s v) := by
  unfold M41; rw [rcx]
  exact h.keep_store (h.keep_store (h.keep_store (h.keep_store (h.keep_store hk _ (by decide) _) _ (by decide) _) _
    (by decide) _) _ (by decide) _) _ (by decide) _

theorem ctx_fields : u64At m (a.ctx + 8) = a.desc + (D m a).fieldsOffset := h.ctxFor.2.2.2.1

theorem fieldAddr_fit (k : Nat) (hk : k < (D m a).fieldsCount) :
    a.desc ≤ (D m a).fieldAddr k ∧ (D m a).fieldAddr k + 32 ≤ a.desc + (D m a).size := by
  obtain ⟨_, hfit, _, _, h1, _, h2, _⟩ := h.valid
  have e : (D m a).size = (descriptorAt m a.desc).size := rfl
  have e2 : (D m a).fieldsOffset = (descriptorAt m a.desc).fieldsOffset := rfl
  have e3 : (D m a).fieldsCount = (descriptorAt m a.desc).fieldsCount := rfl
  unfold fieldStride at h2
  have fa : (D m a).fieldAddr k = a.desc + (D m a).fieldsOffset + 32 * k := rfl
  omega

theorem readable_field (k : Nat) (hk : k < (D m a).fieldsCount) (c : Nat) (hc : c < 32) :
    readable m a (BitVec.ofNat 64 ((D m a).fieldAddr k + c)) := by
  have l := h.layout.1
  obtain ⟨_, hfit, _, _, h1, _, h2, _⟩ := h.valid
  have e : (D m a).size = (descriptorAt m a.desc).size := rfl
  have e2 : (D m a).fieldsOffset = (descriptorAt m a.desc).fieldsOffset := rfl
  have e3 : (D m a).fieldsCount = (descriptorAt m a.desc).fieldsCount := rfl
  unfold fieldStride at h2
  have fa : (D m a).fieldAddr k = a.desc + (D m a).fieldsOffset + 32 * k := rfl
  exact Or.inl (Or.inl (within_of (by rw [← e]; exact l) (by omega) (by omega)))

theorem can {M : Mem} (hk : Keep e a M) : canonical (M.readSize .q (e.cpu.regs.get .rsp)) = true := by
  rw [h.keep_ret hk]; exact h.adm.returnCanonical

/-- Label 30 to the `ret`: the elements level of node `el` from `st`, `cnt` entries. -/
theorem run30 {t : Cpu} {R : Regs} {M : Mem} {L : Level} (tt : To e.link t 256 R M) (hk : Keep e a M)
    (pre : Pre M a.level L) (rcx : R.get .rcx = nv a.level) (rsp : R.get .rsp = e.cpu.regs.get .rsp)
    (el : Nat) (hel : el < (D m a).nodesCount) (rdx : R.get .rdx = nv ((D m a).nodeAddr el))
    (cnt st : Nat) (r10 : R.get .r10 = nv cnt) (r8 : R.get .r8 = nv st) (hcnt : cnt < 2 ^ 64) (hst : st < 2 ^ 64) :
    ∃ Mf, Fin e.link t (tr30 (u64At m) a.level ((D m a).nodeAddr el) (e.cpu.regs.get .rsp)).1
      (tr30 (u64At m) a.level ((D m a).nodeAddr el) (e.cpu.regs.get .rsp)).2 Mf ∧ Keep e a Mf ∧
      (((((D m a).node? el).getD default).sszSize ≠ 0 → (((D m a).node? el).getD default).kind ≤ kindBoolean →
        cnt * (((D m a).node? el).getD default).sszSize + 31 < 2 ^ 64) →
      HoldsLevel Mf.read a.level (vlElements (D m a) L el st cnt)) := by
  have lf := h.levelFits
  have ercx := h.rcx
  have f := h.nodeAddr_fit el hel
  have l := h.layout.1
  have hea : (D m a).nodeAddr el < 2 ^ 64 := by omega
  have en : ((D m a).node? el).getD default = nodeAt m ((D m a).nodeAddr el) := by
    unfold Descriptor.node?; rw [if_pos hel]; rfl
  have ld := fun (d : Val) (hd : d.toNat + 8 ≤ 72) => h.load_node hk el hel d hd
  have tm := tt.mem
  have es : M.readSize .q (R.get .rdx + 0x18) = nv (u64At m ((D m a).nodeAddr el + 24)) := by
    rw [rdx]; exact ld 0x18 (by decide)
  by_cases hz : u64At m ((D m a).nodeAddr el + 24) = 0
  · -- label 35
    obtain ⟨u, k, tu⟩ := at30_var tt.ok (by rw [tt.pc]) (by rw [tm, tt.regs, es, hz]; rfl)
    rw [tt.regs, tm] at tu
    have ku : Keep e a u.mem := by rw [tu.mem]; exact hk
    have rc : u.regs.get .rcx = e.cpu.regs.get .rcx := by rw [tu.regs, Regs.get_set_ne _ _ _ _ (by decide), rcx, ercx]
    have usp : u.regs.get .rsp = e.cpu.regs.get .rsp := by rw [tu.regs, Regs.get_set_ne _ _ _ _ (by decide), rsp]
    have fin := at35 tu.ok tu.pc (by rw [usp]; exact h.can (h.keep_M35 ku rc))
    have g : ∀ g, g ≠ .rax → u.regs.get g = R.get g := fun g hg => by rw [tu.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
    refine ⟨M35 u, (k.fin fin).congr ?_ ?_, h.keep_M35 ku rc, fun _ => ?_⟩
    · simp [tr30, hz]
    · simp only [tr30, hz, if_true, A35, tr35, wr, rd8, List.cons_append, List.nil_append, tt.regs, rdx,
        g .rcx (by decide), rcx, usp]
    · have := level35 M a.level L lf pre cnt ((D m a).nodeAddr el) st hcnt hea hst
      unfold M35
      rw [tu.mem, g .rcx (by decide), g .r10 (by decide), g .rdx (by decide), g .r8 (by decide), rcx, r10, rdx, r8]
      have hv : vlElements (D m a) L el st cnt =
          { L with mode := modeVariable, count := cnt, a := (D m a).nodeAddr el, b := st, walkV := st } := by
        unfold vlElements; rw [en, if_pos (show (nodeAt m ((D m a).nodeAddr el)).sszSize = 0 from hz)]
      rw [hv]; exact this
  have hnz : M.readSize .q (R.get .rdx + 0x18) ≠ 0 := by
    rw [es]; intro c
    have := congrArg BitVec.toNat c
    rw [toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)] at this
    exact hz this
  have ek : M.readSize .q (R.get .rdx + 0) = nv (u64At m ((D m a).nodeAddr el)) := by
    rw [rdx]; simpa using ld 0 (by decide)
  have ekl := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m ((D m a).nodeAddr el)
  have esl := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m ((D m a).nodeAddr el + 24)
  by_cases hk2 : 2 < u64At m ((D m a).nodeAddr el)
  · -- label 32
    obtain ⟨u, k, tu⟩ := at30_fixed tt.ok (by rw [tt.pc]) (nv (u64At m ((D m a).nodeAddr el + 24))) (by rw [tm, tt.regs]; exact es)
      (by rw [← es]; exact hnz)
      (by rw [tm, tt.regs, ek, toNat_ofNat_lt ekl]; exact hk2)
    rw [tt.regs, tm] at tu
    have ku : Keep e a u.mem := by rw [tu.mem]; exact hk
    have rc : u.regs.get .rcx = e.cpu.regs.get .rcx := by rw [tu.regs, Regs.get_set_ne _ _ _ _ (by decide), rcx, ercx]
    have usp : u.regs.get .rsp = e.cpu.regs.get .rsp := by rw [tu.regs, Regs.get_set_ne _ _ _ _ (by decide), rsp]
    have g : ∀ g, g ≠ .rax → u.regs.get g = R.get g := fun g hg => by rw [tu.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
    have hv : (M32a u).readSize .q (u.regs.get .rdx + 0x20) = nv (u64At m ((D m a).nodeAddr el + 32)) := by
      rw [g .rdx (by decide), rdx]; exact h.load_node (h.keep_M32a ku rc) el hel 0x20 (by decide)
    have fin := at32 tu.ok tu.pc _ hv (by rw [usp]; exact h.can (by unfold M32; rw [rc]; exact h.keep_store (h.keep_M32a ku rc) _ (by decide) _))
    refine ⟨_, (k.fin fin).congr ?_ ?_, by unfold M32; rw [rc]; exact h.keep_store (h.keep_M32a ku rc) _ (by decide) _,
      fun _ => ?_⟩
    · simp [tr30, hz, hk2]
    · simp only [tr30, hz, hk2, if_true, if_false, A32, tr32, wr, rd8, List.cons_append, List.nil_append, tt.regs, rdx,
        g .rcx (by decide), g .rdx (by decide), rcx, usp]
    · have := level32 M a.level L lf pre cnt ((D m a).nodeAddr el) st (u64At m ((D m a).nodeAddr el + 32)) hcnt hea hst
        (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)
      unfold M32 M32a
      rw [tu.mem, g .rcx (by decide), g .r10 (by decide), g .rdx (by decide), g .r8 (by decide), rcx, r10, rdx, r8]
      have hv : vlElements (D m a) L el st cnt =
          { L with mode := modeFixed, count := cnt, a := (D m a).nodeAddr el, b := st, c := u64At m ((D m a).nodeAddr el + 32) } := by
        unfold vlElements; rw [en, if_neg (show ¬(nodeAt m ((D m a).nodeAddr el)).sszSize = 0 from hz),
          if_neg (show ¬(nodeAt m ((D m a).nodeAddr el)).kind ≤ kindBoolean by
            show ¬u64At m ((D m a).nodeAddr el) ≤ 2; omega)]
        rfl
      rw [hv]; exact this
  · -- label 50
    obtain ⟨u, k, tu⟩ := at30_packed tt.ok (by rw [tt.pc]) (nv (u64At m ((D m a).nodeAddr el + 24))) (by rw [tm, tt.regs]; exact es)
      (by rw [← es]; exact hnz)
      (by rw [tm, tt.regs, ek, toNat_ofNat_lt ekl]; omega)
    rw [tt.regs, tm] at tu
    have ku : Keep e a u.mem := by rw [tu.mem]; exact hk
    have rc : u.regs.get .rcx = e.cpu.regs.get .rcx := by rw [tu.regs, Regs.get_set_ne _ _ _ _ (by decide), rcx, ercx]
    have usp : u.regs.get .rsp = e.cpu.regs.get .rsp := by rw [tu.regs, Regs.get_set_ne _ _ _ _ (by decide), rsp]
    have g : ∀ g, g ≠ .rax → u.regs.get g = R.get g := fun g hg => by rw [tu.regs, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
    have fin := at50 tu.ok tu.pc (by rw [usp]; exact h.can (h.keep_M50 ku rc))
    refine ⟨_, (k.fin fin).congr ?_ ?_, h.keep_M50 ku rc, fun hpk => ?_⟩
    · simp [tr30, hz, hk2]
    · simp only [tr30, hz, hk2, if_true, if_false, A50, tr50, wr, rd8, List.cons_append, List.nil_append, tt.regs, rdx,
        g .rcx (by decide), rcx, usp]
    · have hb := hpk (by rw [en]; exact hz) (by rw [en]; show u64At m _ ≤ 2; omega)
      rw [en] at hb
      have := level50 M a.level L lf pre st (cnt * u64At m ((D m a).nodeAddr el + 24)) hst hb
      unfold M50
      have rx : u.regs.get .rax = nv (cnt * u64At m ((D m a).nodeAddr el + 24)) := by
        rw [tu.regs, Regs.get_set_same, r10, Nat.mul_comm]; exact (BitVec.ofNat_mul _ _).symm
      rw [tu.mem, g .rcx (by decide), g .r8 (by decide), rcx, r8, rx]
      have hv : vlElements (D m a) L el st cnt = vlPacked L st (cnt * u64At m ((D m a).nodeAddr el + 24)) := by
        unfold vlElements; rw [en, if_neg (show ¬(nodeAt m ((D m a).nodeAddr el)).sszSize = 0 from hz),
          if_pos (show (nodeAt m ((D m a).nodeAddr el)).kind ≤ kindBoolean by
            show u64At m ((D m a).nodeAddr el) ≤ 2; omega)]
        rfl
      rw [hv]; exact this

end Setup

end Ssz.X86_64.ssz_value_level
