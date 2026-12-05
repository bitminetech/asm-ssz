import SszProofs.X86_64.ssz_encode_value.PubTwoMain

/-! `rep movsb` with its exact access list (`copy_run_acc`), and `TwoCopy`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 4000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `rep movsb` of `r` bytes as a run with its access list `copyAcc` and no calls. -/
theorem copy_run_acc (j : Nat) (ok : listed ev j [movsbI] = true) :
    ∀ (r : Nat) (u : Cpu) (S T : Nat), u.ms = none → u.rip = pcAt e.link j → u.flags.df = false →
      MemOK e m a u.mem → u.regs.get .rsi = nv S → u.regs.get .rdi = nv T →
      u.regs.get .rcx = nv r → r < 2 ^ 64 → (∀ k < r, writable m a (nv (T + k))) → S + r ≤ 2 ^ 64 →
      T + r ≤ 2 ^ 64 →
      ∃ tr t, RP e u t tr (r + 1) ∧ accessList (observe u (tr.map Prod.snd)) = copyAcc (nv S) (nv T) r ∧
        Machine.calls e.link (observe u (tr.map Prod.snd)) = [] := by
  have one : ∀ u : Cpu, u.ms = none → u.rip = pcAt e.link j → MemOK e m a u.mem →
      RP e u (X86.step movsbI u) [(u.rip, movsbI)] 1 := fun u live pc mok =>
    ⟨one_run e.link j movsbI ok u pc live (h.text_of mok), rfl, fun d rest => closes_cons_plain d _ movsbI rest rfl rfl⟩
  have cn : ∀ u : Cpu, Machine.calls e.link (observe u ([(u.rip, movsbI)].map Prod.snd)) = [] := by
    intro u
    apply MerkleRec.calls_none
    intro x hx
    simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; rfl
  intro r
  induction r with
  | zero =>
    intro u S T live pc df mok si di cx _ _ _ _
    have z : u.regs.get .rcx = 0 := by rw [cx]; rfl
    refine ⟨_, _, one u live pc mok, ?_, cn u⟩
    simp [observe, accessList, copyAcc, movsbI, Acc.movsb_done u 2 z]
  | succ r ih =>
    intro u S T live pc df mok si di cx hr wr hS hT
    have r0 := h.rR
    have nz : u.regs.get .rcx ≠ 0 := by
      rw [cx]; intro c
      have := congrArg BitVec.toNat c
      rw [nv_toNat hr, toNat_zero'] at this; omega
    have st := movsb_step u live 2 nz df
    have mok1 := h.memOK_byte mok T (by omega) (by simpa using wr 0 (by omega)) (u.mem.readSize .b (u.regs.get .rsi))
    rw [← di] at mok1
    obtain ⟨tr, t, p2, acc, cl⟩ := ih (X86.step movsbI u) (S + 1) (T + 1)
      (by rw [movsbI, st]; exact live) (by rw [movsbI, st]; exact pc) (by rw [movsbI, st]; exact df)
      (by rw [movsbI, st]; exact mok1)
      (by rw [movsbI, st]; simp [Regs.get_set_ne, si, nv_add]) (by rw [movsbI, st]; simp [Regs.get_set_ne, di, nv_add])
      (by rw [movsbI, st]; simp only [Regs.get_set_same, cx]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, nv_toNat (by omega), nv_toNat (by omega)]; simp; omega) (by omega)
      (fun k hk => by rw [show T + 1 + k = T + (k + 1) by omega]; exact wr _ (by omega))
      (by omega) (by omega)
    have p1 := one u live pc mok
    refine ⟨_, t, (p1.append p2).congr_len' (by omega), ?_, ?_⟩
    · show accessList (observe u (movsbI :: tr.map Prod.snd)) = _
      simp only [observe, accessList, List.flatMap_cons] at acc ⊢
      have am : accessOf movsbI u = [⟨false, u.regs.get .rsi, 1⟩, ⟨true, u.regs.get .rdi, 1⟩] := Acc.movsb u 2 nz
      rw [acc, am, si, di]
      simp only [copyAcc, nv_add]
      rfl
    · show Machine.calls e.link (observe u (movsbI :: tr.map Prod.snd)) = []
      simp only [observe, Machine.calls, List.filterMap_cons] at cl ⊢
      rw [cl]; simp [callName, movsbI]

end Setup


/-! ## Pieces with an explicit length -/

/-- A `Two` with its length. -/
def TwoN (e₁ e₂ : Env) (s₁ t₁ s₂ t₂ : Cpu) (n : Nat) : Prop :=
  ∃ tr₁ tr₂, RP e₁ s₁ t₁ tr₁ n ∧ RP e₂ s₂ t₂ tr₂ n ∧
    SameObs e₁ e₂ (observe s₁ (tr₁.map Prod.snd)) (observe s₂ (tr₂.map Prod.snd))

section
variable {e₁ e₂ : Env}

theorem TwoN.two {s₁ t₁ s₂ t₂ : Cpu} {n : Nat} (h : TwoN e₁ e₂ s₁ t₁ s₂ t₂ n) : Two e₁ e₂ s₁ t₁ s₂ t₂ := by
  obtain ⟨x, y, p, q, s⟩ := h; exact ⟨x, y, n, p, q, s⟩

theorem TwoN.nil (s₁ s₂ : Cpu) : TwoN e₁ e₂ s₁ s₁ s₂ s₂ 0 :=
  ⟨[], [], RP.nil e₁ s₁, RP.nil e₂ s₂, by simpa [observe] using SameObs.nil e₁ e₂⟩

theorem TwoN.append {s₁ t₁ u₁ s₂ t₂ u₂ : Cpu} {n k : Nat} (p : TwoN e₁ e₂ s₁ t₁ s₂ t₂ n)
    (q : TwoN e₁ e₂ t₁ u₁ t₂ u₂ k) : TwoN e₁ e₂ s₁ u₁ s₂ u₂ (n + k) := by
  obtain ⟨x₁, x₂, P₁, P₂, S⟩ := p
  obtain ⟨y₁, y₂, Q₁, Q₂, T⟩ := q
  exact ⟨_, _, P₁.append Q₁, P₂.append Q₂, SameObs.run_app' P₁.run P₂.run S T⟩

theorem TwoN.of_two {s₁ t₁ s₂ t₂ : Cpu} {n : Nat} (E : SameEnv e₁ e₂) {tr₁ tr₂ : List (Val × Instr)}
    (P₁ : RP e₁ s₁ t₁ tr₁ n) (P₂ : RP e₂ s₂ t₂ tr₂ n)
    (ha : accessList (observe s₁ (tr₁.map Prod.snd)) = accessList (observe s₂ (tr₂.map Prod.snd)))
    (hc : Machine.calls e₁.link (observe s₁ (tr₁.map Prod.snd)) =
      Machine.calls e₂.link (observe s₂ (tr₂.map Prod.snd))) : TwoN e₁ e₂ s₁ t₁ s₂ t₂ n :=
  ⟨_, _, P₁, P₂, SameObs.of_access E ha hc⟩

theorem twoN_one (E : SameEnv e₁ e₂) (j : Nat) (i : Instr) (ok : listed ev j [i] = true) {s₁ s₂ : Cpu}
    (pc₁ : s₁.rip = pcAt e₁.link j) (pc₂ : s₂.rip = pcAt e₂.link j) (l₁ : s₁.ms = none) (l₂ : s₂.ms = none)
    (x₁ : TextLoaded e₁.link s₁.mem) (x₂ : TextLoaded e₂.link s₂.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) (ha : accessOf i s₁ = accessOf i s₂) :
    TwoN e₁ e₂ s₁ (X86.step i s₁) s₂ (X86.step i s₂) 1 := by
  have R₁ := one_run e₁.link j i ok s₁ pc₁ l₁ x₁
  have R₂ := one_run e₂.link j i ok s₂ pc₂ l₂ x₂
  refine TwoN.of_two E ⟨R₁, rfl, fun d rest => closes_cons_plain d _ i rest r c⟩
    ⟨R₂, rfl, fun d rest => closes_cons_plain d _ i rest r c⟩ ?_ ?_
  · simp [observe, accessList, ha]
  · rw [MerkleRec.calls_none _ _ (fun x hx => ?_), MerkleRec.calls_none _ _ (fun x hx => ?_)]
    all_goals
      simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact c

theorem pathN_two (E : SameEnv e₁ e₂) {m₁ m₂ : Bytes} {a : Args} (p : List (Nat × Instr)) :
    ∀ (s₁ s₂ : Cpu), pathListed p = true → PathOk e₁ m₁ a p s₁ → PathOk e₂ m₂ a p s₂ →
      PathAcc p s₁ s₂ → TwoN e₁ e₂ s₁ (runPath p s₁) s₂ (runPath p s₂) p.length := by
  induction p with
  | nil => intro s₁ s₂ _ _ _ _; exact TwoN.nil s₁ s₂
  | cons x rest ih =>
    obtain ⟨j, i⟩ := x
    intro s₁ s₂ ok h₁ h₂ hA
    obtain ⟨l₁, x₁, pc₁, -, -, r₁, c₁, k₁⟩ := h₁
    obtain ⟨l₂, x₂, pc₂, -, -, r₂, c₂, k₂⟩ := h₂
    simp only [pathListed, List.all_cons, Bool.and_eq_true] at ok
    have := (twoN_one E j i ok.1 pc₁ pc₂ l₁ l₂ x₁ x₂ r₁ c₁ hA.1).append (ih _ _ ok.2 k₁ k₂ hA.2)
    rw [List.length_cons]
    rw [Nat.add_comm rest.length 1]
    exact this

theorem twoN_jcc (E : SameEnv e₁ e₂) (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jcc c d, len⟩] = true) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    {s₁ s₂ : Cpu} (pc₁ : s₁.rip = pcAt e₁.link j) (pc₂ : s₂.rip = pcAt e₂.link j) (l₁ : s₁.ms = none)
    (l₂ : s₂.ms = none) (x₁ : TextLoaded e₁.link s₁.mem) (x₂ : TextLoaded e₂.link s₂.mem)
    (v₁ : e₁.link.Valid) (v₂ : e₂.link.Valid) :
    TwoN e₁ e₂ s₁ {s₁ with rip := pcAt e₁.link (if c.eval s₁.flags then T else j + len)}
      s₂ {s₂ with rip := pcAt e₂.link (if c.eval s₂.flags then T else j + len)} 1 := by
  have h := twoN_one E j ⟨.jcc c d, len⟩ ok pc₁ pc₂ l₁ l₂ x₁ x₂ rfl rfl (by simp [accessOf_jcc])
  rwa [step_jcc e₁.link j c d len T hT target v₁ s₁ pc₁ l₁, step_jcc e₂.link j c d len T hT target v₂ s₂ pc₂ l₂] at h

end


namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The first four instructions of `COPY_OUT`: the path and the state after it. -/
theorem copy_pre {c : Nat} (hc : CopySite c) {u : Cpu} (hb : Base e m a u) (pc : u.rip = pcAt e.link c)
    {n : Nat} {o : ByteArray} (hdx : u.regs.get .rdx = nv n) (hout : Out m a u.mem o)
    (hroom : o.size + n ≤ encodedLength m a) :
    PathOk e m a (copyA c) u ∧ (runPath (copyA c) u).ms = none ∧ (runPath (copyA c) u).rip = pcAt e.link (c + 17) ∧
      MemOK e m a (runPath (copyA c) u).mem ∧ (runPath (copyA c) u).flags.df = false ∧
      Cc.e.eval (runPath (copyA c) u).flags = decide (nv (ctxWrite m a.ctx) = 0#64) ∧
      (runPath (copyA c) u).regs.get .rdi = nv (out m a + o.size) ∧
      (∀ g, g ≠ .rax → g ≠ .rdi → (runPath (copyA c) u).regs.get g = u.regs.get g) := by
  have room := h.outRoom
  have cf := h.cursorFits
  set T := out m a + o.size with hT
  have hTn : T + n < 2 ^ 64 := by omega
  have pA : PathOk e m a (copyA c) u := by
    rcases hc with rfl | rfl | rfl | rfl <;>
    · simp only [copyA]
      ev_path [hb.live, pc, hb.rsp, hb.r13, hb.rbx, h.depth_sub 136 (by decide), SP, h.text_of hb.mem,
        h.text_of (h.memOK_cursor hb.mem _)]
      exact ⟨h.cursor_safe_r, h.cursor_safe_w, h.ctx_safe 16 (by decide)⟩
  have lea : (nv n * 1 : Val).toNat = n := by
    rw [show (nv n * 1 : Val) = nv n by simp, nv_toNat (by omega)]
  have cr : u.mem.readSize .q (nv a.cursor) = nv T := by rw [h.cursor_read, hout.1]
  set M1 := u.mem.writeSize .q (nv a.cursor) (nv (T + n)) with hM1
  have ok1 : MemOK e m a M1 := h.memOK_cursor hb.mem _
  have W := h.ctx_load ok1 16 (by decide)
  set ua := runPath (copyA c) u with hua
  have fa : ua.ms = none ∧ ua.rip = pcAt e.link (c + 17) ∧ ua.mem = M1 ∧ ua.flags.df = false ∧
      Cc.e.eval ua.flags = decide (nv (ctxWrite m a.ctx) = 0#64) ∧ ua.regs.get .rdi = nv T ∧
      (∀ g, g ≠ .rax → g ≠ .rdi → ua.regs.get g = u.regs.get g) := by
    rcases hc with rfl | rfl | rfl | rfl <;>
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hua, copyA] <;>
        ev_path [hb.live, pc, hb.r13, hb.rbx, cr, hdx, lea, ← hM1, W, hb.df, df_sub, ssz_get_generalized_index.e_sub]
      all_goals try rfl
      intro g n1 n2
      ev_path [hb.live, Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]
  obtain ⟨la, pca, ma, dfa, fza, dia, oth⟩ := fa
  exact ⟨pA, la, pca, by rw [ma]; exact ok1, dfa, fza, dia, oth⟩

/-- The `mov %rdx, %rcx` of `COPY_OUT` in write mode. -/
theorem copy_pre_w {c : Nat} (hc : CopySite c) {ua : Cpu} (la : ua.ms = none) (pca : ua.rip = pcAt e.link (c + 17))
    (ma : MemOK e m a ua.mem) (rsp : ua.regs.get .rsp = SP e) {n : Nat} (hdx : ua.regs.get .rdx = nv n) :
    PathOk e m a [(c + 19, i123)] {ua with rip := pcAt e.link (c + 17 + 2)} ∧
      (runPath [(c + 19, i123)] {ua with rip := pcAt e.link (c + 17 + 2)}).ms = none ∧
      (runPath [(c + 19, i123)] {ua with rip := pcAt e.link (c + 17 + 2)}).rip = pcAt e.link (c + 22) ∧
      (runPath [(c + 19, i123)] {ua with rip := pcAt e.link (c + 17 + 2)}).mem = ua.mem ∧
      (runPath [(c + 19, i123)] {ua with rip := pcAt e.link (c + 17 + 2)}).flags = ua.flags ∧
      (runPath [(c + 19, i123)] {ua with rip := pcAt e.link (c + 17 + 2)}).regs.get .rcx = nv n ∧
      (∀ g, g ≠ .rcx → (runPath [(c + 19, i123)] {ua with rip := pcAt e.link (c + 17 + 2)}).regs.get g = ua.regs.get g) := by
  obtain ⟨lA, lJ, lC, lM, lc⟩ := copy_listed hc
  have e19 : c + 17 + 2 = c + 19 := by omega
  have e22 : c + 19 + 3 = c + 22 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ev_path [la, e19, rsp, h.depth_sub 136 (by decide), SP, h.text_of ma]
  · ev_path [la, e19, e22]
  · ev_path [la, e19, e22]
  · ev_path [la, e19, e22]
  · ev_path [la, e19, e22]
  · ev_path [la, e19, e22, hdx]
  · intro g n1
    ev_path [la, e19, e22, Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

/-- The writable range of the copy. -/
theorem copy_wr {n : Nat} {o : ByteArray} (hw : writes m a = true) (hroom : o.size + n ≤ encodedLength m a) :
    ∀ k < n, writable m a (nv (out m a + o.size + k)) := fun k hk => by
  rw [Nat.add_assoc]; exact h.out_writable hw _ (by omega)

end Setup

/-- `TwoCopy`. -/
theorem two_copy : TwoCopy := by
  intro e₁ e₂ m₁ m₂ a P c hc u₁ u₂ hb₁ hb₂ pc₁ pc₂ S n o si₁ si₂ dx₁ dx₂ ho₁ ho₂ hroom src span hS
  have src₂ : ∀ k < n, readable m₂ a (nv (S + k)) ∧ ¬Within a.cursor 8 (nv (S + k)) := fun k hk =>
    ⟨Or.inr (Or.inr (Or.inr (by rw [P.span]; exact span k hk))), (src k hk).2⟩
  have hroom₂ : o.size + n ≤ encodedLength m₂ a := by rw [P.encLen]; exact hroom
  obtain ⟨tr₁, t₁, Q₁, B₁, r₁, O₁, G₁, L₁⟩ := P.h₁.copy_out hc u₁ hb₁ pc₁ S n o si₁ dx₁ ho₁ hroom src hS
  obtain ⟨tr₂, t₂, Q₂, B₂, r₂, O₂, G₂, L₂⟩ := P.h₂.copy_out hc u₂ hb₂ pc₂ S n o si₂ dx₂ ho₂ hroom₂ src₂ hS
  refine ⟨t₁, t₂, ?_, B₁, B₂, r₁, r₂, O₁, O₂, G₁, G₂, L₁, L₂⟩
  obtain ⟨lA, lJ, lC, lM, lc⟩ := copy_listed hc
  obtain ⟨A₁, la₁, pca₁, ma₁, dfa₁, fza₁, dia₁, oth₁⟩ := P.h₁.copy_pre hc hb₁ pc₁ dx₁ ho₁ hroom
  obtain ⟨A₂, la₂, pca₂, ma₂, dfa₂, fza₂, dia₂, oth₂⟩ := P.h₂.copy_pre hc hb₂ pc₂ dx₂ ho₂ hroom₂
  have hR : R e₂ = R e₁ := by unfold R; rw [P.E.rsp]
  have pa : PathAcc (copyA c) u₁ u₂ := by
    rcases hc with rfl | rfl | rfl | rfl <;>
    · simp only [copyA]
      ev_path [PathAcc, hb₁.live, hb₂.live, pc₁, pc₂, hb₁.r13, hb₂.r13, hb₁.rbx, hb₂.rbx]
  have XA := pathN_two P.E (copyA c) u₁ u₂ lA A₁ A₂ pa
  have J := twoN_jcc P.E (c + 17) .e 5#64 2 lJ (c + 24) lc (copy_target hc) pca₁ pca₂ la₁ la₂
    (P.h₁.text_of ma₁) (P.h₂.text_of ma₂) P.h₁.adm.valid P.h₂.adm.valid
  by_cases hw : writes m₁ a = true
  · have hw₂ : writes m₂ a = true := by rw [P.writesEq]; exact hw
    have hz : ∀ {e : Env} {m : Bytes}, Setup e m a → writes m a = true →
        decide (nv (ctxWrite m a.ctx) = 0#64) = false := by
      intro e m h hw
      simp only [decide_eq_false_iff_not]
      intro c0
      have := (nv_eq_iff (u64_lt _ _) (by decide)).mp c0
      exact (h.writes_iff.mp hw) this
    simp only [fza₁, fza₂, hz P.h₁ hw, hz P.h₂ hw₂, Bool.false_eq_true, if_false] at J
    obtain ⟨B₁', lb₁, pb₁, mb₁, fb₁, cb₁, ob₁⟩ := P.h₁.copy_pre_w hc la₁ pca₁ ma₁
      (by rw [oth₁ _ (by decide) (by decide)]; exact hb₁.rsp) (n := n) (by rw [oth₁ _ (by decide) (by decide)]; exact dx₁)
    obtain ⟨B₂', lb₂, pb₂, mb₂, fb₂, cb₂, ob₂⟩ := P.h₂.copy_pre_w hc la₂ pca₂ ma₂
      (by rw [oth₂ _ (by decide) (by decide)]; exact hb₂.rsp) (n := n) (by rw [oth₂ _ (by decide) (by decide)]; exact dx₂)
    have pb : PathAcc [(c + 19, i123)] {runPath (copyA c) u₁ with rip := pcAt e₁.link (c + 17 + 2)}
        {runPath (copyA c) u₂ with rip := pcAt e₂.link (c + 17 + 2)} := by
      ev_path [PathAcc]
    have XB := pathN_two P.E [(c + 19, i123)] _ _ (by simpa [pathListed] using lC) B₁' B₂' pb
    have h2 := P.h₁.outRoom
    have h1 : n < 2 ^ 64 := by omega
    have C₁ := P.h₁.copy_run_acc (c + 22) lM n _ S (out m₁ a + o.size) lb₁ pb₁ (by rw [fb₁, dfa₁]) (by rw [mb₁]; exact ma₁)
      (by rw [ob₁ _ (by decide), oth₁ _ (by decide) (by decide)]; exact si₁) (by rw [ob₁ _ (by decide)]; exact dia₁) cb₁ h1
      (P.h₁.copy_wr hw hroom) hS (by omega)
    have C₂ := P.h₂.copy_run_acc (c + 22) lM n _ S (out m₂ a + o.size) lb₂ pb₂ (by rw [fb₂, dfa₂]) (by rw [mb₂]; exact ma₂)
      (by rw [ob₂ _ (by decide), oth₂ _ (by decide) (by decide)]; exact si₂) (by rw [ob₂ _ (by decide)]; exact dia₂) cb₂ h1
      (P.h₂.copy_wr hw₂ hroom₂) hS (by have := P.h₂.outRoom; omega)
    obtain ⟨y₁, z₁, K₁, ac₁, cl₁⟩ := C₁
    obtain ⟨y₂, z₂, K₂, ac₂, cl₂⟩ := C₂
    have XC := TwoN.of_two P.E K₁ K₂ (by rw [ac₁, ac₂, P.outEq]) (by rw [cl₁, cl₂])
    have tot := ((XA.append J).append XB).append XC
    obtain ⟨x₁, x₂, R₁, R₂, S'⟩ := tot
    obtain ⟨-, rfl⟩ := run_unique' Q₁.run R₁.run (by rw [Q₁.len, R₁.len]; simp [hw, copyA]; omega)
    obtain ⟨-, rfl⟩ := run_unique' Q₂.run R₂.run (by rw [Q₂.len, R₂.len]; simp [hw₂, copyA]; omega)
    exact ⟨_, _, _, R₁, R₂, S'⟩
  · have hw₂ : ¬writes m₂ a = true := by rw [P.writesEq]; exact hw
    have hz : ∀ {e : Env} {m : Bytes}, Setup e m a → ¬writes m a = true →
        decide (nv (ctxWrite m a.ctx) = 0#64) = true := by
      intro e m h hw
      simp only [decide_eq_true_eq]
      have : ctxWrite m a.ctx = 0 := by
        by_contra c0; exact hw (h.writes_iff.mpr c0)
      rw [this]
    simp only [fza₁, fza₂, hz P.h₁ hw, hz P.h₂ hw₂, if_true] at J
    have tot := XA.append J
    obtain ⟨x₁, x₂, R₁, R₂, S'⟩ := tot
    obtain ⟨-, rfl⟩ := run_unique' Q₁.run R₁.run (by rw [Q₁.len, R₁.len]; simp [hw, copyA])
    obtain ⟨-, rfl⟩ := run_unique' Q₂.run R₂.run (by rw [Q₂.len, R₂.len]; simp [hw₂, copyA])
    exact ⟨_, _, _, R₁, R₂, S'⟩

end Ssz.X86_64.ssz_encode_value
