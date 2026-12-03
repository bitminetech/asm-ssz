import SszProofs.ARM64.Contract

/-!
Facts about the projection of a call to `Run`, shared by all functions: the
events of `crypto_sha256` code drop out of reads, writes, calls and stack use;
projected bytes come from asm-ssz accesses; entries with the same public parts
project alike.
-/

namespace Ssz.ARM64.Contract

open Arm64 Ssz.ARM64

@[simp] theorem project_status (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).status = (f.readReg64 (x 0)).toNat := rfl
@[simp] theorem project_after (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).after = fun p => f.mem.read8 p := rfl
@[simp] theorem project_reads (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).reads = dataBytes e false evs := rfl
@[simp] theorem project_writes (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).writes = dataBytes e true evs := rfl
@[simp] theorem project_calls (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).calls = calls e evs := rfl
@[simp] theorem project_stack (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).stack = stackUse e evs := rfl
@[simp] theorem project_steps (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).steps = evs.length := rfl

theorem own_false {e : Env} {ev : Event} (h : (ev.pc - e.sha).toNat < 896) : own e ev = false := by
  unfold own; rw [decide_eq_true h]; rfl

theorem filter_sha {e : Env} {shaEvs : List Event} (h : ∀ ev ∈ shaEvs, (ev.pc - e.sha).toNat < 896) :
    shaEvs.filter (own e) = [] := by
  rw [List.filter_eq_nil_iff]
  intro ev hev
  simp [own_false (h ev hev)]

theorem filter_call {e : Env} {A S B : List Event} (h : S.filter (own e) = []) :
    (A ++ S ++ B).filter (own e) = (A ++ B).filter (own e) := by
  simp only [List.filter_append, h, List.append_nil]

theorem dataBytes_call {e : Env} {A S B : List Event} (h : S.filter (own e) = []) (w : Bool) :
    dataBytes e w (A ++ S ++ B) = dataBytes e w (A ++ B) := by
  simp only [dataBytes, filter_call h]

theorem calls_call {e : Env} {A S B : List Event} (h : S.filter (own e) = []) :
    calls e (A ++ S ++ B) = calls e (A ++ B) := by
  simp only [calls, filter_call h]

theorem stackUse_call {e : Env} {A S B : List Event} (h : S.filter (own e) = []) :
    stackUse e (A ++ S ++ B) = stackUse e (A ++ B) := by
  simp only [stackUse, filter_call h]

theorem foldl_max_le (l : List Nat) (init bound : Nat) (h0 : init ≤ bound) (h : ∀ v ∈ l, v ≤ bound) :
    l.foldl max init ≤ bound := by
  induction l generalizing init with
  | nil => exact h0
  | cons v rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (Nat.max_le.mpr ⟨h0, h v (by simp)⟩) (fun u hu => h u (by simp [hu]))

/-- A projected data byte comes from an asm-ssz access outside the stack and the images. -/
theorem data_of {e : Env} {w : Bool} {evs : List Event} {p : Address} (hp : p ∈ dataBytes e w evs) :
    ∃ ev ∈ evs, own e ev = true ∧ ∃ acc ∈ ev.accesses, acc.write = w ∧ p ∈ DataAccess.addresses acc ∧
      ¬stack e p ∧ ¬image e p := by
  simp only [dataBytes, List.mem_filter, List.mem_flatMap, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hp
  obtain ⟨⟨acc, ⟨⟨ev, ⟨hev, hown⟩, hacc⟩, hw⟩, hpa⟩, ns, ni⟩ := hp
  exact ⟨ev, hev, hown, acc, hacc, hw, hpa, ns, ni⟩

theorem u64At_congr {m₁ m₂ : Crypto.Baseline.Memory} {A : Nat}
    (h : ∀ i, i < 8 → m₁ (Ssz.Layout.addr (A + i)) = m₂ (Ssz.Layout.addr (A + i))) :
    Ssz.Layout.u64At m₁ A = Ssz.Layout.u64At m₂ A := by
  simp only [Ssz.Layout.u64At, Ssz.Layout.readLE, Ssz.Layout.byteAt, Nat.add_zero]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero, Nat.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Nat.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]

theorem dataBytes_congr {e₁ e₂ : Env} (same : SamePublic e₁ e₂) (w : Bool) (l : List Event) :
    dataBytes e₁ w l = dataBytes e₂ w l := by
  obtain ⟨hb, hs, hk, _, hsp, _⟩ := same
  have ho : own e₁ = own e₂ := by funext ev; simp only [own, hs]
  have hst : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by simp only [stack, hk, hsp]
  have him : ∀ p, image e₁ p ↔ image e₂ p := fun p => by simp only [image, hb, hs]
  simp only [dataBytes, ho]
  congr 1
  funext p
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hst, him]

theorem calls_congr {e₁ e₂ : Env} (same : SamePublic e₁ e₂) (l : List Event) : calls e₁ l = calls e₂ l := by
  obtain ⟨hb, hs, _, _, _, _⟩ := same
  have ho : own e₁ = own e₂ := by funext ev; simp only [own, hs]
  have hc : calleeName e₁ = calleeName e₂ := by funext t; simp only [calleeName, hb, hs]
  simp only [calls, ho, hc]

end Ssz.ARM64.Contract
