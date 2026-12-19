module

public import StressTensor.IsingIII.Conservation.Contact.Slice
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! # Periodic neighbourhoods and signed displacements -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N r s : ℕ} {a b c : ZMod N} {i j k : Site N}

/-- Signed lifts of short periodic displacements. -/
theorem near_iff_offset : Near r a b ↔
    ∃ z : ℤ, (-(r : ℤ) ≤ z ∧ z ≤ r) ∧ b = a + z := by
  constructor
  · rintro ⟨n, hn, he | he⟩
    · exact ⟨n, by omega, by simpa only [Int.cast_natCast] using he⟩
    · exact ⟨-(n : ℤ), by omega, by rw [Int.cast_neg, Int.cast_natCast, he, add_neg_cancel_right]⟩
  rintro ⟨z, hz, he⟩
  by_cases h : 0 ≤ z
  · refine ⟨z.toNat, by omega, Or.inl ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h, he]
  refine ⟨(-z).toNat, by omega, Or.inr ?_⟩
  rw [he, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg, add_neg_cancel_right]

theorem near_mono (h : r ≤ s) (e : Near r a b) : Near s a b := by
  obtain ⟨n, hn, he⟩ := e
  exact ⟨n, hn.trans h, he⟩

theorem near_trans (h₁ : Near r a b) (h₂ : Near s b c) : Near (r+s) a c := by
  obtain ⟨x, hx, ex⟩ := near_iff_offset.mp h₁
  obtain ⟨y, hy, ey⟩ := near_iff_offset.mp h₂
  exact near_iff_offset.mpr ⟨x+y, by omega, by rw [ey, ex, Int.cast_add, add_assoc]⟩

theorem patch_self (i : Site N) (r : ℕ) : i ∈ patch i r :=
  ⟨Near.refl _ _, Near.refl _ _⟩

theorem patch_symm (h : i ∈ patch j r) : j ∈ patch i r := ⟨h.1.symm, h.2.symm⟩

theorem patch_mono (h : r ≤ s) : patch i r ⊆ patch i s :=
  fun _ e => ⟨near_mono h e.1, near_mono h e.2⟩

theorem patch_trans (h₁ : j ∈ patch i r) (h₂ : k ∈ patch j s) : k ∈ patch i (r+s) :=
  ⟨near_trans h₁.1 h₂.1, near_trans h₁.2 h₂.2⟩

theorem patch_disjoint (h : j ∉ patch i (r+s)) : Disjoint (patch i r) (patch j s) :=
  Set.disjoint_left.mpr fun _ e₁ e₂ => h (patch_trans e₁ (patch_symm e₂))

theorem patch_step (i : Site N) :
    i + (1, 0) ∈ patch i 1 ∧ i - (1, 0) ∈ patch i 1 ∧
    i + (0, 1) ∈ patch i 1 ∧ i - (0, 1) ∈ patch i 1 := by
  have plus (x : ZMod N) : Near 1 x (x+1) := ⟨1, le_rfl, Or.inl (by simp)⟩
  have minus (x : ZMod N) : Near 1 x (x-1) := ⟨1, le_rfl, Or.inr (by simp)⟩
  simp only [patch, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, add_zero, sub_zero, plus, minus, Near.refl, and_self]

private theorem near_arc (h : Near r a b) : b ∈ arc (a - (r : ZMod N)) (2*r) := by
  obtain ⟨n, hn, he | he⟩ := h
  · exact ⟨r+n, by omega, by rw [he, Nat.cast_add, ← add_assoc, sub_add_cancel]⟩
  exact ⟨r-n, by omega, by rw [Nat.cast_sub hn, ← add_sub_assoc, sub_add_cancel, he,
    add_sub_cancel_right]⟩

theorem patch_box (i : Site N) (r : ℕ) : patch i r ⊆ box (i.1-(r : ZMod N), i.2-(r : ZMod N)) (2*r) :=
  fun _ he => ⟨near_arc he.1, near_arc he.2⟩

theorem block_iff {p w : Point N} : w ∈ block p r ↔
    Near r p.1 w.1 ∧ w.2 ∈ patch p.2 r := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨near_iff_offset.mpr ⟨x 0, mem_cube.mp hx 0, rfl⟩,
      near_iff_offset.mpr ⟨x 1, mem_cube.mp hx 1, rfl⟩,
      near_iff_offset.mpr ⟨x 2, mem_cube.mp hx 2, rfl⟩⟩
  rintro ⟨h₀, h₁, h₂⟩
  obtain ⟨x, hx, ex⟩ := near_iff_offset.mp h₀
  obtain ⟨y, hy, ey⟩ := near_iff_offset.mp h₁
  obtain ⟨z, hz, ez⟩ := near_iff_offset.mp h₂
  refine ⟨![x, y, z], mem_cube.mpr ?_, Prod.ext ex (Prod.ext ey ez)⟩
  intro d
  fin_cases d
  · exact hx
  · exact hy
  exact hz

theorem block_mono {p : Point N} (h : r ≤ s) : block p r ⊆ block p s :=
  fun _ hw => block_iff.mpr ⟨near_mono h (block_iff.mp hw).1, patch_mono h (block_iff.mp hw).2⟩

theorem block_symm {p w : Point N} (h : w ∈ block p r) : p ∈ block w r :=
  block_iff.mpr ⟨(block_iff.mp h).1.symm, patch_symm (block_iff.mp h).2⟩

theorem block_trans {p w u : Point N} (h : w ∈ block p r) (h' : u ∈ block w s) :
    u ∈ block p (r+s) :=
  block_iff.mpr ⟨near_trans (block_iff.mp h).1 (block_iff.mp h').1,
    patch_trans (block_iff.mp h).2 (block_iff.mp h').2⟩

end StressTensor.IsingIII.Conservation.Lattice
