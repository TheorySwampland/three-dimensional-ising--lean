module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! Alternating annuli with integer widths between two buffer regions. -/

@[expose] public section
namespace UniqueCFT.Mixing

/-- Select exactly `m` bands. One unused band follows each selected band,
including the last, so there is no exceptional endpoint arithmetic. -/
theorem exists_band_schedule {m k r R d : ℕ} (hm : 0 < m) (hlarge : 8 * m ≤ d)
    (hr : r + 4 * d ≤ R) (hR : R ≤ k * d) :
    ∃ (w N : ℕ) (f : ℕ → ℕ) (I : Finset ℕ), 0 < w ∧ d ≤ 8 * m * w ∧
      R ≤ (8 * m * k) * w ∧ I.card = m ∧ (∀ i ∈ I, i ≤ N) ∧
      (∀ i ≤ N, f i < f (i+1)) ∧ r + d ≤ f 0 ∧ f (N+1) + d ≤ R ∧
      (∀ i ∈ I, f i + 4 * w = f (i+1)) ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j → f (i+1) + 4 * w ≤ f j) ∧
      (∀ i ≤ N, f 0 ≤ f i ∧ f (i+1) ≤ f (N+1)) := by
  let w := d / (4 * m)
  have hw : 0 < w := Nat.div_pos (by omega) (by omega)
  have h₁ : 4 * m * w ≤ d := Nat.mul_div_le d (4 * m)
  have h₂ : d ≤ 8 * m * w := by
    have h₃ : d % (4 * m) + 4 * m * w = d := Nat.mod_add_div _ _
    have h₄ := Nat.mod_lt d (show 0 < 4 * m by omega)
    rw [show 8 * m * w = 2 * (4 * m * w) by ring]
    omega
  let N := 2 * m - 1
  let f (i : ℕ) := r + d + i * (4 * w)
  have hs (i : ℕ) : f i + 4 * w = f (i+1) := by simp [f, Nat.add_mul, Nat.add_assoc]
  have hmono : Monotone f := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  refine ⟨w, N, f, (Finset.range m).image (2 * ·), hw, h₂, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i _ => hs i, ?_, fun i hi => ⟨hmono (Nat.zero_le i), hmono (Nat.succ_le_succ hi)⟩⟩
  · rw [show 8 * m * k * w = k * (8 * m * w) by ring]
    exact hR.trans (Nat.mul_le_mul_left _ h₂)
  · rw [Finset.card_image_of_injective _ (by intro i j h; dsimp at h; omega),
      Finset.card_range]
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    have := Finset.mem_range.mp ha
    unfold N
    omega
  · intro i _
    rw [← hs i]
    omega
  · simp [f]
  · unfold f
    rw [show (N+1) * (4 * w) = 2 * (4 * m * w) by rw [show N+1 = 2 * m by unfold N; omega]; ring]
    omega
  · intro i hi j hj hij
    rw [hs]
    apply hmono
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    omega

end UniqueCFT.Mixing
