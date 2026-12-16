module

public import UniqueCFT.Lattice.ExternalField.VisibleBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Separation after changing lattice spacings

A gap of width `4*w` in model coordinates leaves an input gap of order
`w * ℓ' / ℓ`. Once both observation lengths exceed a fixed cutoff,
integer rounding does not affect uniformity of the patch comparison.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack

private theorem visible_scale {k K b n : ℕ} {M : ℝ} (hM : 0 < M)
    (hK : M * (1 + 2 * (k : ℝ)) * (4 * M) ≤ K)
    (hb : 1 ≤ b) (hn : 1 ≤ n) (hnM : 2 * M * b ≤ n)
    {R w : ℕ} (hR : R ≤ k * w) {ℓ ℓ' : ℝ}
    (hl : (n : ℝ) ≤ ℓ) (hl' : (n : ℝ) ≤ ℓ') (hw : ℓ ≤ w) :
    ∃ H : ℕ, b ≤ H ∧ M * (1 + 2 * (R : ℝ) * (ℓ' / ℓ)) ≤ (K : ℝ) * H ∧
      M * (1 + 2 * (H : ℝ) * (ℓ / ℓ')) ≤ 4 * (w : ℝ) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hℓ := hn₀.trans_le hl
  have hℓ' := hn₀.trans_le hl'
  have hw₀ := hℓ.trans_le hw
  let z := (w : ℝ) * (ℓ' / ℓ)
  have hz : ℓ' ≤ z := by
    unfold z
    rw [← mul_div_assoc, le_div_iff₀ hℓ, mul_comm ℓ']
    exact mul_le_mul_of_nonneg_right hw hℓ'.le
  have hz₁ := h₁.trans (hl'.trans hz)
  let H := ⌊z / (2 * M)⌋₊
  have hH : b ≤ H := Nat.le_floor ((le_div_iff₀' (by positivity : 0 < 2 * M)).mpr
    (hnM.trans (hl'.trans hz)))
  have hm : M ≤ (w : ℝ) := by
    have hu := hnM.trans (hl.trans hw)
    linarith only [hu, hM, mul_le_mul_of_nonneg_left hb₁ hM.le]
  have hH₁ : 1 ≤ (H : ℝ) := by exact_mod_cast hb.trans hH
  have hu : z ≤ 4 * M * H := by
    have hlt : z < 2 * M * ((H : ℝ) + 1) :=
      (div_lt_iff₀' (by positivity : 0 < 2 * M)).mp (Nat.lt_floor_add_one _)
    linarith only [hlt, mul_le_mul_of_nonneg_left hH₁ hM.le]
  refine ⟨H, hH, ?_, ?_⟩
  · have hR' : (R : ℝ) ≤ (k : ℝ) * w := by exact_mod_cast hR
    have hratio : (R : ℝ) * (ℓ' / ℓ) ≤ (k : ℝ) * z := by
      unfold z
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hR' (by positivity)
    calc
      _ ≤ M * (1 + 2 * (k : ℝ)) * z := by
        rw [mul_assoc M]
        exact mul_le_mul_of_nonneg_left (by linarith only [hratio, hz₁]) hM.le
      _ ≤ M * (1 + 2 * (k : ℝ)) * (4 * M * H) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
  · have hd : 2 * M * H ≤ z :=
      (le_div_iff₀' (by positivity : 0 < 2 * M)).mp
        (Nat.floor_le (div_nonneg (zero_le_one.trans hz₁) (by positivity)))
    have he := mul_le_mul_of_nonneg_right hd (show 0 ≤ ℓ / ℓ' by positivity)
    rw [show z * (ℓ / ℓ') = (w : ℝ) by unfold z; field_simp] at he
    linarith only [he, hm, hw₀]

/-- The visible input patches have a product comparison whose base is
independent of the number of bands and of both lattice spacings. -/
theorem exists_visible_product (ν : CriticalState) (k : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 1 ≤ C ∧
    ∀ (D U : Finset Site) (o : Site) (r : ℕ → ℕ) (I : Finset ℕ) (R w : ℕ) (ℓ ℓ' : ℝ),
      1 ≤ R → R ≤ k * w → (n : ℝ) ≤ ℓ → (n : ℝ) ≤ ℓ' → ℓ ≤ w →
      (∀ i ∈ I, r (i + 1) ≤ R) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → r (i + 1) + 4 * w ≤ r j) →
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [FiniteDimensional ℝ E] (v : ↥D → E) (u : ↥U → E),
      PairedInput v u M ℓ ℓ' →
      SpinProductBound (coupling (graph U)) 0 I (visibleBand v u o r) C := by
  obtain ⟨K, hK⟩ := exists_nat_ge (max 1 (M * (1 + 2 * (k : ℝ)) * (4 * M)))
  have hK₀ : 1 ≤ K := by exact_mod_cast (le_max_left _ _).trans hK
  obtain ⟨b, C, hb, hC, h⟩ := exists_separated_product.{0} ν K hK₀
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (2 * M * b))
  have hn₀ : 1 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  refine ⟨n, C, hn₀, hC, ?_⟩
  intro D U o r I R w ℓ ℓ' hR hsize hl hl' hw hr hgap E _ _ _ _ v u hpair
  obtain ⟨H, hH, hwide, hnarrow⟩ := visible_scale hM ((le_max_right _ _).trans hK)
    hb hn₀ ((le_max_right _ _).trans hn) hsize hl hl' hw
  exact h U H hH I _ (hpair.separated o r I hR (hb.trans hH) hr hgap hwide hnarrow) 0

end UniqueCFT.Mixing
end
