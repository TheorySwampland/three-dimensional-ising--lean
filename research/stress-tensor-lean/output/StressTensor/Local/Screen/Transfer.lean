module

public import StressTensor.Local.Screen.Moment
public import StressTensor.Local.Screen.Markov

/-! A single report error supplies all relative posterior comparisons,
with an eighth moment under any actual masked report. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open QFTModel.Ising3D UniqueCFT.Observation UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Affine.Locality

theorem exists_relative (ν : CriticalState) (k : ℕ) (hk : 0 < k) {c A N : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hN : 0 ≤ N) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 < C ∧
    ∀ (D : Finset Site) (b b' : Site → ℝ) (o : Site) (r R d : ℕ) (s : ℝ),
      (n : ℝ) ≤ s → n ≤ d → r + 4 * d ≤ R → R ≤ k * d →
      (∀ i ∈ D, varianceScale ν s * (b i)^2 ≤ A) →
      (∀ i : Site, r + d ≤ latticeRadius (i - o) → latticeRadius (i - o) + d ≤ R →
        (∀ j, i j % 2 = 0) → i ∈ D ∧ c ≤ varianceScale ν s * (b i)^2) →
      (∀ i ∈ D, varianceScale ν s * (b' i)^2 ≤ A) →
      ∃ e : Affine.Space D → ℝ, Measurable e ∧ (∀ y, 0 ≤ e y) ∧
        RpowBound (reportLaw (Affine.prior ν D) (Affine.signal D b')) e 8
          ((C * ((R : ℝ) / s)^(-N))^8) ∧
        ∀ I T : Finset Site,
          ((∀ i ∈ I, latticeRadius (i - o) ≤ r) ∧ (∀ i ∈ T, R ≤ latticeRadius (i - o)) ∨
           (∀ i ∈ I, R ≤ latticeRadius (i - o)) ∧ (∀ i ∈ T, latticeRadius (i - o) ≤ r)) →
          ∀ (a : Site → ℝ) (y z : Affine.Space D),
            DiffersOn T b a y z → Relative ν I b a y z (e y) := by
  obtain ⟨n, C, L, hn, hC, _, h⟩ := exists_rpow_screen ν k hk hc hA hA hN
    (by norm_num : (1 : ℝ) ≤ 8)
  refine ⟨n, C, hn, hC, ?_⟩
  intro D b b' o r R d s hs hd hr hR hb hlow hb'
  obtain ⟨hL, hm⟩ := h D b o r R d s hs hd hr hR hb hlow
  have hlt : r < R := by omega
  refine ⟨fun y => Real.exp L * residual D b o r R y,
    measurable_const.mul (measurable_residual D b o r R),
    fun y => mul_nonneg (Real.exp_pos _).le (residual_bounds D b hlt hL y).1, ?_, ?_⟩
  · simpa only [Real.rpow_ofNat] using! hm b' hb'
  intro I T hsep a y z hdiff
  apply relative_of_band _ hdiff
  rcases hsep with ⟨hi, ht⟩ | ⟨hi, ht⟩
  · exact Or.inl (relative_bound D b ν hlt hL hi ht)
  · exact Or.inr (relative_bound D b ν hlt hL ht hi)

end StressTensor.Local.Screen
end
