module

public import IsingI.Window.Variance
public import IsingI.Critical

/-! Express the product of four standard deviations in the same lattice
units as the lower estimate for the negative fourth cumulant. -/

@[expose] public section
noncomputable section
namespace IsingI.Window

open Filter QFTModel.Ising3D
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (boxSusceptibility)

theorem standard_deviation_product (ν : CriticalState) (f : Fin 4 → NormalizationTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let Z := ∏ i, normalization ν (f i) a
      0 < Z ∧ Z ≤ C * (boxSusceptibility ν ⌈a⁻¹⌉₊ / (⌈a⁻¹⌉₊ : ℝ)^3)^2 := by
  choose C hC hbound using fun i => variance_upper ν (f i)
  have hprod : 0 < ∏ i, C i := Finset.prod_pos fun i _ => hC i
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, 0 < normalization ν (f i) a :=
    eventually_all.mpr fun i => ((critical_magnetization ν).2 (f i)).2.mono fun _ h => h.1
  refine ⟨Real.sqrt (∏ i, C i), Real.sqrt_pos.mpr hprod, ?_⟩
  filter_upwards [eventually_all.mpr hbound, hpos] with a h hZ
  let q := boxSusceptibility ν ⌈a⁻¹⌉₊ / (⌈a⁻¹⌉₊ : ℝ)^3
  refine ⟨Finset.prod_pos (fun i _ => hZ i), ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  calc
    (∏ i, normalization ν (f i) a)^2 = ∏ i, normalization ν (f i) a ^ 2 :=
      (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ i, (C i * q) := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => h i)
    _ = (Real.sqrt (∏ i, C i) * q ^ 2)^2 := by
      rw [Finset.prod_mul_distrib, Fin.prod_const, mul_pow, Real.sq_sqrt hprod.le]
      ring

end IsingI.Window
end
