module

public import UniqueCFT.Lattice.Observation.CellSpatial

/-! Physical mixing on the radii used by the observation table. In the
near outer layers the central test need not fit into a second well-separated
small box. The one-box estimate suffices on precisely these layers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling

variable {ν : CriticalState} {a : ℕ → ℝ} {q b J ρ u d L : ℝ}

theorem MixingBound.symm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U F : Ω → ℝ} (h : MixingBound μ U F J) :
    MixingBound μ F U J := by
  unfold MixingBound
  rw [ProbabilityTheory.covariance_comm, mul_right_comm]
  exact h

/-- A test supported in the central half-unit ball is exterior to the
box of radius d/2 around any center in the layer of radius d ≥ 1. -/
theorem readsExterior_of_central {t : ℝ} {P : Grid t} {c : Point 2}
    {H : SpinConfiguration → ℝ} (hh : Reads P (Metric.closedBall 0 (1/2)) H)
    (hd : 1 ≤ d) (hc : d ≤ ‖c‖) : ReadsExterior P c (d / 2) H := by
  refine ⟨1/2, hh.mono ?_⟩
  intro x hx
  have h := Metric.mem_closedBall.mp hx
  rw [dist_zero_right] at h
  have hp := dist_triangle (0 : Point 2) x c
  rw [dist_zero_left, dist_zero_left] at hp
  exact ⟨h, by linarith only [h, hp, hd, hc]⟩

/-- One common coefficient covers the near layers where only one box
can be screened and the far layers where both boxes can be screened. -/
def spatialCost (q b J : ℝ) : ℝ := J * (2 : ℝ) ^ (q + 1) * b ^ q

namespace PhysicalMixing

theorem coeff_le (h : PhysicalMixing ν a q b J) (hq : 0 ≤ q) : J ≤ spatialCost q b J := by
  have h1 : 1 ≤ (2 : ℝ) ^ (q + 1) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have h2 : 1 ≤ b ^ q := Real.one_le_rpow (by linarith [h.separation]) hq
  rw [spatialCost, mul_assoc]
  exact le_mul_of_one_le_right h.coeff.le (one_le_mul_of_one_le_of_one_le h1 h2)

theorem core (h : PhysicalMixing ν a q b J) (hq : 0 ≤ q) (hr : 0 < ρ)
    (hu : 2 * b * ρ ≤ u) :
    ∀ᶠ n in atTop, ∀ (P : Grid (a n)) (c : Point 2) (o : Site), dist (latticePoint (a n) o) c ≤ a n →
      ∀ F H : SpinConfiguration → ℝ, Reads P (Metric.closedBall c ρ) F →
      ReadsExterior P c u H → SpinEven F → ∀ j, ReflectionChannel o F j →
      MixingBound ν.val.toMeasure F H (spatialCost q b J * (ρ / u) ^ (q + j)) := by
  have hb : 0 < b := by linarith [h.separation]
  have hu' := (by positivity : 0 < 2 * b * ρ).trans_le hu
  have hsep : b * ρ < u := by linarith [mul_pos hb hr]
  filter_upwards [h.exterior ρ u hr hu' hsep] with n hn
  exact fun P c o ho F H hf hh he j hj => (hn P c o ho F H hf hh he j hj).mono
    (mul_le_mul_of_nonneg_right (h.coeff_le hq) (by positivity))

/-- The fixed near-field test is inside. The initial strip is exterior.
Either spin parity is allowed for the strip observable. -/
theorem boundary (h : PhysicalMixing ν a q b J) (hq : 0 ≤ q) (hL : b < L) :
    ∀ᶠ n in atTop, ∀ (P : Grid (a n)) (U F : SpinConfiguration → ℝ),
      ReadsExterior P 0 (L / 2) U → Reads P (Metric.closedBall 0 (1/2)) F →
      SpinEven F → MixingBound ν.val.toMeasure U F (spatialCost q b J * L ^ (-q)) := by
  have hl : 0 < L := by linarith [h.separation]
  filter_upwards [h.exterior (1/2) (L/2) (by norm_num) (by positivity) (by linarith)] with n hn
  intro P U F hu hf he
  have ho : dist (latticePoint (a n) 0) 0 ≤ a n := by
    have hz : latticePoint (a n) 0 = 0 := by ext; simp [latticePoint]
    simpa only [hz, dist_self] using (h.mesh.1 n).le
  apply (hn P 0 0 ho F U hf hu he 0 (Or.inl rfl)).symm.mono
  rw [add_zero, show (1 : ℝ) / 2 / (L / 2) = L⁻¹ by ring, Real.inv_rpow hl.le, Real.rpow_neg hl.le]
  exact mul_le_mul_of_nonneg_right (h.coeff_le hq) (by positivity)

private theorem near_cost {j : ℝ} (hJ : 0 < J) (hq : 0 ≤ q)
    (hj : j ≤ 1) (hr : 0 < ρ) (hd : 0 < d) (hb : d ≤ b) :
    J * (d * ρ / (d / 2)) ^ (q + j) ≤ spatialCost q b J * ρ ^ (q + j) * d ^ (-q) := by
  have h0 := hd.trans_le hb
  rw [show d * ρ / (d / 2) = 2 * ρ by field_simp, Real.mul_rpow (by norm_num) hr.le,
    Real.rpow_neg hd.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), spatialCost]
  calc
    _ = J * (2 : ℝ) ^ (q + j) * d ^ q * ρ ^ (q + j) := by ring
    _ ≤ _ := by
      gcongr
      linarith

/-- The correct outer cost is uniform at the crossover between the two
geometric regimes. The center may be any point of the indicated layer. -/
theorem outer (h : PhysicalMixing ν a q b J) (hq : 0 ≤ q) (hr : 0 < ρ)
    (hthin : 2 * b * ρ < 1) (hd : 1 ≤ d) :
    ∀ᶠ n in atTop, ∀ (P : Grid (a n)) (c : Point 2) (o : Site), dist (latticePoint (a n) o) c ≤ a n →
      d ≤ ‖c‖ → ∀ F H : SpinConfiguration → ℝ, Reads P (Metric.closedBall c (d * ρ)) F →
      Reads P (Metric.closedBall 0 (1/2)) H → SpinEven F → SpinEven H →
      ∀ j, ReflectionChannel o F j →
      MixingBound ν.val.toMeasure F H (spatialCost q b J * ρ ^ (q + j) * d ^ (-q)) := by
  have hd' := zero_lt_one.trans_le hd
  have hsep : b * (d * ρ) < d / 2 := by
    linarith only [mul_lt_mul_of_pos_right hthin hd']
  by_cases hb : d ≤ b
  · filter_upwards [h.exterior (d * ρ) (d / 2) (by positivity) (by positivity) hsep] with n hn
    intro P c o ho hc F H hf hh he _ j hj
    exact (hn P c o ho F H hf (readsExterior_of_central hh hd hc) he j hj).mono
      (near_cost h.coeff hq hj.le_one hr hd' hb)
  · filter_upwards [h.boxes (d * ρ) (1/2) d (by positivity) (by norm_num) hd'
      (by linarith) (by linarith [h.separation])] with n hn
    intro P c o ho hc F H hf hh he he' j hj
    apply (hn P c o ho hc F H hf hh he he' j hj).mono
    rw [mul_div_cancel_left₀ _ hd'.ne', Real.rpow_neg hd'.le, ← Real.inv_rpow hd'.le]
    have hcost := h.coeff_le hq
    have hJ := h.coeff
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcost (by positivity))
      (Real.rpow_le_rpow (by positivity) (by rw [← one_div]; gcongr; norm_num) hq)
      (by positivity) (mul_nonneg (hJ.le.trans hcost) (by positivity))

end PhysicalMixing
end UniqueCFT.Observation
end
