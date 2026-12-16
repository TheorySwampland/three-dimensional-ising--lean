module

public import UniqueCFT.Lattice.Observation.CellLocation
public import UniqueCFT.Observation.MaskReplacementLimit

/-! Combining local support, symmetries and independent noise on the
physical grid. The spin mixing constant is selected before the grid.
All subsequent estimates hold for a single sufficiently fine mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling
open Tiling Tiling.MaskedContrast

variable {N M K : ℕ} {s : Scale} {a : ℕ → ℝ} {ν : CriticalState}
    {b J A P B : ℝ}

theorem PhysicalMixing.separated_grid (h : PhysicalMixing ν a s.q b J)
    (hN : s.N = N) (hM : s.M = M) (hthin : 2 * b * s.ratio < 1) : 4 * M ≤ N := by
  have he : 4 * s.ratio < 1 := (mul_le_mul_of_nonneg_right
    (show 4 ≤ 2 * b by linarith [h.separation]) s.ratio_pos.le).trans_lt hthin
  rw [Scale.ratio, ← mul_div_assoc, div_lt_iff₀ s.N_pos, one_mul, hM, hN] at he
  exact_mod_cast he.le

variable {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {W : ι → Type*} [∀ i, MeasurableSpace (W i)] {γ : ∀ i, Measure (W i)}
    [∀ i, IsProbabilityMeasure (γ i)] {U : ∀ i, Grid (a (m i))}
    {D : ∀ i, MaskedContrast N M K (SpinConfiguration × W i)}
    {F : ∀ i, SpinConfiguration × W i → ℝ}
    {G : ∀ i, Position → ℝ → SpinConfiguration × W i → ℝ}

/-- The concrete source of all three spatial mixing estimates, including
the extra power exactly on cells where reflection is available. -/
theorem PhysicalMixing.eventually_grid (h : PhysicalMixing ν a s.q b J)
    (hN : s.N = N) (hM : s.M = M) (hL : layerRadius K = s.L)
    (hlarge : b < s.L) (hthin : 2 * b * s.ratio < 1) (ht : Tendsto m l atTop)
    (hr : ∀ᶠ i in l, (D i).Replacement s (ν.val.toMeasure.prod (γ i)) B)
    (hm : ∀ᶠ i in l, (D i).GridMoment s (ν.val.toMeasure.prod (γ i)) (F i) (G i) A P (2 * b))
    (hx : ∀ᶠ i in l, (D i).Locality s (U i) (γ i) (F i) (G i) (2 * b)) :
    ∀ᶠ i in l, (D i).GridMixing s (ν.val.toMeasure.prod (γ i)) (F i) (G i)
      (spatialCost s.q b J) (2 * b) := by
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  have hq := zero_le_one.trans s.hq.le
  have hcost := h.coeff.trans_le (h.coeff_le hq)
  have hρ := s.ratio_pos
  have hc (i : ι) (p : Position) :
      dist (latticePoint (a (m i)) ((U i).site (gridCenter N p))) (gridCenter N p) ≤ a (m i) := by
    rw [dist_eq_norm]
    exact (U i).close _
  apply eventually_gridMixing
  · filter_upwards [hr, hm, hx, ht.eventually (h.boundary hq hlarge)]
      with i hri hmi hxi hbi
    have hL' := s.L_pos
    have he := hri.full ∅
    rw [Mask.region_empty] at he
    exact MixingBound.of_indep_noise (by positivity) he (memLp_cos hmi.test)
      (.of_forall hxi.boundaryNoise)
      (hbi (U i) _ _ (hxi.exterior hn (h.separated_grid hN hM hthin) hL) hxi.central hxi.centralEven)
  · intro p hp hp0 u hu hsep hu1
    filter_upwards [hr, hm, hx, ht.eventually (h.core hq hρ hsep)] with i hri hmi hxi hci
    have hu' := hu.pos
    have hg := (hmi.core p hp hp0).integrable
    have hf := (memLp_cos (hg u hu)).sub (memLp_cos (hg _ (hu.double hu1)))
    have hw := hxi.window p hp
    rw [window_eq_closedBall hN hM p.val, hp0, Nat.zero_sub, layerRadius, pow_zero, one_mul] at hw
    exact MixingBound.of_indep_noise (by positivity)
      ((D i).memLp_correctedIncrement p (hri.corrected p)) hf
      (.of_forall (hxi.shellNoise p hp hp0 u hu hsep hu1))
      (hci (U i) _ _ (hc i p) _ _ hw (hxi.shell p hp hp0 u hu hsep hu1)
        (hxi.even p hp) _ (hxi.channel p))
  · intro p hp hp0
    have hd := layerRadius_one_le (p.val.1 - 1)
    have hd' := zero_lt_one.trans_le hd
    filter_upwards [hr, hm, hx, ht.eventually (h.outer hq hρ hthin hd)] with i hri hmi hxi hoi
    have hw := hxi.window p hp
    rw [window_eq_closedBall hN hM p.val] at hw
    exact MixingBound.of_indep_noise (by positivity)
      ((D i).memLp_correctedIncrement p (hri.corrected p)) (memLp_cos hmi.test)
      (.of_forall (hxi.outerNoise p hp hp0))
      (hoi (U i) _ _ (hc i p) (gridCenter_outer hn p hp0) _ _ hw hxi.central
        (hxi.even p hp) hxi.centralEven _ (hxi.channel p))

/-- The moment and replacement input for the limiting likelihood
comparison already supplies every needed integrability witness. -/
theorem PhysicalMixing.grid_limit (h : PhysicalMixing ν a s.q b J)
    (hN : s.N = N) (hM : s.M = M) (hL : layerRadius K = s.L)
    (hlarge : b < s.L) (hthin : 2 * b * s.ratio < 1) (ht : Tendsto m l atTop)
    (hr : LimReplacement s l (fun i => ν.val.toMeasure.prod (γ i)) D B)
    (hm : LimGridMoment s l (fun i => ν.val.toMeasure.prod (γ i)) D F G A P)
    (hx : ∀ᶠ i in l, (D i).Locality s (U i) (γ i) (F i) (G i) (2 * b)) :
    ∀ᶠ i in l, (D i).GridMixing s (ν.val.toMeasure.prod (γ i)) (F i) (G i)
      (spatialCost s.q b J) (2 * b) :=
  h.eventually_grid hN hM hL hlarge hthin ht (hr.eventually (lt_add_one _))
    (hm.eventually (lt_add_one _) (lt_add_one _)) hx

end UniqueCFT.Observation
end
