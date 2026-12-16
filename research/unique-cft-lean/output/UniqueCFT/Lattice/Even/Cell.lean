module

public import UniqueCFT.Lattice.Even.Readout

/-! Finite spin representations of the sampled observations. A cell
weight is the actual integral over the preimage of its site, including
the part of the cell cut by the observation window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

variable {a R : ℝ} {S : Finset Site}

/-- A finite set containing all sites read within a given window. -/
def Grid.Cover (P : Grid a) (R : ℝ) (S : Finset Site) : Prop :=
  ∀ x : Point 2, ‖x‖ ≤ R → P.site x ∈ S

theorem Grid.exists_cover (P : Grid a) (ha : 0 < a) (R : ℝ) :
    ∃ S : Finset Site, P.Cover R S := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((a + R) / a)
  refine ⟨box k, fun x hx => ?_⟩
  have h := (norm_le_norm_sub_add (latticePoint a (P.site x)) x).trans (add_le_add (P.close x) hx)
  apply Fintype.mem_piFinset.mpr
  intro i
  have hc := (norm_le_pi_norm (latticePoint a (P.site x)) i).trans h
  rw [latticePoint, Real.norm_eq_abs, abs_mul, abs_of_pos ha] at hc
  obtain ⟨hl, hu⟩ := abs_le.mp (((le_div_iff₀' ha).mpr hc).trans hk)
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem evenGrid_exists_cover {m : ℕ} (hm : 0 < m) (R : ℝ) :
    ∃ S : Finset Site, (evenGrid hm).Cover R S ∧ ∀ z ∈ S, ∀ i, Even (z i) := by
  classical
  obtain ⟨S, hS⟩ := (evenGrid hm).exists_cover (by positivity) R
  exact ⟨S.filter (fun z => ∀ i, Even (z i)),
    fun x hx => Finset.mem_filter.mpr ⟨hS x hx, evenGrid_even hm x⟩,
    fun _ hz => (Finset.mem_filter.mp hz).2⟩

/-- The coefficient of one spin in the smeared sampled field. -/
def cellWeight (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (R : ℝ) (f : Point 2 → ℝ) (z : Site) : ℝ :=
  (normalization ν p a)⁻¹ * ∫ x in {x | P.site x = z}, f x ∂localVolume R

theorem Grid.Cover.readout_eq {P : Grid a} (hS : P.Cover R S)
    (ν : CriticalState) (p : NormalizationTest) {f : Point 2 → ℝ}
    (hf : Integrable f (localVolume R)) (σ : SpinConfiguration) :
    readout ν p P R f σ = ∑ z : ↥S, spinValue σ z.val * cellWeight ν p P R f z.val := by
  let A (z : ↥S) := {x | P.site x = z.val}
  have hm (z : ↥S) : MeasurableSet (A z) := P.measurable (measurableSet_singleton z.val)
  let U (z : ↥S) (x : Point 2) := spinValue σ z.val * (A z).indicator f x
  have hi (z : ↥S) : Integrable (U z) (localVolume R) :=
    (hf.indicator (hm z)).const_mul _
  have he : (fun x => f x * spinValue σ (P.site x)) =ᵐ[localVolume R] fun x => ∑ z : ↥S, U z x := by
    filter_upwards [ae_mem_ball R] with x hx
    let z : ↥S := ⟨P.site x, hS x hx⟩
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · unfold U
      rw [Set.indicator_of_mem (show x ∈ A z from rfl)]
      exact mul_comm _ _
    · intro y _ hy
      have hn : x ∉ A y := fun he => hy (Subtype.ext (Eq.symm he))
      unfold U
      rw [Set.indicator_of_notMem hn, mul_zero]
  rw [readout, integral_congr_ae he, integral_finsetSum _ (fun z _ => hi z), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold U cellWeight
  rw [integral_const_mul, integral_indicator (hm z)]
  exact mul_left_comm _ _ _

theorem integrable_test (f : RealTest) (R : ℝ) : Integrable f (localVolume R) :=
  (integrable_const ‖f.toBoundedContinuousFunction‖).mono' f.continuous.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => f.toBoundedContinuousFunction.norm_coe_le_norm x)

end UniqueCFT.Sampling
end
