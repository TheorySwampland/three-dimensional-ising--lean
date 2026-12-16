module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
public import NonGaussianQFT.Mirror.MMS
public import NonzeroQFT.EuclideanCutoff

/-! Axial comparison of spin two-point functions in physical coordinates.
The supremum norm on point tuples is convenient for estimates on the
sampling lattice. It is independent of the Euclidean norm in the power law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open Filter Metric QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation
  translationSite norm_latticePoint_translationSite_sub_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (axial_antitone axial_le_spinCorrelation spinCorrelation_le_axial)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- Anchor the first insertion at the origin. -/
theorem continuousAt_pair (hK : RepresentsSeparatedMoments μ K)
    {x : Point 2} (hx : x ≠ 0) : ContinuousAt (fun y : Point 2 => K 2 ![0, y]) x := by
  obtain ⟨_, _, hk⟩ := hK
  have ht : Continuous (fun y : Point 2 => ![(0 : Point 2), y]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hi : Function.Injective ![(0 : Point 2), x] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hnear : Tendsto (fun y : Point 2 => ![(0 : Point 2), y]) (𝓝 x)
      (𝓝[{z : Config 2 2 | Function.Injective z}] ![(0 : Point 2), x]) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht.tendsto x, ?_⟩
    filter_upwards [continuousAt_id.eventually_ne hx] with y hy
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  exact ((hk 2).1.continuousOn _ hi).tendsto.comp hnear

/-- Coordinatewise rounding is asymptotically exact even at moving locations. -/
theorem tendsto_round (ha : IsVanishingMesh a) {x : Point 2} {v : ℕ → Point 2}
    (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun j => latticePoint (a j) (translationSite (a j) (v j))) atTop (𝓝 x) := by
  apply hv.congr_dist
  rw [show (fun j => dist (v j) (latticePoint (a j) (translationSite (a j) (v j)))) =
      (fun j => ‖latticePoint (a j) (translationSite (a j) (v j)) - v j‖) from
    funext fun j => (dist_comm _ _).trans (dist_eq_norm _ _)]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun j => norm_latticePoint_translationSite_sub_le (ha.1 j) (v j)) ha.2

/-- A displacement physically sampled at a prescribed axis distance. -/
def AxialLimit (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ (s : ℝ), 0 < s → ∀ (n : ℕ → ℕ), Tendsto (fun j => a j * n j) atTop (𝓝 s) →
    Tendsto (fun j => axialCorrelation ν (n j) / normalization ν p (a j) ^ 2) atTop (𝓝 (F s))

/-- A coordinate of a convergent sequence of physical displacements. -/
theorem tendsto_coord {x : Point 2} {u : ℕ → Site}
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x)) (i : Fin 3) :
    Tendsto (fun j => a j * (u j i : ℝ)) atTop (𝓝 (x i)) :=
  (tendsto_pi_nhds.mp hu) i

/-- Taking the absolute value at a lattice coordinate commutes with the
positive scale factor defining the physical displacement. -/
theorem mul_natAbs {t : ℝ} (ht : 0 < t) (m : ℤ) :
    t * (m.natAbs : ℝ) = |t * (m : ℝ)| := by
  rw [abs_mul, abs_of_pos ht, Nat.cast_natAbs, Int.cast_abs]

/-- If the transverse displacement goes to zero in physical units, the
axial comparison bounds have the same limit. The mesh need not be monotone. -/
theorem AxialLimit.near_axis {F : ℝ → ℝ} (h : AxialLimit ν p a F)
    (ha : IsVanishingMesh a) {s : ℝ} (hs : 0 < s) (i : Fin 3) {u : ℕ → Site}
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 (Pi.single i s))) :
    Tendsto (fun j => spinCorrelation ν (u j) / normalization ν p (a j) ^ 2)
      atTop (𝓝 (F s)) := by
  have hc (k : Fin 3) : Tendsto (fun j => a j * ((u j k).natAbs : ℝ))
      atTop (𝓝 |(Pi.single i s : Point 2) k|) := by
    simp_rw [fun j => mul_natAbs (ha.1 j) (u j k)]
    exact (tendsto_coord hu k).abs
  have hupper : Tendsto (fun j => a j * ((u j i).natAbs : ℝ)) atTop (𝓝 s) := by
    simpa only [Pi.single_eq_same, abs_of_pos hs] using hc i
  have hlower : Tendsto (fun j => a j * ((∑ k, (u j k).natAbs : ℕ) : ℝ)) atTop (𝓝 s) := by
    have hsum : (∑ k : Fin 3, |(Pi.single i s : Point 2) k|) = s := by
      simp [Pi.single_apply, apply_ite abs, abs_of_pos hs]
    simp only [Nat.cast_sum, Finset.mul_sum]
    exact hsum ▸ tendsto_finsetSum Finset.univ (fun k _ => hc k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h s hs (fun j => ∑ k, (u j k).natAbs) hlower)
    (h s hs (fun j => (u j i).natAbs) hupper) ?_ ?_
  · exact fun j => div_le_div_of_nonneg_right (axial_le_spinCorrelation ν _) (sq_nonneg _)
  · exact fun j => div_le_div_of_nonneg_right (spinCorrelation_le_axial ν _ i) (sq_nonneg _)

end UniqueCFT.TwoPoint
end

