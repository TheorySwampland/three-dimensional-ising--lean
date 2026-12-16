module

public import UniqueCFT.Field.RadialBump
public import UniqueCFT.Field.TwoPointWeak
import IsingI.Uniqueness
import IsingI.Universal
import IsingI.Every

/-! Radial two-point functions of actual Ising tangents. Euclidean motion
invariance and Griffiths positivity are available before dilation covariance
or uniqueness of the tangent has been established. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isUnitBumpAt_unitBumpTest)
open scoped ContDiff

/-- The two-point kernel at axial separation s, in the original field unit. -/
def radial (K : CorrelationKernel) (s : ℝ) : ℝ := K 2 ![0, Pi.single 0 s]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {n : ℕ}

/-- Positive axial separation gives two distinct insertions. -/
theorem radial_config_injective {s : ℝ} (hs : 0 < s) :
    Function.Injective ![(0 : Point 2), Pi.single 0 s] := by
  have hn : (Pi.single 0 s : Point 2) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [hs.ne'] at this
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hn h).elim | exact (hn h.symm).elim

/-- Smoothness at each positive axial distance is inherited from the
off-diagonal regularity of the representing kernel. -/
theorem radial_smooth (hK : RepresentsSeparatedMoments μ K) :
    ContDiffOn ℝ ∞ (radial K) (Set.Ioi 0) := by
  obtain ⟨_, _, hk⟩ := hK
  have hc : ContDiff ℝ ∞ (fun s : ℝ => ![(0 : Point 2), Pi.single 0 s]) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_single (fun _ : Fin 3 => ℝ) ∞ 0
  exact (hk 2).1.comp hc.contDiffOn (fun _ hs => radial_config_injective hs)

/-- Every smooth representative has nonnegative values at distinct points. -/
theorem kernel_nonneg (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {x : Config 2 n} (hx : Function.Injective x) :
    0 ≤ K n x :=
  ge_of_tendsto' (tendsto_mixed_moment_unit_bump hK hx) fun r =>
    mixed_moment_nonneg hμ _ fun i y => (isUnitBumpAt_unitBumpTest (x i) r r.2).nonneg y

/-- The axial profile is nonnegative away from the contact singularity. -/
theorem radial_nonneg (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {s : ℝ} (hs : 0 < s) : 0 ≤ radial K s :=
  kernel_nonneg hμ hK (radial_config_injective hs)

/-- A Euclidean-invariant law has an axial representative for every
separated two-point function. -/
theorem radial_pair_of_os (ho : HasOSMoments μ) (hK : RepresentsSeparatedMoments μ K)
    {x y : Point 2} (hxy : x ≠ y) : K 2 ![x, y] = radial K (radius (y - x)) := by
  obtain ⟨_, M, hm, he, _⟩ := ho
  have hE (N : MomentDistribution) (hn : RepresentsFieldMoments μ N) :
      IsEuclideanInvariant N := by rwa [IsingI.momentDistribution_unique hn hm]
  let d := radius (y - x)
  have hd : 0 < d := radius_pos_of_ne _ (sub_ne_zero.mpr hxy.symm)
  have hh : (Pi.single 0 d : Point 2) ⬝ᵥ (Pi.single 0 d : Point 2) =
      (y - x) ⬝ᵥ (y - x) := by
    rw [single_dotProduct, Pi.single_eq_same, ← sq]
    exact radius_sq_eq_dotProduct _
  obtain ⟨Q, hQ, hdir⟩ := exists_orthogonal_of_dotProduct_eq _ _ hh
  have ht := kernel_motion hK hE Q hQ x (radial_config_injective hd)
  have hpair : (fun i => Q.mulVec (![0, Pi.single 0 d] i) + x) = ![x, y] := by
    funext i
    fin_cases i <;> simp [hdir]
  rw [hpair] at ht
  exact ht

/-- Radiality holds on every variance-normalized weak limit. -/
theorem radial_pair (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {x y : Point 2} (hxy : x ≠ y) :
    K 2 ![x, y] = radial K (radius (y - x)) := by
  obtain ⟨_, _, _, _, _, _, E, hE, _⟩ :=
    IsingI.every_subsequential_limit_is_qft_normalized ν p a μ hμ
  exact radial_pair_of_os ⟨E, hE⟩ hK hxy

/-- The two-point function does not vanish identically at positive radii. -/
theorem radial_positive_somewhere (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) : ∃ s : ℝ, 0 < s ∧ 0 < radial K s := by
  obtain ⟨x, y, hxy, hp⟩ := exists_positive_two_point hμ hK
  exact ⟨_, radius_pos_of_ne _ (sub_ne_zero.mpr hxy.symm), (radial_pair hμ hK hxy) ▸ hp⟩

/-- Any two nonzero nonnegative windows have a strictly positive two-point
moment. They need not be translates and their supports may be disjoint. -/
theorem pair_moment_pos (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f g : RealTest} (hf : f ≠ 0 ∧ ∀ x, 0 ≤ f x) (hg : g ≠ 0 ∧ ∀ x, 0 ≤ g x) :
    0 < ∫ φ : TemperedField, φ f * φ g ∂μ.toMeasure := by
  obtain ⟨_, _, _, hκ, _⟩ :=
    IsingI.every_subsequential_limit_is_non_gaussian_qft_normalized ν p a μ hμ
  apply pair_pos_of_fourth_sign hκ f g hf hg
  apply mixed_moment_nonneg hμ
  intro i x
  fin_cases i <;> first | exact hf.2 x | exact hg.2 x

end UniqueCFT
end
