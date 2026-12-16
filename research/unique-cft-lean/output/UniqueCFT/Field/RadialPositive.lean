module

public import UniqueCFT.Field.RadialBasic
import IsingI.OrderedTests
import IsingI.Auxiliary
import IsingI.Units
import UniqueCFT.Field.ReflectionRadial
import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel

/-! Positive test windows at arbitrary distance force positivity of a
nonincreasing radial two-point function without any power estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {s : ℝ}

/-- Two compact windows can be separated by more than any prescribed distance. -/
theorem radial_pos_beyond (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hs : 0 < s) :
    ∃ r : ℝ, s < r ∧ 0 < radial K r := by
  obtain ⟨f, hf, hc, hf'⟩ := IsingI.exists_realTest_in_window (zero_lt_one' ℝ)
  obtain ⟨g, hg, hd, hg'⟩ := IsingI.exists_realTest_in_window (show s + 1 < s + 2 by linarith)
  have hsep : Disjoint (tsupport (f : Point 2 → ℝ)) (tsupport (g : Point 2 → ℝ)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    linarith [(hf' x hx).2, (hg' x hy).1]
  obtain ⟨x, hx, y, hy, hxy, hp⟩ :=
    exists_positive_two_point_in_supports hK f g hf.2 hg.2 hc hd hsep (pair_moment_pos hμ hf hg)
  refine ⟨radius (y - x), ?_, (radial_pair hμ hK hxy) ▸ hp⟩
  have ht : s < (y - x) 0 := by
    rw [Pi.sub_apply]
    linarith [(hf' x hx).2, (hg' y hy).1]
  apply ht.trans_le
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => (y - x) i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ 0))

/-- Antitonicity propagates strict positivity from distant windows to all
positive separations. -/
theorem radial_pos_of_antitone (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hanti : AntitoneOn (radial K) (Set.Ioi 0))
    (hs : 0 < s) : 0 < radial K s := by
  obtain ⟨r, hr, hp⟩ := radial_pos_beyond hμ hK hs
  exact hp.trans_le (hanti hs (hs.trans hr) hr.le)

/-- Reflection positivity and the distant-window bound imply strict
positivity at every distinct pair before assuming scale covariance. -/
theorem two_point_pos (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {x y : Point 2} (hxy : x ≠ y) :
    0 < K 2 ![x, y] := by
  rw [radial_pair hμ hK hxy]
  exact radial_pos_of_antitone hμ hK (radial_antitone hμ hK)
    (radius_pos_of_ne _ (sub_ne_zero.mpr hxy.symm))

/-- Strict positivity survives an arbitrary positive choice of lattice
units on the same vanishing mesh. -/
theorem two_point_pos_of_weak_limit (hμ : IsWeakSubsequentialLimit ν μ)
    (hne : IsNonzeroLaw μ) (hK : RepresentsSeparatedMoments μ K)
    {x y : Point 2} (hxy : x ≠ y) : 0 < K 2 ![x, y] := by
  obtain ⟨a, _, ha, hw⟩ := hμ
  obtain ⟨_, η, c, hc, ht, he⟩ := IsingI.reduce_units ha hw hne
  obtain ⟨L, hL⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν _ a η ht
  have hx : Function.Injective ![x, y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hxy hij).elim | exact (hxy hij.symm).elim
  rw [hL.eq_of_rescale hK c he hx]
  exact mul_pos (pow_pos hc _) (two_point_pos ht hL hxy)

end UniqueCFT
end
