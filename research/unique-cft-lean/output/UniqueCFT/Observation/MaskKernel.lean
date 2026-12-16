module

public import UniqueCFT.Observation.MaskFrame
public import UniqueCFT.Observation.MaskMirror
public import UniqueCFT.Field.SimilarityLaw

/-! Equality of the global and recentered signal kernels at distinct
points. The only field symmetry used is similarity covariance. The two
special conformal maps themselves are related by the explicit frame,
so no conformal covariance of the field is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

variable {z b x : Point 2} {n : ℕ} {Δ : ℝ} {K : CorrelationKernel}

/-- Translation part of the output similarity. -/
def chartOffset (b z : Point 2) : Point 2 :=
  specialMap b z - (specialDenom b z)⁻¹ • (localFrame b z).mulVec z

theorem specialDenom_centered (hz : 0 < specialDenom b z) (x : Point 2) :
    specialDenom b x = specialDenom b z * centeredDenom z (specialMap z b) x := by
  simpa only [one_smul, add_sub_cancel, localParameter, centeredDenom] using
    specialDenom_recenter hz 1 (x - z)

/-- Physical-coordinate version of recentering, with precisely the
parameter appearing in the two uncorrected local chart slots. -/
theorem specialMap_centered (hz : 0 < specialDenom b z)
    (hx : 0 < centeredDenom z (specialMap z b) x) :
    specialMap b x = (specialDenom b z)⁻¹ •
      (localFrame b z).mulVec (centeredMap z (specialMap z b) x) + chartOffset b z := by
  have he := specialMap_recenter hz (r := 1) (x := x - z)
    (by simpa only [localParameter, one_smul, centeredDenom] using hx)
  simp only [one_smul, add_sub_cancel, localParameter, one_div] at he
  rw [he, centeredMap, Matrix.mulVec_add, smul_add, chartOffset]
  abel

theorem centeredMap_injective {u v : Point 2}
    (hu : 0 < centeredDenom z b u) (hv : 0 < centeredDenom z b v)
    (he : centeredMap z b u = centeredMap z b v) : u = v :=
  sub_left_inj.mp (specialMap_injective hu hv (add_left_cancel he))

theorem kernel_centered (hs : SimilarityCovariant Δ K)
    (hz : 0 < specialDenom b z) {x : Config 2 n} (hx : Function.Injective x)
    (hr : ∀ i, 0 < centeredDenom z (specialMap z b) (x i)) :
    K n (specialMap b ∘ x) =
      (specialDenom b z)⁻¹ ^ (-(n : ℝ) * Δ) *
        K n (centeredMap z (specialMap z b) ∘ x) := by
  have hi : Function.Injective (centeredMap z (specialMap z b) ∘ x) :=
    fun i j he => hx (centeredMap_injective (hr i) (hr j) he)
  rw [← hs _ _ hi _ (chartOffset b z) _ (localFrame_orthogonal hz) (inv_pos.mpr hz)]
  exact congrArg (K n) (funext fun i => specialMap_centered hz (hr i))

private theorem cancel_weight (hz : 0 < specialDenom b z) (n : ℕ) (Δ : ℝ) :
    ((specialDenom b z) ^ (-Δ)) ^ n * (specialDenom b z)⁻¹ ^ (-(n : ℝ) * Δ) = 1 := by
  rw [← Real.rpow_mul_natCast hz.le, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hz,
    show -Δ * n + -(-(n : ℝ) * Δ) = 0 by ring, Real.rpow_zero]

/-- Every separated weighted signal kernel agrees. The dose d can
contain arbitrary deterministic masks and other test factors. -/
theorem weighted_kernel_centered (hs : SimilarityCovariant Δ K)
    (hz : 0 < specialDenom b z) {x : Config 2 n} (hx : Function.Injective x)
    (hr : ∀ i, 0 < centeredDenom z (specialMap z b) (x i)) (d : Fin n → ℝ) :
    (∏ i, (d i * specialDenom b (x i) ^ (-Δ))) * K n (specialMap b ∘ x) =
      (∏ i, (d i * centeredDenom z (specialMap z b) (x i) ^ (-Δ))) *
        K n (centeredMap z (specialMap z b) ∘ x) := by
  have hw (i : Fin n) :
      d i * specialDenom b (x i) ^ (-Δ) =
        (specialDenom b z) ^ (-Δ) * (d i * centeredDenom z (specialMap z b) (x i) ^ (-Δ)) := by
    rw [specialDenom_centered hz, Real.mul_rpow hz.le (hr i).le, mul_left_comm]
  simp_rw [hw]
  rw [Finset.prod_mul_distrib, Fin.prod_const, kernel_centered hs hz hx hr,
    mul_mul_mul_comm, cancel_weight hz, one_mul]

end UniqueCFT.Observation.Tiling
end
