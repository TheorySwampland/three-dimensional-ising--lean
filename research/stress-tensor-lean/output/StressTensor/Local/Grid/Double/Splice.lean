module

public import StressTensor.Local.Grid.Double.Basic
public import StressTensor.Local.Product

/-! Splice the signal into complementary parts of the two observation
channels. The projection onto this copy of the one-report space is
precisely the masked coordinate selection. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Double

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open StressTensor.Affine (Space signal prior strength select switchIsometry select_sq select_twice)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {D : Finset Site} (T : Finset ↥D) (ν : CriticalState) (s : ℕ)

def splice : Space D →ₗᵢ[ℝ] E D where
  toFun x := WithLp.toLp 2 (select T x 0,select T 0 x)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> ext i <;> by_cases h : i ∈ T <;> simp [h]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> ext i <;> by_cases h : i ∈ T <;> simp [h]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖select T x 0‖^2 + ‖select T 0 x‖^2 = ‖x‖^2
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using select_sq T x 0

theorem splice_inner (y : E D) (x : Space D) :
    ⟪y,splice T x⟫ = ⟪select T y.fst y.snd,x⟫ := by
  rw [WithLp.prod_inner_apply,PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪y.fst i,select T x 0 i⟫ + ⟪y.snd i,select T 0 x i⟫ =
    ⟪select T y.fst y.snd i,x i⟫
  by_cases h : i ∈ T <;> simp [h]

theorem read_splice (y : E D) :
    readProjection (splice T) y = select T y.fst y.snd := by
  apply ext_inner_right ℝ
  intro x
  rw [readProjection_inner_left,splice_inner]

theorem spliced (y : E D) :
    q ν s T y = density (prior ν D) (splice T ∘ signal D (strength ν s)) y := by
  rw [q,← read_splice,density_readProjection]

theorem p_eq (y : E D) : p ν s D y = q ν s Finset.univ y := by
  have he : select Finset.univ y.fst y.snd = y.fst := by ext i; simp
  rw [p,q,he]

theorem q_positive (y : E D) : 0 < q ν s T y :=
  density_pos _ _ (Affine.prior_nonneg ν D) (Affine.prior_total ν D) _

theorem q_continuous : Continuous (q ν s T) := by
  simp_rw [show q ν s T = _ from funext (spliced T ν s)]
  unfold density Gaussian.kernel
  fun_prop

end StressTensor.Local.Grid.Double
