module

public import UniqueCFT.Analysis.Rigidity.Profile.Kernel
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar tests on finite-dimensional input and output slots suffice
for the operator norm estimates used in the construction of the kernel.
The common polynomial exponent is allowed to depend on the test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι τ κ V W : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    {δ : Gap ι} {p : τ → ℕ} {F : τ → Grid ι → V}

def Tested (δ : Gap ι) (p : τ → ℕ) (F : τ → Grid ι → V) : Prop :=
  ∃ Q : ℕ, ∀ t, Control δ Q (p t) (F t)

theorem Tested.assemble [Fintype κ] {G : κ → τ → Grid ι → W} (c : κ → ℝ)
    (hc : ∀ i, 0 ≤ c i) (h : ∀ i, Tested δ p (G i))
    (hn : ∀ t z, ‖F t z‖ ≤ ∑ i, c i * ‖G i t z‖) :
    Tested δ p F := by
  classical
  unfold Tested at h
  choose Q hQ using h
  let N := Finset.univ.sup Q
  refine ⟨N,fun t => ?_⟩
  choose K hK hk using fun i => hQ i t
  refine ⟨∑ i, c i*K i,Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hK i),?_⟩
  intro z hz
  refine (hn t z).trans ?_
  rw [Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hl : 1 ≤ extent z := le_add_of_nonneg_right (norm_nonneg _)
  have hp : 0 < δ.val (realPoint z) := zero_lt_one.trans_le hz
  have he : extent z^(Q i) ≤ extent z^N :=
    pow_le_pow_right₀ hl (Finset.le_sup (f := Q) hi)
  rw [← div_eq_mul_inv,mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((hk i z hz).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (hK i)) (by positivity))) (hc i)

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem Tested.of_dual (h : ∀ l : V →ₗ[ℝ] ℝ, Tested δ p (fun t z => l (F t z))) :
    Tested δ p F := by
  let b := Module.finBasis ℝ V
  apply Tested.assemble (G := fun i t z => b.coord i (F t z))
    (fun i => ‖b i‖) (fun i => norm_nonneg _) (fun i => h _)
  intro t z
  conv_lhs => rw [← b.sum_repr (F t z)]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,mul_comm]
  exact le_rfl

variable [NormedSpace ℝ W]

theorem Tested.of_apply {G : τ → Grid ι → V →L[ℝ] W}
    (h : ∀ v, Tested δ p (fun t z => G t z v)) :
    Tested δ p G := by
  let b := Module.finBasis ℝ V
  let L := fun i => (b.coord i).toContinuousLinearMap
  apply Tested.assemble (G := fun i t z => G t z (b i))
    (fun i => ‖L i‖) (fun i => norm_nonneg _) (fun i => h _)
  intro t z
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => by positivity)
  intro v
  conv_lhs => rw [← b.sum_repr v,map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,norm_smul,mul_right_comm ‖L i‖]
  exact mul_le_mul_of_nonneg_right ((L i).le_opNorm _) (norm_nonneg _)

end UniqueCFT.Rigidity.Profile
end
