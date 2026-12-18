module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated
import Mathlib.Algebra.Order.Round

/-! A nearest-site selector witnesses the universal lattice-limit clauses.
The convergence and support estimates below apply to every tie convention. -/

@[expose] public section
noncomputable section
namespace StressTensor

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {n k m : ℕ} {a : ℝ}

def roundSite (a : ℝ) (x : Point 2) : Site := fun i => round (x i / a)

def sample (x : Config 2 n) (a : ℝ) : Fin n → Site := fun i => roundSite a (x i)

theorem nearest (x : Config 2 n) (ha : 0 < a) : IsNearest a x (sample x a) := by
  intro i d
  change |a * (round (x i d / a) : ℝ) - x i d| ≤ a / 2
  calc
    _ = |a * (x i d / a - (round (x i d / a) : ℝ))| := by
      rw [mul_sub, mul_div_cancel₀ _ ha.ne', abs_sub_comm]
    _ = a * |x i d / a - (round (x i d / a) : ℝ)| := by rw [abs_mul, abs_of_pos ha]
    _ ≤ a * (1 / 2) := mul_le_mul_of_nonneg_left (abs_sub_round _) ha.le
    _ = _ := by ring

theorem sample_tendsto {x : Config 2 n} {p : ℝ → Fin n → Site}
    (hp : ∀ a, 0 < a → IsNearest a x (p a)) (i : Fin n) :
    Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (x i)) := by
  refine tendsto_pi_nhds.mpr fun d => ?_
  have ht : Tendsto (fun a : ℝ => a / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)) tendsto_id).div_const (2 : ℝ)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [Real.dist_eq]
  exact hp a ha i d

theorem nearest_append {x : Config 2 k} {y : Config 2 m} {p : Fin k → Site} {q : Fin m → Site}
    (hp : IsNearest a x p) (hq : IsNearest a y q) :
    IsNearest a (Fin.append x y) (Fin.append p q) := by
  intro i d
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using hp i d
  | right j => simpa only [Fin.append_right] using hq j d

theorem separated_iff {x : Config 2 k} {y : Config 2 m} :
    IsSeparated x y ↔ Function.Injective x ∧ Function.Injective y ∧ ∀ i j, x i ≠ y j :=
  Fin.append_injective_iff

theorem separated_triple {u x y : Point 2} (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    IsSeparated ![u] ![x, y] := by
  rw [separated_iff]
  refine ⟨Function.injective_of_subsingleton _, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j
    fin_cases i; fin_cases j <;> assumption

/-- Lattice limits identify kernels at every separated tuple, including
tuples with equal time or spatial coordinates. -/
theorem kernel_eq {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K L : MixedKernel} (hK : HasSeparatedLimit ν z ℓ K) (hL : HasSeparatedLimit ν z ℓ L)
    {x : Config 2 k} {y : Config 2 m} (h : IsSeparated x y) (A : Fin k → Tensor) :
    K k m x y A = L k m x y A :=
  tendsto_nhds_unique
    (hK k m x y h A (sample x) (sample y) fun _ ha => ⟨nearest x ha, nearest y ha⟩)
    (hL k m x y h A (sample x) (sample y) fun _ ha => ⟨nearest x ha, nearest y ha⟩)

end StressTensor
end
