module

public import UniqueCFT.Lattice.Even.Cosine
public import UniqueCFT.Lattice.Even.Cell
import UniqueCFT.Limit.Mesh

/-! An arbitrary scaling limit can be realized along reciprocal integral
meshes with any fixed divisibility condition. In particular the all-even
lattice can be aligned with every mirror in the observation grid. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- Round each inverse mesh upwards to a multiple of d. This changes
the original mesh by a relative factor converging to one. -/
theorem aligned_mesh (hμ : IsSubsequentialScalingLimit ν p mesh μ) {d : ℕ} (hd : 0 < d) :
    ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧ (∀ n, d ∣ m n) ∧ Tendsto m atTop atTop ∧
      IsSubsequentialScalingLimit ν p (fun n => (m n : ℝ)⁻¹) μ := by
  let m (n : ℕ) := d * ⌈((d : ℝ) * mesh n)⁻¹⌉₊
  have hp (n : ℕ) : 0 < (d : ℝ) * mesh n := mul_pos (by positivity) (hμ.1.1 n)
  have hm (n : ℕ) : 0 < m n := Nat.mul_pos hd (Nat.ceil_pos.mpr (inv_pos.mpr (hp n)))
  have hlo (n : ℕ) : 1 ≤ (m n : ℝ) * mesh n := by
    have h := (inv_le_iff_one_le_mul₀ (hp n)).mp (Nat.le_ceil _)
    unfold m
    rw [Nat.cast_mul]
    linarith only [h]
  have hhi (n : ℕ) : (m n : ℝ) * mesh n ≤ 1 + (d : ℝ) * mesh n := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (inv_pos.mpr (hp n)).le) (hp n)
    rw [add_mul, inv_mul_cancel₀ (hp n).ne', one_mul] at h
    unfold m
    rw [Nat.cast_mul]
    linarith only [h]
  have ht : Tendsto (fun n => (m n : ℝ) * mesh n) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hμ.1.2.const_mul (d : ℝ)).const_add 1) hlo hhi
  have htop : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := fun n => (mesh n)⁻¹)
      (fun n => (inv_le_iff_one_le_mul₀ (hμ.1.1 n)).mpr (hlo n))
      (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hμ.1.2, Eventually.of_forall hμ.1.1⟩))
  refine ⟨m, hm, fun _ => dvd_mul_right _ _, tendsto_natCast_atTop_iff.mp htop, ?_⟩
  have ht' : Tendsto (fun n => ((m n : ℝ) * mesh n)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using ht.inv₀ one_ne_zero
  have hb := transport_nearby (ν := ν) hμ
    (fun n => inv_pos.mpr (zero_lt_one.trans_le (hlo n))) ht'
  have he (n : ℕ) : ((m n : ℝ) * mesh n)⁻¹ * mesh n = (m n : ℝ)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (hμ.1.1 n).ne', mul_one]
  simpa only [he] using hb

/-- For any fixed grid size N one can use only the all-even microscopic
sites, preserving the prescribed scaling limit and all box symmetries. -/
theorem aligned_even_cosine (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) {N : ℕ} (hN : 0 < N) :
    ∃ m : ℕ → ℕ, ∃ hm : ∀ n, 0 < m n, (∀ n, 4 * N ∣ m n) ∧ Tendsto m atTop atTop ∧
      IsSubsequentialScalingLimit ν p (fun n => (m n : ℝ)⁻¹) μ ∧
      ∀ R : ℝ, 0 < R → ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
        (∀ x, f x ≠ 0 → ‖x‖ ≤ R) →
        Tendsto (fun n => ∫ σ, Real.cos (readout ν p (evenGrid (hm n)) R f σ)
          ∂ν.val.toMeasure) atTop (𝓝 (fieldCosine μ f)) := by
  obtain ⟨m, hm, hd, ht, h⟩ := aligned_mesh (ν := ν) hμ (show 0 < 4 * N by positivity)
  exact ⟨m, hm, hd, ht, h, fun _ hR _ hf hs =>
    tendsto_readout_cosine (ν := ν) h hK (fun n => evenGrid (hm n)) hR hf hs⟩

end UniqueCFT.Sampling
end
