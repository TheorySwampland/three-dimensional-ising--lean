module

public import UniqueCFT.Lattice.Erasure.Expansion
public import UniqueCFT.Lattice.Erasure.Color

/-!
# Terminal cluster mass and truncated correlations

A disagreement bond can be sampled using the same kernel for every value
of the common field. The only price for choosing the terminal orientation
is the product of its two marginal probabilities.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Graph
open UniqueCFT.Mixing UniqueCFT.Mirror UniqueCFT.Observation
open IsingI.Harnack (coupling)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (h : V → ℝ) (x : V)

theorem delta_merge_eq (S : Finset V) (σ τ : V → Bool) :
    delta x (merge S σ τ) (merge S σ (fun v => !τ v)) =
      onSector (Finset.univ \ S) x τ := by
  by_cases hx : x ∈ S <;> simp [delta_merge, onSector, hx]

theorem sectorTest_reaches (i : V) :
    sectorTest g h x (reaches g x {i}) =
      pairNorm g h * independent (coupling g) h (fun σ τ => delta x σ τ * delta i σ τ) := by
  rw [common_field_expansion, sectorTest]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hx : x ∈ S
  · simp [hx, delta_merge, spinAvg]
  · have hx' : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
    have he := spinAvg_reaches (doubled g) hx' i
    rw [bondTest_mass] at he
    simp only [ite_eq_right hx, delta_merge_eq, spinAvg_mul_left,
      show ∀ τ, onSector (Finset.univ \ S) x τ = DSS.sgn (τ x) from
        fun τ => ite_eq_left hx']
    rw [spinAvg_mul_right]
    exact congrArg (fieldZ g h S * ·) he

theorem hit_covariance (i : V) :
    4 * pinProb (coupling g) h x true * pinProb (coupling g) h x false *
      opposite (coupling g) h x (hit g x {i}) =
      DSS.correlation (coupling g) h x i -
        DSS.mean (coupling g) h x * DSS.mean (coupling g) h i := by
  have he := opposite_eq_sectorTest g h x (reaches g x {i})
  rw [sectorTest_reaches, independent_delta] at he
  have eh := mul_left_cancel₀ (pairNorm_pos g h).ne' he
  unfold hit
  linarith only [eh]

theorem opposite_volume (I : Finset V) (v : ℝ) :
    opposite (coupling g) h x (volume g x I v) =
      (∑ i ∈ I, opposite (coupling g) h x (hit g x {i})) / v := by
  simp only [opposite, Mixture.pairMean, volume_eq, ← mul_div_assoc, ← Finset.sum_div,
    Finset.mul_sum]
  congr 1
  conv_lhs =>
    arg 2
    ext σ
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem volume_covariance (I : Finset V) (v : ℝ) :
    4 * pinProb (coupling g) h x true * pinProb (coupling g) h x false *
      opposite (coupling g) h x (volume g x I v) =
      (∑ i ∈ I, (DSS.correlation (coupling g) h x i -
        DSS.mean (coupling g) h x * DSS.mean (coupling g) h i)) / v := by
  rw [opposite_volume, ← mul_div_assoc, Finset.mul_sum]
  exact congrArg (· / v) (Finset.sum_congr rfl fun i _ => hit_covariance g h x i)

/-- In a compensated field, both terminal signs have probability at least c. -/
theorem volume_le_covariance (I : Finset V) {v c : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hp : c ≤ pinProb (coupling g) h x true) (hm : c ≤ pinProb (coupling g) h x false) :
    opposite (coupling g) h x (volume g x I v) ≤
      (∑ i ∈ I, (DSS.correlation (coupling g) h x i -
        DSS.mean (coupling g) h x * DSS.mean (coupling g) h i)) / v / (4 * c ^ 2) := by
  rw [le_div_iff₀ (by positivity), ← volume_covariance, mul_comm _ (4 * c ^ 2)]
  have h₀ : 0 ≤ opposite (coupling g) h x (volume g x I v) :=
    Mixture.pairMean_nonneg _ _ _ (pinnedLaw_nonneg _ _ _ _) (pinnedLaw_nonneg _ _ _ _)
      (volume_nonneg g x I hv.le)
  rw [sq, ← mul_assoc]
  gcongr
  exact mul_nonneg (by norm_num) (hc.le.trans hp)

variable {ι A : Type*} [Fintype ι] [NormedAddCommGroup A] [InnerProductSpace ℝ A]

/-- The same identity after updating the field by an orthogonal batch
of Gaussian reports. The conditional cluster observable does not change. -/
theorem replica_volume (I : Finset V) (v : ℝ) (r : ι → V) {w : ι → A}
    (hw : Signal.Orthogonal w) (y : A) :
    Mixture.replica (pinnedLaw (coupling g) h x true) (pinnedLaw (coupling g) h x false)
      (Signal.linear w (Gibbs.spin r)) (Signal.linear w (Gibbs.spin r)) (volume g x I v) y =
      opposite (coupling g) (h + Gibbs.field r w y) x (volume g x I v) := by
  rw [Mixture.replica, pinnedLaw_posterior _ _ _ _ _ hw, pinnedLaw_posterior _ _ _ _ _ hw]
  rfl

end UniqueCFT.Erasure

end
