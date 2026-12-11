module

public import NonGaussianQFT.Energy.Covariance
import NonzeroQFT.MirrorBox
import NonzeroQFT.MirrorGeometry
import NonzeroQFT.SelectionGibbs

/-! Reflection positivity of the covariance on a closed lattice half-space.
Conditioning on the spins in the fixed layer gives the square of a real
half-box sum, even when the observable depends on spins in the layer. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

open Filter
open scoped Topology

/-- The observable may depend on the middle layer and the positive half. -/
private theorem box_pairing_nonneg (m : LatticeMirror) (β : ℝ) (r : ℕ) (A : BoxConfig r → ℝ)
    (hA : ∀ (z : m.ZeroConfig r) (p n b : m.PositiveConfig r),
      A (m.glue z p n) = A (m.glue z p b)) :
    0 ≤ boxExpectation r β .free (fun σ => A σ * A (σ ∘ m.boxSite r)) := by
  classical
  let b : m.PositiveConfig r := fun _ => false
  let W (z : m.ZeroConfig r) (p : m.PositiveConfig r) := weight β .free (m.glue z p b)
  unfold boxExpectation
  refine div_nonneg ?_ (freeBoxWeight_sum_pos β r).le
  rw [m.sum_boxConfig_eq_sum_glue]
  refine Finset.sum_nonneg fun z _ => ?_
  calc
    0 ≤ (∑ p, A (m.glue z p b) * W z p) ^ 2 / W z b :=
      div_nonneg (sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [sq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only
      rw [m.glue_reflect, hA z p n b, hA z n p b, m.weight_factor β z p n b]
      dsimp only [W]
      ring

private theorem box_cov_mirror_nonneg (m : LatticeMirror) (β : ℝ) (r : ℕ)
    (u : Profile) (hu : ∀ x ∈ u.support, 0 ≤ m.height x) :
    0 ≤ ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y *
      boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ (m.site y)) := by
  let A (σ : BoxConfig r) := ∑ x ∈ u.support, u x * localSpin .free σ x
  have hA (z : m.ZeroConfig r) (p n b : m.PositiveConfig r) :
      A (m.glue z p n) = A (m.glue z p b) :=
    Finset.sum_congr rfl fun x hx => by
      rw [m.localSpin_glue_eq_of_nonneg z p n b x (hu x hx)]
  refine (box_pairing_nonneg m β r A hA).trans_eq ?_
  simp only [boxExpectation, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum,
    Finset.sum_comm (s := u.support) (t := (Finset.univ : Finset (BoxConfig r)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [A, Finset.sum_mul, Finset.mul_sum, m.localSpin_reflect]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The reflection pairing is nonnegative for every finitely supported test
on the closed positive side of a coordinate plane. -/
theorem cov_mirror_nonneg (ν : CriticalState) (i : Fin 3) (u : Profile)
    (hu : ∀ x ∈ u.support, 0 ≤ x i) : 0 ≤ cov ν u (mirror i u) := by
  simp only [cov_eq, support_mirror, Finset.sum_map, Equiv.toEmbedding_apply,
    mirror_apply, reflectSite_invol]
  have hpair (x y : Site) :
      Tendsto (fun r => boxExpectation r criticalBeta .free (fun σ =>
        localSpin .free σ x * localSpin .free σ (reflectSite i y))) atTop
        (𝓝 (spinCorrelation ν (reflectSite i y - x))) := by
    rw [← ν.correlate]
    exact ν.property.tendsto_pair x _
  apply ge_of_tendsto (tendsto_finsetSum u.support fun x _ =>
    tendsto_finsetSum u.support fun y _ => (hpair x y).const_mul (u x * u y))
  exact Eventually.of_forall fun r => box_cov_mirror_nonneg (coordinateMirror i) criticalBeta r u hu

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
