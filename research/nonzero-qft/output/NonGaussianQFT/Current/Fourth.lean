module

public import NonGaussianQFT.Current.Cost
public import NonGaussianQFT.Current.Cumulant
public import NonGaussianQFT.Current.Hit
public import NonGaussianQFT.Current.SecondMoment
public import NonGaussianQFT.Current.Visit
public import NonGaussianQFT.Current.VisitWeights

/-! A fourth cumulant bound on every finite zero-field ferromagnetic
Ising graph. No connectivity or positivity of the variance is assumed. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical

variable {V E : Type}
namespace Graph

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (g : Graph V E)

/-- The inverse-square visit weights remove the four-arm factor from the
second moment. Their first moment still detects the sum of squared potentials. -/
theorem potential_sq_sum_bound (D S : Finset V) (hS : S ⊆ D) (f : V → ℝ)
    (hf : ∀ a ∈ S, 0 ≤ f a) :
    (∑ x ∈ S, g.potential D S f x ^ 2)^2 ≤
      9 * (∑ x ∈ S, ∑ y ∈ S, g.corr D x y ^ 2) *
        (3 * bilinearSum S f (g.corr D)^2 - g.fourthMoment D S f) * g.Z D 0 ^ 4 := by
  have h₁ := g.le_weightedHit_of_hitAt D S f hf (g.le_hitAt D)
  have h₂ := g.weightedHit_sq_le D S f (g.visitWeight D S f) hf
  have h₃ := g.totalHit_le_of_joinedMass D S f hf (fun _ ha _ hb _ hc _ hd =>
    g.hitMass_le (hS ha) (hS hb) (hS hc) (hS hd))
  have h₄ := g.visitMoment_le_of_visitTwo D S f hf (fun _ hx _ hy _ ha _ hb =>
    g.visitTwo_le (hS ha) (hS hb) (hS hx) (hS hy))
  have h₅ := h₂.trans (mul_le_mul h₃ h₄ (g.visitMoment_nonneg D S f)
    ((g.totalHit_nonneg D S f hf).trans h₃))
  have h₀ : 0 ≤ 2 * (∑ x ∈ S, g.potential D S f x ^ 2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq := (sq_le_sq₀ h₀ (h₀.trans h₁)).mpr h₁
  linarith only [hsq, h₅]

/-- The normalized fourth cumulant deficit is bounded below by a ratio of
the squared smeared two-point potential and the bubble sum. -/
theorem hasCumulantBound (g : Graph V E) : g.HasCumulantBound := by
  intro S f hf
  let D : Finset V := Finset.univ
  let A := ∑ x ∈ S, f x ^ 2
  let P := ∑ x ∈ S, g.potential D S f x ^ 2
  let B := ∑ x ∈ S, ∑ y ∈ S, g.corr D x y ^ 2
  let M := bilinearSum S f (g.corr D)
  let Δ := 3 * M ^ 2 - g.fourthMoment D S f
  have hV : (M * g.Z D 0)^2 ≤ A * P := g.bilinearSum_sq_le D S f
  have hP : P^2 ≤ 9 * B * Δ * g.Z D 0 ^ 4 :=
    g.potential_sq_sum_bound D S (Finset.subset_univ _) f hf
  change M^4 ≤ 9 * A^2 * B * Δ
  apply le_of_mul_le_mul_right _ (pow_pos (g.Z_pos D) 4)
  calc
    _ = ((M * g.Z D 0)^2)^2 := by ring
    _ ≤ (A * P)^2 := (sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans hV)).mpr hV
    _ = A^2 * P^2 := mul_pow _ _ _
    _ ≤ A^2 * (9 * B * Δ * g.Z D 0 ^ 4) :=
      mul_le_mul_of_nonneg_left hP (sq_nonneg _)
    _ = _ := by ring

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
