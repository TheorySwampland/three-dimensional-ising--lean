module

public import StressTensor.Conservation.Inversion.Kernel

/-! Local inversion covariance transports vanishing divergence from
plane-separated configurations to all separated configurations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation

open QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Inversion
open scoped Topology

variable {K : MixedKernel} {Δ : ℝ} {k m : ℕ} {x : Point 2} {p : Config 2 k} {q : Config 2 m}

/-- The first-index divergence transforms with one reflection matrix and
the extra length factor from differentiation. All other slots retain
their own weights and rotations. -/
theorem head_div_inversion (hp : IsPrimary Δ K) (hs : IsSmoothOffDiagonal K)
    (ht : IsSymmetricTraceless K) (h : IsSeparated (Fin.cons x p) q)
    (hx : x ≠ 0) (hp' : ∀ i, p i ≠ 0) (hq' : ∀ j, q j ≠ 0)
    (A : Fin k → Tensor) (b : Fin 3) :
    tailWeight Δ p q * sqLength x ^ 5 * headDivergence K x p q A b =
      ∑ j, headDivergence K (Kelvin.inv x) (fun i => Kelvin.inv (p i))
        (fun l => Kelvin.inv (q l)) (fun i => transform (inversionMatrix (p i)) (A i)) j *
        frame x j b := by
  let B := fun i => transform (inversionMatrix (p i)) (A i)
  have hi := head_invert h
  refine covariance (F := component K p q A) (G := inverseComponent K p q A)
    (C := tailWeight Δ p q) hx
    (fun d j => head_diff hs h A (Matrix.single d j 1))
    (fun d j => head_diff hs hi B (Matrix.single d j 1))
    (component_symm ht hi B) (component_trace ht hi B) ?_ b
  intro d j
  filter_upwards [head_eventually h, eventually_ne_nhds hx] with z hz hn
  exact pullback_eq hp hz hn hp' hq' A d j

theorem head_conserved (hp : IsPrimary Δ K) (hs : IsSmoothOffDiagonal K)
    (ht : IsSymmetricTraceless K) (h : IsPlaneConserved K) : IsHeadConserved K := by
  apply head_conserved_of_inversion hp hs h
  intro k m x p q hsep hx hp' hq' hz A b
  have he := head_div_inversion hp hs ht hsep hx hp' hq' A b
  simp only [hz, zero_mul, Finset.sum_const_zero] at he
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (tail_weight_ne hp' hq' Δ) (pow_ne_zero 5 (sqLength_pos hx).ne'))

end StressTensor.Conservation
end
