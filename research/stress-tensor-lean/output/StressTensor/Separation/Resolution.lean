module

public import StressTensor.Separation.TopJet
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The two finite coefficient identities used at a double collision.
The set of allowed positive exponents can be fixed once at each radial
degree n, independently of the higher differentiation order m. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter Unitarity
open scoped Topology

/-- Moving one of the two paired endpoints and adding the exchanged term. -/
def shifted (V : ℂ → ℂ → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  V ((r : ℂ) * (1 + z)) r + V r ((r : ℂ) * (1 + z))

def diagonalTerm (Δ : ℝ) (V : ℂ → ℂ → ℂ) (n : ℕ) :=
  extract n (fun θ => radialCoefficient n
    (fun r => power (2*Δ) r * V ((r : ℂ) * wave 1 θ) ((r : ℂ) * wave 1 θ)))

def offDiagonalTerm (Δ : ℝ) (V : ℂ → ℂ → ℂ) (n m : ℕ) :=
  radialCoefficient n (fun r => power (2*Δ) r * topJet m (shifted V r))

structure Resolution (Δ : ℝ) (s : ℕ → Finset ℝ) (V : ℂ → ℂ → ℂ) (H : ℂ → ℂ) : Prop where
  diagonal : ∀ n, diagonalTerm Δ V n = topJet n H
  offDiagonal : ∀ n, ∃ c : ℝ → ℤ → ℂ, ∀ m > n,
    offDiagonalTerm Δ V n m = jet n (fun r : ℝ => H r) * coeff (-Δ) m +
      ∑ q ∈ s n, ∑ k ∈ band q, c q k * coeff ((q + (k : ℝ))/2 - Δ) m

variable {Δ : ℝ} {s : ℕ → Finset ℝ} {V : ℂ → ℂ → ℂ} {H : ℂ → ℂ}

/-- First recover the highest angular term in every degree. -/
theorem Resolution.top (h : Resolution Δ s V H)
    (he : ∀ θ, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), V ((r : ℂ)*wave 1 θ) ((r : ℂ)*wave 1 θ) = 0)
    (m : ℕ) : topJet m H = 0 := by
  have hz (θ : ℝ) :
      radialCoefficient m (fun r => power (2*Δ) r * V ((r : ℂ)*wave 1 θ) ((r : ℂ)*wave 1 θ)) = 0 :=
    radial_eventually_zero ((he θ).mono fun r hr => by rw [hr,mul_zero]) _
  rw [← h.diagonal, diagonalTerm, funext hz]
  exact map_zero _

/-- Then vary m at fixed n. The coefficients of all the non-vacuum
channels are independent of m, so a finite difference calculation suffices. -/
theorem Resolution.trace (h : Resolution Δ s V H) (hΔ : 0 < Δ)
    (he : ∀ m, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), topJet m (shifted V r) = 0)
    (n : ℕ) : jet n (fun r : ℝ => H r) = 0 := by
  obtain ⟨c,hc⟩ := h.offDiagonal n
  refine vacuum_coefficient ((s n).sigma band) hΔ (fun i => i.1) (fun i => i.2)
    (fun _ hi => mem_band.mp (Finset.mem_sigma.mp hi).2) (fun i => c i.1 i.2) _ ?_
  filter_upwards [eventually_gt_atTop n] with m hm
  rw [Finset.sum_sigma, ← hc m hm]
  exact radial_eventually_zero ((he m).mono fun r hr => by rw [hr,mul_zero]) _

end StressTensor.Separation
end
