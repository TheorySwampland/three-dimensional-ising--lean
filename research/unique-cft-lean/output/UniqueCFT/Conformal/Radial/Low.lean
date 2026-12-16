module

public import UniqueCFT.Conformal.Radial.Average
public import UniqueCFT.Conformal.Radial.PacketPower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The volume approximation to a packet, including the case where
its index is outside the finite square-root cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.LocalFunctional.Averages

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Rigidity.Quadrature

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r ρ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    {h : LocalFunctional μ F ρ} {M : LowModes hs} (A : h.Averages hμ M r)
    {N m : ℕ}

def volume (N m : ℕ) (w : Space μ) : F :=
  ∑ d ∈ M.levels, (N:ℝ)^(3-d) • ((packetRadius m)^d • A.value d w)

def cost : ℝ := ∑ d ∈ M.levels, A.C d

theorem cost_nonneg : 0 ≤ A.cost := Finset.sum_nonneg A.positive

theorem low (hN : 0 < N) (m : ℕ) (w : Space μ) :
    ‖(∑ d ∈ M.levels, (packetRadius m/N)^d •
        ∑ i : Fin 3 → Fin N, h.profile hμ hs d r (M.part d w) (node i)) -
      A.volume N m w‖ ≤ A.cost * (packetRadius m)^3 * ‖w‖ / (N:ℝ) := by
  have hp := packetRadius_pos m
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [volume,← Finset.sum_sub_distrib,cost,Finset.sum_mul,Finset.sum_mul,Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hc := A.positive d hd
  rw [smul_smul,← sample_factor hN,← smul_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul (sample_power hN (M.range d hd) m) (A.error d hd w N hN)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem omitted (hN : 0 < N) (hm : Nat.sqrt N ≤ m) (w : Space μ) :
    ‖A.volume N m w‖ ≤ A.cost * (packetRadius m)^8 * ‖w‖ := by
  have hp := packetRadius_pos m
  rw [volume,cost,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [smul_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul (omitted_power hN hm (M.range d hd)) (A.bound d hd w)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem coefficient {d : ℝ} (hd : d ∈ M.levels) (m : ℕ) (w : Space μ) :
    ‖(packetRadius m)^d • A.value d w‖ ≤ A.C d * ((packetRadius m)^8 * ‖w‖) := by
  have hp := packetRadius_pos m
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul ((packet_pow (M.range d hd).2 m).trans (packet_cube m)) (A.bound d hd w)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

end UniqueCFT.Radial.LocalFunctional.Averages
end
