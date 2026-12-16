module

public import UniqueCFT.Observation.Collision.Dyadic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Local costs in the derivative estimate

Each removed coordinate costs the square root of a three-dimensional
volume. A label kept in a small box instead gains the exponent `kappa γ`.
The factorizations below leave only positive powers of dyadic ratios.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision.Regime

variable (s : Regime)

/-- One active label separated at the outer scale. -/
def single : ℝ := s.l ^ (3 / 2 : ℝ) * s.l ^ (-1 - s.γ)

/-- The velocity difference cancels the inverse distance of the pair derivative. -/
def cancellation (i : ℕ) : ℝ :=
  s.l ^ (3 / 2 : ℝ) * (s.width i ^ (3 / 2 : ℝ) * s.width i ^ (-2 * s.γ))

/-- Two removed labels and no further label at a small distance. -/
def pair (i : ℕ) : ℝ :=
  s.l ^ (3 / 2 : ℝ) * (s.width i ^ (3 / 2 : ℝ) * s.width i ^ (-1 : ℝ)) *
    s.l ^ (-2 * s.γ)

/-- Two removed labels and two further labels retained at level `j`. -/
def crowdedPair (i j : ℕ) : ℝ :=
  s.l ^ (3 / 2 : ℝ) * (s.width i ^ (3 / 2 : ℝ) * s.width i ^ (-1 : ℝ)) *
    (s.width j ^ (-2 * s.γ) * (s.width j ^ kappa s.γ) ^ 2)

/-- One removed label and three further labels retained at level `i`. -/
def crowdedSingle (i : ℕ) : ℝ :=
  s.l ^ (3 / 2 : ℝ) * (s.width i ^ (-1 - s.γ) * (s.width i ^ kappa s.γ) ^ 3)

/-- Three removed labels separated from all others at the outer scale. -/
def triple (i j : ℕ) : ℝ :=
  s.l ^ (3 / 2 : ℝ) * (s.width i ^ (3 / 2 : ℝ) * s.width i ^ (-1 : ℝ)) *
    (s.width j ^ (3 / 2 : ℝ) * s.width j ^ (-2 * s.γ)) * s.l ^ (-s.γ)

/-- Three removed labels and one further label retained at level `k`. -/
def crowdedTriple (i j k : ℕ) : ℝ :=
  s.l ^ (3 / 2 : ℝ) * (s.width i ^ (3 / 2 : ℝ) * s.width i ^ (-1 : ℝ)) *
    (s.width j ^ (3 / 2 : ℝ) * s.width j ^ (-2 * s.γ)) *
    (s.width k ^ (-s.γ) * s.width k ^ kappa s.γ)

private theorem half_factor (i : ℕ) :
    s.width i ^ (3 / 2 : ℝ) * s.width i ^ (-1 : ℝ) =
      s.l ^ (1 / 2 : ℝ) * decay (1 / 2) i := by
  rw [← Real.rpow_add (s.width_pos i), s.width_rpow]
  norm_num

private theorem beta_factor (i : ℕ) :
    s.width i ^ (3 / 2 : ℝ) * s.width i ^ (-2 * s.γ) =
      s.l ^ beta s.γ * decay (beta s.γ) i := by
  rw [← Real.rpow_add (s.width_pos i), s.width_rpow]
  simp only [beta, neg_mul, sub_eq_add_neg]

theorem single_eq : s.single = s.target 1 := by
  rw [single, ← Real.rpow_add s.pos, target]
  congr 1
  unfold kappa
  norm_num
  ring

theorem cancellation_eq (i : ℕ) :
    s.cancellation i = s.target 2 * s.l * decay (beta s.γ) i := by
  rw [cancellation, s.beta_factor, ← mul_assoc, ← Real.rpow_add s.pos, target,
    ← Real.rpow_add_one s.pos.ne']
  congr 2
  unfold beta kappa
  norm_num
  ring

theorem pair_eq (i : ℕ) : s.pair i = s.target 2 * decay (1 / 2) i := by
  rw [pair, s.half_factor, ← mul_assoc, mul_right_comm, ← Real.rpow_add s.pos,
    ← Real.rpow_add s.pos, target]
  congr 2
  unfold kappa
  norm_num
  ring

theorem crowdedPair_eq (i j : ℕ) :
    s.crowdedPair i j = s.target 4 * decay (1 / 2) i * decay (2 * beta s.γ) j := by
  have he : -2 * s.γ + kappa s.γ * (↑(2 : ℕ) : ℝ) = 2 * beta s.γ := by
    unfold kappa beta
    norm_num
    ring
  rw [crowdedPair, s.half_factor, ← Real.rpow_mul_natCast (s.width_pos j).le,
    ← Real.rpow_add (s.width_pos j), he, s.width_rpow j, ← mul_assoc, ← mul_assoc,
    mul_right_comm _ (decay (1 / 2) i), ← Real.rpow_add s.pos, ← Real.rpow_add s.pos, target]
  congr 3
  unfold beta kappa
  norm_num
  ring

theorem crowdedSingle_eq (i : ℕ) :
    s.crowdedSingle i = s.target 4 * decay (1 / 2 + 2 * beta s.γ) i := by
  have he : -1 - s.γ + kappa s.γ * (↑(3 : ℕ) : ℝ) = 1 / 2 + 2 * beta s.γ := by
    unfold kappa beta
    norm_num
    ring
  rw [crowdedSingle, ← Real.rpow_mul_natCast (s.width_pos i).le,
    ← Real.rpow_add (s.width_pos i), he, s.width_rpow, ← mul_assoc, ← Real.rpow_add s.pos, target]
  congr 2
  unfold beta kappa
  norm_num
  ring

theorem triple_eq (i j : ℕ) :
    s.triple i j = s.target 3 * decay (1 / 2) i * decay (beta s.γ) j := by
  rw [triple, s.half_factor, s.beta_factor]
  have he : s.l ^ (3 / 2 : ℝ) * s.l ^ (1 / 2 : ℝ) * s.l ^ beta s.γ *
      s.l ^ (-s.γ) = s.target 3 := by
    rw [← Real.rpow_add s.pos, ← Real.rpow_add s.pos, ← Real.rpow_add s.pos, target]
    congr 1
    unfold beta kappa
    norm_num
    ring
  rw [← he]
  ring

theorem crowdedTriple_eq (i j k : ℕ) :
    s.crowdedTriple i j k =
      s.target 4 * decay (1 / 2) i * decay (beta s.γ) j * decay (beta s.γ) k := by
  have hk : -s.γ + kappa s.γ = beta s.γ := by unfold kappa beta; ring
  rw [crowdedTriple, s.half_factor, s.beta_factor, ← Real.rpow_add (s.width_pos k),
    hk, s.width_rpow k]
  have he : s.l ^ (3 / 2 : ℝ) * s.l ^ (1 / 2 : ℝ) * s.l ^ beta s.γ *
      s.l ^ beta s.γ = s.target 4 := by
    rw [← Real.rpow_add s.pos, ← Real.rpow_add s.pos, ← Real.rpow_add s.pos, target]
    congr 1
    unfold beta kappa
    norm_num
    ring
  rw [← he]
  ring

end UniqueCFT.Observation.Collision.Regime
end
