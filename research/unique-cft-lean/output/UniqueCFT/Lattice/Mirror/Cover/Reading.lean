module

public import UniqueCFT.Lattice.Mirror.Cover.Spin
public import UniqueCFT.Lattice.Mirror.Cover.Normalize
public import UniqueCFT.Lattice.Mixing.Moment
import UniqueCFT.Lattice.Mirror.Patch

/-! Single mirror differences under the normalized finite-volume Gibbs
law. The conversion to and from the fair-spin averages uses the same
partition function for both observables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror.Cover

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack IsingI.BoxHit RandomCurrent Mixing Filter

variable {N r t : ℕ} {ν : CriticalState} {i : Fin 3} {x : ↥(box N)}
variable {H : (↥(box N) → Bool) → ℝ}

def spinDifference (i : Fin 3) (x : ↥(box N)) (σ : ↥(box N) → Bool) : ℝ :=
  DSS.sgn (σ x) - DSS.sgn (σ ((foldedBox N i).flip x))

theorem spinDifference_local (hr : 0 < r) (hx : x.val = Pi.single i 1) :
    SpinLocal (inside (box N) 0 r) (spinDifference i x) := by
  have h₁ := (mem_upperShell.mp (axial_mem_upperShell hx)).1
  have hx' : x ∈ inside (box N) 0 r := by simp only [Mixing.mem_inside, sub_zero, h₁]; omega
  have hy : (foldedBox N i).flip x ∈ inside (box N) 0 r := by
    simp only [Mixing.mem_inside, sub_zero, foldedBox_flip_val, mirror_radius, h₁]
    omega
  intro σ τ he
  rw [spinDifference, spinDifference, he _ hx', he _ hy]

theorem local_outside (hH : OnShell t H) : SpinLocal (outside (box N) 0 t) H := by
  intro σ τ he
  apply hH
  intro y hy
  exact he y (mem_outside.mpr (by rw [sub_zero, hy]))

theorem on_shell (hH : SpinLocal (surface (box N) 0 t) H) : OnShell t H := by
  intro σ τ he
  apply hH
  intro y hy
  exact he y (by simpa only [sub_zero] using (mem_surface.mp hy).symm)

theorem spinDifference_trivial (i : Fin 3) (x : ↥(box N)) (H : (↥(box N) → Bool) → ℝ) :
    |DSS.average (coupling (graph (box N))) 0 (fun σ => spinDifference i x σ * H σ)| ≤
      2 * DSS.average (coupling (graph (box N))) 0 (fun σ => |H σ|) := by
  refine (abs_average_le _ _ _).trans ?_
  unfold DSS.average
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (DSS.part_pos _ _).le
  refine Finset.sum_le_sum fun σ _ => ?_
  have hd : |spinDifference i x σ| ≤ 2 := by
    unfold spinDifference
    cases σ x <;> cases σ ((foldedBox N i).flip x) <;> norm_num [DSS.sgn]
  dsimp only
  rw [abs_mul, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    (DSS.mass_pos _ _ _).le

/-- The free-volume estimate for all bounded shell observables at once. -/
theorem exists_bounded_reading (ν : CriticalState) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℕ, 2 ≤ t → ∀ i : Fin 3,
      ∀ᶠ N : ℕ in atTop, ∀ x : ↥(box N), x.val = Pi.single i 1 →
        ∀ H : (↥(box N) → Bool) → ℝ, (∀ σ, |H σ| ≤ 1) → OnShell t H →
        |DSS.average (coupling (graph (box N))) 0 (fun σ => spinDifference i x σ * H σ)| ≤
          D * Real.sqrt (density ν t) / (t : ℝ) := by
  obtain ⟨M, C, _, hC, hb⟩ := exists_patch_bound ν
  obtain ⟨D, hD, hd⟩ := exists_single_odd_shell ν hC hb
  refine ⟨D, hD, ?_⟩
  intro t ht i
  filter_upwards [hd t ht i] with N hN
  intro x hx H hh hh'
  have h := hN x hx H hh hh'
  rw [spinAvg_eq_average_univ, FoldedGraph.vacuum, foldedBox_full, abs_mul,
    abs_of_pos (Graph.Z_pos _ _)] at h
  exact le_of_mul_le_mul_left h (Graph.Z_pos _ _)

/-- Return to the unnormalized convention used by the boundary coupling. -/
theorem singleBoundary_of_average {C : ℝ}
    (h : ∀ i : Fin 3, ∀ᶠ N : ℕ in atTop, ∀ x : ↥(box N), x.val = Pi.single i 1 →
      ∀ H : (↥(box N) → Bool) → ℝ, OnShell t H →
        |DSS.average (coupling (graph (box N))) 0 (fun σ => spinDifference i x σ * H σ)| ≤
          C * Real.sqrt (density ν t) / (t : ℝ) *
            DSS.average (coupling (graph (box N))) 0 (fun σ => |H σ|)) :
    SingleBoundary ν C t := by
  intro i
  filter_upwards [h i] with N hN
  intro x hx H hH
  rw [spinAvg_eq_average_univ, spinAvg_eq_average_univ, abs_mul, abs_of_pos (Graph.Z_pos _ _),
    mul_left_comm (C * _ / _)]
  exact mul_le_mul_of_nonneg_left (hN x hx H hH) (Graph.Z_pos _ _).le

end UniqueCFT.Mirror.Cover
end
