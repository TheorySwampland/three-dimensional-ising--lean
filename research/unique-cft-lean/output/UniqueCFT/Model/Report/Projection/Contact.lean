module

public import UniqueCFT.Conformal.Radial.Ball
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith

/-! A small Euclidean ball can meet at most one report support.
The ball itself then lies in the larger permitted support of that
report. The radius is independent of the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {D R r : ℝ} {c : Point 2} {i j : Site}

theorem report_unique (h : dist (latticePoint 1 i) (latticePoint 1 j) < 1) : i = j := by
  rw [dist_eq_norm] at h
  funext k
  have hk := (norm_le_pi_norm (latticePoint 1 i - latticePoint 1 j) k).trans_lt h
  simp only [Pi.sub_apply,latticePoint,one_mul,Real.norm_eq_abs] at hk
  have he : |i k - j k| < (1:ℤ) := by exact_mod_cast hk
  obtain ⟨h₁,h₂⟩ := abs_lt.mp he
  omega

theorem contact_distance (h : ¬ Metric.ball (latticePoint 1 i) R ⊆ outsideAt c r) :
    dist c (latticePoint 1 i) < r + R := by
  obtain ⟨x,hx,hy⟩ := Set.not_subset.mp h
  have ht : radius (x-c) ≤ r := le_of_not_gt hy
  refine (dist_triangle c x _).trans_lt
    (add_lt_add_of_le_of_lt ?_ (Metric.mem_ball.mp hx))
  rw [dist_comm,dist_eq_norm]
  exact (norm_le_euclidean_radius _).trans ht

theorem report_contact (_hR : 0 < R) (hD : R < D) (hhalf : D < 1/2) :
    ∃ ρ > 0, ∀ c : Point 2, ∀ r : ℝ, 0 < r → r ≤ ρ →
      (∀ j : Site, Metric.ball (latticePoint 1 j) R ⊆ outsideAt c r) ∨
        ∃ i : Site, (∀ j, j ≠ i → Metric.ball (latticePoint 1 j) R ⊆ outsideAt c r) ∧
          insideAt c r ⊆ Metric.ball (latticePoint 1 i) D := by
  refine ⟨(D-R)/2,half_pos (sub_pos.mpr hD),fun c r _ hr => ?_⟩
  by_cases h : ∀ j : Site, Metric.ball (latticePoint 1 j) R ⊆ outsideAt c r
  · exact .inl h
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hc := contact_distance hi
  refine .inr ⟨i,fun j hj => ?_,?_⟩
  · by_contra hh
    apply hj
    apply report_unique
    refine (dist_triangle _ c _).trans_lt ?_
    rw [dist_comm _ c]
    linarith only [hr,hD,hhalf,hc,contact_distance hh]
  · intro x hx
    have hv : dist x c < r := by
      rw [dist_eq_norm]
      exact (norm_le_euclidean_radius _).trans_lt hx
    exact Metric.mem_ball.mpr ((dist_triangle _ c _).trans_lt (by linarith only [hr,hc,hv]))

end UniqueCFT.Radial
end
