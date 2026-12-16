module

public import UniqueCFT.Lattice.Reserve.Separated
public import UniqueCFT.Lattice.Reserve.Germ

/-!
# Separated planar observations

Two planar sets at positive distance have disjoint bulk neighborhoods
at a common depth. Their complete local fields enjoy the same two-sided
probability comparison, hence so do both types of planar germ.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Set MeasureTheory Metric Bornology QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {U V : Set ℂ}

theorem germNeighborhood_bounded (hU : IsBounded U) (j : ℕ) :
    IsBounded (germNeighborhood U j) := by
  unfold germNeighborhood
  apply IsBounded.thickening
  obtain ⟨M, hm⟩ := hU.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzero : planeLift 0 = 0 := by
    ext i
    fin_cases i <;> simp [planeLift]
  have h := (Reserve.lift_dist z 0).1
  rw [hzero, dist_zero_right, dist_zero_right] at h
  exact h.trans (hm z hz)

theorem germNeighborhood_gap {d : ℝ} (hd : 0 < d)
    (h : ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) :
    ∃ j : ℕ, ∀ x ∈ germNeighborhood U j, ∀ y ∈ germNeighborhood V j,
      d / 4 ≤ dist x y := by
  obtain ⟨j, hj⟩ := (germWidth_tendsto.eventually_le_const
    (show 0 < d / 8 by positivity)).exists
  refine ⟨j, ?_⟩
  intro x hx y hy
  obtain ⟨_, ⟨u, hu, rfl⟩, hx'⟩ := mem_thickening_iff.mp hx
  obtain ⟨_, ⟨v, hv, rfl⟩, hy'⟩ := mem_thickening_iff.mp hy
  have he := (h u hu v hv).trans (Reserve.lift_dist u v).2
  have ht := dist_triangle (planeLift u) x (planeLift v)
  rw [dist_comm _ x] at ht
  linarith only [hj, hx', hy', he, ht, dist_triangle x y (planeLift v)]

theorem exists_separated_neighborhoods (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hU : IsBounded U) (hsep : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) :
    ∃ k : ℕ, Disjoint (germNeighborhood U k) (germNeighborhood V k) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ s t, MeasurableSet[localField (germNeighborhood U k)] s →
        MeasurableSet[localField (germNeighborhood V k)] t →
        (μ.toMeasure.real s * μ.toMeasure.real t ≤ C * μ.toMeasure.real (s ∩ t)) ∧
        (μ.toMeasure.real (s ∩ t) ≤ C * (μ.toMeasure.real s * μ.toMeasure.real t)) := by
  obtain ⟨d, hd, hs⟩ := hsep
  obtain ⟨k, hk⟩ := germNeighborhood_gap hd hs
  have hp : 0 < d / 4 := by positivity
  refine ⟨k, Set.disjoint_left.mpr ?_, exists_separated_events hμ
    (germNeighborhood_bounded hU k) ⟨d / 4, hp, hk⟩⟩
  intro x hx hy
  exact hp.not_ge ((hk x hx x hy).trans_eq (dist_self _))

theorem exists_separated_germs (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hU : IsBounded U) (hsep : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s t, MeasurableSet[planeGerm U] s → MeasurableSet[planeGerm V] t →
      (μ.toMeasure.real s * μ.toMeasure.real t ≤ C * μ.toMeasure.real (s ∩ t)) ∧
      (μ.toMeasure.real (s ∩ t) ≤ C * (μ.toMeasure.real s * μ.toMeasure.real t)) := by
  obtain ⟨k, _, C, hC, h⟩ := exists_separated_neighborhoods hμ hU hsep
  exact ⟨C, hC, fun s t hs ht => h s t
    (MeasurableSpace.measurableSet_iInf.mp hs k) (MeasurableSpace.measurableSet_iInf.mp ht k)⟩

end UniqueCFT.Coupling

end
