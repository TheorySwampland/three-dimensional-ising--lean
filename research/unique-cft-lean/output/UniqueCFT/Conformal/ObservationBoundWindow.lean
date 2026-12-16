module

public import UniqueCFT.Conformal.ObservationBoundLayer
public import UniqueCFT.Analysis.ObservationScaleBound

/-! Uniform geometric admissibility of the concrete observation experiment.
The small time threshold for the transported test is independent of N, M,
and L. The remainder of the domain only requires h L ≤ 1/8. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling Tiling
open scoped Topology

variable {r L h Δ : ℝ} {f : RealTest}

theorem timeParameter_sq (t : ℝ) : sqLength (timeParameter t) = t ^ 2 := by
  rw [timeParameter, sqLength_smul]
  simp [sqLength]

private theorem signedStep_abs (h : ℝ) (j : Fin 3) : |signedStep h j| ≤ |h| := by
  fin_cases j <;> simp [signedStep]

/-- The whole transformed observation is in the cube of radius 3L.
This gives one common finite set of microscopic sites for the three signs. -/
theorem mapped_cube (hL : 0 < L) (hsmall : |h| * L ≤ 1/8)
    (j : Fin 3) (x : Point 2) (hx : x ∈ Metric.closedBall (0 : Point 2) L) :
    0 < specialDenom (timeParameter (signedStep h j)) x ∧
      ‖specialMap (timeParameter (signedStep h j)) x‖ ≤ 3 * L := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hsq := sqLength_le_three (z := x) (L := L) fun i => (norm_le_pi_norm x i).trans hx
  have hb := specialDenom_lower (abs_nonneg (signedStep h j)) hL.le
    ((mul_le_mul_of_nonneg_right (signedStep_abs h j) hL.le).trans hsmall)
    ((timeParameter_sq _).trans (sq_abs _).symm) hsq
  have hp : 0 < specialDenom (timeParameter (signedStep h j)) x := by linarith
  refine ⟨hp, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (coord_sq_le _ i).trans ?_
  rw [sqLength_specialMap hp]
  calc
    _ ≤ 3 * L ^ 2 / (1/2) := div_le_div₀ (by positivity) hsq (by norm_num) hb
    _ ≤ (3 * L) ^ 2 := by nlinarith [sq_nonneg L]

theorem regularObservation_cube (hL : 0 < L) (hr : r ≤ L)
    (hp : RegularStep Δ f r h) (hn : RegularStep Δ f r (-h)) (hsmall : |h| * L ≤ 1/8) :
    RegularObservation (Metric.closedBall 0 L) Δ f (3 * L) h := by
  have hr' : r ≤ 3 * L := by linarith
  exact ⟨by positivity,
    ⟨fun x hx => (hp.inside x hx).trans hr', hp.transfer⟩,
    ⟨fun x hx => (hn.inside x hx).trans hr', hn.transfer⟩,
    fun j x hx => (mapped_cube hL hsmall j x hx).1,
    fun j x hx => (mapped_cube hL hsmall j x hx).2⟩

theorem uniform_regularObservation (Δ : ℝ) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∃ A ε : ℝ, 0 < ε ∧ ∀ s : Scale, A ≤ s.L → s.h < ε → s.N * s.L * s.h < ε →
      RegularObservation (Metric.closedBall 0 s.L) Δ f (3 * s.L) s.h := by
  obtain ⟨A, _, ha⟩ := eventually_regularStep Δ hf
  obtain ⟨d, hd, hreg⟩ := Metric.eventually_nhds_iff.mp ha
  refine ⟨A, min d (1/8), by positivity, ?_⟩
  intro s hL hh hn
  have ht : dist s.h 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_pos s.hh]
    exact (lt_min_iff.mp hh).1
  obtain ⟨hp, hm⟩ := hreg ht
  apply regularObservation_cube s.L_pos hL hp hm
  rw [abs_of_pos s.hh, mul_comm]
  refine le_trans ?_ (lt_min_iff.mp hn).2.le
  rw [mul_assoc]
  exact le_mul_of_one_le_left (mul_pos s.L_pos s.hh).le s.hN

/-- A lattice realization of the dyadic macroscopic scale. The same site
set and microscopic sequence serve all signs, including zero, and every
site selected here has all three coordinates even. -/
structure AlignedGrid (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (Δ : ℝ) (f : RealTest) (s : Scale) where
  N : ℕ
  M : ℕ
  K : ℕ
  mesh : s.N = N
  width : s.M = M
  radius : layerRadius K = s.L
  m : ℕ → ℕ
  positive : ∀ n, 0 < m n
  divisible : ∀ n, 4 * N ∣ m n
  large : Tendsto m atTop atTop
  limit : IsSubsequentialScalingLimit ν p (fun n => (m n : ℝ)⁻¹) μ
  sites : ℕ → Finset Site
  cover : ∀ n, (evenGrid (positive n)).Cover (3 * s.L) (sites n)
  even : ∀ n, ∀ z ∈ sites n, ∀ i, Even (z i)
  regular : RegularObservation (Metric.closedBall 0 s.L) Δ f (3 * s.L) s.h
  core : ∀ x, f x ≠ 0 → layerDose N K Δ x = s.N ^ (3/2 - Δ)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}

/-- The geometric portion of the observation problem holds on every
sufficiently large dyadic window of the prescribed regime. -/
theorem exists_alignedGrid (hμ : IsSubsequentialScalingLimit ν p a μ)
    (Δ : ℝ) (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hs : ∀ y ∈ tsupport (f : Point 2 → ℝ), sqLength y < (1/8 : ℝ)^2) :
    ∃ A ε : ℝ, 0 < ε ∧ ∀ s : Scale, Observation.Window s.N s.M s.L s.h →
      A ≤ s.L → s.h < ε → s.N * s.L * s.h < ε → Nonempty (AlignedGrid ν p μ Δ f s) := by
  obtain ⟨A, ε, hε, hreg⟩ := uniform_regularObservation Δ hf
  refine ⟨A, ε, hε, ?_⟩
  intro s w hL hh hn
  obtain ⟨i, hi⟩ := w.dyadicN
  obtain ⟨j, hj⟩ := w.dyadicM
  obtain ⟨K, hK⟩ := w.dyadicL
  let N : ℕ := 2 ^ i
  let M : ℕ := 2 ^ j
  have hN : s.N = (N : ℝ) := by simp [N, hi]
  have hM : s.M = (M : ℝ) := by simp [M, hj]
  have hpos : 0 < N := by unfold N; positivity
  obtain ⟨m, hm, hd, ht, hlim⟩ := aligned_mesh (ν := ν) hμ (show 0 < 4 * N by positivity)
  choose S hS he using fun n => evenGrid_exists_cover (hm n) (3 * s.L)
  exact ⟨⟨N, M, K, hN, hM, hK.symm, m, hm, hd, ht, hlim, S, hS, he, hreg s hL hh hn,
    fun x hx => (layerDose_test N K Δ hs x hx).trans (by rw [hN])⟩⟩

end UniqueCFT.Observation.Spin
end
