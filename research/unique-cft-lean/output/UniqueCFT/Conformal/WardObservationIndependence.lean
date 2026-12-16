module

public import UniqueCFT.Conformal.WardObservationSupport

/-! Independence of the reference test and a local observable follows
from a support condition on the test vector. A single replacement of the
white noise suffices even for a difference of two cosines. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (e : G.Report) {n : ℕ} {S : Set (Point 2)}

/-- Dependence on the first noise only through its restriction to S.
No restriction is imposed on use of the second, auxiliary noise. -/
def LocalNoise (hs : StableMask (e.family n).span S) (U : e.Sample n → ℝ) : Prop :=
  ∀ σ, Measurable (fun w => U (σ, w)) ∧
    ∀ x y z, U (σ, hs.select x y, z) = U (σ, x, z)

theorem indep_reference (hs : StableMask (e.family n).span S)
    (hf : ∀ x ∈ S, f x = 0) {U : e.Sample n → ℝ} (hU : e.LocalNoise hs U)
    (σ : SpinConfiguration) :
    IndepFun (fun w => U (σ, w))
      (fun w => Real.cos (e.readout n (e.observation n 0 (σ, w)))) (e.noiseMeasure n) := by
  have hz : ∀ᵐ x ∂volume, x ∈ S → (e.test n).val x = 0 := by
    filter_upwards [e.testVector n] with x hx h
    exact hx.trans (by simp [testProfile, hf x h])
  let v := e.signal n 0 (pattern (G.sites n) σ)
  exact hs.indepFun_select (F := fun y => Real.cos ⟪e.test n, v + y⟫)
    (hU σ).1 (by fun_prop) (hU σ).2 (fun a b => by
      rw [inner_add_right, hs.inner_select_right hz, inner_add_right])

/-- The larger truncation is also zero on the support of the local input. -/
theorem indep_shell (h : e.ContainsTruncations)
    (hs : StableMask (e.family n).span S) (z : ↥(grid G.N G.K)) {u : ℝ}
    (hu : s.TestRadius u) (hu1 : u ≤ 1) (hsub : S ⊆ Metric.closedBall (gridCenter G.N z) u)
    {U : e.Sample n → ℝ} (hU : e.LocalNoise hs U) (σ : SpinConfiguration) :
    IndepFun (fun w => U (σ, w))
      (fun w => Real.cos (e.outsideReadout h n z u (σ, w)) -
        Real.cos (e.outsideReadout h n z (2 * u) (σ, w))) (e.noiseMeasure n) := by
  have hz (t : ℝ) (ht : s.TestRadius t) (hut : u ≤ t) :
      ∀ᵐ x ∂volume, x ∈ S → (e.outside h n z t).val x = 0 := by
    filter_upwards [e.outside_vector h n z ht] with x hx hmem
    have hb := Metric.closedBall_subset_closedBall hut (hsub hmem)
    exact hx.trans (by simp [outsideTest, hb])
  let v := e.signal n 0 (pattern (G.sites n) σ)
  exact hs.indepFun_select (F := fun y => Real.cos ⟪e.outside h n z u, v + y⟫ -
      Real.cos ⟪e.outside h n z (2 * u), v + y⟫)
    (hU σ).1 (by fun_prop) (hU σ).2 (fun a b => by
      simp only [inner_add_right, hs.inner_select_right (hz u hu le_rfl),
        hs.inner_select_right (hz (2 * u) (hu.double hu1) (by linarith [hu.pos]))])

/-- The outer test is central, while the local observation is supported
on the cell window. Their supports are disjoint at every listed layer. -/
theorem zero_on_outer (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2)
    (hthin : 2 * s.ratio < 1) (z : ↥(grid G.N G.K)) (hz : 0 < z.val.1) :
    ∀ x ∈ Tiling.Window (Tiling.width G.N z.val.1) G.M z.val.2, f x = 0 := by
  intro x hx
  by_contra hn
  rw [window_eq_closedBall G.mesh G.width z.val, Metric.mem_closedBall] at hx
  have hd := layerRadius_one_le (z.val.1 - 1)
  have hl := gridCenter_outer G.N_pos z hz
  have ht := dist_triangle (0 : Point 2) x (gridCenter G.N z)
  rw [dist_zero_left, dist_zero_left] at ht
  linarith only [hd, hl, ht, hx, hf x hn,
    mul_lt_mul_of_pos_left hthin (zero_lt_one.trans_le hd)]

theorem zero_on_boundary (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2)
    (hM : 4 * G.M ≤ G.N) (hL : 1 < s.L) :
    ∀ x ∈ (gridMask G.N G.M G.K).region ∅, f x = 0 := by
  rw [Mask.region_empty]
  intro x hx
  by_contra hn
  have he := le_norm_of_notMem_cube (gridMask_boundary_subset G.N_pos hM G.K hx).2
  rw [← G.radius] at hL
  unfold layerRadius at hL
  linarith only [he, hf x hn, hL]

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
