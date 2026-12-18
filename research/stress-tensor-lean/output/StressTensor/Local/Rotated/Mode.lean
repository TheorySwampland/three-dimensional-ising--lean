module

public import StressTensor.Local.Rotated.Approx
public import StressTensor.Local.RotatedMode.Sample
public import StressTensor.Local.Physical

/-! A smooth mode and its reflected pullback have the same limiting
response. Uniform score estimates and joint approximation extend
this equality to every vector of the physical Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Rotated

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Radial UniqueCFT.Observation
open StressTensor.Affine (strength prior signal velocity)
open Grid (siteLift Physical)
open scoped Topology

def Together (x y : ℕ → ℝ) : Prop :=
  ∃ l : ℝ, Tendsto x atTop (𝓝 l) ∧ Tendsto y atTop (𝓝 l)

theorem together_of_approx {x y : ℕ → ℝ} (hx : ∃ l : ℝ, Tendsto x atTop (𝓝 l))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ u v : ℕ → ℝ, Together u v ∧
      ∀ᶠ n in atTop, dist (x n) (u n) ≤ ε ∧ dist (y n) (v n) ≤ ε) :
    Together x y := by
  obtain ⟨l,hl⟩ := hx
  refine ⟨l,hl,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have ht : 0 < ε/5 := by positivity
  obtain ⟨u,v,⟨k,hu,hv⟩,hb⟩ := ha (ε/5) ht
  filter_upwards [hb, Metric.tendsto_nhds.mp hu _ ht,
    Metric.tendsto_nhds.mp hv _ ht, Metric.tendsto_nhds.mp hl _ ht] with n hn h₁ h₂ h₃
  have h₄ := dist_triangle (v n) k (u n)
  have h₅ := dist_triangle (y n) (v n) (u n)
  have h₆ := dist_triangle (y n) (u n) (x n)
  rw [dist_comm k] at h₄
  rw [dist_comm (u n) (x n)] at h₆
  linarith only [hn,h₁,h₂,h₃,h₄,h₅,h₆,dist_triangle (y n) (x n) l]

theorem norm_together (u : Point 2) (M : ℕ) (v : Physical) :
    Together (fun s => ‖project (siteLift s M) v‖)
      (fun s => ‖project (sensor u M s) v‖) := by
  apply together_of_approx ⟨_,Support.fixed_norm_limit M v⟩
  intro ε he
  obtain ⟨φ,hφ,hb⟩ := paired u M v ε he
  have h₁ : Tendsto (fun s => ‖Fourier.sample s M φ‖) atTop (𝓝 ‖φ.toLp 2 volume‖) := by
    simpa only [LinearIsometry.norm_map] using (Fourier.lift_tendsto hφ).norm
  have h₂ : Tendsto (fun s => ‖Support.sample s (inner u M s) ((mirror u).pull φ)‖)
      atTop (𝓝 ‖φ.toLp 2 volume‖) := by
    simpa only [LinearIsometry.norm_map] using (lift_sample u hφ).norm
  refine ⟨_,_,⟨_,h₁,h₂⟩,hb.mono fun s h => ?_⟩
  rw [dist_eq_norm] at h
  exact ⟨(dist_norm_norm_le _ _).trans h.1,
    (dist_norm_norm_le _ _).trans (by rw [← dist_eq_norm]; exact h.2)⟩

def orientedMode (ν : CriticalState) (u : Point 2) (A : Tensor) (M s : ℕ)
    (a : ℝ) (w : Affine.Space (inner u M s)) :=
  let D := inner u M s
  mode (reportLaw (prior ν D) (signal D (strength ν s)))
    (Affine.score ν D (strength ν s) (velocity (transform (householder u) A) 0) 0) a w

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} {M : ℕ}

theorem mode_together (h : IsMagneticCFTLimit ν z μ W Δ) (hM : 0 < M)
    (u : Point 2) (A : Tensor) (a : ℝ) (v : Physical) :
    Together (fun s => mode (model ν M s) (tangent ν M A 0 s) a (project (siteLift s M) v))
      (fun s => orientedMode ν u A M s a (project (sensor u M s) v)) := by
  obtain ⟨B,hB,hb⟩ := full_l2 ν M
  obtain ⟨C,hC,hc⟩ := true_control ν hM A
  obtain ⟨B',hB',hb'⟩ := Primary.Rotation.law_bound ν (2*M)
  obtain ⟨C',hC',hc'⟩ := Primary.Rotation.both ν (by omega : 0 < 2*M)
    (transform (householder u) A) 0
  apply together_of_approx (physical_limit h hM (true_control ν hM A) v a).2
  intro ε he
  have small (p q : ℝ) :
      ∀ᶠ δ in 𝓝[>] (0:ℝ), p * Real.sqrt (q * (2*δ)) ≤ ε := by
    have ht : Tendsto (fun t : ℝ => p * Real.sqrt (q * (2*t))) (𝓝[>] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt] using
        (show Continuous (fun t : ℝ => p * Real.sqrt (q * (2*t))) from by fun_prop).continuousWithinAt
          (s := Set.Ioi (0:ℝ)) (x := 0)
    exact ht.eventually_le_const he
  obtain ⟨δ,hδ,h₁,h₂⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    ((small C B).and (small C' B'))).exists
  obtain ⟨φ,hφ,hp⟩ := paired u M v δ hδ
  obtain ⟨l,ho,hr⟩ := RotatedMode.sample_limit h u A a hφ
  refine ⟨_,_,⟨l,ho,hr⟩,?_⟩
  filter_upwards [hp,hb,hc,hc',eventually_gt_atTop 0] with s hd hbs hcs hcs' hs
  constructor
  · exact (mode_dist (full_density ν M s) hbs hcs a _ _).trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd.1 zero_le_two) hB.le)) hC.le).trans h₁)
  · have hi := inner_subset u s M
    exact (mode_dist (Mixture.isDensity _ _ (Affine.prior_nonneg ν _) (Affine.prior_total ν _))
      (hb' _ hs _ hi) (hcs' _ hi).2 a _ _).trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd.2 zero_le_two) hB'.le)) hC'.le).trans h₂)

end StressTensor.Local.Rotated
end
