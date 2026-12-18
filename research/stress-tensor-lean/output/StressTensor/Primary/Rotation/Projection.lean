module

public import StressTensor.Primary.Rotation.Mode
public import StressTensor.Primary.Rotation.Gain
public import StressTensor.Local.Support.Domain

/-! Restricting a score mode to a moving box agrees exactly with
zero extension of that mode to the larger observation. Both tangents
use the underlying critical configuration including its full stencil. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local StressTensor.Affine UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ γ r : ℝ} {M : ℕ} {f : RealTest} {A : Tensor}

def law (ν : CriticalState) (s : ℕ) (D : Finset Site) :=
  density (prior ν D) (signal D (strength ν s))

def response (ν : CriticalState) (A : Tensor) (γ : ℝ) (s : ℕ) (D : Finset Site) :=
  Affine.score ν D (strength ν s) (velocity A 0) (fun _ => γ)

theorem law_bound (ν : CriticalState) (M : ℕ) :
    ∃ B > 0, ∀ (s : ℕ), 0 < s → ∀ (D : Finset Site), D ⊆ Grid.Box s M →
      L2Bound (stdGaussian (Space D)) (law ν s D) B := by
  obtain ⟨K,_,hk⟩ := Amplified.density_bound ν one_pos 1
  let r := 2*(M:ℝ)+1
  have hr : 1 ≤ r := le_add_of_nonneg_left (by positivity)
  refine ⟨Real.sqrt (Real.exp (K*r^6)), by positivity, ?_⟩
  intro s hs D hD
  have hcard : (D.card:ℝ) ≤ r^3 * s^3 :=
    (Nat.cast_le.mpr (Finset.card_le_card hD)).trans (Grid.volume_bound hs M)
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hx := hk s r h₁ hr D (strength ν s) hcard (fun i _ => dose ν hs i)
  simp only [one_smul] at hx
  apply L2Bound.of_integral_le (memLp_two_iff_integrable_sq
    (continuous_density _ _).aestronglyMeasurable |>.mpr (integrable_density_sq _ _))
    (Real.sqrt_nonneg _)
  simpa only [Real.rpow_two,Real.sq_sqrt (Real.exp_pos _).le] using hx.integral_le

theorem extend {D T : Finset Site} (hD : D ⊆ T) (ν : CriticalState) (b : Site → ℝ)
    (u : Site → Point 2) (g : Site → ℝ) (v : Space D) (a : ℝ) :
    mode (reportLaw (prior ν D) (signal D b)) (Affine.score ν D b u g) a v =
      mode (reportLaw (prior ν T) (signal T b)) (Affine.score ν T b u g) a (embed hD v) := by
  have hs (σ : SpinConfiguration) :
      readProjection (embed hD) (rawSignal T b σ) = rawSignal D b σ := by
    rw [embed_read]
    rfl
  have hv (σ : SpinConfiguration) :
      readProjection (embed hD) (rawDirection T b u g σ) = rawDirection D b u g σ := by
    rw [embed_read]
    rfl
  rw [mode,mode,Fourier.affine_phase,Fourier.affine_phase]
  simp only [LinearIsometry.norm_map,← readProjection_inner_right,hs,hv]

variable {s : ℕ → ℕ} {D : ℕ → Finset Site}

theorem sample_zero (h : IsMagneticCFTLimit ν z μ R Δ) (hA : Silent Δ A γ)
    (hs : Tendsto s atTop atTop) (hD : ∀ n, D n ⊆ Grid.Box (s n) M)
    (hr : r ≤ (M:ℝ)) (hd : Support.Fits s D r)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {x | ‖x‖ < r}) (a : ℝ) :
    Tendsto (fun n => mode (densityMeasure (stdGaussian (Space (D n))) (law ν (s n) (D n)))
      (response ν A γ (s n) (D n)) a (Support.sample (s n) (D n) f)) atTop (𝓝 0) := by
  have hu : tsupport (f : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)} :=
    fun _ hx => (hf hx).trans_le hr
  refine ((mode_zero h hA hu a).comp hs).congr' ?_
  filter_upwards [hd.embed_sample hD hf] with n hn
  rw [Function.comp_apply,← hn]
  exact (extend (hD n) ν _ _ _ _ _).symm

theorem projected_zero (h : IsMagneticCFTLimit ν z μ R Δ) (hA : Silent Δ A γ)
    (hs : Tendsto s atTop atTop) (hD : ∀ n, D n ⊆ Grid.Box (s n) M)
    (hM : 0 < M) (hr : r ≤ (M:ℝ)) (hd : Support.Fits s D r)
    (v : ∀ n, Space (D n)) (a : ℝ)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ f : RealTest, tsupport (f : Point 2 → ℝ) ⊆ {x | ‖x‖ < r} ∧
      ∀ᶠ n in atTop, dist (v n) (Support.sample (s n) (D n) f) ≤ ε) :
    Tendsto (fun n => mode (densityMeasure (stdGaussian (Space (D n))) (law ν (s n) (D n)))
      (response ν A γ (s n) (D n)) a (v n)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := law_bound ν M
  obtain ⟨C,hC,hc⟩ := both ν hM A γ
  let I := {f : RealTest // tsupport (f : Point 2 → ℝ) ⊆ {x | ‖x‖ < r}}
  refine mode_zero_of_samples (I := I) (fun f n => Support.sample (s n) (D n) f.val)
    a hC.le hB.le ?_ (fun f => sample_zero h hA hs hD hr hd f.property a) ?_
  · filter_upwards [hs.eventually hc,hs.eventually (eventually_gt_atTop 0)] with n hn hp
    exact ⟨isDensity _ _ (prior_nonneg ν _) (prior_total ν _),hb _ hp _ (hD n),
      (hn _ (hD n)).2⟩
  intro ε hε
  obtain ⟨f,hf,he⟩ := hv ε hε
  exact ⟨⟨f,hf⟩,he⟩

end StressTensor.Primary.Rotation
end
