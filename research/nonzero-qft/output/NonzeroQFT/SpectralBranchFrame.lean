module

public import NonzeroQFT.SpectralBranchYukawa
public import NonzeroQFT.SpectralBranchFourierYukawa
public import NonzeroQFT.SpectralPacketFrameFourier
import Mathlib.MeasureTheory.Integral.Prod

/-! The one-normal Fourier descriptions in different orthonormal frames have the
same real trace, namely the ambient Fourier transform of the regularized packet. -/

@[expose] public section
noncomputable section

open MeasureTheory NonzeroQFT

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Frame" => WithLp 2 (ℝ × Plane) ≃ₗᵢ[ℝ] Space

/-- The physical correlation pulled back along a longitudinal/transverse frame. -/
def packetFrameCorrelation {G : Type*} (e : Frame) (C : Point 2 → G → G → ℂ)
    (t : ℝ) (y : Plane) (i j : G) : ℂ :=
  C (e (WithLp.toLp 2 (t, y))).ofLp i j

/-- The ambient Yukawa multiplier, written in a form unchanged under every orthonormal frame. -/
def packetRadialYukawa (m : ℝ) (z : Space) : ℝ :=
  Real.exp (-m * ‖z‖) / (4 * Real.pi * ‖z‖)

theorem packetRadialYukawa_frame (m : ℝ) (e : Frame) (t : ℝ) (y : Plane) :
    packetRadialYukawa m (e (WithLp.toLp 2 (t, y))) = yukawaSlice m t y := by
  rw [packetRadialYukawa, spectralPacketFrame_norm, yukawaSlice]

/-- The ordinary full Fourier integral in ambient angular-frequency units. -/
def packetFullFourier (C : Space → ℂ) (q : Space) : ℂ :=
  ∫ z : Space, Complex.exp ((-inner ℝ q z : ℝ) * Complex.I) * C z

theorem continuous_packetFullFourier {C : Space → ℂ} (hC : Integrable C volume) :
    Continuous (packetFullFourier C) := by
  unfold packetFullFourier
  apply continuous_of_dominated (bound := fun z => ‖C z‖)
  · intro q
    have hq : Continuous fun z : Space => Complex.exp ((-inner ℝ q z : ℝ) * Complex.I) := by
      fun_prop
    exact hq.aestronglyMeasurable.mul hC.aestronglyMeasurable
  · intro q
    exact ae_of_all _ fun z => by
      simp [Complex.norm_exp, Complex.mul_re]
  · exact hC.norm
  · exact ae_of_all _ fun z => by fun_prop

theorem integrable_packetRadialYukawa_mul {G : Type*} (e : Frame)
    {C : Point 2 → G → G → ℂ} {m K : ℝ} (hm : 0 < m)
    (hB : ∀ x i j, ‖C x i j‖ ≤ K)
    (hc : ∀ i j, Continuous (fun x => C x i j)) (i j : G) :
    Integrable (fun z : Space => packetRadialYukawa m z • C z.ofLp i j) volume := by
  have hcont : Continuous (fun z : ℝ × Plane => packetFrameCorrelation e C z.1 z.2 i j) :=
    (hc i j).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
      (e.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ Plane)))
  have hi := integrable_yukawaCorrelation_prod (C := fun t y => packetFrameCorrelation e C t y i j)
    hm (fun t y => hB _ i j) hcont
  apply ((measurePreserving_spectralPacketFrame e).integrable_comp_emb
    (spectralPacketFrameMeasurableEquiv e).measurableEmbedding).mp
  refine hi.congr (ae_of_all _ fun z => ?_)
  obtain ⟨t, y⟩ := z
  simp only [Function.comp_apply, spectralPacketFrameMeasurableEquiv_apply,
    packetRadialYukawa_frame, packetFrameCorrelation]

/-- Fubini and the orthonormal change of variables identify a longitudinal transform
of the transverse slices with the ambient full transform. -/
theorem spectralBranchFourier_packetFrame_eq_full {G : Type*} (e : Frame)
    {C : Point 2 → G → G → ℂ} {m K : ℝ} (hm : 0 < m)
    (hB : ∀ x i j, ‖C x i j‖ ≤ K)
    (hc : ∀ i j, Continuous (fun x => C x i j)) (q : ℝ) (p : Plane) (i j : G) :
    spectralBranchFourier (packetYukawaTimeSlices (packetFrameCorrelation e C) m p) q i j =
      packetFullFourier (fun z => packetRadialYukawa m z • C z.ofLp i j)
        (e (WithLp.toLp 2 (q, p))) := by
  have hcont : Continuous (fun z : ℝ × Plane => packetFrameCorrelation e C z.1 z.2 i j) :=
    (hc i j).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp
      (e.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ Plane)))
  unfold spectralBranchFourier packetYukawaTimeSlices packetFullFourier
  rw [integral_fourier_yukawaCorrelation
    (C := fun t y => packetFrameCorrelation e C t y i j) hm (fun t y => hB _ i j) hcont q p]
  rw [← spectralPacketFrame_fourier e (fun z => packetRadialYukawa m z • C z.ofLp i j) q p]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  obtain ⟨t, y⟩ := z
  simp only [packetRadialYukawa_frame, packetFrameCorrelation]

/-- The transverse coordinates for continuation in two frame directions with
the remaining physical frequency held fixed. -/
def packetPlaneMomentum (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

theorem continuous_packetPlaneMomentum (y : ℝ) : Continuous (fun x => packetPlaneMomentum x y) := by
  unfold packetPlaneMomentum
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

/-- A pair of orthonormal native frames obtained by swapping the normal and first
transverse coordinate provides a joint wedge continuation of the same packet. -/
theorem exists_yukawaPacket_wedge_of_frames {G : Type*} {m K : ℝ} (hm : 0 < m)
    {C : Point 2 → G → G → ℂ} (hB : ∀ x i j, ‖C x i j‖ ≤ K)
    (hc : ∀ i j, Continuous (fun x => C x i j)) (e₁ e₂ : Frame)
    (hframe : ∀ x y z : ℝ, e₁ (WithLp.toLp 2 (x, packetPlaneMomentum y z)) =
      e₂ (WithLp.toLp 2 (y, packetPlaneMomentum x z)))
    (B₁ : SpectralSliceData (Fin 4) (packetYukawaTimeSlices (packetFrameCorrelation e₁ C) m) m)
    (B₂ : SpectralSliceData (Fin 4) (packetYukawaTimeSlices (packetFrameCorrelation e₂ C) m) m)
    (s : ℝ) (hs : |s| = 1) (r : ℝ) :
    ∃ F : (ℂ × ℂ) → G → G → ℂ,
      (∀ i j, DifferentiableOn ℂ (fun w => F w i j) spectralFrequencyWedge) ∧
      ∀ x y : ℝ, 0 < x → 0 < y → ∀ i j,
        F (x, y) i j = packetFullFourier (fun z => packetRadialYukawa m z • C z.ofLp i j)
          (e₁ (WithLp.toLp 2 (s * x, packetPlaneMomentum (s * y) r))) := by
  let f (w : ℝ × ℝ) (i j : G) :=
    packetFullFourier (fun z => packetRadialYukawa m z • C z.ofLp i j)
      (e₁ (WithLp.toLp 2 (s * w.1, packetPlaneMomentum (s * w.2) r)))
  apply exists_wedge_of_spectralSlices hm B₁ B₂ s hs (fun y => packetPlaneMomentum (s * y) r)
    (fun x => packetPlaneMomentum (s * x) r) (f := f)
  · intro i j
    apply (continuous_packetFullFourier (integrable_packetRadialYukawa_mul e₁ hm hB hc i j)).comp
    exact e₁.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ Plane).comp
      ((continuous_const.mul continuous_fst).prodMk
        ((continuous_packetPlaneMomentum r).comp (continuous_const.mul continuous_snd))))
  · intro x y i j
    exact spectralBranchFourier_packetFrame_eq_full e₁ hm hB hc (s * x) (packetPlaneMomentum (s * y) r) i j
  · intro x y i j
    dsimp only [f]
    rw [hframe (s * x) (s * y) r]
    exact spectralBranchFourier_packetFrame_eq_full e₂ hm hB hc (s * y) (packetPlaneMomentum (s * x) r) i j

end ConstructiveQFT.Model.Ising3D.ScalingLimit
