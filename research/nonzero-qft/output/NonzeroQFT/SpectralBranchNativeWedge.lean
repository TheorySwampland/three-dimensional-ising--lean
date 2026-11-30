module

public import NonzeroQFT.SpectralBranchFrame
public import NonzeroQFT.SpectralPacketFrame
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The two tilted native mirrors give the disk continuation of the original
coordinate Fourier branch at either sign of the selected transverse momentum. -/

@[expose] public section
noncomputable section

open MeasureTheory NonzeroQFT

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- For the actual cubic orbit, the positive diagonal wedge can be evaluated at
normalized frequencies whose pullback agrees with the coordinate Fourier trace.
A negative transverse momentum uses the two left-half-plane branches. -/
theorem exists_cubic_yukawa_coordinateWedge (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hμ : ProbeMomentsConverge ν p a μ)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ))
    (j : Fin 3) (slot : Fin 2) (w : Plane) (hw0 : w slot ≠ 0) {m : ℝ} (hm : 0 < m) :
    let C := spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
    let h := packetYukawaTimeSlices (packetFrameCorrelation (coordinatePacketProductFrame j) C) m w
    ∃ F : (ℂ × ℂ) → CubicLabel → CubicLabel → ℂ,
      (∀ b d, DifferentiableOn ℂ (fun z => F z b d) spectralFrequencyWedge) ∧
      ∀ q : ℝ, |q| < |w slot| → ∀ b d,
        F (spectralDiagonalPair |w slot| (q : ℂ)) b d = spectralBranchFourier h q b d := by
  dsimp only
  let C := spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
  let i := j.succAbove slot
  let hij : i ≠ j := Fin.succAbove_ne j slot
  let e₁ := negativeDiagonalPacketProductFrame i j hij
  let e₂ := diagonalPacketProductFrame i j hij
  let P := w slot
  let R := w (if slot = 0 then 1 else 0)
  obtain ⟨K, hK⟩ := exists_bound_spectralPacketCorrelation_of_tangent ν p ha hw hμ c
    (CubicLabel.orbitFamily f)
  have hC (b d : CubicLabel) : Continuous (fun x => C x b d) :=
    continuous_spectralPacketCorrelation_of_tangent ha hw hμ c (CubicLabel.orbitFamily f) b d
  obtain ⟨A₁, _, hA₁⟩ := exists_cubic_yukawaSpectralSliceData ν p ha hw hμ
    (negativeDiagonalFieldMirror i j hij) (negativeDiagonal_packetNormal i j hij)
    (CubicLabel.negativeDiagonal i j) (CubicLabel.negativeDiagonal_pointEquiv i j hij)
    (CubicLabel.negativeDiagonal_orbitLabelEquiv_involutive i j)
    (negativeDiagonalPacketTransverse i j hij) (negativeDiagonalPacketTransverse_reflect i j hij) c f hf
  obtain ⟨A₂, _, hA₂⟩ := exists_cubic_yukawaSpectralSliceData ν p ha hw hμ
    (diagonalFieldMirror i j hij) (diagonal_packetNormal i j hij)
    (CubicLabel.diagonal i j) (CubicLabel.diagonal_pointEquiv i j hij)
    (CubicLabel.diagonal_orbitLabelEquiv_involutive i j)
    (diagonalPacketTransverse i j hij) (diagonalPacketTransverse_reflect i j hij) c f hf
  have h₁ : Nonempty (SpectralSliceData (Fin 4) (packetYukawaTimeSlices
      (packetFrameCorrelation e₁ C) m) m) := by
    have heq : packetFrameCorrelation e₁ C = fun t y b d =>
        C (t • ((Real.sqrt 2)⁻¹ • (Pi.single i 1 + Pi.single j 1)) +
          negativeDiagonalPacketTransverse i j hij y) b d := by
      funext t y b d
      simp only [packetFrameCorrelation, e₁, negativeDiagonalPacketProductFrame_apply]
    rw [heq]
    obtain ⟨D, _, _, _⟩ := hA₁ A₁ le_rfl m hm
    exact ⟨D⟩
  have h₂ : Nonempty (SpectralSliceData (Fin 4) (packetYukawaTimeSlices
      (packetFrameCorrelation e₂ C) m) m) := by
    have heq : packetFrameCorrelation e₂ C = fun t y b d =>
        C (t • ((Real.sqrt 2)⁻¹ • (Pi.single i 1 - Pi.single j 1)) +
          diagonalPacketTransverse i j hij y) b d := by
      funext t y b d
      simp only [packetFrameCorrelation, e₂, diagonalPacketProductFrame_apply]
    rw [heq]
    obtain ⟨D, _, _, _⟩ := hA₂ A₂ le_rfl m hm
    exact ⟨D⟩
  let s : ℝ := if 0 < P then 1 else -1
  have hs : |s| = 1 := by by_cases h : 0 < P <;> simp [s, h]
  obtain ⟨G, hG, htrace⟩ := exists_yukawaPacket_wedge_of_frames hm hK hC e₁ e₂
    (fun x y z => negativeDiagonalPacketProductFrame_swap_diagonal i j hij x y z)
    (Classical.choice h₁) (Classical.choice h₂) s hs R
  let e (z : ℂ × ℂ) : ℂ × ℂ := if 0 < P then z else (z.2, z.1)
  have he : Differentiable ℂ e := by
    by_cases h : 0 < P
    · simp only [e, ite_eq_left h]
      fun_prop
    · simp only [e, ite_eq_right h]
      fun_prop
  have hmaps : Set.MapsTo e spectralFrequencyWedge spectralFrequencyWedge := by
    by_cases h : 0 < P
    · intro z hz
      simpa only [e, ite_eq_left h] using hz
    · intro z hz
      rcases hz with ⟨h1, h2, ha⟩
      exact ⟨by simpa [e, h] using h2, by simpa [e, h] using h1,
        by simpa [e, h, add_comm] using ha⟩
  refine ⟨fun z b d => G (e z) b d, fun b d => (hG b d).comp he.differentiableOn hmaps, ?_⟩
  intro q hq b d
  change |q| < |P| at hq
  let α := (Real.sqrt 2)⁻¹
  let x := α * (|P| + s * q)
  let y := α * (|P| - s * q)
  have haα : 0 < α := by dsimp [α]; positivity
  have hsq : |s * q| < |P| := by rwa [abs_mul, hs, one_mul]
  have hposx : 0 < x := mul_pos haα (by linarith [(abs_lt.mp hsq).1])
  have hposy : 0 < y := mul_pos haα (by linarith [(abs_lt.mp hsq).2])
  have heq : e (spectralDiagonalPair |P| (q : ℂ)) = ((x : ℂ), (y : ℂ)) := by
    by_cases h : 0 < P
    · simp [e, h, spectralDiagonalPair, x, y, s, α]
    · simp [e, h, spectralDiagonalPair, x, y, s, α, sub_eq_add_neg, add_comm]
  have hx : s * x = α * (P + q) := by
    by_cases h : 0 < P
    · simp [s, x, abs_of_pos h, h]
    · have hneg : P < 0 := lt_of_le_of_ne (le_of_not_gt h) hw0
      simp only [s, x, ite_eq_right h, abs_of_neg hneg]
      ring
  have hy : s * y = α * (P - q) := by
    by_cases h : 0 < P
    · simp [s, y, abs_of_pos h, h]
    · have hneg : P < 0 := lt_of_le_of_ne (le_of_not_gt h) hw0
      simp only [s, y, ite_eq_right h, abs_of_neg hneg]
      ring
  change G (e (spectralDiagonalPair |P| (q : ℂ))) b d = _
  rw [heq, htrace x y hposx hposy, hx, hy]
  have hframe : e₁ (WithLp.toLp 2 (α * (P + q), packetPlaneMomentum (α * (P - q)) R)) =
      coordinatePacketProductFrame j (WithLp.toLp 2 (q, w)) :=
    negativeDiagonalPacketProductFrame_to_coordinate j slot q w
  rw [hframe]
  exact (spectralBranchFourier_packetFrame_eq_full (coordinatePacketProductFrame j)
    hm hK hC q w b d).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
