module

public import UniqueCFT.Lattice.Strip.Window.Interior.CoordinateProxy
import Mathlib.Tactic.Linarith

/-! A Euclidean representative of a complex plane insertion against
all complex tests in the upper exterior. The constant is universal for
the fixed lattice state, independently of the subsequence and scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Metric Entropy Kosaki Planar QFTModel.Ising3D
open Coupling (globalGerm localField)
open UniqueCFT.Transfer (proxyBall farAbove)
open scoped RealInnerProductSpace

section

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {ρ : Measure α}

theorem complex_norm (x : Lp ℝ 2 ρ) : ‖complexVector x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← real_inner_self_eq_norm_sq, complexVector_inner]
  rfl

theorem complex_pair {x y : Lp ℝ 2 ρ}
    (h : ∀ b ∈ lpMeas ℝ ℝ m 2 ρ, ⟪x,b⟫ = ⟪y,b⟫)
    {b : Lp ℂ 2 ρ} (hb : b ∈ lpMeas ℂ ℂ m 2 ρ) :
    inner ℂ (complexVector x) b = inner ℂ (complexVector y) b := by
  rw [← complexVector_parts b]
  simp only [inner_add_right, inner_smul_right, complexVector_inner,
    h _ (realPart_mem hb), h _ (imagPart_mem hb)]

end

theorem magnetic_action {μ : FieldLaw}
    (T : Space globalGerm μ.toMeasure →L[ℂ] Space globalGerm μ.toMeasure) :
    (T (vacuum globalGerm μ.toMeasure)).val =
      complexVector (((magnetic μ).re T) (Single.one μ)).val +
      Complex.I • complexVector (((magnetic μ).im T) (Single.one μ)).val := by
  rw [← magnetic_vacuum]
  exact congrArg Subtype.val ((magnetic μ).act T (Single.one μ))

theorem exists_complex_proxy (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
        (_r : UniqueCFT.Transfer.Realization ν p a μ) (D : Records μ) (z : ℂ) {h : ℝ}, 0 < h →
      ∀ T ∈ D.net (ball z h),
      ∃ w ∈ lpMeas ℂ ℂ (localField (proxyBall z h)) 2 μ.toMeasure, ‖w‖ ≤ C * (‖T‖ + 1) ∧
        ∀ b ∈ lpMeas ℂ ℂ (localField (farAbove z h)) 2 μ.toMeasure,
          inner ℂ w b = inner ℂ (T (vacuum globalGerm μ.toMeasure)).val b := by
  obtain ⟨C,hC,h⟩ := exists_coordinate_proxy ν
  refine ⟨C + C, by linarith only [hC],?_⟩
  intro p a μ r D z t ht T hT
  obtain ⟨x,hx,hx',ex⟩ := h r D z ht T hT true
  obtain ⟨y,hy,hy',ey⟩ := h r D z ht T hT false
  refine ⟨_,Submodule.add_mem _ (complexVector_mem hx)
    (Submodule.smul_mem _ Complex.I (complexVector_mem hy)),?_,?_⟩
  · apply (norm_add_le _ _).trans
    rw [norm_smul, Complex.norm_I, one_mul, complex_norm, complex_norm, add_mul]
    exact add_le_add hx' hy'
  · intro b hb
    rw [magnetic_action, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      complex_pair ex hb, complex_pair ey hb]
    rfl

end UniqueCFT.StripWindow.Interior
end
