module

public import UniqueCFT.Lattice.Inner.Crown.Contact
public import UniqueCFT.Lattice.Inner.Crown.Exchange
public import UniqueCFT.Lattice.Inner.Crown.Sample
public import UniqueCFT.Lattice.Inner.Crown.Time
public import UniqueCFT.Entropy.Inner.Crown.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A regular polygon and the straight sweep have a common top arc.
Two fixed tangencies suffice to bound the cost of the change in
conditioning. The averaging is over the original label and time law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter MeasureTheory Set Real QFTModel.Ising3D
open Geometry.Crown Entropy.Sweep Loop

namespace PolygonLabel

theorem local_seam (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {v : ℝ}, 256 ≤ n → v ∈ Ioc (0:ℝ) 1 →
      v ^ (-(8:ℝ)) ≤ (n:ℝ) → ∀ N, 0 < N →
        IntegrableOn (fun r => meanSeam ν n v r / r) (Icc N (2*N)) ∧
        (∫ r in Icc N (2*N), meanSeam ν n v r / r) ≤
          C*(n:ℝ)^9*(1+excess (planeEntropy ν) (depth n N) (2*depth n N)) := by
  obtain ⟨C,hC,h⟩ := Layout.exists_track_contact ν
  refine ⟨16*(C+2),by positivity,?_⟩
  intro n v hn hv hl N hN
  let E := excess (planeEntropy ν) (depth n N) (2*depth n N)
  have hp : 0 ≤ E := excess_nonneg (planeEntropy_submodular ν)
    (planeEntropy_translation ν) (planeEntropy_nonneg ν) _
    (mul_nonneg zero_le_two (depth_pos hn hN).le)
  have hx (X : ℝ) (hX : X ∈ crossSection n N) :
      (∫ r in Icc N (2*N), rawSeam ν n r X / r) ≤ 8*(n:ℝ)^2 * (C*(n:ℝ)^6 + 2*E) := by
    have hi : N*sin (angle n) ≤ X :=
      (mul_le_mul_of_nonneg_right (show N ≤ 2*N by linarith only [hN])
        (sine_bounds hn).1).trans hX.1
    let g := trialLayout hn hN hi hX.2
    have ht : g.Track n N N (2*N) :=
      Layout.trial_track hn hN hi hX.2 le_rfl (by linarith only [hN]) le_rfl hX.1
    have hu := h ht (g.window_upperPart N) (g.window_stadium N) (g.window_outerPart N) ht.split
    exact (ht.seam_integral (planeStripEntropy ν)).2.trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  refine ⟨meanSeam_integrable ν hn v hN,(exchange_seam ν hn hv hl hN (by positivity) hx).trans ?_⟩
  have h₁ : 1 ≤ (n:ℝ)^6 := one_le_pow₀ (by linarith only [cast_large hn])
  have h₂ : C*(n:ℝ)^6 + 2*E ≤ (C+2)*(n:ℝ)^6*(1+E) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hp,h₁,
      mul_nonneg (mul_nonneg hC.le (pow_nonneg (Nat.cast_nonneg n) 6)) hp]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 8*(n:ℝ)^2)) (by positivity : 0 ≤ 2*(n:ℝ))).trans_eq (by unfold E; ring)

end PolygonLabel

open PolygonLabel

/-- The common-arc budget for the original critical Ising state. The
exponent, angular fraction and minimum order are universal. -/
theorem exists_seam_budget (ν : CriticalState) {α : ℝ} (hα : 0 < α) (ha : α ≤ 1/8) :
    ∃ K : ℝ, 0 ≤ K ∧ SeamBudget ν uniform α 10 K (π/4) 256 := by
  obtain ⟨C,hC,h⟩ := local_seam ν
  obtain ⟨K,hK,ht⟩ := time_seam ν hα ha hC
  refine ⟨K,hK,?_⟩
  intro v hv n _ hn hl T t
  obtain ⟨hi,he⟩ := ht hn (meanSeam ν n v) (meanSeam_measurable ν hn v)
    (meanSeam_nonneg ν hn hv.1 hl) (h hn hv hl) t
  obtain ⟨hj,hf⟩ := sample_seam ν hn hv.1 hl hα hi
  exact ⟨hj,hf.trans_le he⟩

end UniqueCFT.Selection.FiniteArm
end
