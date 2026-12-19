module

public import StressTensor.IsingIII.StarCore.Interval.Boost
import Mathlib.Analysis.SpecialFunctions.Artanh

/-! Every pair of strictly timelike ordered tips gives a generated
double cone. Two boosts suffice to reach the rest frame. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation
open QFTInfra.Foundation.Minkowski
open UniqueCFT.Diamond (boostEquiv time)
open Matrix

namespace Interval

theorem zero_component {x : Point 2} (hx : x ∈ openFutureCone 2) (j : Fin 2) :
    ∃ s : ℝ, boostEquiv j s x j.succ = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (spatial_lt hx j)
  have hv : -x j.succ / x 0 ∈ Set.Ioo (-1) 1 :=
    ⟨(lt_div_iff₀ hx.1).mpr (by linarith), (div_lt_iff₀ hx.1).mpr (by linarith)⟩
  have he := Real.tanh_artanh hv
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_div_iff (Real.cosh_pos _).ne' hx.1.ne'] at he
  refine ⟨Real.artanh (-x j.succ / x 0), ?_⟩
  rw [boost_space, he]
  ring

/-- The second boost fixes the spatial coordinate already made zero.
Future orientation ensures strict positivity of the resulting time. -/
theorem rest_frame {x : Point 2} (hx : x ∈ openFutureCone 2) :
    ∃ s t r : ℝ, 0 < r ∧ boostEquiv 1 t (boostEquiv 0 s x) = r • time := by
  obtain ⟨s, hs⟩ := zero_component hx 0
  let y := boostEquiv 0 s x
  have hy := boost_future 0 s hx
  obtain ⟨t, ht⟩ := zero_component hy 1
  have h₁ : boostEquiv 1 t y 1 = 0 := by
    change y 1 = 0 at hs
    change (Diamond.boostMatrix 1 t *ᵥ y) 1 = 0
    simp [Diamond.boostMatrix, mulVec, dotProduct, Fin.sum_univ_succ, hs]
  have h₂ : boostEquiv 1 t y 2 = 0 := ht
  refine ⟨s, t, boostEquiv 1 t y 0, (boost_future 1 t hy).1, ?_⟩
  change boostEquiv 1 t y = _
  funext i
  fin_cases i <;> simp [Diamond.time, h₁, h₂]

end Interval

theorem ConeImage.of_boost_interval {x : Point 2} {j : Fin 2} {s : ℝ}
    (h : ConeImage (interval 0 (boostEquiv j s x))) : ConeImage (interval 0 x) := by
  have hi := h.boost_interval j (-s)
  rw [map_zero] at hi
  change ConeImage (interval 0 ((boostEquiv j s).symm (boostEquiv j s x))) at hi
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hi

/-- Any chronological interval with timelike separated endpoints is
obtained from the standard double cone by positive dilation, boosts
and translations. -/
theorem ConeImage.interval {p q : Point 2} (hpq : q - p ∈ openFutureCone 2) :
    ConeImage (StarCore.interval p q) := by
  obtain ⟨s, t, r, hr, he⟩ := Interval.rest_frame hpq
  have h := ConeImage.vertical_interval hr
  rw [← he] at h
  have ht := h.of_boost_interval.of_boost_interval.translate p
  rwa [Interval.translate, zero_add, sub_add_cancel] at ht

end StressTensor.IsingIII.StarCore
end
