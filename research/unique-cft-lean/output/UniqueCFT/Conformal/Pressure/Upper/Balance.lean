module

public import UniqueCFT.Conformal.Pressure.Upper.Bridge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Passing to the boundary of the crossing equation. The two outer
relative entropies are proved finite first, by positivity of their
chords. The reverse estimate can then be differentiated as well. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open UniqueCFT.Modular UniqueCFT.Modular.Borchers
open Geometry.Wedge Diamond.Domain Filter MeasureTheory Upper
open scoped Topology Real ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω ψ : H} {U : Flow (Motion H)} {A : TubeAxis H} {s : ℝ}

namespace RelativeOrbit

variable (o : RelativeOrbit M Ω ψ)

private theorem back_eq {t : ℝ} (ht : 0 < t) (hu : t < π/2) :
    o.delta (back t) / (2*t) = o.chord t := by
  have hz : back t ∈ strip := by
    change 0 ≤ (back t).im ∧ (back t).im ≤ π
    rw [back_im]
    exact ⟨ht.le,(hu.trans (half_lt_self Real.pi_pos)).le⟩
  simpa only [back_im] using o.chord_eq hz

private theorem path_eq {t : ℝ} (ht : 0 < t) (hu : t < π/2) :
    o.delta (path t) / (2*t) = o.chord t := by
  simpa only [path_im] using o.chord_eq (punctured_le (interior_le (path_inside ht hu)))

end RelativeOrbit

namespace Upper

variable {M' : VonNeumannAlgebra H}

private def edgeResidual (m : RelativeOrbit M Ω ψ) (n : RelativeOrbit M' Ω ψ) (t : ℝ) :=
  m.error (back t) / (2*t) + n.error (path t) / (2*t)

private theorem edgeResidual_tendsto (m : RelativeOrbit M Ω ψ) (n : RelativeOrbit M' Ω ψ)
    (hi : FiniteD M Ω ψ) (hj : FiniteD M' Ω ψ) :
    Tendsto (edgeResidual m n) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_add] using! (m.error_back hi).add (n.error_path hj)

end Upper

namespace Crosses

variable {m : RelativeOrbit M Ω ψ} {m' : RelativeOrbit M.commutant Ω ψ}
    {n : RelativeOrbit N Ω ψ} {n' : RelativeOrbit N.commutant Ω ψ}
    (h : Crosses U s m m' n n') (hu : ∀ t : ℝ, ∀ x, A.act t x = U t x)
    (hs : 0 < s) (hp : ‖ψ‖ = 1)

include h hu hs hp

private theorem upper {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] 0, m.chord t + n'.chord t ≤ m'.chord t + n.chord t +
      (1+d) * heatRate A ψ s t + (5+d⁻¹) * edgeResidual m' n t := by
  filter_upwards [small] with t ht
  obtain ⟨ht,ht'⟩ := ht
  have he := h.estimate hu hs hp (path_inside ht ht')
    (mul_pos hs (Real.tan_pos_of_pos_of_lt_pi_div_two ht ht')).le (path_vertical s ht ht') hd
  rw [← m.back_eq ht ht', ← n'.path_eq ht ht', ← m'.back_eq ht ht', ← n.path_eq ht ht']
  unfold edgeResidual back heatRate
  convert div_le_div_of_nonneg_right he (mul_nonneg zero_le_two ht.le) using 1 <;> ring

private theorem lower {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] 0, (1+d) * (m'.chord t + n.chord t) + heatRate A ψ s t ≤
      (1+d) * (m.chord t + n'.chord t + 4 * edgeResidual m n' t) +
      (1 + d⁻¹) * edgeResidual m' n t := by
  filter_upwards [small] with t ht
  obtain ⟨ht,ht'⟩ := ht
  have he := h.reverse_estimate hu hs hp (path_inside ht ht')
    (mul_pos hs (Real.tan_pos_of_pos_of_lt_pi_div_two ht ht')).le (path_vertical s ht ht') hd
  rw [← m.back_eq ht ht', ← n'.path_eq ht ht', ← m'.back_eq ht ht', ← n.path_eq ht ht']
  unfold edgeResidual back heatRate
  convert div_le_div_of_nonneg_right he (mul_nonneg zero_le_two ht.le) using 1 <;> ring

variable (hE : cost A ψ ≠ ⊤) (hi : FiniteD M.commutant Ω ψ) (hj : FiniteD N Ω ψ)

include hE hi hj

/-- Two finite inner readings force both outer readings to be finite. -/
theorem outer_finite : FiniteD M Ω ψ ∧ FiniteD N.commutant Ω ψ := by
  have hc := (((m'.chord_tendsto hi).add (n.chord_tendsto hj)).add
    ((heatRate_tendsto hu hs hE).const_mul (1+1))).add
    ((edgeResidual_tendsto m' n hi hj).const_mul (5+(1:ℝ)⁻¹))
  obtain ⟨C,hc⟩ := hc.isBoundedUnder_le
  have hb : ∀ᶠ t in 𝓝[>] 0, m.chord t + n'.chord t ≤ C := by
    filter_upwards [h.upper hu hs hp one_pos,hc] with t ht hv
    exact ht.trans hv
  constructor
  · refine m.finite_of_chord (C := C) ?_
    filter_upwards [hb,small] with t ht hv
    exact (le_add_of_nonneg_right (n'.chord_nonneg hv.1 hv.2)).trans ht
  · refine n'.finite_of_chord (C := C) ?_
    filter_upwards [hb,small] with t ht hv
    exact (le_add_of_nonneg_left (m.chord_nonneg hv.1 hv.2)).trans ht

theorem balance :
    FiniteD M Ω ψ ∧ FiniteD N.commutant Ω ψ ∧
      D M Ω ψ - D N Ω ψ + (D N.commutant Ω ψ - D M.commutant Ω ψ) =
        2 * π * s * (cost A ψ).toReal := by
  obtain ⟨hm,hn⟩ := h.outer_finite hu hs hp hE hi hj
  refine ⟨hm,hn,?_⟩
  let P := D M Ω ψ / (2 * π) + D N.commutant Ω ψ / (2 * π)
  let Q := D M.commutant Ω ψ / (2 * π) + D N Ω ψ / (2 * π)
  let R := s * (cost A ψ).toReal
  have h₁ := (m.chord_tendsto hm).add (n'.chord_tendsto hn)
  have h₂ := (m'.chord_tendsto hi).add (n.chord_tendsto hj)
  have h₃ := heatRate_tendsto hu hs hE
  have h₄ := edgeResidual_tendsto m n' hm hn
  have h₅ := edgeResidual_tendsto m' n hi hj
  have ha (d : ℝ) (hd : 0 < d) : P ≤ Q + (1+d)*R := by
    have hx := le_of_tendsto_of_tendsto h₁
      ((h₂.add (h₃.const_mul (1+d))).add (h₅.const_mul (5+d⁻¹))) (h.upper hu hs hp hd)
    rwa [mul_zero,add_zero] at hx
  have hb (d : ℝ) (hd : 0 < d) : (1+d)*Q + R ≤ (1+d)*P := by
    have hx := le_of_tendsto_of_tendsto ((h₂.const_mul (1+d)).add h₃)
      (((h₁.add (h₄.const_mul 4)).const_mul (1+d)).add (h₅.const_mul (1+d⁻¹)))
      (h.lower hu hs hp hd)
    simpa only [mul_zero,add_zero] using! hx
  have ht : Tendsto (fun d : ℝ => 1+d) (𝓝[>] 0) (𝓝 1) := by
    have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hi.const_add 1
  have e : P = Q + R := by
    apply le_antisymm
    · simpa using ge_of_tendsto ((ht.mul_const R).const_add Q)
        (show ∀ᶠ d : ℝ in 𝓝[>] 0, P ≤ Q + (1+d)*R from
          (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).mono ha)
    · simpa using le_of_tendsto_of_tendsto ((ht.mul_const Q).add_const R) (ht.mul_const P)
        ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).mono hb)
  unfold P Q R at e
  field_simp at e
  linarith only [e]

end Crosses
end UniqueCFT.Entropy.Pressure
end
