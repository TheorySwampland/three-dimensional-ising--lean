module

public import UniqueCFT.Analysis.Modular.Logarithm.Tangent
public import UniqueCFT.Conformal.Pressure.Upper.Estimate
public import UniqueCFT.Conformal.Pressure.Upper.Coordinate
public import UniqueCFT.Entropy.Pressure.Relative
import Mathlib.Tactic.FieldSimp

/-! Normalized secants along the two paths approaching the boundary.
The finite logarithmic form is equivalent to boundedness of the
Laplace secants. This equivalence will supply the two missing finite
entropies from the crossing estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm UniqueCFT.Modular.Borchers
open Geometry.Wedge Diamond.Domain PulseWord.Algebra Filter MeasureTheory Set
open scoped Topology Real ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Upper

variable {A : TubeAxis H} {U : Flow (Motion H)} {ψ : H} {s : ℝ}

/-- The heat loss divided by the strip height. -/
def heatRate (A : TubeAxis H) (ψ : H) (s t : ℝ) :=
  loss A ψ (s * Real.tan t) / t

theorem heatRate_tendsto (h : ∀ t : ℝ, ∀ x, A.act t x = U t x) (hs : 0 < s)
    (hp : cost A ψ ≠ ⊤) :
    Tendsto (heatRate A ψ s) (𝓝[>] 0) (𝓝 (s * (cost A ψ).toReal)) := by
  have ht : Tendsto (fun t => s * Real.tan t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (((Real.hasDerivAt_tan (x := 0) (by simp)).continuousAt.tendsto.const_mul
        s).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    · filter_upwards [small] with t ht
      exact mul_pos hs (Real.tan_pos_of_pos_of_lt_pi_div_two ht.1 ht.2)
  have he := (tan_ratio.const_mul s).mul
    ((ENNReal.tendsto_toReal hp).comp ((rate_tendsto h ψ).comp ht))
  rw [mul_one] at he
  refine he.congr' ?_
  filter_upwards [small] with t ht
  have hn := Real.tan_pos_of_pos_of_lt_pi_div_two ht.1 ht.2
  have hh := mul_pos hs hn
  have h₀ := ht.1
  change s * (Real.tan t / t) * (rate A ψ (s * Real.tan t)).toReal = _
  rw [rate, ENNReal.toReal_ofReal (div_nonneg (loss_nonneg h ψ hh.le) hh.le), heatRate]
  field_simp

end Upper

namespace RelativeOrbit

variable [CompleteSpace H] {M : VonNeumannAlgebra H} {Ω ψ : H} (o : RelativeOrbit M Ω ψ)

private theorem gap_eq : EqOn (gap o.S o.x)
    (Kosaki.integrand (FiniteChain.score M (expect ψ) (expect Ω))) (Ioi 0) := by
  intro t ht
  rw [gap, o.score t ht, o.norm, one_pow, Kosaki.integrand]

theorem finite_iff : FiniteD M Ω ψ ↔ IntegrableOn (gap o.S o.x) (Ioi 0) :=
  (integrableOn_congr_fun o.gap_eq measurableSet_Ioi).symm

theorem entropy_eq : entropy o.S o.x = D M Ω ψ :=
  setIntegral_congr_fun measurableSet_Ioi o.gap_eq

/-- The height is doubled when taking the squared norm. -/
def chord (t : ℝ) := laplace o.S o.x (2*t)

theorem chord_eq {z : ℂ} (hz : z ∈ strip) :
    o.delta z / (2 * z.im) = o.chord z.im := by
  obtain ⟨y,hg,_⟩ := o.graph
  simpa only [delta, chord, o.norm, one_pow] using norm_power_laplace hg hz

theorem chord_nonneg {t : ℝ} (ht : 0 < t) (hp : t < π/2) : 0 ≤ o.chord t := by
  have hz := punctured_le (interior_le (Upper.path_inside ht hp))
  have he := o.chord_eq hz
  rw [Upper.path_im] at he
  exact (div_nonneg (o.delta_nonneg hz) (mul_nonneg zero_le_two ht.le)).trans_eq he

theorem chord_tendsto (hi : FiniteD M Ω ψ) :
    Tendsto o.chord (𝓝[>] 0) (𝓝 (D M Ω ψ / (2 * π))) := by
  obtain ⟨y,hg,_⟩ := o.graph
  rw [← o.entropy_eq]
  exact (laplace_tendsto hg (o.finite_iff.mp hi)).comp double_pos

theorem finite_of_chord {C : ℝ} (hb : ∀ᶠ t in 𝓝[>] 0, o.chord t ≤ C) : FiniteD M Ω ψ := by
  obtain ⟨y,hg,_⟩ := o.graph
  have hh : Tendsto (fun t : ℝ => t/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine ⟨by simpa using ht.div_const 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact half_pos ht
  refine o.finite_iff.mpr (integrable_gap_of_laplace hg (C := C) (Eventually.frequently ?_))
  filter_upwards [hh.eventually hb] with t ht
  simpa only [chord, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using ht

theorem error_back (hi : FiniteD M Ω ψ) :
    Tendsto (fun t => o.error (Upper.back t) / (2*t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,hg,_⟩ := o.graph
  exact power_tangent hg (o.finite_iff.mp hi) Upper.back_im Upper.back_re_zero Upper.back_deriv

theorem error_path (hi : FiniteD M Ω ψ) :
    Tendsto (fun t => o.error (Upper.path t) / (2*t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,hg,_⟩ := o.graph
  exact power_tangent hg (o.finite_iff.mp hi) Upper.path_im Upper.path_re_zero Upper.path_deriv

end RelativeOrbit
end UniqueCFT.Entropy.Pressure
end
