module

public import UniqueCFT.Lattice.Report.Vector.Limit
public import UniqueCFT.Lattice.Report.Vector.Value
public import UniqueCFT.Lattice.Report.Speed.Slope
public import UniqueCFT.Analysis.Rigidity.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the closure of the actual steps, the derivative converges in
operator norm and is compact. The common error estimate yields the
two-point derivative for the true map on its compact domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Set Filter Metric
open scoped Classical ENNReal Topology

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    (B : BlockMap P n w a D.slot D.parameter) (hn : 32 ≤ n) (hw : w.value^8 * (3/4) < 1)
    {u : Space P.menu.A}

theorem domain_region : B.domain ⊆ P.region w := by
  have hs : P.states w a ⊆ P.region w := by
    apply closure_minimal _ (P.region_compact w).isClosed
    rintro _ ⟨_,W,rfl⟩
    exact W.radial_mem w a
  exact B.source.trans hs

include hn hw

theorem derivative_uniform :
    TendstoUniformlyOn D.vectorDerivative D.derivativeLimit atTop B.domain := by
  obtain ⟨r,hr,hr',h⟩ := D.slope_uniform hn hw
  have hw' := w.pos
  have hc := (summable_geometric_of_lt_one
    (show 0 ≤ w.value^8*r by positivity) hr').mul_left (2*w.value^8)
  apply D.uniform_limit hc
  filter_upwards [h] with j hj
  intro u hu
  let f := fun z : Space P.menu.A × Space P.menu.A =>
    ‖D.vectorDerivative (j+1) z.1 - D.vectorDerivative j z.1‖
  have ht : Continuous f :=
    (((D.vectorDerivative_continuous _).comp continuous_fst).sub
      ((D.vectorDerivative_continuous _).comp continuous_fst)).norm
  have hs : ∀ z ∈ Samples P n w a D.slot D.parameter,
      f z ≤ 2*w.value^8*(w.value^8*r)^j := by
    intro z hz
    obtain ⟨_,W,Y,h',rfl⟩ := D.sample_is_realized z hz
    exact D.vectorDerivative_gap j _ hr.le (hj h')
  exact closure_bound ht hs (u,B.step u) ((B.graph _ _).mpr ⟨hu,rfl⟩)

theorem derivative_tendsto (hu : u ∈ B.domain) :
    Tendsto (fun j => D.vectorDerivative j u) atTop (𝓝 (D.derivativeLimit u)) :=
  (D.derivative_uniform B hn hw).tendsto_at hu

theorem derivative_compact (hu : u ∈ B.domain) :
    IsCompactOperator (D.derivativeLimit u) :=
  D.compact_of_tendsto (D.derivative_tendsto B hn hw hu)

theorem derivative_read (hu : u ∈ B.domain) (h : Space P.menu.A) (x : Site → P.menu.A) :
    Tendsto (fun j => fderiv ℝ (D.trial (8*j) x) u h) atTop
      (𝓝 (read w x (D.derivativeLimit u h))) :=
  D.read_of_tendsto (D.derivative_tendsto B hn hw hu) h x

theorem derivative_layer (hu : u ∈ B.domain) (h : Space P.menu.A)
    (k : ℕ) (y : Table P.menu.A k) :
    D.derivativeLimit u h k y =
      w.value^k * layer a (fun x => read w x (D.derivativeLimit u h)) k y :=
  D.layer_of_tendsto (D.derivative_tendsto B hn hw hu) h k y

theorem derivative_strict (hu : u ∈ B.domain) :
    HasFDerivAtFilter B.step (D.derivativeLimit u) (𝓝[B.domain] u ×ˢ 𝓝[B.domain] u) := by
  obtain ⟨C,hC,hc⟩ := D.value_control
  obtain ⟨M,hM,hm⟩ := D.vector_growth
  have hw' := w.pos
  have hr : 0 < (w.value*(3/4))^8 := pow_pos (radial_rate_pos w) _
  have hv := one_le_pow₀ (n := 8) w.lo.le
  have hp : (w.value*(3/4))^8 * w.value^8 < 1 := by
    have hx : w.value^2 * (3/4) < 1 := by
      linarith only [hw,mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ w.lo.le (by decide : 2 ≤ 8)) (by norm_num : (0:ℝ) ≤ 3/4)]
    have hy := pow_lt_one₀ (by positivity : 0 ≤ w.value^2*(3/4)) hx (by decide : (8:ℕ) ≠ 0)
    rw [← mul_pow,show w.value*(3/4)*w.value = w.value^2*(3/4) by ring]
    exact hy
  refine Rigidity.strict_of_interpolation (Q := D.vectorTrial) (D := D.vectorDerivative)
    (T := B.step) (A := D.derivativeLimit) (K := B.domain) hu
    (show 0 ≤ max C M from hC.le.trans (le_max_left _ _)) hr hv hp
    (fun j => (D.vectorDerivative_continuous j).continuousOn) (D.derivative_uniform B hn hw) ?_ ?_
  · intro j x hx
    exact (hc j x (B.step x) ((B.graph _ _).mpr ⟨hx,rfl⟩)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le _))
  intro j x hx y hy
  exact (hm j x (D.domain_region B hx) y (D.domain_region B hy)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (pow_nonneg (zero_le_one.trans hv) j)) (sq_nonneg _))

end UniqueCFT.Report.Radial.Step
end
