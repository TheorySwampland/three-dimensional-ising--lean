module

public import StressTensor.IsingIII.RealTime.Band.Cut

/-! Inversion of the actual heat semigroup on a unit energy band.
The growing exponential occurs only inside a compact frequency packet.
No global negative-time heat operator is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open scoped Real InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {n : ℕ} {x : E} {f g : TestLine}

/-- Holomorphic continuation on a compact packet is multiplication
by the complex time phase, with the original Fourier sign. -/
theorem continuation_packet (hU : PositiveSpectrum U)
    {z : ℂ} (hz : 0 ≤ z.im) (hf : HasCompactSupport (f : ℝ → ℂ)) (x : E) :
    continuation hU z (packet U f x) = packet U (twist f hf z) x := by
  refine tendsto_nhds_unique (regularized_tendsto hU _ hz) ?_
  refine (((packet U (twist f hf z)).continuous.tendsto x).comp (packet_tendsto U x)).congr
    fun k => ?_
  rw [Function.comp_apply, regularized, ← packet_product, ← packet_product]
  refine DFunLike.congr_fun (packet_congr hU ?_) x
  intro p _
  simp only [multiplierProduct_apply, twist_apply]
  ring

def mask (n : ℕ) : TestLine := cut (edge_pos n) (edge_lt (n+1))

theorem mask_compact (n : ℕ) : HasCompactSupport (mask n : ℝ → ℂ) := compact_cut _ _

theorem mask_one {p : ℝ} (hp : 0 ≤ p) (hb : angular p ≤ (n : ℝ) + 1) :
    mask n p = 1 := cut_one _ _ hp (le_edge.mpr (by simpa using hb))

theorem mask_fixed (hU : PositiveSpectrum U) (hx : x ∈ space U n) :
    packet U (mask n) x = x := cut_fixed hU hx.1 (edge_lt (n+1))

def inverseTest (n : ℕ) (h : ℝ) : TestLine :=
  twist (mask n) (mask_compact n) (-(vertical h))

theorem inverseTest_compact (n : ℕ) (h : ℝ) :
    HasCompactSupport (inverseTest n h : ℝ → ℂ) :=
  (mask_compact n).mul_left (f := phase (-(vertical h)))

theorem inverseTest_norm (n : ℕ) (h p : ℝ) (hp : 0 ≤ p)
    (hb : angular p ≤ (n : ℝ) + 1) :
    ‖inverseTest n h p‖ = Real.exp (angular p * h) := by
  rw [inverseTest, twist_apply, mask_one hp hb, mul_one, phase, Complex.norm_exp]
  simp [frequency, vertical, angular, Complex.mul_re, Complex.mul_im]
  ring

/-- The inverse multiplier after orthogonal projection. -/
def lift (U : OneParameterUnitaryGroup E) (n : ℕ) (h : ℝ) : E →L[ℂ] E :=
  (packet U (inverseTest n h)).comp (proj U n)

variable {h : ℝ}

theorem heat_lift (hU : PositiveSpectrum U) (n : ℕ) (hh : 0 ≤ h) (x : E) :
    (groupHeat hU).T h (lift U n h x) = proj U n x := by
  change continuation hU (vertical h) (packet U (inverseTest n h) (proj U n x)) = _
  rw [continuation_packet hU (by simpa using hh) (inverseTest_compact n h)]
  have he : twist (inverseTest n h) (inverseTest_compact n h) (vertical h) = mask n := by
    apply SchwartzMap.ext
    intro p
    rw [twist_apply, inverseTest, twist_apply, ← mul_assoc, phase, phase, ← Complex.exp_add,
      neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [he, mask_fixed hU (proj_mem U n x)]

theorem norm_lift_exp (hU : PositiveSpectrum U) (n : ℕ) (hh : 0 ≤ h) (x : E) :
    ‖lift U n h x‖ ≤ Real.exp (((n : ℝ) + 1) * h) * ‖proj U n x‖ := by
  refine norm_packet hU (proj_mem U n x) (Real.exp_pos _).le ?_
  intro p hp hb
  have hp' : 0 ≤ p :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg n).trans hp) Real.two_pi_pos
  rw [inverseTest_norm n h p hp' hb]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hh)

theorem norm_lift_proj (hU : PositiveSpectrum U) (n : ℕ) (hh : 0 ≤ h)
    (hn : ((n : ℝ) + 1) * h ≤ 1) (x : E) :
    ‖lift U n h x‖ ≤ Real.exp 1 * ‖proj U n x‖ :=
  (norm_lift_exp hU n hh x).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hn) (norm_nonneg _))

theorem norm_lift (hU : PositiveSpectrum U) (n : ℕ) (hh : 0 ≤ h)
    (hn : ((n : ℝ) + 1) * h ≤ 1) (x : E) :
    ‖lift U n h x‖ ≤ Real.exp 1 * ‖x‖ :=
  (norm_lift_proj hU n hh hn x).trans
    (mul_le_mul_of_nonneg_left (norm_proj U n x) (Real.exp_pos _).le)

theorem lift_proj (U : OneParameterUnitaryGroup E) (n : ℕ) (h : ℝ) (x : E) :
    lift U n h (proj U n x) = lift U n h x := by
  simp only [lift, ContinuousLinearMap.comp_apply, proj_eq_self (proj_mem U n x)]

end StressTensor.IsingIII.RealTime.Band
end
