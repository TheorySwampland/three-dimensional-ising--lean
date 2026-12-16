module

public import UniqueCFT.Conformal.Domain.Smooth

/-! Keeping the heat clock fixed while the real-time window shrinks.
The tail on each bounded approximant is tested before smoothing, so
it passes to the limit by continuity of bounded operators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {M : ModularAction E}

/-- The imaginary time is u in physical units and is independent of the
additional smoothing width h. -/
def PhysicalTail (P : Resolution M) (S : Heat U) (f : ℝ → ℝ) (h : ℝ)
    (x : E) (B c : ℝ) : Prop :=
  ∀ n : ℕ, ∀ s ∈ tsupport f, ∀ u : ℝ, 0 < u → u ≤ 1 →
    ‖P.high n (S.T u (U.U (h * s) x))‖ ≤ 2 * B * Real.exp (-(c * u^3 * 16^n))

namespace PhysicalTail

variable {P : Resolution M} {S : Heat U} {h c B : ℝ} {f : ℝ → ℝ} {x : E}

theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {v : ι → E}
    (hv : Tendsto v l (𝓝 x)) (ht : ∀ᶠ j in l, PhysicalTail P S f h (v j) B c) :
    PhysicalTail P S f h x B c := by
  intro n s hs u hu hu'
  have hc : Continuous (fun y => P.high n (S.T u (U.U (h * s) y))) :=
    (P.high n).continuous.comp ((S.T u).continuous.comp (U.U (h * s)).continuous)
  exact le_of_tendsto ((hc.tendsto x).comp hv).norm
    (ht.mono fun _ h' => h' n s hs u hu hu')

theorem relative (ht : PhysicalTail P S f h x B c) (hh : 0 < h) (hh' : h ≤ 1) :
    ThermalTail P S f h x B (c * h^3) := by
  intro n s hs u hu hu'
  have he := ht n s hs (h*u) (mul_pos hh hu) ((mul_le_of_le_one_left hu.le hh').trans hu')
  simpa only [mul_pow, ← mul_assoc] using he

theorem sample (ht : PhysicalTail P S f h x B c)
    (hf : Continuous f) (hc : HasCompactSupport f) (hB : 0 ≤ B) (hc₀ : 0 < c)
    (n : ℕ) {k : ℕ} (hk : 0 < k) (hk' : k ≤ 5) :
    ‖P.high n (S.T (k * heatWidth n) (window U f h x))‖ ≤
      (∫ s : ℝ, |f s|) * (2 * B * (heatCost c * (1/32 : ℝ)^n)) := by
  refine norm_test_window ((P.high n).comp (S.T (k * heatWidth n))) hf hc ?_
  intro s hs
  have hu : 0 < (k : ℝ) * heatWidth n := mul_pos (by positivity) (heatWidth_pos n)
  exact (ht n s hs _ hu (heat_sample_le hk' n)).trans
    (mul_le_mul_of_nonneg_left (heat_exp_le hc₀ hk n) (by positivity))

/-- This bound survives h tending to zero. The fifth derivative of the
original orbit replaces the fifth derivative of the additional kernel. -/
theorem uniform (ht : PhysicalTail P S f h x B c) (hx : SmoothVector U x)
    (hf : Continuous f) (hc : HasCompactSupport f) (hB : 0 ≤ B) (hc₀ : 0 < c) :
    P.Tail ((∫ s : ℝ, |f s|) * (62 * B * heatCost c + ‖(velocity U)^[5] x‖))
      (window U f h x) := by
  intro n
  have hu := heatWidth_pos n
  refine (S.norm_test_le (P.high n) hu.le 5
    (fun _ hk hk' => ht.sample hf hc hB hc₀ n hk hk')).trans ?_
  have hd := (P.contract n _).trans (hx.norm_difference_window S hu.le 5 hf hc h)
  have ha : 0 ≤ ∫ s : ℝ, |f s| := integral_nonneg fun _ => abs_nonneg _
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (heatWidth_fifth n) (norm_nonneg ((velocity U)^[5] x))) ha
  exact (add_le_add_right (hd.trans he) _).trans_eq (by ring)

end PhysicalTail
end UniqueCFT.Diamond.Domain
end
