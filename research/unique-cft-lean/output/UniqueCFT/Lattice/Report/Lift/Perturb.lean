module

public import UniqueCFT.Lattice.Report.Lift.Interior
import Mathlib.Tactic.Linarith

/-! Perturb a probability kernel by a bounded field direction. At
small parameters the rows stay strictly positive and the entire
variation is the usual block update. Its derivative still reads
only the original local field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D Coupling
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {K : Kernel P.menu.A} {n : ℕ} {hn : 0 < n} {m z : ℝ}

def Permitted (K : Kernel P.menu.A) (L : Direction P i) (z : ℝ) : Prop :=
  ∀ X b, 0 < (K X).mass b + z * L.val b X

theorem Floor.small (h : Floor K m) (hm : 0 < m) (L : Direction P i) :
    ∀ᶠ z in 𝓝 (0 : ℝ), Permitted K L z := by
  obtain ⟨C,hC⟩ := L.bounded
  have ht : Tendsto (fun z : ℝ => |z| * C) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using
      (continuous_abs.continuousAt (x := (0:ℝ)) |>.tendsto).mul_const C
  filter_upwards [ht.eventually_lt_const hm] with t ht X b
  have hu : |t * L.val b X| < m := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hC b X) (abs_nonneg _)).trans_lt ht
  linarith only [h X b,(abs_lt.mp hu).1]

variable {L : Direction P i}

def perturb (K : Kernel P.menu.A) (L : Direction P i) (z : ℝ) : Kernel P.menu.A := by
  classical
  exact if h : Permitted K L z then fun X =>
    ⟨fun b => (K X).mass b + z * L.val b X, h X, by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,(K X).total,L.zero,mul_zero,add_zero]⟩
    else K

theorem Permitted.mass (h : Permitted K L z) (X : TemperedField) (b : P.menu.A) :
    (perturb K L z X).mass b = (K X).mass b + z * L.val b X := by
  simp [perturb,h]

theorem Local.perturb (hk : Local K (P.menu.radius i)) (L : Direction P i) (z : ℝ) :
    Local (Lift.perturb K L z) (P.menu.radius i) := by
  intro b
  by_cases h : Permitted K L z
  · simp only [h.mass]
    exact (hk b).add (measurable_const.mul (L.localAt b))
  simpa only [Lift.perturb,dite_eq_right h] using hk b

theorem Parity.perturb (hk : Parity K P.menu.flip) (L : Direction P i) (z : ℝ) :
    Parity (Lift.perturb K L z) P.menu.flip := by
  intro X b
  by_cases h : Permitted K L z
  · rw [h.mass,h.mass,hk X b,L.flip]
  simpa only [Lift.perturb,dite_eq_right h] using hk X b

theorem Permitted.variation_eq (h : Permitted K L z) (n : ℕ) (hn : 0 < n)
    (Δ α β : ℝ) (b : P.menu.A) (X : TemperedField) :
    variation K L n hn Δ α β b X z = (after P i (perturb K L z) n hn Δ (α+z*β) X).mass b := by
  simp only [variation,after,product,Law.bind,Law.mean,Law.array,h.mass]

theorem Interior.response (h : Interior P i n)
    (hk : Local K (P.menu.radius i)) (hf : Floor K m) (hm : 0 < m)
    (L : Direction P i) (Δ α β : ℝ) (b : P.menu.A) :
    Measurable[localField (Metric.ball 0 (P.menu.radius i))]
      (Lift.response K L n hn Δ α β b) := by
  let _ : MeasurableSpace TemperedField := localField (Metric.ball 0 (P.menu.radius i))
  obtain ⟨r,_,hr,hs⟩ := h.support hn
  let J (z : ℝ) (X : TemperedField) :=
    (after P i (perturb K L z) n hn Δ (α+z*β) X).mass b
  have hj (z : ℝ) : Measurable (J z) :=
    ((hs (hk.perturb L z) Δ _).mono hr.le) b
  have hz : Permitted K L 0 := mem_of_mem_nhds (hf.small hm L)
  apply measurable_of_tendsto_metrizable' (f := fun z X => z⁻¹ • (J z X - J 0 X))
    (𝓝[≠] (0:ℝ)) (fun z => ((hj z).sub (hj 0)).const_smul z⁻¹)
  apply tendsto_pi_nhds.mpr
  intro X
  apply (hasDerivAt_iff_tendsto_slope_zero.mp (variation_deriv K L n hn Δ α β b X)).congr'
  filter_upwards [(hf.small hm L).filter_mono nhdsWithin_le_nhds] with z hz'
  rw [zero_add,hz'.variation_eq,hz.variation_eq]

end UniqueCFT.Report.Lift
end
