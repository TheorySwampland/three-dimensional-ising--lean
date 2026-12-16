module

public import UniqueCFT.Lattice.FiniteArm.Secant
public import UniqueCFT.Entropy.FiniteArm.Spatial

/-!
# One unit arm controls all finite lengths at almost every radius

Fatou is first applied to the unit arm only. At each resulting regular
radius, all positive lengths are handled deterministically by monotonicity
of the extended spatial contact and concavity on the original lattice.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Loop TopologicalSpace
open UniqueCFT.Entropy UniqueCFT.Entropy.FiniteArm Sweep
open QFTModel.Ising3D ContactTransfer
open scoped ENNReal

def unitEnvelope (ν : CriticalState) (t : ℕ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  liminf (fun j => ENNReal.ofReal (latticeSecant ν 1 (t j+s))) atTop

variable {ν : CriticalState} {α s u v B : ℝ} {t : ℕ → ℝ}

theorem unitEnvelope_finite (hα : 0 < α)
    (hb : ∀ j, armReading ν α 1 (t j) ≤ B) : ∀ᵐ s, unitEnvelope ν t s ≠ ⊤ := by
  let F (j : ℕ) (s : ℝ) := ENNReal.ofReal (latticeSecant ν 1 (t j+s))
  have hm (j) : Measurable (F j) :=
    ((latticeSecant.measurable ν zero_le_one).comp
      (measurable_const.add measurable_id)).ennreal_ofReal
  have hi (j) : (∫⁻ s, F j s ∂timeMeasure α) ≤ ENNReal.ofReal B := by
    have he := (timeMeasure.integrable_iff hα _).mpr (latticeSecant.weighted ν hα zero_lt_one (t j))
    have hp : 0 ≤ᵐ[timeMeasure α] (fun s => latticeSecant ν 1 (t j+s)) :=
      Eventually.of_forall fun _ => (latticeSecant.bounds ν zero_lt_one _).1
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal he hp,timeMeasure.smooth hα]
    exact ENNReal.ofReal_le_ofReal (hb j)
  have hu : (∫⁻ s, unitEnvelope ν t s ∂timeMeasure α) ≤ ENNReal.ofReal B :=
    (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' (Frequently.of_forall hi))
  have hx : Measurable (unitEnvelope ν t) := Measurable.liminf hm
  exact (timeMeasure.ae_iff hα).mp ((ae_lt_top hx (hu.trans_lt ENNReal.ofReal_lt_top).ne).mono
    fun _ h => h.ne)

/-- For long arms use their secant at length one on the original lattice. -/
theorem contactLimit_unit (ν : CriticalState) (t : ℕ → ℝ)
    (hu : exp s ≤ u) (hv : 0 < v) :
    contactLimit (planeEntropy ν) (fun j => exp (t j)) (fun _ => exp s) u v ≤
      ENNReal.ofReal (u / exp s) * unitEnvelope ν t s := by
  unfold contactLimit unitEnvelope
  rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
  have h := planeStripEntropy ν
  have hu' := (exp_pos s).trans_le hu
  have hs := mul_pos (exp_pos (t j)) (exp_pos s)
  have hl := mul_pos (exp_pos (t j)) hu'
  have hf := secant_antitone (excess_concave h.submod h.translate h.nonneg (exp (t j)*exp s))
    (excess_zero _ _).ge hs hl (mul_le_mul_of_nonneg_left hu (exp_pos _).le)
  rw [div_le_div_iff₀ hl hs] at hf
  rw [← ENNReal.ofReal_mul (div_pos hu' (exp_pos s)).le]
  apply ENNReal.ofReal_le_ofReal
  refine (contact_le_excess h.submod h.translate h.nonneg _ hl.le (mul_pos (exp_pos _) hv).le).trans ?_
  rw [latticeSecant,one_mul,div_one,exp_add,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  exact le_of_mul_le_mul_left (by linarith only [hf]) (exp_pos (t j))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H] {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

/-- In particular the extended chain has finite entries for every
finite nonnegative arm at each regular logarithmic radius. -/
theorem law_of_unit (hΩ : ‖Ω‖ = 1) (ht : Tendsto t atTop atTop)
    (hn : StraightNet Ω M (exp s))
    (hp : NetTrials Ω M (exp s) (fun j => exp (t j)) (fun _ => exp s))
    (hf : unitEnvelope ν t s ≠ ⊤) : Law (netContact Ω M (exp s)) := by
  apply Law.of_net hn hΩ
  intro a ha
  let u := max a (exp s)
  have hu : exp s ≤ u := le_max_right _ _
  refine ⟨ENNReal.ofReal (u/exp s) * unitEnvelope ν t s,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf,?_⟩
  intro b hb
  exact (cut_mono_left hn hΩ ha hb (le_max_left _ _)).trans
    ((hp.le_contactLimit ν hΩ (exp_pos _) ((exp_pos s).trans_le hu) hb
      tendsto_const_nhds (tendsto_exp_atTop.comp ht)).trans (contactLimit_unit ν t hu hb))

theorem ae_law_of_unit (hΩ : ‖Ω‖ = 1) (hα : 0 < α) (ht : Tendsto t atTop atTop)
    (hn : ∀ᵐ s, StraightNet Ω M (exp s))
    (hp : ∀ᵐ s, NetTrials Ω M (exp s) (fun j => exp (t j)) (fun _ => exp s))
    (hb : ∀ j, armReading ν α 1 (t j) ≤ B) :
    ∀ᵐ s, Law (netContact Ω M (exp s)) := by
  filter_upwards [hn,hp,unitEnvelope_finite hα hb] with s hs hx hu
  exact law_of_unit hΩ ht hs hx hu

end UniqueCFT.Selection.FiniteArm
end
