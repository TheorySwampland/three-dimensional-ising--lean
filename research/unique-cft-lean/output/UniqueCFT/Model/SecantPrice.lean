module

public import UniqueCFT.Model.IsolatedSecant
public import UniqueCFT.Model.CapPrice
public import UniqueCFT.Entropy.Isolated.FixedBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The fixed positive-length secant bounds every marked cap at almost every
radius. Summing over quadrupled radii gives a single fee independent of
the length. Its two dyadic tails are summable, and the same series
controls shallow openings on an unbounded sequence of radii.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set Real MeasureTheory Entropy Entropy.Isolated Entropy.Planar Entropy.Pulse
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {g : ℝ → ℝ} {α C y r : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

theorem Budget.overhead (hb : Budget α y g) (hC : 0 ≤ C) :
    Budget α (y+C) (fun s => g s+C) := by
  have hc : MeanBound α (fun _ => C) C := by
    refine ⟨(Loop.kernel_integrable hb.positive).mul_const C,?_⟩
    rw [integral_mul_const,Loop.kernel_mass hb.positive,one_mul]
  exact (hb.mean.add hc).budget hb.positive (hb.measurable.add measurable_const)
    (fun _ => add_nonneg (hb.nonneg _) hC)

def secantPrice (g : ℝ → ℝ) (s : ℝ) := g s + 2 * radiusSeries g s

theorem Budget.price (hb : Budget α y g) (ha : α < 1/2) :
    Budget α (y + 2 * ((1-tailRatio (2*α))⁻¹ * y)) (secantPrice g) := by
  have hq := (hb.radius_series ha).2
  exact (hb.mean.add (hq.mean.scale zero_le_two)).budget hb.positive
    (hb.measurable.add (measurable_const.mul hq.measurable))
    (fun _ => add_nonneg (hb.nonneg _) (mul_nonneg zero_le_two (hq.nonneg _)))

theorem stepCost_secantFee (g : ℝ → ℝ) (hr : 0 < r) (L : ℝ) (n : ℕ) :
    stepCost r L (secantFee g) n = 2*L/r * radiusTerm g n (log r) := by
  have hpow : (1/2:ℝ)^n = (2:ℝ)^n / 4^n := by rw [← div_pow]; norm_num
  rw [stepCost,secantFee,radiusTerm,shifted,log_mul (by positivity) hr.ne',hpow]
  field_simp

theorem seriesCost_secantFee (g : ℝ → ℝ) (hr : 0 < r) (L : ℝ) :
    seriesCost r L (secantFee g) = L/r * secantPrice g (log r) := by
  rw [seriesCost]
  simp_rw [stepCost_secantFee g hr,tsum_mul_left]
  rw [secantPrice,radiusSeries,secantFee]
  ring

theorem Budget.secant_summable (hb : Budget α y g) (ha : α < 1/2) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ∀ L : ℝ, Summable (stepCost r L (secantFee g)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    log_quasiMeasurePreserving.tendsto_ae.eventually (hb.radius_series ha).1] with r hr hs L
  exact (hs.mul_left (2*L/r)).congr fun n => (stepCost_secantFee g hr L n).symm

theorem Budget.secant_fixed (hb : Budget α y g) (ha : α < 1/2)
    (hi : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), BoundAt Ω M (secantFee g) r) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), FixedBoundAt Ω M (secantPrice g (log r)) r := by
  filter_upwards [hi] with r h
  intro L m e hm hl he hr hx hL
  have hr' := he.trans hr
  refine (h hm hl he hr hx).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [seriesCost_secantFee g hr']
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hr').mpr (by linarith only [hr',hL]))
    ((hb.price ha).nonneg _)

theorem Budget.secant_thin (hb : Budget α y g) (ha : α < 1/2)
    (hi : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), BoundAt Ω M (secantFee g) r) : ThinControl Ω M := by
  obtain ⟨r,hr,hw⟩ := exists_cap_radius one_pos one_lt_two ((hb.secant_summable ha).and hi)
  have hs : ∀ L, Summable (stepCost r L (secantFee g)) := by
    simpa only [pow_zero,one_mul] using (hw 0).1
  exact ⟨r,secantFee g,fun {_ _} hm hl =>
    ⟨one_pos.trans hr.1,hm,hl,hs _,fun n _ he hr hx => (hw n).2 hm hl he hr hx⟩⟩

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {t : ℕ → ℝ}

theorem isolated_of_secant (hμ : IsSubsequentialScalingLimit ν p (fun n => exp (-t n)) μ)
    (D : Records μ) (ht : Tendsto t atTop atTop) (hb : Budget α y g) (ha : α < 1/2)
    (hc : Isolated.StripConstant ν C) (hf : ∀ᵐ s, SecantBound ν t s (g s)) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      BoundAt (Planar.vacuum globalGerm μ.toMeasure) D.net (secantFee (fun s => g s+C)) r := by
  have hh := hb.overhead hc.1
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hh.secant_summable ha,
    ae_cap_radii (adjacent_of_secant hμ D ht hc hf)] with r hr hs hi
  have hr' : 0 < r := hr
  intro L m e hm hl he hR hx
  exact boundAt_of_adjacent (g := secantFee (fun s => g s+C)) (R := r)
    (norm_vacuum globalGerm μ.toMeasure) (D.local_of_limit (ν := ν) hμ)
    (D.rigid_of_limit (ν := ν) hμ) (Isolated.openLimit D hμ)
    (fun n => div_nonneg (hh.nonneg (log (4^n*r))) (show 0 ≤ 4^n*r by positivity)) hi hs hm hl he hR hx

end UniqueCFT.Selection.FiniteArm
end
