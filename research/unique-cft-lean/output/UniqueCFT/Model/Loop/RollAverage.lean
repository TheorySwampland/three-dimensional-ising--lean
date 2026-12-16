module

public import UniqueCFT.Model.Loop.RollCharge
public import UniqueCFT.Selection.Loop.RollDominated
import Mathlib.Tactic.Linarith

/-! The finite moving charges have one bound through the entire
contraction of the short front. Thus taking the lattice limit and
then the shrinking limit uses only two ordinary dominated integrals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Metric Real Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open Geometry.Roll Selection Selection.Loop Inner.Saturation
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {x k κ ℓ C : ℝ} {u : RollPoint}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

theorem average_front
    (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t (GNS.unitContact hμ hR) r)
    (hQ : Q.Centered) (hC : 0 < C) (hB : ∀ z, Q.weight z ≤ C)
    (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ ℓ : ℝ, 0 ≤ ℓ → k+2*(ℓ*C) ≤ x/2 →
    (∀ u, OnArc u → Tendsto (fun n => Q.frontRead (planeEntropy ν) (t n) x k ℓ u)
      atTop (𝓝 (frontCharge hμ hR Q x k ℓ u))) →
    Integrable (frontCharge hμ hR Q x k ℓ) Q.rollLaw ∧
      (∀ u, OnArc u → ‖frontCharge hμ hR Q x k ℓ u‖ ≤ D) ∧
      Tendsto (fun n => ∫ u, Q.frontRead (planeEntropy ν) (t n) x k ℓ u ∂Q.rollLaw)
        atTop (𝓝 (∫ u, frontCharge hμ hR Q x k ℓ u ∂Q.rollLaw)) := by
  obtain ⟨D,hD,hu⟩ := front_uniform_read hg Q hx
  refine ⟨D,hD,?_⟩
  intro ℓ hh hb ht
  have hv : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; exact hx.2
  have hk' : k ≤ 1 := by linarith only [hb,hx.2,mul_nonneg hh hC.le]
  refine roll_dominated (fun n =>
    (Q.frontRead_aemeasurable (planeEntropy ν) (t n) ℓ hv hk').aestronglyMeasurable) ?_ ht
  filter_upwards [hu] with n hn u ha
  have he := ha.length hQ hB hh
  exact hn u ha k hk ℓ he.1 ((add_le_add le_rfl he.2).trans hb)

theorem average_linear
    (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t (GNS.unitContact hμ hR) r)
    (hQ : Q.Centered) (hB : ∀ z, Q.weight z ≤ C)
    (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048))
    (hh : 0 ≤ ℓ) (hb : 2*(ℓ*C) ≤ x/2)
    (ht : ∀ u, OnArc u → Tendsto (fun n => Q.linearRead (planeEntropy ν) (t n) x κ ℓ u)
      atTop (𝓝 (linearCharge hμ hR Q x κ ℓ u))) :
    Integrable (linearCharge hμ hR Q x κ ℓ) Q.rollLaw ∧
      Tendsto (fun n => ∫ u, Q.linearRead (planeEntropy ν) (t n) x κ ℓ u ∂Q.rollLaw)
        atTop (𝓝 (∫ u, linearCharge hμ hR Q x κ ℓ u ∂Q.rollLaw)) := by
  obtain ⟨D,_,hu⟩ := straight_uniform_read hg Q hκ hx
  have hv : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  have hr : ∀ᶠ n in atTop, ∀ u, OnArc u → ‖Q.linearRead (planeEntropy ν) (t n) x κ ℓ u‖ ≤ D := by
    filter_upwards [hu] with n hn u ha
    exact hn u ha ℓ ((ha.length hQ hB hh).2.trans hb)
  have he := roll_dominated (fun n =>
    (Q.linearRead_aemeasurable (planeEntropy ν) (t n) ℓ hv hκ.1.le).aestronglyMeasurable) hr ht
  exact ⟨he.1,he.2.2⟩

theorem average_shrink (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t (GNS.unitContact hμ hR) r)
    (hQ : Q.Centered) (hC : 0 < C) (hB : ∀ z, Q.weight z ≤ C)
    (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k)
    (hh : 0 ≤ ℓ) (hb : k+2*(ℓ*C) ≤ x/2) (hk' : k < x/2)
    (ht : ∀ m ∈ Icc 0 ℓ, ∀ u, OnArc u →
      Tendsto (fun n => Q.frontRead (planeEntropy ν) (t n) x k m u)
        atTop (𝓝 (frontCharge hμ hR Q x k m u))) :
    Tendsto (fun v => ∫ u, frontCharge hμ hR Q x k (v*ℓ) u ∂Q.rollLaw)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have := Q.rollLaw_finite
  obtain ⟨D,_,hd⟩ := average_front hg hQ hC hB hx hk
  have hf : ∀ᶠ v : ℝ in 𝓝[>] 0, Integrable (frontCharge hμ hR Q x k (v*ℓ)) Q.rollLaw ∧
      ∀ᵐ u ∂Q.rollLaw, ‖frontCharge hμ hR Q x k (v*ℓ) u‖ ≤ D := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with v hv
    have hm : v*ℓ ∈ Icc 0 ℓ :=
      ⟨mul_nonneg hv.1.le hh,mul_le_of_le_one_left hh hv.2⟩
    have hu := hd (v*ℓ) hm.1
      (by linarith only [hb,mul_le_mul_of_nonneg_right hm.2 hC.le]) (ht _ hm)
    exact ⟨hu.1,(ae_onArc Q).mono hu.2.1⟩
  have hz : ∀ᵐ u ∂Q.rollLaw, Tendsto (fun v => frontCharge hμ hR Q x k (v*ℓ) u)
      (𝓝[>] (0:ℝ)) (𝓝 ((fun _ : RollPoint => (0:ℝ)) u)) :=
    (ae_onArc Q).mono fun _ hu => h.sample_shrink hα hQ hx hk hh hk' hu
  have he := tendsto_integral_filter_of_dominated_convergence (fun _ => D)
    (hf.mono fun _ ht => ht.1.aestronglyMeasurable) (hf.mono fun _ ht => ht.2) (integrable_const _) hz
  simpa only [integral_zero] using he

end UniqueCFT.FixedArmLimit
end
