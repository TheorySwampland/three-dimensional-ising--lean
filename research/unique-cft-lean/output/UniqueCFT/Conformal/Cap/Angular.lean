module

public import UniqueCFT.Conformal.Cap.Limit
public import UniqueCFT.Geometry.Cone.Angular.Data
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Positivity

/-!
# Angular measurability of the modular readings

At positive cutoff, neighboring directions are bounded from within
by a clipped dilation. At zero cutoff we use internal exhaustion by
these lower semicontinuous readings.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular.Inclusion Geometry.Wedge Geometry.Sector Filter Set MeasureTheory
open Geometry.Cone (tilted vertical turn mean CapSide)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : H} {t ε : ℝ}
    (ht : 0 < t) (hv : Admits G ξ (vertical t))
    (hc : ∀ θ, Admits G ξ (tilted 0 t θ))

include ht hv hc

theorem admits_tilted (he : ε ∈ Icc (0:ℝ) 1) (θ : ℝ) : Admits G ξ (tilted ε t θ) :=
  (hc θ).between hv (tilted_mono ht θ he.1) (tilted_le_vertical ht he.2 θ)

theorem tilted_lowerSemicontinuous (he : ε ∈ Ioc (0:ℝ) 1) :
    LowerSemicontinuous (fun θ => reading G ξ (tilted ε t θ)) := by
  intro θ a ha
  have h₁ := admits_tilted ht hv hc (Ioc_subset_Icc_self he) θ
  have h₂ := tilted_nonneg ht he.1.le θ
  have h₃ := tilted_le_vertical ht he.2 θ
  have h₄ := h₁.clipped_limit hv h₂ h₃
  obtain ⟨d,hd,h⟩ := (eventually_mem_nhdsWithin.and (h₄.eventually_const_lt ha) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ a < reading G ξ (clipped (tilted ε t θ) (vertical t) d)).exists
  have h₅ := h₁.between hv (le_clipped h₂ h₃ hd) inf_le_right
  filter_upwards [Metric.ball_mem_nhds θ (mul_pos hd he.1)] with φ hφ
  have hφ' : |φ-θ| < d * ε := by rwa [← Real.dist_eq]
  exact h.trans_le ((admits_tilted ht hv hc (Ioc_subset_Icc_self he) φ).anti h₅
    (le_inf (tilted_close ht he hd hφ'.le) (tilted_le_vertical ht he.2 φ)))

theorem tilted_measurable (he : ε ∈ Ioc (0:ℝ) 1) :
    Measurable (fun θ => reading G ξ (tilted ε t θ)) :=
  (tilted_lowerSemicontinuous ht hv hc he).measurable

theorem cap_lowerSemicontinuous :
    LowerSemicontinuous (fun θ => reading G ξ (tilted 0 t θ)) := by
  intro θ a ha
  have hl := reading_tilted_limit ht hv (hc θ)
  have ht' : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0:ℝ) 1 :=
    eventually_mem_nhdsWithin.and ((ge_mem_nhds one_pos :
      ∀ᶠ ε : ℝ in 𝓝 0, ε ≤ 1).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε,he,h⟩ := (ht'.and (hl.eventually_const_lt ha)).exists
  filter_upwards [tilted_lowerSemicontinuous ht hv hc he θ a h] with φ hφ
  exact hφ.trans_le ((hc φ).anti (admits_tilted ht hv hc (Ioc_subset_Icc_self he) φ)
    (tilted_mono ht φ he.1.le))

theorem cap_integrable {w : ℝ → ℝ} (hi : Integrable w turn)
    (hw : ∀ θ, reading G ξ (tilted 0 t θ) ≤ w θ) :
    Integrable (fun θ => reading G ξ (tilted 0 t θ)) turn := by
  apply ((integrable_const |reading G ξ (vertical t)|).add hi.norm).mono'
    (cap_lowerSemicontinuous ht hv hc).measurable.aestronglyMeasurable
  filter_upwards with θ
  have hb := (hc θ).anti hv (tilted_le_vertical ht zero_le_one θ)
  simp only [Real.norm_eq_abs,Pi.add_apply]
  exact abs_le.mpr ⟨by linarith only [hb,neg_le_abs (reading G ξ (vertical t)),abs_nonneg (w θ)],
    (hw θ).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩

theorem capSide_of_mean {b : ℝ} (hi : Integrable (fun θ => reading G ξ (tilted 0 t θ)) turn)
    (he : mean (fun θ => reading G ξ (tilted 0 t θ)) = b) :
    CapSide t b (fun ε θ => reading G ξ (tilted ε t θ)) :=
  ⟨_,hi,.of_forall fun θ => reading_tilted_limit ht hv (hc θ),he⟩

end UniqueCFT.Entropy.Sector
end
