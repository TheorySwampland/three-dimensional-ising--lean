module

public import StressTensor.Shear.Matrix.Representation
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity on separated configurations by keeping all spherical
cuts fixed throughout a neighborhood. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x y u : Space μ}
    {n : ℕ} {z : Config 2 n}

theorem radius_continuous : Continuous (radius : Point 2 → ℝ) := by
  unfold radius
  fun_prop

theorem room_exists (hz : Function.Injective z) (hz₀ : ∀ i, z i ≠ 0) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ (∀ i, 2*r < radius (z i)) ∧
      (∀ i, radius (z i) + r < R) ∧ (∀ i j, i ≠ j → 2*r < radius (z i-z j)) := by
  have hi : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, 2*r < radius (z i) := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_const.mul continuous_id).continuousAt.eventually_lt_const
      (by simpa using UniqueCFT.radius_pos_of_ne _ (hz₀ i))
  have hd : ∀ᶠ r : ℝ in 𝓝 0, ∀ i j, i ≠ j → 2*r < radius (z i-z j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hp := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr (hz.ne hij))
    have he : ∀ᶠ r : ℝ in 𝓝 0, 2*r < radius (z i-z j) :=
      (continuous_const.mul continuous_id).continuousAt.eventually_lt_const (by simpa using hp)
    exact he.mono fun _ h _ => h
  obtain ⟨r,⟨h₁,h₂⟩,hr⟩ := (((hi.and hd).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  have ho : ∀ᶠ R : ℝ in atTop, ∀ i, radius (z i) + r < R :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨R,h₃,h₄⟩ := (ho.and (eventually_gt_atTop r)).exists
  exact ⟨r,R,hr,h₄,h₁,h₃,h₂⟩

theorem fixed_continuous (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hu : Mode hcf.1 Δ u) (r R ρ : ℝ) :
    Continuous (fun z : Config 2 n => ∫ ω, profile hcf.1 x r ω *
      ((∏ i, point hμ hcf.1 u (z i) ρ ω) * outer hcf.1 y R ω) ∂μ.toMeasure) := by
  let F (z : Config 2 n) : Option (Option (Fin n)) → Ambient μ
    | none => profile hcf.1 x r
    | some none => outer hcf.1 y R
    | some (some i) => point hμ hcf.1 u (z i) ρ
  have hc : Continuous (fun z => integralProduct (μ := μ) (F z)) := by
    refine integralProduct_continuous (f := F) ?_ ?_
    · rintro (_|(_|i))
      · exact continuous_const
      · exact continuous_const
      · exact (point_continuous hμ hcf.1 u ρ).comp (continuous_apply i)
    rintro (_|(_|i))
    · obtain ⟨C,hC⟩ := profile_bounded hμ hcf.1 hx r
      exact ⟨|C|,abs_nonneg _,fun _ => hC.mono fun _ ht => ht.trans (le_abs_self _)⟩
    · obtain ⟨C,hC⟩ := outer_bounded hμ hcf.1 hy R
      exact ⟨|C|,abs_nonneg _,fun _ => hC.mono fun _ ht => ht.trans (le_abs_self _)⟩
    obtain ⟨C,hC,h⟩ := point_bound hμ hcf.1 hu ρ
    exact ⟨C,hC,fun z => h (z i)⟩
  refine hc.congr fun q => ?_
  rw [integralProduct]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Fintype.prod_option,Fintype.prod_option,mul_comm (F q (some none) ω)]

theorem continuous (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hu : Mode hcf.1 Δ u)
    (hz : Function.Injective z) (hz₀ : ∀ i, z i ≠ 0) :
    ContinuousAt (fun z : Config 2 n => matrix hμ hcf.1 x y u (List.ofFn z)) z := by
  obtain ⟨r,R,hr,hR,hi,ho,hd⟩ := room_exists hz hz₀
  have h₁ : ∀ᶠ q : Config 2 n in 𝓝 z, ∀ i, 2*r < radius (q i) :=
    eventually_all.mpr fun i => ((radius_continuous.comp (continuous_apply i)).tendsto z).eventually_const_lt (hi i)
  have h₂ : ∀ᶠ q : Config 2 n in 𝓝 z, ∀ i, radius (q i) + r < R :=
    eventually_all.mpr fun i => (((radius_continuous.comp (continuous_apply i)).tendsto z).add_const r).eventually_lt_const (ho i)
  have h₃ : ∀ᶠ q : Config 2 n in 𝓝 z, ∀ i j, i ≠ j → 2*r < radius (q i-q j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have he := (radius_continuous.comp ((continuous_apply i).sub (continuous_apply j))).tendsto z
    exact (he.eventually_const_lt (hd i j hij)).mono fun _ h _ => h
  refine (fixed_continuous hμ hcf hx hy hu r R r).continuousAt.congr ?_
  filter_upwards [h₁,h₂,h₃] with q H₁ H₂ H₃
  exact (representation hμ hcf hx hy hu q r R r hr (hr.trans hR) hr hR.le
    (fun i => by rw [← two_mul]; exact (H₁ i).le)
    (fun i => (H₂ i).le) (fun i j hij => (H₃ i j hij).le)).symm

end StressTensor.Shear.Element
end
