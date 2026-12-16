module

public import UniqueCFT.Lattice.Inner.Polygon.Deficit
public import UniqueCFT.Lattice.Inner.Polygon.Finite
public import UniqueCFT.Lattice.Inner.Radial.Lower
public import UniqueCFT.Entropy.Inner.Polygon.Radial
public import UniqueCFT.Selection.Inner.Polygon.Backward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare each rounded polygon with the square of the same
inradius. Their endpoint entropies are equal and the coefficients of
the common straight slope cancel exactly before time integration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon

variable {ν : CriticalState} {α p γ K H u A ρ C η : ℝ} {m n n₀ : ℕ}

namespace PolygonLabel

theorem upper_scale (ν : CriticalState) (hα : 0 < α) (hγ : 0 < γ)
    (hg : γ ≤ 1) (hp : p ≤ γ) (hm : 2 ≤ m) (hmn : m ≤ n) (t : ℝ) :
    1 + armReading ν α 1 t + (m:ℝ)^p * baseReading ν α p t ≤
      (n:ℝ)^γ * (1 + polygonMoment ν α γ t + baseReading ν α p t) := by
  rw [mul_add]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  exact add_le_add ((add_le_add_right (armReading_one_le_moment ν hα hγ hg t) 1).trans
    (le_mul_of_one_le_left (add_nonneg zero_le_one (polygonMoment_nonneg ν hα hγ t))
      (one_le_rpow hn hγ.le)))
    (mul_le_mul_of_nonneg_right (order_power hγ.le hp hm hmn) (baseReading_nonneg ν hα p t))

theorem squareDeviation_measurable (ν : CriticalState) (hn : 2 ≤ n) (u : ℝ) :
    Measurable (squareDeviation ν n u) :=
  ((measurable_polygonCost (planeEntropy ν) (by omega : 0 < n)
    (continuous_const.mul continuous_exp) continuous_exp).sub
    (measurable_polygonCost (planeEntropy ν) (by decide : 0 < 2)
      (continuous_const.mul continuous_exp) continuous_exp)).abs

theorem squareDeviation_compare (ν : CriticalState) (hα : 0 < α) (hg : γ < 1)
    (hn : 2 ≤ n) (hu : 1 ≤ u) {X : ℝ → ℝ} (hm : Measurable X)
    (hx : ∀ s, 0 ≤ X s) (t : ℝ) (hi : Weighted α X t)
    (hd : ∀ q : ℝ, 0 < q → ∀ᵐ x ∂volume.restrict (Iio (log q)),
      |deriv (fun z => polygonCost (planeEntropy ν) n q (exp z)) x -
        deriv (fun z => polygonCost (planeEntropy ν) 2 q (exp z)) x| ≤
      endpointKernel γ (log q - x) * X x) :
    Weighted α (squareDeviation ν n u) t ∧ smooth α (squareDeviation ν n u) t ≤
      discountMass α γ * (u^α * smooth α X t) := by
  have hp := zero_lt_one.trans_le hu
  rw [rpow_def_of_pos hp, mul_comm (log u) α]
  apply compare_backward hα hg hm hx hi (squareDeviation_measurable ν hn u)
    (fun _ => abs_nonneg _) (log_nonneg hu)
  intro s
  let q := u * exp s
  have hq : 0 < q := mul_pos hp (exp_pos _)
  have he : s + log u = log q := by rw [show q = u * exp s by rfl,
    log_mul hp.ne' (exp_pos _).ne', log_exp, add_comm]
  have ha : s ≤ log q := he ▸ le_add_of_nonneg_right (log_nonneg hu)
  rw [he]
  refine ⟨fun z => polygonCost (planeEntropy ν) n q (exp z),
    fun z => polygonCost (planeEntropy ν) 2 q (exp z),rfl,radial_ac (planeStripEntropy ν).site hn hq ha,
    radial_ac (planeStripEntropy ν).site le_rfl hq ha,?_,hd q hq⟩
  simp only [exp_log hq, cost_disk _ (by omega : 0 < n),cost_disk _ (by decide : 0 < 2)]

end PolygonLabel

open PolygonLabel

theorem RadialLower.budget (hl : RadialLower ν p K) (hu : RadialUpper ν α p H)
    (hα : 0 < α) (hγ : 0 < γ) (hg : γ < 1) (hp : p ≤ γ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) :
    RadialBudget ν α p γ (discountMass α γ * (H+H+K)) 0 := by
  intro n _ hn u hv t
  have hn' : 2 ≤ n := by omega
  obtain ⟨F,hF,f₀,hf,bf⟩ := hu n hn'
  obtain ⟨G,hG,g₀,hg',bg⟩ := hu 2 le_rfl
  let X := fun s => F s + G s + radialDeficit ν p γ K n s
  have hm : Measurable X := (hF.add hG).add (radialDeficit_measurable ν p γ K n)
  have hx (s : ℝ) : 0 ≤ X s :=
    add_nonneg (add_nonneg (f₀ s) (g₀ s)) (radialDeficit_nonneg ν p hγ hK n s)
  obtain ⟨hi₁,he₁⟩ := hf t
  obtain ⟨hi₂,he₂⟩ := hg' t
  obtain ⟨hi₃,he₃⟩ := radialDeficit_bound ν hα p hγ hK n t
  have hi : Weighted α X t := (hi₁.add hi₂).add hi₃
  have hu' := (by norm_num : (1:ℝ) ≤ 8).trans hv
  have hc := squareDeviation_compare ν hα hg hn' hu' hm hx t hi (by
    intro q hq
    filter_upwards [ae_restrict_mem measurableSet_Iio,
      lower_common hl hγ hp hK hn' le_rfl hq,lower_common hl hγ hp hK le_rfl hn' hq,
      bf q hq,bg q hq] with x hx' ha hb hf' hg''
    exact common_difference (endpointKernel_ge γ (sub_nonneg.mpr (mem_Iio.mp hx').le))
      (f₀ x) (g₀ x) ha hb hf' hg'')
  have he : smooth α X t ≤
      (H+H+K) * (n:ℝ)^γ * (1 + polygonMoment ν α γ t + baseReading ν α p t) := by
    unfold X
    rw [smooth_add (hi₁.add hi₂) hi₃,smooth_add hi₁ hi₂]
    have e₁ := he₁.trans (mul_le_mul_of_nonneg_left (upper_scale ν hα hγ hg.le hp hn' le_rfl t) hH)
    have e₂ := he₂.trans (mul_le_mul_of_nonneg_left (upper_scale ν hα hγ hg.le hp le_rfl hn' t) hH)
    exact (add_le_add (add_le_add e₁ e₂) he₃).trans_eq (by ring)
  refine ⟨hc.1,hc.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (rpow_nonneg (zero_le_one.trans hu') _)) (discountMass_nonneg α γ)).trans_eq (by ring)

theorem RadialFormula.bounds (hf : RadialFormula ν) (hu : RadialUpper ν α p H)
    (hs : SeamBudget ν uniform α A K ρ n₀)
    (hr : PolygonRange α p γ A K ρ) (hH : 0 ≤ H) (hα : α ≤ 1/8)
    (hγ : γ ≤ 1/4) (hρ : ρ ≤ π/2) (hc : Reserve p C η) :
    ∃ B δ L : ℝ, 0 < B ∧ 0 < δ ∧ 0 < L ∧ PolygonMean ν α p γ B ∧
      PolygonLoss ν α p C η δ L := by
  have hp : p ≤ γ := by
    have he := mul_nonneg hr.growth hr.power
    linarith only [he,hr.small,hr.power]
  have hl := hf.lower ⟨hc.power,hp.trans hr.short.le⟩
  exact (hl.budget hu hr.time hr.moment hr.short hp (by norm_num) hH).physical hs hr
    (mul_nonneg (discountMass_nonneg α γ) (by positivity)) hα hγ hρ hc

end UniqueCFT.Selection.FiniteArm
end
