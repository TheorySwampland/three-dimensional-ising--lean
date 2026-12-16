module

public import UniqueCFT.Selection.Loop.Splice.Coordinate
public import UniqueCFT.Selection.Loop.Splice.Label
import Mathlib.Tactic.Positivity

/-! A fixed upper density for the pair of physical coordinates
(total radius, active radius), independent of the mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Splice

open Real MeasureTheory Set Filter
open scoped ENNReal

def interval := Ioc (log (1/4)) (log 6)

theorem inside {z : ℝ × ℝ} (hz : LoopRange z) : z ∈ interval ×ˢ interval := by
  have hi {x : ℝ} (hx : exp x ∈ Ioo (1/4:ℝ) 6) : x ∈ interval := by
    change log (1/4) < x ∧ x ≤ log 6
    exact ⟨(log_lt_iff_lt_exp (by norm_num)).mpr hx.1,
      (le_log_iff_exp_le (by norm_num)).mpr hx.2.le⟩
  exact ⟨hi hz.1,hi hz.2.1⟩

theorem single :
    Measure.map exp (volume.restrict interval) ≤ ENNReal.ofReal 4 • volume := by
  have h := exp_interval (show log (1/4) ≤ log 6 from log_le_log (by norm_num) (by norm_num))
  rw [exp_log (by norm_num),show (1/4:ℝ)⁻¹ = 4 by norm_num] at h
  exact h.trans (Measure.le_iff.mpr fun U _ => mul_le_mul_right (Measure.restrict_le_self U) _)

theorem both :
    Measure.map (Prod.map exp exp) (volume.restrict (interval ×ˢ interval)) ≤
      ENNReal.ofReal 16 • volume := by
  have h := Measure.prod_mono single single
  rw [Measure.map_prod_map _ _ measurable_exp measurable_exp,Measure.prod_restrict,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),show (4:ℝ)*4 = 16 by norm_num] at h
  exact h

def physical (t : ℝ) := pair ∘ (Prod.map exp exp) ∘ centered t

theorem measurable_physical (t : ℝ) : Measurable (physical t) :=
  measurable_pair.comp ((measurable_exp.prodMap measurable_exp).comp (measurable_centered t))

variable {φ : ℝ → ℝ} {χ : ℝ × ℝ → ℝ} {a b B D : ℝ}

theorem density (h : PhysicalDensity φ χ a b B)
    (hl : ∀ t, ∀ᵐ z ∂testedRadii a b φ χ t, LoopRange (centered t z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Measure.map (physical t) (testedRadii a b φ χ t) ≤
      ENNReal.ofReal C • volume := by
  obtain ⟨D,hD,hd⟩ := flat h.label
  refine ⟨D*(16*2),by positivity,?_⟩
  intro t
  let V := testedRadii a b φ χ t
  have hc : ∀ᵐ z ∂V.map (centered t), z ∈ interval ×ˢ interval := by
    apply ae_map_iff (measurable_centered t).aemeasurable
      (measurableSet_Ioc.prod measurableSet_Ioc) |>.mpr
    exact (hl t).mono fun _ hz => inside hz
  have hx := Measure.restrict_mono (subset_refl (interval ×ˢ interval)) (center_map h hd t)
  rw [Measure.restrict_eq_self_of_ae_mem hc,Measure.restrict_smul] at hx
  have hm := measurable_exp.prodMap measurable_exp
  have ha := Measure.map_mono hx hm
  rw [Measure.map_smul _ hm.aemeasurable] at ha
  have hb := ha.trans (show _ ≤ ENNReal.ofReal D • (ENNReal.ofReal 16 • volume) from
    Measure.le_iff.mpr fun U hU => mul_le_mul_right (Measure.le_iff.mp both U hU) _)
  have he := Measure.map_mono hb measurable_pair
  rw [Measure.map_smul _ measurable_pair.aemeasurable,Measure.map_smul _ measurable_pair.aemeasurable,
    pair_map,Measure.map_map hm (measurable_centered t),
    Measure.map_map measurable_pair (hm.comp (measurable_centered t))] at he
  rw [ENNReal.ofReal_mul hD,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),←smul_smul,←smul_smul]
  exact he

end UniqueCFT.Selection.Loop.Splice
end
