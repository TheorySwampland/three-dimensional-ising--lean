module

public import UniqueCFT.Observation.MaskMirror
public import UniqueCFT.Observation.TilingSubgrid
import Mathlib.MeasureTheory.Function.Jacobian

/-! The lattice sampling identity persists after the centered special
map. Null sampling faces pull back to null sets by differentiability
of the explicit inverse on the regular chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open Filter MeasureTheory

variable {z b x : Space}

theorem centeredDenom_neg_centeredMap (hx : 0 < centeredDenom z b x) :
    centeredDenom z (-b) (centeredMap z b x) = (centeredDenom z b x)⁻¹ := by
  rw [centeredDenom, centeredMap, add_sub_cancel_left]
  exact specialDenom_neg_specialMap hx

theorem centeredMap_neg_centeredMap (hx : 0 < centeredDenom z b x) :
    centeredMap z (-b) (centeredMap z b x) = x := by
  rw [centeredMap, centeredMap, add_sub_cancel_left, specialMap_neg_specialMap hx, add_sub_cancel]

theorem differentiableAt_centeredMap (hx : 0 < centeredDenom z b x) :
    DifferentiableAt ℝ (centeredMap z b) x := by
  have hd : DifferentiableAt ℝ (fun y => specialDenom b (y - z)) x := by
    unfold specialDenom sqLength dotProduct
    fun_prop
  unfold centeredMap specialMap
  exact (differentiableAt_const z).add ((hd.inv hx.ne').smul (by
    unfold sqLength dotProduct
    fun_prop))

/-- Any scalar or vector-valued lattice input can use the same exceptional
set of volume zero, before or after the corrected chart. -/
theorem ae_centeredMap (z b : Space) {P : Space → Prop} (hP : ∀ᵐ y : Space, P y) :
    ∀ᵐ x : Space, 0 < centeredDenom z b x → P (centeredMap z b x) := by
  let T := {y : Space | ¬P y ∧ 0 < centeredDenom z (-b) y}
  have hT : volume T = 0 := measure_mono_null (fun _ h => h.1) (ae_iff.mp hP)
  have hd : DifferentiableOn ℝ (centeredMap z (-b)) T :=
    fun _ hy => (differentiableAt_centeredMap hy.2).differentiableWithinAt
  rw [ae_iff]
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hT)
  intro x hx
  obtain ⟨hp, he⟩ := not_imp.mp hx
  exact ⟨centeredMap z b x, ⟨he, by rw [centeredDenom_neg_centeredMap hp]; exact inv_pos.mpr hp⟩,
    centeredMap_neg_centeredMap hp⟩

variable {N M K R : ℕ} {s : Scale} {a : Fin 3}

/-- Both signs are regular everywhere on the local physical box. -/
theorem centeredDenom_window_pos (hN : s.N = N) (hM : s.M = M)
    (hL : layerRadius K = s.L) (hsmall : s.h * s.L ≤ 1 / 8)
    (hb : sqLength b = s.h ^ 2) (p : ↥(grid N K))
    (hx : x ∈ Window (width N p.val.1) M p.val.2) :
    0 < centeredDenom (center (width N p.val.1) p.val.2) b x := by
  have hw : M * width N p.val.1 ≤ s.L := by
    rw [mul_comm, ← hM]
    exact width_mul_le hN hL p
  have hz : ∀ i, |(x - center (width N p.val.1) p.val.2) i| ≤ s.L :=
    fun i => (hx i).trans hw
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (specialDenom_lower s.hh.le s.L_pos.le hsmall hb (sqLength_le_three hz))

/-- A single null set suffices for every spin configuration. The mirror
center on the microscopic lattice is an all-even site. -/
theorem ae_sampleSite_centeredMap_reflect (hN : s.N = N) (hM : s.M = M)
    (hL : layerRadius K = s.L) (hsmall : s.h * s.L ≤ 1 / 8)
    (hR : 0 < R) (hd : 4 * N ∣ R) (hb : sqLength b = s.h ^ 2) (ha : flipAxis a b = -b)
    (p : ↥(grid N K)) :
    let r := width N p.val.1
    let c := center r p.val.2
    ∀ᵐ x ∂volume.restrict (Window r M p.val.2),
      sampleSite R (centeredMap c b (reflect a r p.val.2 x)) =
        mirrorIndex a (evenIndex (centerLabel N R p.val.1 p.val.2))
          (sampleSite R (centeredMap c (-b) x)) := by
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  have hb' : sqLength (-b) = s.h ^ 2 := by
    simpa only [sqLength, neg_dotProduct, dotProduct_neg, neg_neg] using hb
  have ht := ae_centeredMap (center (width N p.val.1) p.val.2) (-b)
    (ae_sampleSite_reflect hn hR hd a p.val.1 p.val.2)
  filter_upwards [ae_restrict_mem (measurableSet_window _ _ _), ae_restrict_of_ae ht] with x hx he
  rw [centeredMap_reflect ha]
  exact he (centeredDenom_window_pos hN hM hL hsmall hb' p hx)

end UniqueCFT.Observation.Tiling
end
