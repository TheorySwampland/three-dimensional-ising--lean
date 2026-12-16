module

public import UniqueCFT.Lattice.Report.Null.Translate
public import UniqueCFT.Lattice.Report.Null.Decompose
public import UniqueCFT.Lattice.Report.Null.Difference
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Truncating a rapidly localized observation loses a single
power of its modulus. Thus finite table readings suffice for
testing any continuous linear functional and its translates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Filter Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology NNReal

variable {Y : Type}

def boxCut (a : Y) (k : ℕ) (f : ↥(localized Y)) : ↥(localized Y) := by
  refine ⟨fun x => f.val (cut a k x),localized_iff.mpr fun p =>
    ⟨gauge p f,apply_nonneg _ _,fun _ => gauge_point _ _ _,?_⟩⟩
  intro m x y h
  apply gauge_gap
  intro i hi
  by_cases hk : i ∈ box k
  · rw [cut_box _ _ _ hk,cut_box _ _ _ hk,h i hi]
  have hs : i ∉ around 0 k := fun hj =>
    hk (mem_box_iff_latticeRadius_le.mpr (by simpa only [sub_zero] using mem_around.mp hj))
  simp only [cut,pin,Instrument.overwrite,dite_eq_right hs]

theorem boxCut_reads (a : Y) (k : ℕ) (f : ↥(localized Y)) :
    Reads (box k) (boxCut a k f).val := cut_reads a k f.val

private theorem boxCut_small (a : Y) (k p : ℕ) (f : ↥(localized Y)) :
    gauge p (boxCut a k f - f) ≤ 2 * gauge (p+1) f / (1+(k:ℝ)) := by
  have hp : 0 ≤ gauge (p+1) f := apply_nonneg _ _
  have he (x : Site → Y) :
      (1+(k:ℝ))^(p+1) * |(boxCut a k f - f).val x| ≤ gauge (p+1) f :=
    gauge_gap (p+1) f (fun i hi => cut_box a k x hi)
  apply gauge_le _ _ (by positivity)
  intro z
  rw [le_div_iff₀' (by positivity),← mul_assoc]
  cases z with
  | point x =>
    rw [Probe.point_apply,Probe.weight,one_pow,mul_one]
    apply le_trans _ ((he x).trans (le_mul_of_one_le_left hp one_le_two))
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact le_self_pow₀ (by simp) (Nat.succ_ne_zero _)
  | variation m x y hs =>
    rw [Probe.variation_apply,Probe.weight]
    rcases le_total m k with h|h
    · have hm : (1+(k:ℝ)) * (1+(m:ℝ))^p ≤ (1+(k:ℝ))^(p+1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add_right (Nat.cast_le.mpr h) _) _) (by positivity)
      apply (mul_le_mul hm (abs_sub _ _) (abs_nonneg _) (by positivity)).trans
      rw [mul_add,two_mul]
      exact add_le_add (he _) (he _)
    have hx := boxCut_reads a k f x y (fun i hi => hs i
      (mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans h)))
    simp only [Submodule.coe_sub,Pi.sub_apply,hx,sub_sub_sub_cancel_left,abs_sub_comm (f.val y)]
    have hm : (1+(k:ℝ)) * (1+(m:ℝ))^p ≤ (1+(m:ℝ))^(p+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr h) _) (by positivity)
    exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans
      ((gauge_gap (p+1) f hs).trans (le_mul_of_one_le_left hp one_le_two))

theorem boxCut_limit (a : Y) (f : ↥(localized Y)) :
    let _ := localTopology Y
    Tendsto (fun k => boxCut a k f) atTop (𝓝 f) := by
  let _ := localTopology Y
  rw [(local_withSeminorms Y).tendsto_nhds]
  intro p ε hε
  have ht : Tendsto (fun k : ℕ => 1+(k:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_const_nhds.div_atTop ht (a := 2*gauge (p+1) f)).eventually_lt_const hε]
    with k hk
  exact (boxCut_small a k p f).trans_lt hk

theorem difference_continuous (Y : Type) (i : Site) :
    let _ := localTopology Y
    Continuous (shiftMap Y i - 1 : Module.End ℝ ↥(localized Y)) := by
  let _ := localTopology Y
  have ht := local_withSeminorms Y
  have := ht.isTopologicalAddGroup
  have hh : Continuous (shiftMap Y i) := by
    apply ht.continuous_of_isBounded ht
    intro p
    refine ⟨{p},⟨2*(1+(latticeRadius i:ℝ))^p,by positivity⟩,?_⟩
    rw [Finset.sup_singleton]
    exact fun f => shiftMap_bound i f p
  exact hh.sub continuous_id

theorem gauge_bound_of_continuous {l : ↥(localized Y) →ₗ[ℝ] ℝ}
    (h : let _ := localTopology Y; Continuous l) :
    ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f, |l f| ≤ C * gauge p f := by
  let _ := localTopology Y
  let q := (normSeminorm ℝ ℝ).comp l
  have hc : Continuous q := h.norm
  obtain ⟨s,C,_,hu⟩ := Seminorm.bound_of_continuous (local_withSeminorms Y) q hc
  let p := s.sup id
  have he : s.sup (gauge (Y := Y)) ≤ gauge p :=
    Finset.sup_le fun j hj f => gauge_mono f (Finset.le_sup (f := id) hj)
  refine ⟨p,C,C.coe_nonneg,fun f => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hu f).trans (mul_le_mul_of_nonneg_left (he f) C.coe_nonneg)

end UniqueCFT.Report.Null
end
