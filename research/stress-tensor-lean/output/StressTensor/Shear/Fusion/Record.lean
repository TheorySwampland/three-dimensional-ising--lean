module

public import StressTensor.Shear.Fusion.Action
public import StressTensor.Shear.Fusion.Support
import Mathlib.Tactic.Positivity

/-! Recovering the projected pair and all of its symmetries from testing
with arbitrary normalized pinching probes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Fusion

open MeasureTheory Filter UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Joint
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ τ r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    {hm : Lower.Magnetic μ Δ} {D : ShellData μ} {e : Point 2} {f g : ℕ → RealTest}

theorem shell_dual (hs : IsScaleCovariant μ Δ) (x : Point 2) (R : ℝ)
    (F : Ambient μ) (v : Space μ) :
    ⟪shell hs R (shiftLp hμ (-x) F),v⟫ = ⟪place hμ hs x R v.val,F⟫ := by
  rw [shell_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,move_inner,
    ← (shiftLp hμ x).inner_map_map,shiftLp_add,add_neg_cancel,shiftLp_zero,
    real_inner_comm,place_apply]

theorem shell_zero (hs : IsScaleCovariant μ Δ) (R : ℝ)
    (F : Ambient μ) (v : Space μ) :
    ⟪shell hs R F,v⟫ = ⟪place hμ hs 0 R v.val,F⟫ := by
  rw [← shell_dual,neg_zero,shiftLp_zero]

include hμ in
theorem probe_limit (ht : PairTest hm D τ) (he : radius e = 1)
    (hf : Pinches e f) (hg : Pinches (-e) g) (v : Space μ) :
    Tendsto (fun n => ⟪shell hm.scale 2 (hm.vector (f n) (g n)), v⟫)
      atTop (𝓝 (τ ^ 2 * ⟪record hm.scale D e,v⟫)) := by
  have hp := ht 0 e 1 one_pos he _
    (place_outside hμ hm.scale 0 (mul_pos zero_lt_two one_pos) (below_outside μ v.property))
    f g (by simpa using hf) (by simpa using hg)
  rw [mul_one] at hp
  simp only [record,shell_zero hμ]
  exact hp

theorem record_scale (ht : PairTest hm D τ) (hτ : τ ≠ 0)
    (x : Point 2) (he : radius e = 1) (hr : 0 < r) :
    r^(2*Δ) • shell hm.scale (2*r) (shiftLp hμ (-x) (D.pairVector x e r)) =
      record hm.scale D e := by
  obtain ⟨f,hf⟩ := exists_pinches e
  obtain ⟨g,hg⟩ := exists_pinches (-e)
  apply ext_inner_right ℝ
  intro v
  apply mul_left_cancel₀ (pow_ne_zero 2 hτ)
  have hp := ht x e r hr he _
    (place_outside hμ hm.scale x (mul_pos zero_lt_two hr) (below_outside μ v.property))
    _ (fun n => transport x hr (g n)) (pinch_transport hf x hr)
    (by simpa only [smul_neg,sub_eq_add_neg] using pinch_transport hg x hr)
  rw [real_inner_smul_left _ v (r^(2*Δ)),shell_dual,mul_left_comm]
  refine tendsto_nhds_unique (hp.const_mul (r^(2*Δ))) ((probe_limit hμ ht he hf hg v).congr
    fun n => ?_)
  rw [shell_zero hμ,← (place hμ hm.scale x r).inner_map_map,vector_transport hμ hm x hr,
    place_comp hμ hm.scale hr zero_lt_two,smul_zero,add_zero,mul_comm r 2,
    real_inner_smul_right _ _ (r^(2*Δ))]

theorem record_mirror (ht : PairTest hm D τ) (hτ : τ ≠ 0)
    (y : Point 2) (he : radius e = 1) :
    record hm.scale D ((mirror y).motion e) = reflect hμ y (record hm.scale D e) := by
  obtain ⟨f,hf⟩ := exists_pinches e
  obtain ⟨g,hg⟩ := exists_pinches (-e)
  have hn : (mirror y).motion (-e) = - (mirror y).motion e := by
    rw [mirror_motion,mirror_motion,Matrix.mulVec_neg]
  apply ext_inner_right ℝ
  intro v
  apply mul_left_cancel₀ (pow_ne_zero 2 hτ)
  rw [← (reflect hμ y).inner_map_map (reflect hμ y _) v,reflect_twice]
  have hgp := pinch_reflect hg y
  rw [hn] at hgp
  refine tendsto_nhds_unique (probe_limit hμ ht ((mirror_radius y e).trans he)
    (pinch_reflect hf y) hgp v) ((probe_limit hμ ht he hf hg (reflect hμ y v)).congr fun n => ?_)
  rw [← (reflect hμ y).inner_map_map _ (reflect hμ y v),reflect_twice,
    shell_reflect,vector_reflect]

theorem record_even (ht : PairTest hm D τ) (hτ : τ ≠ 0) (he : radius e = 1) :
    spin hμ (record hm.scale D e) = record hm.scale D e := by
  obtain ⟨f,hf⟩ := exists_pinches e
  obtain ⟨g,hg⟩ := exists_pinches (-e)
  apply ext_inner_right ℝ
  intro v
  apply mul_left_cancel₀ (pow_ne_zero 2 hτ)
  rw [← (spin hμ).inner_map_map (spin hμ _) v,spin_twice]
  refine tendsto_nhds_unique ((probe_limit hμ ht he hf hg (spin hμ v)).congr fun n => ?_)
    (probe_limit hμ ht he hf hg v)
  rw [← (spin hμ).inner_map_map _ (spin hμ v),spin_twice,shell_spin,vector_spin]

include hμ in
theorem record_opposite (ht : PairTest hm D τ) (hτ : τ ≠ 0) (he : radius e = 1) :
    record hm.scale D (-e) = record hm.scale D e := by
  obtain ⟨f,hf⟩ := exists_pinches e
  obtain ⟨g,hg⟩ := exists_pinches (-e)
  apply ext_inner_right ℝ
  intro v
  apply mul_left_cancel₀ (pow_ne_zero 2 hτ)
  refine tendsto_nhds_unique (probe_limit hμ ht (by simpa [radius] using he) hg
    (by rw [neg_neg]; exact hf) v) ((probe_limit hμ ht he hf hg v).congr fun n => ?_)
  rw [vector_swap]

theorem magnetic_frame (ht : PairTest hm D τ) (hτ : τ ≠ 0) (hc : MagneticLaw D) :
    PairFrame hμ hm.scale D :=
  ⟨fun x _ _ => supported hμ hc x, fun x _ _ => record_scale hμ ht hτ x,
    fun y _ => record_mirror hμ ht hτ y, fun _ => record_even hμ ht hτ,
    fun _ => record_opposite hμ ht hτ⟩

theorem pair_frame (ht : PairTest hm D τ) (hτ : τ ≠ 0) (hc : Coherent D) :
    PairFrame hμ hm.scale D :=
  magnetic_frame hμ ht hτ (fun x => (hc x).2)

end StressTensor.Shear.Fusion
end
