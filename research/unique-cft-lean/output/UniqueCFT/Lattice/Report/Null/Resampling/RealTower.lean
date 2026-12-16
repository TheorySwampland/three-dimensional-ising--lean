module

public import UniqueCFT.Lattice.Report.Null.Resampling.Real
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity

/-! Exact consistency extends from actual lattice states to their
entire radial closure. Every reading differs from its resampling by
an invisible reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Instrument TensorProduct Radial Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical TensorProduct Topology

variable {ν : CriticalState} {p₀ : NormalizationTest} {P : Protocol ν p₀}
    (w : Weight) (a : P.menu.A) (u : Space P.menu.A)

theorem base_nested (hu : u ∈ P.states w a) : Rapid.Nested (base w a u) := by
  let _ : TopologicalSpace P.menu.A := ⊥
  let _ : DiscreteTopology P.menu.A := ⟨rfl⟩
  have hc (k) (f : ↥(localized P.menu.A)) (x) :
      Continuous (fun v => (base w a v k f).val x) := by
    simp only [base_formula,Law.mean]
    exact continuous_finsetSum _ fun z _ => Continuous.mul
      (continuous_iff_continuousAt.mpr fun v => (analytic_mass w x z _ v).continuousAt)
      continuous_const
  intro i j hij f
  refine Subtype.ext (funext fun x => ?_)
  have hc' : Continuous (fun v => (base w a v j (base w a v i f)).val x) := by
    simp only [base_formula,Law.mean]
    exact continuous_finsetSum _ fun z _ => Continuous.mul
      (continuous_iff_continuousAt.mpr fun v => (analytic_mass w x z _ v).continuousAt)
      (hc i f _)
  refine closure_minimal ?_ (isClosed_eq hc' (hc j f x)) hu
  rintro _ ⟨s,W,rfl⟩
  have hs := W.mem_states w a
  have hsub : box i ⊆ box j := fun _ hi =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans hij)
  have he : (base w a (W.radial w a) i f).val =
      resample W.conditional a (box i) f.val := by
    funext y
    rw [base_eval w a _ hs,kernel_radial]
  rw [Set.mem_ofPred,base_eval w a _ hs,base_eval w a _ hs,he,kernel_radial,
    tower W a hsub (localized_continuous f.property)]

variable [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

theorem base_subtract (hu : u ∈ P.states w a) (j : ℕ) (f : ↥(localized P.menu.A)) :
    (f - base w a u j f).val ∈ invisible (kernel w u) a := by
  have hg := localized_continuous (f - base w a u j f).property
  obtain ⟨C,hC⟩ := bounded hg
  refine ⟨hg,fun d => ⟨(1+(j:ℝ))^d * |C|,by positivity,fun k x => ?_⟩⟩
  rcases le_total k j with h|h
  · refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ d)
      ((resample_le hC).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
    exact add_le_add_right (Nat.cast_le.mpr h) _
  rw [←base_eval w a u hu,map_sub,base_nested w a u hu j k h,sub_self]
  simp
  positivity

end UniqueCFT.Report.Null.Resampling
end
