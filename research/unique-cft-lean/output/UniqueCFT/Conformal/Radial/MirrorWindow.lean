module

public import UniqueCFT.Conformal.Radial.MirrorCentral
public import UniqueCFT.Conformal.Radial.MirrorField
public import UniqueCFT.Conformal.Radial.Bound
import UniqueCFT.Lattice.TwoPoint.Full
import UniqueCFT.Analysis.HarmonicProfile
import IsingI.Auxiliary
import NonzeroQFT.EuclideanCutoff
import Mathlib.Tactic.Linarith

/-! Comparing a shrinking ball against the exterior of the unit sphere
uses only a fixed cube inside the unit sphere. The separation threshold
and the cost do not depend on the two finite cylinders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Gap

open Coupling Coupling.Reserve MeasureTheory Filter Mixing Signed
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite mem_box_iff_latticeRadius_le
  latticeRadius)

private theorem origin (b : ℝ) : translationSite b 0 = 0 := by
  funext j
  change ⌊(0:ℝ) / b⌋ = (0:ℤ)
  simp

private theorem ball_local {b s : ℝ} (hb : 0 < b)
    {F : TemperedField → ℝ} (hf : Window (inside s) F) (ν : CriticalState)
    (p : NormalizationTest) :
    SpinLocal (box (innerRadius b s)) (F ∘ normalizedMagnetization ν p b) := by
  obtain ⟨T,hT,h⟩ := hf.spin ν p hb
  refine h.mono fun i hi => mem_box_iff_latticeRadius_le.mpr ?_
  have hdist : dist (latticePoint b i) 0 ≤ s := by
    rw [dist_zero_right]
    exact (norm_le_euclidean_radius _).trans (show radius _ < s from hT i hi).le
  simpa only [origin,sub_zero] using inner_site hb hdist

private theorem exterior {b : ℝ} (hb : 0 < b) {i : Site}
    (hi : latticePoint b i ∈ outside 1) : outerRadius b (1/4) ≤ latticeRadius i := by
  have hp : (0 : Point 2) ∈ inside (1/2) := by norm_num [inside,radius]
  have hd : 1/4 ≤ dist (latticePoint b i) 0 := by
    rw [dist_comm]
    linarith only [radial_gap hp hi]
  simpa only [origin,sub_zero] using outer_site hb hd

theorem exists_window_bound {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) :
    ∃ (b C : ℝ), 0 < b ∧ 0 < C ∧ 1 < 2*Δ ∧ ∀ {s : ℝ}, 0 < s → b*s < 1/4 →
      ∀ {F H : TemperedField → ℝ}, Window (inside s) F → Window (outside 1) H →
      FieldEven F → ∀ j : ℝ, (j = 0 ∨ (j = 1 ∧ FieldOdd F)) →
      Pair μ.toMeasure (C * (s/(1/4)) ^ (2*Δ+j)) F H := by
  obtain ⟨K,hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ hμ
  have hΔ := (TwoPoint.strict_dimension_bounds hμ hs hK).1
  obtain ⟨b,C,hb,hC,h⟩ := exists_mesh_bound ν
  refine ⟨b,C,by exact_mod_cast (by omega : 0 < b),hC,by linarith only [hΔ],?_⟩
  intro s h₁ hsep F H hf hh he j hj
  apply pair_limit hμ hf hh
  filter_upwards [h hμ hs hK h₁ (by norm_num) hsep] with n hn
  have hp := hμ.1.1 n
  obtain ⟨T,hT,hH⟩ := hh.spin ν p hp
  refine hn T (fun i hi => exterior hp (hT i hi)) _ _ (ball_local hp hf ν p) hH ?_ j ?_
  · intro σ
    simp only [Function.comp_apply,spin_field,he _]
  · rcases hj with h₀|⟨h₁,ho⟩
    · exact .inl h₀
    refine .inr ⟨h₁,fun σ => ?_⟩
    simp only [Function.comp_apply,central_field ν p hp,ho _]

end UniqueCFT.Radial.Gap
end
