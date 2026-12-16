module

public import UniqueCFT.Model.Report.Projection.Center
public import UniqueCFT.Model.Report.Null.FiniteReading
public import UniqueCFT.Lattice.Report.Insertion.EvenLayer

/-! On a finite symmetric layer the central reading is the actual
degree-three sphere coordinate. Summing the identity uses continuity
only in the original Banach norm of the perturbation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null Filter
open _root_.UniqueCFT.Radial (scalarLevel symmetricLevel symmetricProjection
  symmetricProjection_self coordinate coordinate_local reading_spec packetRadius packetRadius_pos level)
open _root_.UniqueCFT.Report.Radial (Space Weight)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ R : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {Y : Type} [Fintype Y] {K : Kernel Y} (hL : Local K R) (hr : R < 1/2)
    (w : Weight) (a : Y)

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

theorem center_layer (h₁ : centralReading hμ hcf hL hr a (Arc.one Y) = 0)
    (ht : ∀ (i : Site) f, centralReading hμ hcf hL hr a (shiftMap Y i f) =
      centralReading hμ hcf hL hr a f)
    (f : ↥(localized Y)) {j : ℕ} (hread : Reads (box j) f.val)
    (hs : radialRead hμ hcf hL hr a 3 f ∈ symmetricLevel hμ hcf 3) :
    (center hμ hcf hL hr w a (bracket w a f.val)).val.val =
      coordinate hcf.1 3 (packetRadius j) (readField μ hL a (box j) f.val) := by
  have hf := hread.cube_decay (apply_nonneg _ _) (gauge_point 0 f) w
  let u : scalarLevel hμ hcf := ⟨_,hs⟩
  have hu : centralReading hμ hcf hL hr a f = u := symmetricProjection_self hμ hcf u
  rw [center_descend hμ hcf hL hr w a h₁ ht f hf w.cube_decay,hu]
  have hc := reading_spec hcf.1 3 (Null.read hμ hcf hL hr a f)
  have hc' := coordinate_local hμ hcf 3 (packetRadius_pos j) (readField_box μ hL hr a j f.val)
  refine hc.unique ?_
  rw [read_finite hμ hcf hL hr a hread]
  exact hc'

def centerValue : Space Y →L[ℝ] _root_.UniqueCFT.Radial.Space μ :=
  (level hcf.1 3).subtypeL.comp
    ((symmetricLevel hμ hcf 3).subtypeL.comp (center hμ hcf hL hr w a))

theorem center_zero_series {v : Space Y} {V : ℕ → (Site → Y) → ℝ}
    (he : ∀ j, (center hμ hcf hL hr w a (bracket w a (V j))).val.val =
      coordinate hcf.1 3 (packetRadius j) (readField μ hL a (box j) (V j)))
    {C γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (ht : ∀ l, ‖v - ∑ j ∈ Finset.range l, bracket w a (V j)‖ ≤ C*γ^l)
    (hz : center hμ hcf hL hr w a v = 0) :
    Tendsto (fun l : ℕ => ∑ j ∈ Finset.range l,
      coordinate hcf.1 3 (packetRadius j) (readField μ hL a (box j) (V j))) atTop (𝓝 0) := by
  have hv : Tendsto (fun l => ∑ j ∈ Finset.range l, bracket w a (V j)) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun l =>
      (norm_sub_rev _ _).trans_le (ht l)) ?_
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ').const_mul C
  let L := centerValue hμ hcf hL hr w a
  have h := (L.continuous.tendsto v).comp hv
  have h₀ : L v = 0 := by
    change (center hμ hcf hL hr w a v).val.val = _
    rw [hz]
    rfl
  rw [h₀] at h
  refine h.congr fun l => ?_
  rw [Function.comp_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => he j

end UniqueCFT.Report.Projection
end
