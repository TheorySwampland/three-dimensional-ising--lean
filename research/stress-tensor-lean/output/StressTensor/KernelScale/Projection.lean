module

public import StressTensor.KernelScale.Basic
public import UniqueCFT.Conformal.Radial.Strong

/-! Dilation intertwines conditional projection on any region scaled
about the origin. In particular cube boundaries admit a strong limit
for every positive radius and every field in the magnetic sample space. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial (Ambient move move_zero move_add move_local move_continuous localSpace_mono)
open Real (exp exp_pos log exp_log)
open scoped Topology

/-- Positive dilation of the region maps it into the corresponding region
at the scaled radius. Both interiors and exteriors are admissible. -/
def Scales (V : ℝ → Set (Point 2)) : Prop :=
  ∀ {s : ℝ}, 0 < s → ∀ r : ℝ, (fun p => s • p) '' V r ⊆ V (s * r)

theorem scales_ball : Scales (Metric.ball (0 : Point 2)) := by
  rintro s hs r _ ⟨p,hp,rfl⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  rw [Metric.mem_ball, dist_zero_right] at hp
  exact mul_lt_mul_of_pos_left hp hs

theorem scales_exterior : Scales (fun r => {p : Point 2 | r < ‖p‖}) := by
  rintro s hs r _ ⟨p,hp,rfl⟩
  change s * r < ‖s • p‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_lt_mul_of_pos_left hp hs

variable {μ : FieldLaw} {Δ R : ℝ} {V : ℝ → Set (Point 2)}
    (hs : IsScaleCovariant μ Δ)

theorem Scales.move_mem (hV : Scales V) (t r : ℝ) {x : Ambient μ} (hx : x ∈ space μ (V r)) :
    move hs t x ∈ space μ (V (exp (-t) * r)) :=
  localSpace_mono μ (hV (exp_pos _) r) (move_local hs t hx)

/-- Exact conjugation formula, acting on the full field L² space. -/
theorem projection_eq (hV : Scales V) (hR : 0 < R) (x : Ambient μ) :
    (space μ (V R)).starProjection x =
      move hs (-log R) ((space μ (V 1)).starProjection (move hs (log R) x)) := by
  have hin {y : Ambient μ} (hy : y ∈ space μ (V R)) :
      move hs (log R) y ∈ space μ (V 1) := by
    have he := hV.move_mem hs (log R) R hy
    rwa [Real.exp_neg, exp_log hR, inv_mul_cancel₀ hR.ne'] at he
  have hout {y : Ambient μ} (hy : y ∈ space μ (V 1)) :
      move hs (-log R) y ∈ space μ (V R) := by
    have he := hV.move_mem hs (-log R) 1 hy
    rwa [neg_neg, exp_log hR, mul_one] at he
  refine eq_starProjection_of_mem_of_inner_eq_zero
    (hout ((space μ (V 1)).starProjection_apply_mem _)) ?_
  intro y hy
  rw [← (move hs (log R)).inner_map_map, map_sub, ← move_add, add_neg_cancel, move_zero]
  exact starProjection_inner_eq_zero _ _ (hin hy)

/-- Joint strong continuity for a varying group parameter and a varying vector. -/
theorem move_tendsto {ι : Type*} {l : Filter ι} {f : ι → ℝ} {t : ℝ}
    {b : ι → Ambient μ} {x : Ambient μ} (hf : Tendsto f l (𝓝 t)) (hb : Tendsto b l (𝓝 x)) :
    Tendsto (fun i => move hs (f i) (b i)) l (𝓝 (move hs t x)) := by
  refine (((move_continuous hs x).tendsto t).comp hf).congr_dist ?_
  simp only [Function.comp_apply, LinearIsometry.dist_map]
  simpa using (tendsto_const_nhds (x := x)).dist hb

include hs in
/-- Strong continuity, with no restriction on the direction of approach. -/
theorem continuousAt_projection (hV : Scales V) (hR : 0 < R) (x : Ambient μ) :
    ContinuousAt (fun r => (space μ (V r)).starProjection x) R := by
  have hl := Real.continuousAt_log hR.ne'
  have ht : Tendsto (fun r => move hs (log r) x) (𝓝 R) (𝓝 (move hs (log R) x)) :=
    ((move_continuous hs x).tendsto (log R)).comp hl
  have hp := ((space μ (V 1)).starProjection.continuous.tendsto _).comp ht
  change Tendsto _ _ (𝓝 ((space μ (V R)).starProjection x))
  rw [projection_eq hs hV hR]
  refine (move_tendsto hs hl.tendsto.neg hp).congr' ?_
  filter_upwards [lt_mem_nhds hR] with r hr
  exact (projection_eq hs hV hr x).symm

end StressTensor.KernelScale
end
