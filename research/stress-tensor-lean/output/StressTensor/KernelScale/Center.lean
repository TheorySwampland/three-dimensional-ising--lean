module

public import StressTensor.KernelScale.Main
public import UniqueCFT.Conformal.Radial.Affine

/-! Joint continuity of cubic record projections when both the radius and the
center move. The stationarity used here is already a theorem for the limit law. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling (shiftLp shiftLp_local)
open UniqueCFT.Radial (Ambient shiftLp_continuous shiftLp_add shiftLp_zero localSpace_mono)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {ι : Type*} {l : Filter ι}
    {c : Point 2} {u : ι → Point 2} {r : ι → ℝ} {b : ι → Ambient μ} {x : Ambient μ}

theorem shift_tendsto (hu : Tendsto u l (𝓝 c)) (hb : Tendsto b l (𝓝 x)) :
    Tendsto (fun i => shiftLp hμ (u i) (b i)) l (𝓝 (shiftLp hμ c x)) := by
  refine (((shiftLp_continuous hμ x).tendsto c).comp hu).congr_dist ?_
  simp only [Function.comp_apply, LinearIsometry.dist_map]
  simpa using (tendsto_const_nhds (x := x)).dist hb

theorem shift_mem (c : Point 2) {V : Set (Point 2)} (hx : x ∈ space μ V) :
    shiftLp hμ c x ∈ space μ {y | y - c ∈ V} := by
  refine localSpace_mono μ ?_ (shiftLp_local hμ c hx)
  rintro _ ⟨y,hy,rfl⟩
  change y + c - c ∈ V
  rwa [add_sub_cancel_right]

theorem unshift_mem (c : Point 2) {V : Set (Point 2)} (hx : x ∈ space μ {y | y - c ∈ V}) :
    shiftLp hμ (-c) x ∈ space μ V := by
  refine localSpace_mono μ ?_ (shiftLp_local hμ (-c) hx)
  rintro _ ⟨y,hy,rfl⟩
  change y + -c ∈ V
  rwa [← sub_eq_add_neg]

theorem projection_shift (c : Point 2) (V : Set (Point 2)) (x : Ambient μ) :
    (space μ {y | y - c ∈ V}).starProjection x =
      shiftLp hμ c ((space μ V).starProjection (shiftLp hμ (-c) x)) := by
  refine eq_starProjection_of_mem_of_inner_eq_zero
    (shift_mem hμ c ((space μ V).starProjection_apply_mem _)) ?_
  intro y hy
  rw [← (shiftLp hμ (-c)).inner_map_map, map_sub, shiftLp_add, neg_add_cancel, shiftLp_zero]
  exact starProjection_inner_eq_zero _ _ (unshift_mem hμ c hy)

theorem projection_ball (c : Point 2) (R : ℝ) (x : Ambient μ) :
    (space μ (Metric.ball c R)).starProjection x =
      shiftLp hμ c ((space μ (Metric.ball 0 R)).starProjection (shiftLp hμ (-c) x)) := by
  have he : {y | y - c ∈ Metric.ball 0 R} = Metric.ball c R := by
    ext y
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, dist_eq_norm y c]
  rw [← he, projection_shift hμ]

theorem projection_exterior (c : Point 2) (R : ℝ) (x : Ambient μ) :
    (space μ {y | R < dist y c}).starProjection x =
      shiftLp hμ c ((space μ {y | R < ‖y‖}).starProjection (shiftLp hμ (-c) x)) := by
  simp only [dist_eq_norm]
  exact projection_shift hμ c {y | R < ‖y‖} x

include hμ hs

theorem tendsto_ball_center (hR : 0 < R) (hu : Tendsto u l (𝓝 c))
    (hr : Tendsto r l (𝓝 R)) (hb : Tendsto b l (𝓝 x)) :
    Tendsto (fun i => (space μ (Metric.ball (u i) (r i))).starProjection (b i)) l
      (𝓝 ((space μ (Metric.ball c R)).starProjection x)) := by
  rw [projection_ball hμ c]
  exact (shift_tendsto hμ hu (tendsto_ball hs hR hr (shift_tendsto hμ hu.neg hb))).congr
    (fun i => (projection_ball hμ (u i) (r i) (b i)).symm)

theorem tendsto_exterior_center (hR : 0 < R) (hu : Tendsto u l (𝓝 c))
    (hr : Tendsto r l (𝓝 R)) (hb : Tendsto b l (𝓝 x)) :
    Tendsto (fun i => (space μ {y | r i < dist y (u i)}).starProjection (b i)) l
      (𝓝 ((space μ {y | R < dist y c}).starProjection x)) := by
  simp_rw [projection_exterior hμ]
  exact shift_tendsto hμ hu (tendsto_exterior hs hR hr (shift_tendsto hμ hu.neg hb))

theorem mem_ball_center (c : Point 2) (hR : 0 < R) {b : Ambient μ}
    (hb : ∀ r, R < r → b ∈ space μ (Metric.ball c r)) :
    b ∈ space μ (Metric.ball c R) := by
  have ht := tendsto_ball_center hμ hs hR (tendsto_const_nhds (x := c))
    (show Tendsto (fun r : ℝ => r) (𝓝[>] R) (𝓝 R) from nhdsWithin_le_nhds)
    (tendsto_const_nhds (x := b))
  apply starProjection_eq_self_iff.mp
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (starProjection_eq_self_iff.mpr (hb r hr)).symm

theorem mem_exterior_center (c : Point 2) (hR : 0 < R) {b : Ambient μ}
    (hb : ∀ r, 0 < r → r < R → b ∈ space μ {x | r < dist x c}) :
    b ∈ space μ {x | R < dist x c} := by
  have ht := tendsto_exterior_center hμ hs hR (tendsto_const_nhds (x := c))
    (show Tendsto (fun r : ℝ => r) (𝓝[<] R) (𝓝 R) from nhdsWithin_le_nhds)
    (tendsto_const_nhds (x := b))
  apply starProjection_eq_self_iff.mp
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hR)] with r hr h
  exact (starProjection_eq_self_iff.mpr (hb r h hr)).symm

end StressTensor.KernelScale
end
