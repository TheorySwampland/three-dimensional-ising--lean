module

public import UniqueCFT.Analysis.Modular.Approximation
public import UniqueCFT.Analysis.Modular.Strong
public import OSReconstruction.vNA.Unbounded.StoneTheorem

/-! The modular group of a standard real subspace, obtained as the strong
limit of bounded unitary evolutions. The convergence is uniform in time
on every individual vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Complex
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

theorem approx_cauchy (t : ℝ) (x : E) : CauchySeq (fun n => approx S n t x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp (low_tendsto S x) _ (half_pos hε)).exists
  refine ⟨N, fun m hm n hn => ?_⟩
  refine (dist_triangle _ (approx S N t (low S N x)) _).trans_lt ?_
  calc
    _ = dist x (low S N x) + dist (low S N x) x := by
      congr 1
      · rw [← approx_low S hm, (approx_isometry S m t).dist_eq]
      · rw [← approx_low S hn, (approx_isometry S n t).dist_eq]
    _ < ε := by rw [dist_comm x]; linarith

/-- Strong limit of bounded modular evolutions. -/
def orbit (t : ℝ) (x : E) : E := (cauchySeq_tendsto_of_complete (approx_cauchy S t x)).choose

theorem tendsto_orbit (t : ℝ) (x : E) :
    Tendsto (fun n => approx S n t x) atTop (𝓝 (orbit S t x)) :=
  (cauchySeq_tendsto_of_complete (approx_cauchy S t x)).choose_spec

theorem orbit_norm (t : ℝ) (x : E) : ‖orbit S t x‖ = ‖x‖ :=
  tendsto_nhds_unique (tendsto_orbit S t x).norm
    (tendsto_const_nhds.congr fun n => (approx_norm S n t x).symm)

/-- The modular group as complex-linear isometries. -/
def motion (t : ℝ) : E →ₗᵢ[ℂ] E where
  toFun := orbit S t
  map_add' x y := tendsto_nhds_unique (tendsto_orbit S t (x+y))
    (((tendsto_orbit S t x).add (tendsto_orbit S t y)).congr fun _ => (map_add _ _ _).symm)
  map_smul' c x := tendsto_nhds_unique (tendsto_orbit S t (c • x))
    (((tendsto_orbit S t x).const_smul c).congr fun _ => (map_smul _ _ _).symm)
  norm_map' := orbit_norm S t

/-- On a low window the exact modular group has a bounded generator. -/
theorem motion_low (n : ℕ) (t : ℝ) (x : E) :
    motion S t (low S n x) = approx S n t (low S n x) := by
  exact tendsto_nhds_unique (tendsto_orbit S t _) (tendsto_const_nhds.congr'
    ((eventually_ge_atTop n).mono fun m hm => (approx_low S hm t x).symm))

theorem motion_zero (x : E) : motion S 0 x = x := by
  exact tendsto_nhds_unique (tendsto_orbit S 0 x)
    (tendsto_const_nhds.congr fun n => by rw [approx_zero, one_apply_eq_self])

theorem motion_add (s t : ℝ) (x : E) :
    motion S (s + t) x = motion S s (motion S t x) := by
  have hm := (motion S (s+t)).continuous.continuousAt.tendsto.comp (low_tendsto S x)
  have hn := ((motion S s).continuous.comp (motion S t).continuous).continuousAt.tendsto.comp
    (low_tendsto S x)
  refine tendsto_nhds_unique hm (hn.congr fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [motion_low, motion_low, approx_add, mul_apply_eq_comp,
    show approx S n t (low S n x) = low S n (approx S n t x) from
      DFunLike.congr_fun (approx_commute S n n t).eq x, motion_low]

theorem motion_uniform (x : E) :
    TendstoUniformly (fun n t => approx S n t x) (fun t => motion S t x) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (low_tendsto S x) _ (half_pos hε)] with n hn t
  refine (dist_triangle _ (motion S t (low S n x)) _).trans_lt ?_
  rw [(motion S t).isometry.dist_eq, motion_low, (approx_isometry S n t).dist_eq, dist_comm x]
  linarith

theorem motion_continuous (x : E) : Continuous (fun t => motion S t x) :=
  (motion_uniform S x).continuous (Eventually.of_forall fun n => approx_continuous S n x).frequently

theorem motion_joint : Continuous (fun p : ℝ × E => motion S p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  have ht := ((motion_continuous S p.2).comp continuous_fst).tendsto p
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε),
    Metric.tendsto_nhds.mp (continuous_snd.tendsto p) _ (half_pos hε)] with q hq hq'
  refine (dist_triangle _ (motion S q.1 p.2) _).trans_lt ?_
  rw [(motion S q.1).isometry.dist_eq]
  exact add_halves ε ▸ add_lt_add hq' hq

/-- The modular group is a genuine unitary group. -/
def group : OneParameterUnitaryGroup E where
  U t := (motion S t).toContinuousLinearMap
  unitary_left t := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self]
    exact (motion S t).inner_map_map _ _
  unitary_right t := by
    apply ContinuousLinearMap.ext
    intro x
    have he : (motion S t).toContinuousLinearMap.adjoint x = motion S (-t) x := by
      apply ext_inner_left ℂ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (show ⟪motion S t y, x⟫_ℂ = ⟪y, motion S (-t) x⟫_ℂ by
        simpa only [← motion_add, add_neg_cancel, motion_zero] using
          (motion S t).inner_map_map y (motion S (-t) x))
    rw [ContinuousLinearMap.comp_apply, he, one_apply_eq_self]
    exact (motion_add S t (-t) _).symm.trans (by rw [add_neg_cancel, motion_zero])
  zero := ContinuousLinearMap.ext (motion_zero S)
  add s t := ContinuousLinearMap.ext (motion_add S s t)
  continuous := motion_continuous S

end UniqueCFT.Modular
end
