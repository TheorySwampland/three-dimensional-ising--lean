module

public import UniqueCFT.Analysis.Modular.Inclusion.Boundary

/-!
# The relative motion is contractive in the closed strip

The proof removes two independent spectral cutoffs after taking the
maximum-principle estimate. Boundary continuity is in the strong
operator topology.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Complex Filter Borchers
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : StandardSubspace E} (h : N.toClosedSubmodule ≤ M.toClosedSubmodule)

def eval (M N : StandardSubspace E) (z : ℂ) (x : E) :=
  extension (fun n w => relative M N n w x) z

include h

theorem eval_limit {z : ℂ} (hz : z ∈ strip) (x : E) :
    Tendsto (fun n => relative M N n z x) atTop (𝓝 (eval M N z x)) :=
  (strip_limit (relative_cauchy h x)).1 z hz

theorem eval_bound {z : ℂ} (hz : z ∈ strip) (x : E) : ‖eval M N z x‖ ≤ ‖x‖ :=
  le_of_tendsto (eval_limit h hz x).norm
    (Eventually.of_forall fun n => relative_contract h n z hz x)

def atPoint {z : ℂ} (hz : z ∈ strip) : E →ₗ[ℂ] E where
  toFun := eval M N z
  map_add' x y := tendsto_nhds_unique (eval_limit h hz (x+y))
    (((eval_limit h hz x).add (eval_limit h hz y)).congr fun _ => (map_add _ _ _).symm)
  map_smul' a x := tendsto_nhds_unique (eval_limit h hz (a • x))
    (((eval_limit h hz x).const_smul a).congr fun _ => (map_smul _ _ _).symm)

open Classical in
def W (z : ℂ) : E →L[ℂ] E :=
  if hz : z ∈ strip then
    (atPoint h hz).mkContinuous 1 (fun x => (eval_bound h hz x).trans_eq (one_mul _).symm)
  else 0

theorem W_apply {z : ℂ} (hz : z ∈ strip) (x : E) :
    W h z x = eval M N z x := by rw [W, dite_eq_left hz]; rfl

theorem W_family : Family (W h) strip where
  hol x := by
    have he := (strip_analytic
      (f := fun n z => relative M N n z x)
      (fun n => (relative_diff M N n).clm_apply (differentiable_const x))
      (relative_cauchy h x)).1
    exact he.congr (fun z hz => W_apply h (punctured_le (interior_le hz)) x)
  cont x := by
    have he := (strip_analytic
      (f := fun n z => relative M N n z x)
      (fun n => (relative_diff M N n).clm_apply (differentiable_const x))
      (relative_cauchy h x)).2
    exact he.congr (fun z hz => W_apply h hz x)
  bound z hz x := by rw [W_apply h hz]; exact eval_bound h hz x

theorem W_bottom (t : ℝ) (x : E) : W h t x = bottom M N t x := by
  rw [W_apply h (base_point t)]
  exact tendsto_nhds_unique (eval_limit h (base_point t) x)
    ((tendstoLocallyUniformly_iff_forall_isCompact.mp (lower_local M N x)
      {t} isCompact_singleton).tendsto_at (Set.mem_singleton t))

theorem W_upper (t : ℝ) (x : E) : W h (t + π * I) x = upper M N t x := by
  rw [W_apply h (top_point t)]
  exact tendsto_nhds_unique (eval_limit h (top_point t) x)
    ((tendstoLocallyUniformly_iff_forall_isCompact.mp (upper_local h x)
      {t} isCompact_singleton).tendsto_at (Set.mem_singleton t))

end UniqueCFT.Modular.Inclusion
end
