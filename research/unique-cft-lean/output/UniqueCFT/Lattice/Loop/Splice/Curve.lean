module

public import UniqueCFT.Lattice.Loop.Splice.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Each curved part of the two wing boundaries is a true circle.
The quadratic margin and the angular cut have explicit centers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Geometry.Collar.Chart

variable {g : Bend} {r b L : ℝ} {z : ℂ}

private theorem radial_eq (hr : 0 < r) (hz : 0 = height r z) :
    z ∈ sphere (0:ℂ) r := by
  rw [height_norm] at hz
  rw [mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) hr.le]
  linarith only [hz]

private theorem cross_eq (a : ℝ) (hz : gap r z = 2*a*z.re) :
    z ∈ sphere (⟨a,r⟩ : ℂ) |a| := by
  rw [mem_sphere,← sq_eq_sq₀ dist_nonneg (abs_nonneg _),sq_abs,dist_eq_norm,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  dsimp only
  rw [gap] at hz
  linarith only [hz]

private theorem ceiling_eq (hz : height r z = curvature * gap r z) :
    let a := r / (curvature-1)
    z ∈ sphere (⟨0,r+a⟩ : ℂ) |a| := by
  let a := r / (curvature-1)
  have hk : curvature - 1 ≠ 0 := by unfold curvature; norm_num
  have hm : (curvature - 1)*a = r := mul_div_cancel₀ _ hk
  change z ∈ sphere (⟨0,r+a⟩ : ℂ) |a|
  rw [mem_sphere,← sq_eq_sq₀ dist_nonneg (abs_nonneg _),sq_abs,dist_eq_norm,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  dsimp only
  rw [height,Complex.normSq_apply,gap] at hz
  apply mul_left_cancel₀ hk
  linarith only [hz,congrArg (· * (z.im-r)) hm]

private theorem radial (hr : 0 < r) : Edge {z | 0 < height r z} := by
  refine Edge.lt continuous_const (by unfold height; fun_prop) ?_
  exact fun _ => (CurveCover.sphere _ _).mono fun _ hz => radial_eq hr hz.1

private theorem ceiling (r : ℝ) : Edge {z | height r z < curvature * gap r z} := by
  refine Edge.lt (by unfold height; fun_prop) (by unfold gap; fun_prop) ?_
  exact fun _ => (CurveCover.sphere _ _).mono fun _ hz => ceiling_eq hz.1

theorem forward_edge (hr : 0 < r) (b : ℝ) : Edge (forward r b) := by
  change Edge ({z | 0 < height r z} ∩ ({z | height r z < curvature * gap r z} ∩
    {z | 2*gap r z < b*(2*r*z.re)}))
  refine (radial hr).inter ((ceiling r).inter ?_)
  refine Edge.lt (by unfold gap; fun_prop) (by fun_prop) ?_
  intro R
  apply (CurveCover.sphere (⟨b*r/2,r⟩ : ℂ) |b*r/2|).mono
  exact fun _ hz => cross_eq _ (by linarith only [hz.1])

theorem backward_edge (hr : 0 < r) (b L : ℝ) : Edge (backward r b L) := by
  change Edge ({z | 0 < height r z} ∩ ({z | height r z < curvature * gap r z} ∩
    ({z : ℂ | 2*(b*(2*r*z.re)) < gap r z} ∩ {z : ℂ | ‖z‖ < L})))
  refine (radial hr).inter ((ceiling r).inter (Edge.inter ?_ ?_))
  · refine Edge.lt (by fun_prop) (by unfold gap; fun_prop) ?_
    intro R
    apply (CurveCover.sphere (⟨2*b*r,r⟩ : ℂ) |2*b*r|).mono
    exact fun _ hz => cross_eq _ (by linarith only [hz.1])
  exact Edge.lt continuous_norm continuous_const (level_norm L)

theorem cap_edge (r T : ℝ) : Edge (cap r T) := by
  refine Edge.lt (by fun_prop) continuous_const ?_
  intro R
  apply (CurveCover.sphere (pole T-pole r) T).mono
  rintro z ⟨hz,_⟩
  rw [mem_sphere,dist_eq_norm,show z-(pole T-pole r) = z+pole r-pole T by abel,← dist_eq_norm]
  exact hz

theorem head_curve (g : Bend) (hr : 0 < r) (b : ℝ) :
    CurveCover (frontier (head g r b)) := by
  apply Edge.cover _ ((forward_bounded r b).subset inter_subset_left)
  exact (forward_edge hr b).inter
    ((Edge.lt Complex.continuous_im continuous_const (level_im r)).inter
      ((Edge.reverse Complex.continuous_re continuous_const (level_re (g.d/4))).union
        (cap_edge r g.T)))

theorem tail_curve (g : Bend) (hr : 0 < r) (b L : ℝ) :
    CurveCover (frontier (tail g r b L)) := by
  apply Edge.cover _ ((backward_bounded r b L).subset inter_subset_left)
  exact (backward_edge hr b L).inter
    ((Edge.lt Complex.continuous_re continuous_const (level_re (-g.d/8))).union
      (((Edge.lt Complex.continuous_re continuous_const (level_re 0)).inter (cap_edge r g.T)).union
        ((Edge.lt Complex.continuous_im continuous_const (level_im (-r/4))).union
          (Edge.reverse continuous_norm continuous_const (level_norm (4*r))))))

end UniqueCFT.Entropy.Sweep.Splice
end
