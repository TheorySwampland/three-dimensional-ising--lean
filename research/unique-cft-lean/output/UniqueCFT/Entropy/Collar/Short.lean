module

public import UniqueCFT.Entropy.Collar.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common aperture and time bound for the two wings. Shrinking
the duration is allowed after choosing the test interval. Positive
dilations preserve all the hypotheses. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Probe

open Set Metric Real Filter Roll.Linear UniqueCFT.Entropy.Sweep
open scoped Topology ComplexConjugate

structure Short (R b δ h : ℝ) : Prop extends Valid b δ where
  initial : 0 < R
  duration : 0 ≤ h
  short : h ≤ R/2
  depth : h ≤ R*(sin (tilt δ))^2/64
  front : 4*h*cos (axis b+tilt δ)^2 ≤ (slope b δ - sin (axis b+tilt δ))*R

def pole (b δ : ℝ) := Circle.exp (axis b+tilt δ)

def reserve (R b δ : ℝ) : Set ℂ :=
  {z | R ≤ ‖z‖ ∧ ‖z‖ ≤ 8*R ∧ Chart.Inset R (8*b) (sin (tilt δ)) z ∧
    (z.im ≤ R/2 ∨ z.re ≤ -(R*sin (tilt δ)/8))}

def crown (R b δ h : ℝ) : Set ℂ :=
  rotation (pole b δ) '' (Roll.Linear.swept R (slope b δ) h \ closedBall 0 R)

def probe (R b δ : ℝ) : Set ℂ :=
  rotation (pole b δ) ⁻¹' reserve R b δ

variable {R b δ h N s d ψ K : ℝ} {z : ℂ} {i : Bool}

theorem Valid.shortly (g : Valid b δ) (hR : 0 < R) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Short R b δ h := by
  have hs := g.shift_pos
  have ht := mul_pos (sub_pos.mpr g.direction.2.2.2) hR
  have he : Continuous (fun t : ℝ => 4*t*cos (axis b+tilt δ)^2) := by fun_prop
  have hv := he.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
  have h₁ := hv.eventually (gt_mem_nhds (show 4*0*cos (axis b+tilt δ)^2 <
      (slope b δ - sin (axis b+tilt δ))*R by simpa only [mul_zero,zero_mul] using ht))
  filter_upwards [self_mem_nhdsWithin,h₁,Ioo_mem_nhdsGT (half_pos hR),
    Ioo_mem_nhdsGT (show 0 < R*sin (tilt δ)^2/64 by positivity)] with h hp hq hu hv
  exact ⟨g,hR,(show 0 < h from hp).le,hu.2.le,hv.2.le,le_of_lt hq⟩

theorem Short.scale (g : Short R b δ h) (hn : 0 < N) : Short (N*R) b δ (N*h) := by
  refine ⟨g.toValid,mul_pos hn g.initial,mul_nonneg hn.le g.duration,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left g.short hn.le]
  · linarith only [mul_le_mul_of_nonneg_left g.depth hn.le]
  linarith only [mul_le_mul_of_nonneg_left g.front hn.le]

theorem Short.run (g : Short R b δ h) : Run R (slope b δ) h :=
  ⟨g.initial,g.toValid.slope_mem,g.duration,g.short⟩

theorem reserve_closed (R b δ : ℝ) : IsClosed (reserve R b δ) := by
  have hh : Continuous (Chart.height R) := by
    unfold Chart.height
    simp only [Complex.normSq_eq_norm_sq]
    fun_prop
  have hg : Continuous (Chart.gap R) := by unfold Chart.gap; fun_prop
  have he : reserve R b δ = {z | R ≤ ‖z‖} ∩ ({z | ‖z‖ ≤ 8*R} ∩
      (({z | Chart.height R z ≤ 34*Chart.gap R z} ∩
        ({z | 4*(8*b*(2*R*z.re)) ≤ Chart.gap R z} ∩
          {z | R^2*sin (tilt δ)^2 ≤ 256*Chart.gap R z})) ∩
          ({z | z.im ≤ R/2} ∪ {z | z.re ≤ -(R*sin (tilt δ)/8)}))) := by
    ext z
    simp only [reserve,mem_ofPred_eq,mem_inter_iff,mem_union]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun h => ⟨h.parabola,h.side,h.lower⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  rw [he]
  exact (isClosed_le continuous_const continuous_norm).inter
    ((isClosed_le continuous_norm continuous_const).inter
      (((isClosed_le hh (hg.const_mul _)).inter
        ((isClosed_le (by fun_prop) hg).inter (isClosed_le continuous_const (hg.const_mul _)))).inter
          ((isClosed_le Complex.continuous_im continuous_const).union
            (isClosed_le Complex.continuous_re continuous_const))))

theorem reserve_bound (R b δ : ℝ) : reserve R b δ ⊆ closedBall 0 (8*R) :=
  fun _ hz => mem_closedBall_zero_iff.mpr hz.2.1

theorem reserve_compact (R b δ : ℝ) : IsCompact (reserve R b δ) :=
  (isCompact_closedBall _ _).of_isClosed_subset (reserve_closed _ _ _) (reserve_bound _ _ _)

theorem window_probe (R b δ : ℝ) : Window (probe R b δ) := by
  refine ⟨(reserve_closed R b δ).measurableSet.preimage (rotation _).continuous.measurable,?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨8*R,fun z hz => ?_⟩
  change rotation (pole b δ) z ∈ reserve R b δ at hz
  simpa only [LinearIsometryEquiv.norm_map] using hz.2.1

namespace Short

variable (g : Short R b δ h)
include g

theorem reserve_rear (hK : 34 ≤ K) :
    reserve R b δ \ closedBall 0 R ⊆ Chart.rear R (8*b) K := by
  rintro z ⟨hz,hn⟩
  exact hz.2.2.1.mem hK (lt_of_not_ge fun hh => hn ((Chart.mem_closed_iff g.initial).mpr hh))

theorem crown_front (hK : 1 ≤ K) :
    crown R b δ h ⊆ Chart.front R (8*b) K (h/R) := by
  rintro _ ⟨z,⟨hz,hn⟩,rfl⟩
  have he : (pole b δ : ℂ).re = cos (axis b+tilt δ) := by simp [pole,cos_add]
  have hi : (pole b δ : ℂ).im = sin (axis b+tilt δ) := by simp [pole,sin_add,add_comm]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := g.toValid.direction
  rw [rotation_apply]
  exact g.run.rotated_front (pole b δ) (Circle.norm_coe _) (h₁.trans_eq he.symm)
    (h₃.trans_eq hi.symm) (hi.trans_lt h₄) (by rw [he]; exact h₂) hK
    (by rw [he,hi]; exact g.front) hz (lt_of_not_ge fun hy => hn (mem_closedBall_zero_iff.mpr hy))

theorem separated : Disjoint (crown R b δ h) (reserve R b δ) := by
  apply Set.disjoint_left.mpr
  intro z hz hv
  have hp := g.crown_front (le_refl (1:ℝ)) hz
  linarith only [hp.2.2.1,hv.2.2.1.side,Chart.gap_pos hp.1]

theorem probe_separated :
    Disjoint (Roll.Linear.swept R (slope b δ) h \ closedBall 0 R) (probe R b δ) :=
  Set.disjoint_left.mpr fun z hz hp => Set.disjoint_left.mp g.separated ⟨z,hz,rfl⟩ hp

theorem history (hs : s ∈ Icc 0 h) (hd : 3*live R (slope b δ) s/2 ≤ d)
    (hd' : d ≤ 3*R) (hψ : ψ ≤ π/2)
    (hz : z ∈ ArcLoop.aligned i (axis b) d (live R (slope b δ) s) ψ) :
    z + (s:ℂ) ∈ Roll.Linear.swept R (slope b δ) s ∪ probe R b δ := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have hp := (ArcLoop.aligned_inset g.run g.toValid.range g.toValid.shift_cos
    g.toValid.shift_pos g.depth hs hd (hψ.trans (half_le_self pi_pos.le)) hz).resolve_left hn
  have hq := barrier g.toValid g.run g.depth hs hd hψ hz hn
  have h₁ : R ≤ ‖z+(s:ℂ)‖ := le_of_not_gt fun hu =>
    hn (initial_disk hs.1 (mem_ball_zero_iff.mpr hu))
  have h₂ : ‖z+(s:ℂ)‖ ≤ 8*R := by
    have hd₀ : 0 ≤ d := by linarith only [hd,g.run.pos hs]
    obtain ⟨θ,_,ht⟩ := hz
    let v := rotation (Circle.exp (axis b)) z
    have hx := (dist_triangle (if i then v else conj v) (Roll.center d θ) 0).trans
      (add_le_add ht.le (by rw [dist_zero_right]))
    have hv : ‖z‖ ≤ live R (slope b δ) s + ‖Roll.center d θ‖ := by
      cases i <;> simpa [v] using hx
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg hs.1]
    linarith only [hv,Roll.center_bound hd₀ θ,g.run.radius_le hs,hd',hs.2,g.short,g.initial]
  change rotation (pole b δ) (z+(s:ℂ)) ∈ reserve R b δ
  refine ⟨?_,?_,hp,hq⟩ <;> rwa [LinearIsometryEquiv.norm_map]

theorem scaled_history {A : ℝ} (hn : 0 < N) (hg : R ≤ 2*A) (hg' : A ≤ 2*R)
    (hp : ψ ∈ Icc 0 (π/2)) (i : Bool) :
    ∀ s ∈ Ioo 0 h, ∀ z ∈ ArcLoop.aligned i (axis b) (N*A+N*R)
        (N*(R-slope b δ*s)) ψ, z+((N*s:ℝ):ℂ) ∈
        Roll.Linear.swept (N*R) (slope b δ) (N*s) ∪ probe (N*R) b δ := by
  intro s hs z hz
  have he : N*(R-slope b δ*s) = live (N*R) (slope b δ) (N*s) := by unfold live; ring
  rw [he] at hz
  have ht : N*s ∈ Icc 0 (N*h) := ⟨(mul_pos hn hs.1).le,mul_le_mul_of_nonneg_left hs.2.le hn.le⟩
  apply (g.scale hn).history ht _ _ hp.2 hz
  · linarith only [(g.scale hn).run.radius_le ht,mul_le_mul_of_nonneg_left hg hn.le]
  linarith only [mul_le_mul_of_nonneg_left hg' hn.le]

end Short
end UniqueCFT.Geometry.Collar.Probe
end
