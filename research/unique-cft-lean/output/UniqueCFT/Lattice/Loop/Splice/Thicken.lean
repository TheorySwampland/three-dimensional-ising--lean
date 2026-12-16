module

public import UniqueCFT.Lattice.Collar.Mesh
public import UniqueCFT.Lattice.Loop.Splice.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A compact subset of a prescribed open set is covered by finitely
many disks. Their radii grow fast enough to absorb the motion of their
centers under the common dilation of both terminal disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart
open Filter Geometry.Collar.Probe
open scoped Topology

structure Thickens (K O : Set ℂ) (r : ℝ) (F : ℝ → Set ℂ) : Prop where
  opened : ∀ ρ, IsOpen (F ρ)
  curve : ∀ ρ, CurveCover (frontier (F ρ \ closedBall 0 r))
  fits : ∀ᶠ ρ in 𝓝[>] (0:ℝ), K ⊆ F ρ ∧ F ρ ⊆ O
  grow : ∀ {ρ σ : ℝ}, 0 < ρ → ρ < σ → ∀ z ∈ closure (F ρ), ((r+ρ)/(r+σ)) • z ∈ F σ

theorem exists_thickens {K O : Set ℂ} {r : ℝ} (hr : 0 < r) (hk : IsCompact K)
    (ho : IsOpen O) (hi : K ⊆ O) : ∃ F, Thickens K O r F := by
  obtain ⟨d,hd,hs⟩ := hk.exists_thickening_subset_open ho hi
  obtain ⟨P,hp,hf,hc⟩ := Metric.finite_approx_of_totallyBounded hk.totallyBounded (d/2)
    (half_pos hd)
  obtain ⟨C,hC⟩ := hk.isBounded.exists_norm_le
  let A := (|C|+1)/r
  have ha : 0 < A := div_pos (by positivity) hr
  refine ⟨fun ρ => mesh P (d/2+A*ρ),⟨fun _ => open_mesh _ _,fun _ => patch_cover hf _ _,?_,?_⟩⟩
  · filter_upwards [Ioo_mem_nhdsGT (div_pos (half_pos hd) ha)] with ρ hρ
    refine ⟨hc.trans (mesh_mono P (le_add_of_nonneg_right (mul_pos ha hρ.1).le)),?_⟩
    intro z hz
    obtain ⟨p,hp',hz⟩ := mem_iUnion₂.mp hz
    apply hs
    have hu := (lt_div_iff₀' ha).mp hρ.2
    exact mem_thickening_iff.mpr ⟨p,hp hp',(mem_ball.mp hz).trans_le
      (by linarith only [hu] : d/2+A*ρ ≤ d)⟩
  intro ρ σ hρ hσ z hz
  have ht := hρ.trans hσ
  rw [mesh,hf.closure_biUnion] at hz
  obtain ⟨p,hp',hz⟩ := mem_iUnion₂.mp hz
  let k := (r+ρ)/(r+σ)
  have hk : k ∈ Ioo (0:ℝ) 1 := ⟨div_pos (by positivity) (by positivity),
    (div_lt_one (by positivity)).mpr (add_lt_add_right hσ _)⟩
  have hdist : dist (k • p) p < A*(σ-ρ) := by
    have hc' : ‖p‖ < A*(r+σ) := by
      have h₁ : ‖p‖ ≤ |C| := (hC p (hp hp')).trans (le_abs_self _)
      have h₂ : A*r = |C|+1 := div_mul_cancel₀ _ hr.ne'
      linarith only [h₁,h₂,mul_pos ha ht]
    rw [dist_eq_norm,show k • p - p = (k-1) • p by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hk.2),neg_sub]
    have he : (1-k)*(r+σ) = σ-ρ := by
      unfold k
      rw [sub_mul,one_mul,div_mul_cancel₀ _ (add_pos hr ht).ne']
      ring
    linarith only [mul_lt_mul_of_pos_left hc' (sub_pos.mpr hk.2),congrArg (A * ·) he]
  have hdist' : dist (k • z) (k • p) ≤ d/2+A*ρ := by
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hk.1,←dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hk.2.le).trans
      (mem_closedBall.mp (closure_ball_subset_closedBall hz))
  exact mem_iUnion₂.mpr ⟨p,hp',mem_ball.mpr ((dist_triangle _ (k • p) _).trans_lt
    (by change dist (k • z) (k • p) + dist (k • p) p < d/2+A*σ
        linarith only [hdist,hdist']))⟩

end UniqueCFT.Entropy.Sweep.Splice
end
