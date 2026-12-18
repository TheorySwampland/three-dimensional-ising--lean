module
public import StressTensor.Local.Remote.Basic
import StressTensor.Kernel.Geometry

/-! A compact annulus remains outside the masked detector box and
inside the larger observation box, uniformly along moving centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter Metric MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

theorem position {s : ℕ} (hs : 0 < s) (R : ℝ) (x i : Site) :
    latticePoint R⁻¹ (i+x) =
      ((s:ℝ) / R) • latticePoint (Grid.mesh s) i + latticePoint R⁻¹ x := by
  rw [Grid.mesh_eq s hs]
  have hs' := (Nat.cast_pos.mpr hs : (0:ℝ) < s)
  ext d
  simp only [latticePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
    div_eq_mul_inv, mul_add]
  rw [mul_left_comm, mul_assoc (s:ℝ), inv_mul_cancel_left₀ hs'.ne']

theorem location {s : ℕ} (hs : 0 < s) {R : ℝ} (hR : 0 < R) (x i : Site) :
    dist (latticePoint R⁻¹ (i+x)) (latticePoint R⁻¹ x) =
      ((s:ℝ) / R) * ‖latticePoint (Grid.mesh s) i‖ := by
  rw [position hs, dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (s:ℝ) / R)]

variable {M L : ℕ} {R : ℕ → ℝ} {s : ℕ → ℕ} {x : ℕ → Site} {δ : ℝ}
    {y : Point 2} {f : RealTest}

theorem eventually_annulus (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y)) (hML : M < L)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    ∀ᶠ n in atTop, ∀ i : Site, f (latticePoint (R n)⁻¹ (i + x n)) ≠ 0 →
      i ∉ Grid.Box (s n) M ∧ i ∈ Grid.Box (s n) L := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hML
  have hu : tsupport (f : Point 2 → ℝ) ⊆ ball y (δ*L) :=
    fun _ hv => mem_ball.mpr (by rw [dist_eq_norm]; exact (hf hv).2)
  have hd : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < dist v y} :=
    fun _ hv => (hf hv).1.trans_eq (dist_eq_norm _ _).symm
  have hc : IsCompact (tsupport (f : Point 2 → ℝ)) :=
    (isCompact_closedBall y (δ*L)).of_isClosed_subset (isClosed_tsupport _)
      (hu.trans ball_subset_closedBall)
  obtain ⟨d,hd',hdist⟩ := Kernel.compact_outside hc hd
  obtain ⟨b,_,hb,hnear⟩ := Kernel.compact_inside hc (by positivity) hu
  have he := (hratio.mul_const (M:ℝ)).add (hx.dist (tendsto_const_nhds (x := y)))
  have he' := (hratio.mul_const (L:ℝ)).sub ((tendsto_const_nhds (x := y)).dist hx)
  rw [dist_self, add_zero] at he
  rw [dist_self, sub_zero] at he'
  filter_upwards [hR.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_gt_atTop 0), he.eventually_lt_const hd',
    he'.eventually_const_lt hb] with n hRn hsn hm hn i hi
  have hp := subset_tsupport (f : Point 2 → ℝ) hi
  have hpos : 0 < (s n : ℝ) / R n := by positivity
  rw [Grid.mem_box hsn, Grid.mem_box hsn]
  constructor
  · intro h
    have e := (hdist _ hp).trans (dist_triangle _ (latticePoint (R n)⁻¹ (x n)) _)
    rw [location hsn hRn] at e
    exact hm.not_ge (e.trans (add_le_add_left (mul_le_mul_of_nonneg_left h hpos.le) _))
  have e := (dist_triangle _ y (latticePoint (R n)⁻¹ (x n))).trans
    (add_le_add_left (hnear _ hp) _)
  rw [location hsn hRn] at e
  exact le_of_mul_le_mul_left (e.trans (lt_sub_iff_add_lt.mp hn).le) hpos

end StressTensor.Local.Remote
end
