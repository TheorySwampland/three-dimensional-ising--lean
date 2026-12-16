module

public import UniqueCFT.Geometry.Collar.Partition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The conditioning domain contracts strictly towards the center.
Removing the common radial boundary leaves precisely the two open
wings in the disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric Filter
open scoped Topology

variable {s r t η k : ℝ} {z : ℂ}

theorem dir_continuous (hz : z ≠ 0) : ContinuousAt dir z :=
  Complex.continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hz)

theorem edge_continuous (hz : z ≠ 0) : ContinuousAt (edge s r t η) z := by
  have hh := dir_continuous hz
  unfold edge
  fun_prop

theorem dir_scale (hk : 0 < k) (z : ℂ) : dir (k • z) = dir z := by
  rw [dir,Complex.smul_re,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hk,
    mul_div_mul_left _ _ hk.ne']
  rfl

theorem edge_scale (hk : 0 < k) (s r t η : ℝ) (z : ℂ) :
    edge s r t η (k • z) = edge s r t η z := by
  rw [edge,dir_scale hk,edge]

namespace Valid

variable (h : Valid s r t η)
include h

theorem base_open : IsOpen (base s r t η) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases he : z = 0
  · subst z
    exact mem_of_superset (ball_mem_nhds _ h.inner) (ball_base _ _ _ _)
  exact continuous_norm.continuousAt.eventually_lt (edge_continuous he) hz

theorem edge_le_of_closure (hz : z ∈ closure (base s r t η)) : ‖z‖ ≤ edge s r t η z := by
  by_cases he : z = 0
  · rw [he,norm_zero]
    exact h.inner.le.trans (inner_le _ _ _ _ _)
  by_contra! hh
  obtain ⟨w, hw, hu⟩ := (mem_closure_iff_nhds.mp hz _
    ((edge_continuous he).eventually_lt continuous_norm.continuousAt hh))
  exact (show edge s r t η w < ‖w‖ from hw).asymm hu

theorem contract (hk : k ∈ Ioo 0 1) (hz : z ∈ closure (base s r t η)) :
    k • z ∈ base s r t η := by
  change ‖k • z‖ < edge s r t η (k • z)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk.1,edge_scale hk.1]
  exact (mul_le_mul_of_nonneg_left (h.edge_le_of_closure hz) hk.1.le).trans_lt
    (mul_lt_of_lt_one_left (h.inner.trans_le (inner_le _ _ _ _ _)) hk.2)

theorem closure_of_le (hz : ‖z‖ ≤ edge s r t η z) : z ∈ closure (base s r t η) := by
  have ht : Tendsto (fun k : ℝ => k • z) (𝓝[<] 1) (𝓝 z) := by
    have hu : Continuous (fun k : ℝ => k • z) := by fun_prop
    simpa only [one_smul] using (hu.tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  apply mem_closure_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk
  change ‖k • z‖ < edge s r t η (k • z)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk.1,edge_scale hk.1]
  exact (mul_le_mul_of_nonneg_left hz hk.1.le).trans_lt
    (mul_lt_of_lt_one_left (h.inner.trans_le (inner_le _ _ _ _ _)) hk.2)

theorem wing_open (i : Bool) : IsOpen (openWing s r t η i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hn := h.inner.trans ((inner_le s r t η z).trans_lt hz.2.1)
  have he := norm_pos_iff.mp hn
  have hh : ∀ᶠ w in 𝓝 z, if i then t < dir w else dir w < t := by
    cases i
    · exact (dir_continuous he).eventually_lt continuousAt_const hz.2.2
    exact continuousAt_const.eventually_lt (dir_continuous he) hz.2.2
  exact inter_mem (isOpen_ball.mem_nhds hz.1) (inter_mem
    ((edge_continuous he).eventually_lt continuous_norm.continuousAt hz.2.1) hh)

theorem outside_open (hr : ‖z‖ < r) (hb : z ∉ closure (base s r t η)) :
    z ∈ openWing s r t η true ∪ openWing s r t η false := by
  have hx := lt_of_not_ge (mt h.closure_of_le hb)
  have hs : z ∈ shell s r := mem_shell.mpr ⟨hr,(inner_le _ _ _ _ _).trans hx.le⟩
  have hy : z ∈ ball (0:ℂ) r := by rwa [mem_ball,dist_zero_right]
  rcases h.outside hs (fun hz => hb (subset_closure hz)) with hu|hu
  · exact Or.inl ⟨hy,hx,hu.2.2⟩
  exact Or.inr ⟨hy,hx,hu.2.2⟩

end Valid
end UniqueCFT.Geometry.Collar.Band
end
