module

public import UniqueCFT.Geometry.Collar.Partition

/-! Paying arcs separated from their corresponding guards. The
central test is a fixed sector about the positive real axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Collar.Band Metric Set

def side (i : Bool) (z : ℂ) : ℝ := if i then z.im else -z.im

def pay (s r δ : ℝ) (i : Bool) : Set ℂ :=
  {z ∈ shell s r | side i z ≤ δ*‖z‖}

def focus (s r t η δ : ℝ) : Set ℂ :=
  {z ∈ shell s r | t+η < dir z ∧ |z.im| ≤ δ*‖z‖}

variable {s r t η δ : ℝ} {z : ℂ} {i : Bool}

theorem pay_measurable (s r δ : ℝ) (i : Bool) : MeasurableSet (pay s r δ i) := by
  have hi : Measurable (side i) := by
    cases i
    · exact Complex.continuous_im.measurable.neg
    exact Complex.continuous_im.measurable
  have hs : MeasurableSet (shell s r) := measurableSet_ball.inter measurableSet_ball.compl
  exact hs.inter
    (measurableSet_le hi (measurable_const.mul continuous_norm.measurable))

theorem focus_measurable (s r t η δ : ℝ) : MeasurableSet (focus s r t η δ) := by
  have hi := continuous_abs.measurable.comp Complex.continuous_im.measurable
  have hs : MeasurableSet (shell s r) := measurableSet_ball.inter measurableSet_ball.compl
  exact hs.inter
    ((measurableSet_lt measurable_const dir_measurable).inter
      (measurableSet_le hi (measurable_const.mul continuous_norm.measurable)))

theorem pay_cover (hδ : 0 ≤ δ) : shell s r ⊆ pay s r δ true ∪ pay s r δ false := by
  intro z hz
  have hi := mul_nonneg hδ (norm_nonneg z)
  rcases le_total z.im 0 with hh | hh
  · exact Or.inl ⟨hz, hh.trans hi⟩
  exact Or.inr ⟨hz, (neg_nonpos.mpr hh).trans hi⟩

theorem focus_both : focus s r t η δ ⊆ pay s r δ true ∩ pay s r δ false := by
  rintro z ⟨hz, _, hh⟩
  exact ⟨⟨hz,(le_abs_self _).trans hh⟩,⟨hz,(neg_le_abs _).trans hh⟩⟩

theorem focus_wing (h : Valid s r t η) : focus s r t η δ ⊆ wing s r t η true :=
  fun _ hz => h.target hz.1 hz.2.1

theorem exists_width (h : Valid s r t η) : ∃ δ : ℝ, 0 < δ ∧ 16*δ ≤ 1-η-|t| := by
  have ht : |t| < 1-η := abs_lt.mpr ⟨by linarith [h.low], by linarith [h.high]⟩
  exact ⟨(1-η-|t|)/16, by linarith, by linarith⟩

theorem guard_height (h : Valid s r t η) (hd : 16*δ ≤ 1-η-|t|)
    (hz : z ∈ guard s r t η i) : 16*δ*‖z‖ ≤ side i z := by
  have hp := h.inner.trans_le (mem_shell.mp hz.1).2
  have hx : |dir z| ≤ η+|t| :=
    abs_le.mpr ⟨by linarith [(h.guard_dir hz).1, neg_le_abs t],
      by linarith [(h.guard_dir hz).2, le_abs_self t]⟩
  rw [dir, abs_div, abs_of_pos hp, div_le_iff₀ hp] at hx
  have he : side i z = |z.im| := by
    cases i
    · exact (abs_of_neg (show z.im < 0 from hz.2.2)).symm
    exact (abs_of_pos (show 0 < z.im from hz.2.2)).symm
  rw [he]
  linarith only [Complex.norm_le_abs_re_add_abs_im z, hx, mul_le_mul_of_nonneg_right hd hp.le]

theorem pay_disjoint (h : Valid s r t η) (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|) (i : Bool) :
    Disjoint (pay s r δ i) (guard s r t η i) := by
  refine disjoint_left.mpr fun z hz hh => ?_
  have hp := h.inner.trans_le (mem_shell.mp hh.1).2
  linarith only [guard_height h hd hh, hz.2, mul_pos hδ hp]

end UniqueCFT.Geometry.Roll
end
