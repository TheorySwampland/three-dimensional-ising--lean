module

public import UniqueCFT.Entropy.Repair.Join.Slice
public import UniqueCFT.Lattice.Loop.Splice.Short
public import UniqueCFT.Entropy.Loop.Splice.Broad
public import UniqueCFT.Lattice.Loop.Anchor.Radius
public import UniqueCFT.Lattice.Inner.Saturation.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform domination on a fixed angular band. Select one good
radius from the common full-measure set. The same fixed arm then
controls the whole physical interval and every angle in the band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Link

open MeasureTheory Real Set Filter Sweep Sweep.Anchor QFTModel.Ising3D Inner.Saturation Selection
open scoped Topology

variable {ν : CriticalState} {t : ℕ → ℝ} {q : ℝ → ℝ → ℝ} {ε u : ℝ}

private theorem choose_radius (ht : ∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν t q r)
    (hu : 0 < u) :
    ∃ r ∈ Icc u (2*u), AtRadius ν t q r := by
  have hn : (volume : Measure ℝ) (Ioo u (2*u)) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith only [hu]))).ne'
  have : NeZero ((volume : Measure ℝ).restrict (Ioo u (2*u))) :=
    ⟨mt Measure.restrict_eq_zero.mp hn⟩
  have hi : Ioo u (2*u) ⊆ Ioi 0 := fun _ hx => hu.trans hx.1
  obtain ⟨r,hr,h⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset hi ht)).exists
  exact ⟨r,Ioo_subset_Icc_self hr,h⟩

variable {j : Link} {c β s : ℝ}

theorem fixed_band (ht : ∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν t q r)
    (he : ε ∈ Ioc 0 (1/1048576)) (hc : 0 ≤ c)
    (hj : ∀ β ∈ Icc (ε/4) ε, j.Trapped (c*ε) β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ β ∈ Icc (ε/4) ε, ∀ s ∈ Icc (1/2:ℝ) 6,
      j.slice (planeEntropy ν) (exp (t n)) (c*ε) β s ≤ C := by
  obtain ⟨r,hr,hu⟩ := choose_radius ht (lower_pos he.1)
  have hr₀ := (lower_pos he.1).trans_le hr.1
  have hh := hu.excess (8/r) (by positivity)
  let D := |armLimit q (8/r)| + 1
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) zero_le_one
  have hm : armLimit q (8/r) < D := (le_abs_self _).trans_lt (lt_add_one _)
  obtain ⟨E,hE,hp⟩ := Layout.uniform ν _ (ratio_pos he.1).le
  refine ⟨6144*c/(ε/4)*(E+2*D),mul_nonneg (div_nonneg (by positivity) (div_nonneg he.1.le
    (by norm_num))) (add_nonneg hE (mul_nonneg zero_le_two hD)),?_⟩
  filter_upwards [hh.eventually_le_const hm] with n hn β hβ s hs
  have ha : Band ε β := ⟨he.1,he.2,hβ⟩
  obtain ⟨g,hg,ht,hd,hl,hk⟩ := ha.wider (exp_pos (t n)) (j.total_range hs) hr
  have hx : g.Reserve g.d := ⟨g.radius,by linarith only [g.narrow,g.flat,g.radius]⟩
  have hh' : g.d ≤ g.T/128 := by linarith only [g.narrow,g.flat,g.radius]
  have hw' : c*ε ≤ 4*c*β := by linarith only [mul_le_mul_of_nonneg_left hβ.1 hc]
  have hu := Trapped.slice_le (hj β hβ) (planeStripEntropy ν) (planeExteriorDecay ν)
    (exp_pos (t n)) ht hg hx hh' (mul_nonneg hc he.1.le) hc hw' hs
  have hv : g.filled g.d = g.plate := by
    apply union_eq_self_of_subset_right
    have ht := g.tangent
    rw [Layout.disk_eq] at ht
    exact ht
  rw [hv] at hu
  have hh := hp g.toLayout hk _ _ _ g.junction g.window_active g.window_plate g.window_upper
  rw [hd,hl] at hh
  rw [show 8/r*(exp (t n)*r) = 8*exp (t n) by field_simp] at hn
  have hw := hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn zero_le_two))
  exact hu.trans ((mul_le_mul_of_nonneg_left hw (div_nonneg (by positivity) ha.positive.le)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (div_pos he.1 (by norm_num)) hβ.1) (add_nonneg hE (mul_nonneg zero_le_two hD))))

theorem Trapped.short (hj : j.Trapped (c*ε) β)
    (hc : 0 ≤ c) (he : ε ∈ Ioc 0 Splice.threshold) (hb : β ∈ Icc (ε/4) ε)
    (hs : s ∈ Icc (1/2:ℝ) 6) {δ : ℝ} (hk : Splice.Estimate ν t δ (1024*β)) :
    ∀ᶠ n in atTop, j.slice (planeEntropy ν) (exp (t n)) (c*ε) β s ≤ 6291456*c*δ := by
  have hu := j.total_range hs
  have hp : 0 < β := by linarith only [he.1,hb.1]
  obtain ⟨g,hg,ha,hw⟩ := Splice.exists_guard (by linarith only [hu.1] : 0 < j.total s)
    ⟨hp,hb.2.trans he.2⟩
  have hm : c*ε ≤ 4*c*β := by linarith only [mul_le_mul_of_nonneg_left hb.1 hc]
  filter_upwards [hk g _ hw] with n h
  rw [g.stretch_active (exp_pos (t n)),g.stretch_filled (exp_pos (t n)),
    g.stretch_far (exp_pos (t n))] at h
  have ht : (g.stretch (exp_pos (t n))).T = exp (t n) * j.total s := by rw [← hg]; rfl
  have hr : exp (t n) * (j.total s/128) ≤ (g.stretch (exp_pos (t n))).T/128 := by
    rw [ht,mul_div_assoc]
  have hl := hj.slice_le (planeStripEntropy ν) (planeExteriorDecay ν) (exp_pos (t n))
    ht (ha.stretch (exp_pos (t n))) (hw.reserve.stretch (exp_pos (t n))) hr
    (mul_nonneg hc he.1.le) hc hm hs
  refine hl.trans ((mul_le_mul_of_nonneg_left h.le (div_nonneg (by positivity) hp.le)).trans_eq ?_)
  field_simp
  ring

end UniqueCFT.Entropy.Repair.Join.Link
end
