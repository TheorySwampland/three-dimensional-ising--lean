module

public import UniqueCFT.Geometry.Collar.Thin
public import UniqueCFT.Entropy.Contact.Fractional
public import UniqueCFT.Entropy.Curve.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The inverted annulus sits in two actual straight arms. The two
arms are opposite and have length proportional to relative thickness.
A pole of the change of frame is allowed inside the original disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy.Sweep Wedge Metric Set Complex Filter
open scoped Topology

variable {s r t η c : ℝ} {z : ℂ}

theorem flip_out (hr : 0 < r) (hc : c ∈ Ioo (0:ℝ) 1)
    (hd : z-c*r ≠ 0) (hz : ‖z‖ < r) : flip r c z ∉ ball (0 : ℂ) 1 := by
  have hh := (sq_lt_sq₀ (norm_nonneg z) hr.le).mpr hz
  have hk : c^2 < 1 := by simpa using (sq_lt_sq₀ hc.1.le zero_le_one).mpr hc.2
  rw [Chart.mem_ball_iff one_pos,flip_height hd,not_lt]
  exact (div_pos (mul_pos (sub_pos.mpr hk) (sub_pos.mpr hh)) (normSq_pos.mpr hd)).le

theorem flip_determinant (hr : 0 < r) (hc : c ∈ Ioo (0:ℝ) 1) :
    -(c:ℂ)*(-(c:ℂ)*r) - r*1 ≠ 0 := by
  have hx : c^2 < 1 := by simpa using (sq_lt_sq₀ hc.1.le zero_le_one).mpr hc.2
  have he : -(c:ℂ)*(-(c:ℂ)*r) - r*1 = Complex.ofReal ((c^2-1)*r) := by push_cast; ring
  rw [he]
  exact ofReal_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hx.ne) hr.ne')

theorem flip_motion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    (hf : PlanarFractional Ω M) (hr : 0 < r) (hc : c ∈ Ioo (0:ℝ) 1) :
    ∃ u : Motion H, u Ω = Ω ∧ ∀ E : Set ℂ, IsOpen E → Bornology.IsBounded E →
      (∀ z ∈ closure E, z-c*r ≠ 0) → conjugate u (M E) = M (flip r c '' E) := by
  obtain ⟨u,hu,he⟩ := hf _ _ _ _ (flip_determinant hr hc)
  refine ⟨u,hu,?_⟩
  intro E ho hb hd
  have hs : ∀ z ∈ closure E, 1*z + -(c:ℂ)*r ≠ 0 := by
    simpa only [one_mul,neg_mul,← sub_eq_add_neg] using hd
  rw [← he E ho hb hs]
  congr 2
  funext z
  unfold flip
  ring

namespace Thin

variable (h : Thin s r t η c)
include h

theorem inverted_outside {i : Bool} (hz : z ∈ wing s r t η i) :
    flip r c z ∉ closedBall (0 : ℂ) 1 := by
  have hd := h.shell_regular hz.1
  have hx := (sq_lt_sq₀ (norm_nonneg z) h.pos.le).mpr (mem_shell.mp hz.1).1
  have he : c^2 < 1 := by simpa using (sq_lt_sq₀ h.shift.1.le zero_le_one).mpr h.shift.2
  rw [Chart.mem_closed_iff one_pos,flip_height hd,not_le]
  exact div_pos (mul_pos (sub_pos.mpr he) (sub_pos.mpr hx)) (normSq_pos.mpr hd)

theorem inverted_right :
    flip r c '' openWing s r t η true ⊆ rightArm 1 (length s r η) := by
  rintro _ ⟨z,hz,rfl⟩
  have hu := openWing_subset true hz
  exact ⟨(mem_tube_iff_exists h.length_pos.le).mpr ⟨_,⟨h.length_pos.le,le_rfl⟩,h.end_disk hu⟩,
    h.inverted_outside hu⟩

theorem inverted_left :
    flip r c '' openWing s r t η false ⊆ leftArm 1 (length s r η) := by
  rintro _ ⟨z,hz,rfl⟩
  have hu := openWing_subset false hz
  have hd : ‖flip r c z - ((-length s r η : ℝ) : ℂ)‖ < 1 := h.end_disk hu
  have hn := neg_nonpos.mpr h.length_pos.le
  exact ⟨(mem_tube_iff_exists hn).mpr ⟨_,⟨le_rfl,hn⟩,hd⟩,h.inverted_outside hu⟩

theorem regular (i : Bool) : ∀ z ∈ closure (openWing s r t η i), z-c*r ≠ 0 := by
  have hs : closure (openWing s r t η i) ⊆ (ball (0:ℂ) s)ᶜ :=
    closure_minimal (fun _ hz => (openWing_subset i hz).1.2) isOpen_ball.isClosed_compl
  intro z hz he
  apply hs hz
  rw [sub_eq_zero.mp he,mem_ball,dist_zero_right,norm_mul,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h.shift.1,abs_of_pos h.pos]
  exact h.margin

end Thin
end UniqueCFT.Geometry.Collar.Band
end
