module

public import UniqueCFT.Geometry.Roll.ForwardAxis
public import UniqueCFT.Lattice.Loop.ContactReverseRegion
public import UniqueCFT.Lattice.Loop.ContactHole
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! On either side of the real diameter the folded coordinate
is a signed distance to a line through the disk center. Each
end of the cut can therefore use the circular port construction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real Entropy.Sweep Entropy.Sweep.ArcLoop Entropy.Sweep.Curve

def angle (η : ℝ) (i : Bool) := π/2 + orient i (arcsin η)

def up (i : Bool) (z : ℂ) := orient i z.im

def high (η : ℝ) (i : Bool) (z : ℂ) := height (angle η i) i z

def port (η ρ : ℝ) (i : Bool) := outerBase (angle η i) 1 ρ i

def halfPort (η ρ : ℝ) (o i : Bool) := Reverse.piece (angle η o) 1 0 ρ o false i

variable {η ρ : ℝ} {o i : Bool} {z : ℂ}

theorem up_choice (z : ℂ) : ∃ o : Bool, 0 ≤ up o z := by
  rcases le_total 0 z.im with h|h
  · exact ⟨false,h⟩
  exact ⟨true,neg_nonneg.mpr h⟩

theorem angle_eq (hη : |η| ≤ 1/8) (o : Bool) (z : ℂ) :
    side (angle η o) z = √(1-η^2)*z.re + η*up o z ∧
    high η o z = -η*z.re + √(1-η^2)*up o z := by
  have hs := sin_arcsin (by linarith only [(abs_le.mp hη).1] : -1 ≤ η)
    (by linarith only [(abs_le.mp hη).2] : η ≤ 1)
  cases o <;> simp only [side_eq,high,height,angle,orient,projection,up,
    Bool.false_eq_true,ite_false,ite_true,sin_add,cos_add,sin_neg,cos_neg,sin_pi_div_two,
    cos_pi_div_two,hs,cos_arcsin] <;> constructor <;> ring

theorem bent_eq (hη : |η| ≤ 1/8) (hz : 0 ≤ up o z) :
    bent η z = side (angle η o) z := by
  rw [(angle_eq hη o z).1,bent,← abs_orient o,abs_of_nonneg (show 0 ≤ orient o z.im from hz)]
  rfl

theorem bent_height (hη : |η| ≤ 1/8) (hz : 0 ≤ up o z) :
    bent η z ^ 2 + high η o z ^ 2 = ‖z‖^2 := by
  rw [bent_eq hη hz]
  exact height_sq _ _ _

theorem bent_line (hη : |η| ≤ 1/8) (c : ℝ) :
    Narrow.CurveCover {z | bent η z = c ∧ ‖z‖ ≤ 20} := by
  apply ((lineSegment_cover (angle η false) c).union (lineSegment_cover (angle η true) c)).mono
  rintro z ⟨he,hz⟩
  obtain ⟨o,ho⟩ := up_choice z
  rw [bent_eq hη ho] at he
  cases o
  · exact Or.inl ⟨he,hz⟩
  exact Or.inr ⟨he,hz⟩

theorem high_up (hη : |η| ≤ 1/8) (hh : 7/8 < high η o z) (hn : ‖z‖ ≤ 2) :
    1/2 < up o z := by
  have ha := abs_le.mp ((abs_mul η z.re).trans_le
    (mul_le_mul hη ((Complex.abs_re_le_norm z).trans hn) (abs_nonneg _) (by norm_num)))
  by_contra! he
  have hs := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (1-η^2))
  linarith only [hs,hh,(angle_eq hη o z).2,(bent_norm hη).2.2,ha.1]

theorem port_bound (hρ : ρ ≤ 1/32) (hz : z ∈ port η ρ o) :
    7/8 < high η o z ∧ ‖z‖ ≤ 2 := by
  obtain ⟨hx,hy⟩ := outerBase_bound hz
  change |high η o z-(1-ρ)| < ρ at hy
  have ha := abs_lt.mp hy
  have hh : 7/8 < high η o z := by linarith only [hρ,ha.1]
  refine ⟨hh,?_⟩
  have hw := norm_le_axes (angle η o) o z
  change ‖z‖ ≤ _ + |high η o z| at hw
  rw [abs_of_pos (by linarith only [hh] : 0 < high η o z)] at hw
  linarith only [hw,hx,hρ,ha.2]

theorem halfPort_bound (hρ : ρ ≤ 1/32) (hz : z ∈ halfPort η ρ o i) :
    7/8 < high η o z ∧ ‖z‖ ≤ 2 := by
  have hy : |high η o z-(1-ρ)| < ρ := hz.2.2.1
  have hx : |side (angle η o) z| < 3*ρ := by
    rw [← abs_orient i,abs_of_pos hz.1]
    exact hz.2.1
  have ha := abs_lt.mp hy
  have hh : 7/8 < high η o z := by linarith only [hρ,ha.1]
  refine ⟨hh,?_⟩
  have hw := norm_le_axes (angle η o) o z
  change ‖z‖ ≤ _ + |high η o z| at hw
  rw [abs_of_pos (by linarith only [hh] : 0 < high η o z)] at hw
  linarith only [hw,hx,hρ,ha.2]

theorem port_inside (hρ : ρ ∈ Ioc 0 (1/32)) (hz : z ∈ port η ρ o) :
    z ∈ ball (0:ℂ) 1 := by
  have hh : height (angle η o) o z < 1 := by
    have he := (abs_lt.mp (outerBase_bound hz).2).2
    linarith only [he]
  rw [mem_ball_zero_iff,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,← height_sq (angle η o) o]
  linarith only [(mem_outerBase hρ.1).mp hz,
    mul_lt_mul_of_pos_right hh (show 0 < 1-ρ by linarith only [hρ.2])]

end UniqueCFT.Geometry.Roll
end
