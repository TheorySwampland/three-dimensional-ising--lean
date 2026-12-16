module

public import UniqueCFT.Entropy.Loop.Quarter
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Circular motion of the active disk center. The swept region is
defined for arbitrary angular intervals in unwrapped coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Metric Set Real

def orbit (d θ : ℝ) : ℂ := (d : ℂ) * Circle.exp θ

def path (d a b : ℝ) : Set ℂ := orbit d '' Icc a b

def region (d r a b : ℝ) : Set ℂ := swept r (path d a b)

def entropy (S : Finset Site → ℝ) (d r t : ℝ) : ℝ := average S (region d r 0 t)

variable {d r a b c : ℝ}

theorem orbit_norm (hd : 0 < d) (θ : ℝ) : ‖orbit d θ‖ = d := by
  rw [orbit, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd]

theorem orbit_re (d θ : ℝ) : (orbit d θ).re = d * cos θ := by
  rw [orbit, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem orbit_im (d θ : ℝ) : (orbit d θ).im = d * sin θ := by
  rw [orbit, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem path_bounded (d a b : ℝ) : Bornology.IsBounded (path d a b) := by
  apply (isBounded_sphere (x := (0 : ℂ)) (r := |d|)).subset
  rintro _ ⟨θ, _, rfl⟩
  rw [mem_sphere, dist_zero_right, orbit, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

theorem window (d r a b : ℝ) : Window (region d r a b) :=
  window_swept _ (path_bounded _ _ _)

theorem mem {z : ℂ} : z ∈ region d r a b ↔ ∃ θ ∈ Icc a b, dist z (orbit d θ) < r := by
  rw [region, mem_swept, path]
  constructor
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, ht⟩
    exact ⟨θ, hθ, ht⟩
  · rintro ⟨θ, hθ, ht⟩
    exact ⟨_, ⟨θ, hθ, rfl⟩, ht⟩

theorem mono {e : ℝ} (hab : a ≤ b) (hce : c ≤ e) :
    region d r b c ⊆ region d r a e :=
  swept_mono _ (image_mono (Icc_subset_Icc hab hce))

theorem join (d r : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    region d r a b ∪ region d r b c = region d r a c := by
  rw [region, region, region, ← swept_union, path, path, path, ← image_union, Icc_union_Icc_eq_Icc hab hbc]

theorem turn (d θ s : ℝ) : rotation (Circle.exp s) (orbit d θ) = orbit d (s + θ) := by
  rw [orbit, orbit, rotation_apply, Circle.exp_add, Circle.coe_mul]
  ring

theorem rotated (d r a b s : ℝ) (z : ℂ) :
    z ∈ region d r a b ↔ rotation (Circle.exp s) z ∈ region d r (s + a) (s + b) := by
  rw [mem, mem]
  constructor
  · rintro ⟨θ, hθ, h⟩
    exact ⟨s + θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
      by rwa [← turn, LinearIsometryEquiv.dist_map]⟩
  · rintro ⟨θ, hθ, h⟩
    refine ⟨θ - s, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    rwa [← (rotation (Circle.exp s)).dist_map, turn, add_sub_cancel]

theorem entropy_eq (S : Finset Site → ℝ) (d r a b : ℝ) :
    average S (region d r a b) = entropy S d r (b - a) :=
  average_rotate S (window _ _ _ _) (window _ _ _ _) (Circle.exp (-a)) (fun z => by
    simpa only [neg_add_cancel, sub_eq_neg_add] using rotated d r a b (-a) z)

end UniqueCFT.Entropy.Sweep.ArcLoop
end
