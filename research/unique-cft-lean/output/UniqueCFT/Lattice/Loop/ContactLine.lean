module

public import UniqueCFT.Lattice.Loop.ContactWindow
import UniqueCFT.Entropy.Inner.Far.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A normal cut through the middle of the common arc separates the two
increments. Reflection in that cut would produce a second hit if a
wing crossed the cut. The intervening center must then be a strict
hit, which cannot occur on the closed wing.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Real UniqueCFT.Geometry

variable {d r m a b u : ℝ} {A B : Set ℂ} {z : ℂ} {j : ℕ}

def normalFrame (m : ℝ) : Circle := Circle.exp (π/2-m)

def side (m : ℝ) (z : ℂ) := (rotation (normalFrame m) z).re

theorem side_eq (m : ℝ) (z : ℂ) : side m z = sin m * z.re - cos m * z.im := by
  rw [side,normalFrame,Inner.Far.rotation_along,Inner.Far.along,cos_pi_div_two_sub,
    sin_pi_div_two_sub]

theorem radial_eq (m : ℝ) (z : ℂ) : (rotation (normalFrame m) z).im = projection z m := by
  rw [normalFrame,Inner.Far.rotation_above,Inner.Far.above,cos_pi_div_two_sub,
    sin_pi_div_two_sub,projection]
  ring

theorem side_continuous (m : ℝ) : Continuous (side m) :=
  Complex.continuous_re.comp (rotation (normalFrame m)).continuous

theorem reflection (m u d : ℝ) (z : ℂ) :
    dist z (orbit d (m+u)) ^ 2 - dist z (orbit d (m-u)) ^ 2 =
      4*d*sin u*side m z := by
  simp only [distance_sq,projection,cos_add,cos_sub,sin_add,sin_sub,side_eq]
  ring

theorem Gap.signs (h : Gap d r) (hu : u ∈ Icc angleWidth (6*angleWidth))
    (hm : r ≤ dist z (orbit d m)) :
    (dist z (orbit d (m-u)) ≤ r → 0 < side m z) ∧
    (dist z (orbit d (m+u)) ≤ r → side m z < 0) := by
  have hp := angleWidth_pos.trans_le hu.1
  have hs := hu.2
  unfold angleWidth at hs
  have hi : 0 < 4*d*sin u :=
    mul_pos (by linarith only [h.large]) (sin_pos_of_pos_of_lt_pi hp (by linarith only [hs,hp]))
  have hf (h₁ : dist z (orbit d (m-u)) ≤ r) (h₂ : dist z (orbit d (m+u)) ≤ r) : False :=
    hm.not_gt (h.interior_hit (by linarith only [hs]) h₁ h₂ ⟨sub_lt_self _ hp,lt_add_of_pos_right _ hp⟩)
  constructor
  · intro hx
    have hy := lt_of_not_ge (hf hx)
    have ht := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr (hx.trans_lt hy)
    have hw := sub_pos.mpr ht
    rw [reflection] at hw
    exact pos_of_mul_pos_right hw hi.le
  intro hy
  have hx := lt_of_not_ge fun hx => hf hx hy
  have ht := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr (hy.trans_lt hx)
  have hw := sub_neg.mpr ht
  rw [reflection] at hw
  exact neg_of_mul_neg_right hw hi.le

/-- An interval of possible hit angles on either side of the cut. -/
structure Flanks (d r m : ℝ) (A B : Set ℂ) : Prop where
  first : ∀ z ∈ closure (A \ B), r ≤ dist z (orbit d m) ∧
    ∃ u ∈ Icc angleWidth (6*angleWidth), dist z (orbit d (m-u)) ≤ r
  second : ∀ z ∈ closure (B \ A), r ≤ dist z (orbit d m) ∧
    ∃ u ∈ Icc angleWidth (6*angleWidth), dist z (orbit d (m+u)) ≤ r

theorem Flanks.positive (f : Flanks d r m A B) (h : Gap d r) (hz : z ∈ closure (A \ B)) :
    0 < side m z := by
  obtain ⟨hm,u,hu,hz'⟩ := f.first z hz
  exact (h.signs hu hm).1 hz'

theorem Flanks.negative (f : Flanks d r m A B) (h : Gap d r) (hz : z ∈ closure (B \ A)) :
    side m z < 0 := by
  obtain ⟨hm,u,hu,hz'⟩ := f.second z hz
  exact (h.signs hu hm).2 hz'

private theorem avoid_middle (hm : ball (orbit d m) r ⊆ B) (hz : z ∈ closure (A \ B)) :
    r ≤ dist z (orbit d m) := by
  apply le_of_not_gt
  exact closure_minimal (show A \ B ⊆ (ball (orbit d m) r)ᶜ from
    fun _ hx hy => hx.2 (hm hy)) isOpen_ball.isClosed_compl hz

theorem center_ball (hm : m ∈ Icc a b) : ball (orbit d m) r ⊆ region d r a b :=
  fun _ hx => mem.mpr ⟨m,hm,hx⟩

def stepAngle (j : ℕ) := ((j:ℝ)+1)*angleWidth/2
def gapAngle := 10*angleWidth

theorem step_range (hj : j ∈ Finset.Ico 4 12) :
    4*angleWidth ≤ (j:ℝ)*angleWidth ∧ (j:ℝ)*angleWidth ≤ 11*angleWidth := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
  exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast hl) angleWidth_pos.le,
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ 11 by omega)) angleWidth_pos.le⟩

theorem step_flanks (d r : ℝ) (hj : j ∈ Finset.Ico 4 12) :
    Flanks d r (stepAngle j) (stepFirst d r j) (stepSecond d r j) := by
  have hp := angleWidth_pos
  obtain ⟨hl,hu⟩ := step_range hj
  unfold stepAngle stepFirst stepSecond
  constructor
  · intro z hz
    refine ⟨avoid_middle (center_ball ⟨by linarith,by linarith⟩) hz,?_⟩
    have hs : region d r 0 (j*angleWidth) \ region d r angleWidth ((j+1:ℝ)*angleWidth)
        ⊆ region d r 0 angleWidth := by
      rw [← join d r hp.le (show angleWidth ≤ (j:ℝ)*angleWidth by linarith)]
      exact fun _ hx => hx.1.resolve_right fun he => hx.2 (mono le_rfl (by linarith) he)
    obtain ⟨t,ht,ha⟩ := closed_hit hp.le (closure_mono hs hz)
    refine ⟨(j+1:ℝ)*angleWidth/2-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
    rwa [sub_sub_cancel]
  intro z hz
  refine ⟨avoid_middle (center_ball ⟨by linarith,by linarith⟩) hz,?_⟩
  have he : (j:ℝ)*angleWidth ≤ (j+1:ℝ)*angleWidth := by linarith
  have hs : region d r angleWidth ((j+1:ℝ)*angleWidth) \ region d r 0 (j*angleWidth)
      ⊆ region d r (j*angleWidth) ((j+1:ℝ)*angleWidth) := by
    rw [← join d r (show angleWidth ≤ (j:ℝ)*angleWidth by linarith) he]
    exact fun _ hx => hx.1.resolve_left fun h => hx.2 (mono hp.le le_rfl h)
  obtain ⟨t,ht,ha⟩ := closed_hit he (closure_mono hs hz)
  refine ⟨t-(j+1:ℝ)*angleWidth/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
  rwa [add_sub_cancel]

theorem Gap.gap_flanks (h : Gap d r) :
    Flanks d r gapAngle (long₁ d r) (long₂ d r) := by
  have hp := angleWidth_pos
  have h₁ : long₁ d r \ long₂ d r ⊆ region d r (4*angleWidth) (8*angleWidth) := by
    rw [long₁_eq h.large,long₂_eq h.large,region,path₁ h.large]
    intro z hz
    simp only [arc,neg_neg,swept_union,mem_sdiff,mem_union] at hz
    tauto
  have h₂ : long₂ d r \ long₁ d r ⊆ region d r (12*angleWidth) (16*angleWidth) := by
    rw [long₁_eq h.large,long₂_eq h.large,region,path₃ h.large]
    intro z hz
    simp only [arc,neg_neg,swept_union,mem_sdiff,mem_union] at hz
    tauto
  unfold gapAngle
  constructor
  · intro z hz
    refine ⟨avoid_middle (center_ball ⟨by linarith,by linarith⟩) hz,?_⟩
    obtain ⟨t,ht,ha⟩ := closed_hit (by linarith) (closure_mono h₁ hz)
    refine ⟨10*angleWidth-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
    rwa [sub_sub_cancel]
  intro z hz
  refine ⟨avoid_middle (center_ball ⟨by linarith,by linarith⟩) hz,?_⟩
  obtain ⟨t,ht,ha⟩ := closed_hit (by linarith) (closure_mono h₂ hz)
  refine ⟨t-10*angleWidth,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
  rwa [add_sub_cancel]

end UniqueCFT.Entropy.Sweep.ArcLoop
end
