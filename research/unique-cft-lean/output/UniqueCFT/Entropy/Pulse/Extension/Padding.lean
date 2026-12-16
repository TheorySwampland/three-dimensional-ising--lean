module

public import UniqueCFT.Entropy.Pulse.Reversal.ExtensionPath
public import UniqueCFT.Entropy.Pulse.Extension.Finite
import Mathlib.Tactic.Positivity

/-! For an arbitrary cut, pad the two arms independently to horizontal
endpoints. The left completion has the original word as its suffix,
and the right completion has the original word as its prefix. This
only increases the loss, even before finiteness is known. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord

open scoped ENNReal

theorem Cut.Realizes.pad_le {A α : Type*} {C : Cut A ℝ≥0∞}
    {d : List α → List α → ℝ≥0∞} (h : C.Realizes d) (hc : C.Chain)
    (l p q r : List α) : d p q ≤ d (l++p) (q++r) := by
  apply le_trans (b := d (l++p) q)
  · obtain ⟨x,hx⟩ := h.cuts l p q
    rw [hx.inner₂,hx.outer₂,hc.split x.second]
    exact le_self_add
  obtain ⟨x,hx⟩ := h.cuts (l++p) q r
  rw [hx.inner₁,hx.outer₁,hc.split x.first]
  exact le_self_add

namespace Path

theorem balanced_length (w : Path) : (balancedPath w).length = 4 * w.length := by
  simp only [balancedPath,oppositePath,List.length_append,List.length_map]
  omega

theorem endpoint_length_bound (w : Path) : (endpoint w).length ≤ 4 * w.length := by
  induction w with
  | nil => simp [endpoint,horizontal]
  | cons i w ih =>
    cases i <;> simp only [endpoint,join,step,horizontal,List.length_cons] <;> omega

theorem balanced_flat (w : Path) : endpoint (flats (endpoint w).length) = endpoint (balancedPath w) :=
  (endpoint_flats _).trans (endpoint_balancedPath w).symm

theorem balanced_straight (w : Path) : Straight (balancedPath w) :=
  ⟨_, endpoint_balancedPath w⟩

theorem balanced_le {A : Type*} {C : Cut A ℝ≥0∞} {d : Path → Path → ℝ≥0∞}
    (h : C.Realizes d) (hc : C.Chain) (p q : Path) : d p q ≤ d (balancedPath p) (balancedPath q) := by
  have he : balancedPath p = (p ++ oppositePath p ++ oppositePath p) ++ p := by
    simp only [balancedPath,List.append_assoc]
  rw [he]
  exact h.pad_le hc _ _ _ _

end Path
end UniqueCFT.Entropy.PulseWord

namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Sweep
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k g : ℝ}

theorem full_flat_bound (hh : 0 < h) (hf : ContactBound Ω (planeNet N) R g)
    (hu : (spatialGain Ω).cut.Realizes (full N Ω R h τ k)) (m n : ℕ) :
    full N Ω R h τ k (Path.flats m) (Path.flats n) ≤ ENNReal.ofReal (4*m*h*|g|) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [show Path.flats 0 = [] from rfl,hu.nil_left]
    exact zero_le
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [show Path.flats 0 = [] from rfl,hu.nil_right]
    exact zero_le
  have h₁ : 0 < 4 * (m : ℝ) * h := by positivity
  have h₂ : 0 < 4 * (n : ℝ) * h := by positivity
  have ht := hf _ _ h₁ h₂
  rw [cutContact_zero] at ht
  rw [full,pathArm_flats,pathArm_flats]
  exact ht.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_abs_self g) (le_min h₁.le h₂.le) |>.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg g))))

variable [TopologicalSpace.SeparableSpace H] {u : Frames N Ω h τ k}
    {c : DiskSeam u R} {V : RailMotion N Ω R} {s : Speed R h τ k}
    {d : RailSchedule N Ω R} {v : Vacuum Ω}

theorem Stages.full_finite (hpair : Stages c V s d v)
    (hr : (spatialGain Ω).Represents Ω) (hg : Gluing N R h τ k)
    (hd : TubeDuality N s) (hf : ContactBound Ω (planeNet N) R g)
    (p q : Path) : full N Ω R h τ k p q ≠ ⊤ := by
  have hu : (spatialGain Ω).cut.Realizes (full N Ω R h τ k) := c.cuts.realizes v
  refine ne_top_of_le_ne_top ?_ (Path.balanced_le hu (v.chain.cut_chain v.symmetric) p q)
  exact hpair.pair_finite hr hg hd (Path.balanced_flat p) (Path.balanced_flat q)
    (Path.straight_flats _) (Path.straight_flats _)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (full_flat_bound s.step hf hu _ _))

end UniqueCFT.Entropy.Pulse
end
