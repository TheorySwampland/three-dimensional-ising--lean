module

public import UniqueCFT.Entropy.Pulse.Position
public import UniqueCFT.Entropy.Pulse.Ridge
public import UniqueCFT.Geometry.Pulse.Rails
import Mathlib.Tactic.Linarith

/-! The paired null-plane profiles of a balanced word. They are written
in the two actual horizontal coordinates, with a full diameter of
separation and both stationary shoulders retained. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Speed

open Geometry.Pulse PulseWord Set

variable {R h τ k x : ℝ} (s : Speed R h τ k) {w : Path}

def upperProfile (w : Path) (x : ℝ) : ℝ :=
  let a := (s.top w).symm x
  pathDrift h τ k w a + R*(pathBend h τ k w a)^2

def lowerProfile (w : Path) (x : ℝ) : ℝ :=
  let a := (s.bottom w).symm x
  2*R + pathDrift h τ k w a - R*(pathBend h τ k w a)^2

theorem upperProfile_top (w : Path) (a : ℝ) :
    s.upperProfile w (s.top w a) = pathDrift h τ k w a + R*(pathBend h τ k w a)^2 := by
  simp [upperProfile]

theorem lowerProfile_bottom (w : Path) (a : ℝ) :
    s.lowerProfile w (s.bottom w a) = 2*R + pathDrift h τ k w a - R*(pathBend h τ k w a)^2 := by
  simp [lowerProfile]

@[fun_prop] theorem continuous_upperProfile (w : Path) : Continuous (s.upperProfile w) := by
  have ht := (s.top w).symm.continuous
  unfold upperProfile
  fun_prop

@[fun_prop] theorem continuous_lowerProfile (w : Path) : Continuous (s.lowerProfile w) := by
  have ht := (s.bottom w).symm.continuous
  unfold lowerProfile
  fun_prop

theorem profile_gap (w : Path) (x y : ℝ) :
    2*R ≤ s.lowerProfile w y - s.upperProfile w x + (x-y)^2/(2*R) := by
  obtain ⟨a,rfl⟩ := (s.top w).surjective x
  obtain ⟨b,rfl⟩ := (s.bottom w).surjective y
  rw [upperProfile_top, lowerProfile_bottom, top_apply, bottom_apply]
  exact path_rail_gap s.radius ((mul_comm _ _).trans_lt s.subluminal)
    s.step s.shoulder s.short w a b

theorem profiles_flat (w : Path) (hb : pathBend h τ k w x = 0)
    (hc : pathDrift h τ k w x = 0) : s.upperProfile w x = 0 ∧ s.lowerProfile w x = 2*R := by
  have hu := s.upperProfile_top w x
  have hd := s.lowerProfile_bottom w x
  simpa [top_apply, bottom_apply, hb, hc] using And.intro hu hd

theorem profiles_before (w : Path) (hx : x ≤ τ*h) :
    s.upperProfile w x = 0 ∧ s.lowerProfile w x = 2*R :=
  (before k w s.step s.shoulder s.short hx).elim (s.profiles_flat w)

theorem profiles_after (hw : Path.Straight w) (hx : duration h w - τ*h ≤ x) :
    s.upperProfile w x = 0 ∧ s.lowerProfile w x = 2*R := by
  obtain ⟨m,hm⟩ := hw
  have he := after k w s.step s.shoulder s.short hx
  simp [endBend, endDrift, Path.coords, hm, Path.horizontal] at he
  exact s.profiles_flat w he.1 he.2

theorem profiles_support (hw : Path.Straight w) (hx : x ∉ Ioo 0 (duration h w)) :
    s.upperProfile w x = 0 ∧ s.lowerProfile w x = 2*R := by
  have hp := (mul_pos s.shoulder s.step).le
  rcases le_or_gt x 0 with he | he
  · exact s.profiles_before w (he.trans hp)
  · exact s.profiles_after hw ((sub_le_self _ hp).trans (le_of_not_gt (fun h => hx ⟨he,h⟩)))

/-- A straight endpoint makes the two profile changes compactly
supported, even if the path has arbitrarily many turns in between. -/
def rails (hw : Path.Straight w) : Rails (2*R) (duration h w) where
  g := s.upperProfile w
  k := s.lowerProfile w
  pos := mul_pos two_pos s.radius
  length := duration_nonneg s.step.le w
  g_cont := s.continuous_upperProfile w
  k_cont := s.continuous_lowerProfile w
  g_out _ hx := (s.profiles_support hw hx).1
  k_out _ hx := (s.profiles_support hw hx).2
  gap := ⟨2*R, mul_pos two_pos s.radius, s.profile_gap w⟩

end UniqueCFT.Entropy.Pulse.Speed
end
