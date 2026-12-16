module

public import UniqueCFT.Entropy.Splice.Inward.Track
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The aperture geometry places no upper restriction on the
distant cutoff. The initial trial uses explicit positive margins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Filter

theorem arbitrary (p : Track) : ∀ᶠ L in atTop,
    ∃ u : Track, u.r = p.r ∧ u.b = p.b ∧ u.s = p.s ∧ u.d = p.d ∧ u.L = L := by
  filter_upwards [eventually_ge_atTop (4*p.r)] with L hL
  exact ⟨{p with L := L,outer := hL},rfl,rfl,rfl,rfl,rfl⟩

def initial {r b s d : ℝ} (hr : 0 < r) (hb : 0 < b) (hs : r ≤ s)
    (hn : 1024*curvature*b ≤ 1) (hd : 0 < d) (hw : 16*d ≤ b*r) : Track where
  r := r
  b := b
  s := s
  d := d
  L := 4*r
  ρ := d/512
  δ := min ((d/512)/64) ((d/512)^2/(32*r))
  rad := hr
  pos := hb
  upper := hs
  narrow := hn
  depth := hd
  local_width := hw
  outer := le_rfl
  gap := lt_min (by positivity) (by positivity)
  thin := by linarith only [min_le_left ((d/512)/64) ((d/512)^2/(32*r))]
  tiny := by linarith
  margin := by
    rw [mul_comm,← le_div_iff₀ (show 0 < 32*r by positivity)]
    exact min_le_right _ _

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
