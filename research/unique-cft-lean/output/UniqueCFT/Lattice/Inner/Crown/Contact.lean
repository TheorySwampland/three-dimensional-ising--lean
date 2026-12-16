module

public import UniqueCFT.Lattice.Inner.Crown.Fee
public import UniqueCFT.Lattice.Inner.Rectangle.Limit
public import UniqueCFT.Entropy.Inner.Crown.Average
public import UniqueCFT.Geometry.Crown.SweepScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The conditional information of the two swept portions at a fixed
horizontal separation. All pinning estimates hold at the original
lattice spacing. Passing to the free state requires no comparison of
conditioned limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Entropy Entropy.Partition Entropy.Sweep Entropy.Sweep.Inner.Polygon.Rectangle
open MeasureTheory QFTModel.Ising3D Filter
open scoped Topology

variable {g : Layout} {A B D : Set ℂ} {C : ℝ}

theorem Split.frame (h : g.Split A B D) (ν : CriticalState)
    (ha : Window A) (hb : Window B) (hd : Window D) (ω : Circle × ℂ)
    (hc : ∀ n, g.Fees (planeBox n) (profile n) (position ω) C) :
    cmi (planeEntropy ν) (sites ω A) (sites ω B) (sites ω D) ≤
      14*C + g.sample (planeEntropy ν) true ω + g.sample (planeEntropy ν) false ω := by
  have hf (j : Bool) := frame_limit ν (g.window_left j) (g.window_disk j) (g.window_right j) ω
  apply le_of_tendsto_of_tendsto (frame_limit ν ha hb hd ω)
    (((hf true).const_add _).add (hf false))
  exact Eventually.of_forall fun n => h.arm_bound (Pinned.law _ _) (hc n)

theorem exists_crown_contact (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Layout) {A B D : Set ℂ}, Window A → Window B → Window D →
      g.Split A B D →
      (∫ ω, cmi (planeEntropy ν) (sites ω A) (sites ω B) (sites ω D) ∂law) ≤
        C*(1+g.R/g.δ)^2 + 2*excess (planeEntropy ν) g.d (2*g.d) := by
  obtain ⟨C,hC,hc⟩ := exists_fee ν
  refine ⟨14*C,by positivity,fun g A B D ha hb hd h => ?_⟩
  rw [mul_assoc 14 C]
  exact average_bound (planeEntropy_submodular ν) (planeEntropy_translation ν)
    (planeEntropy_nonneg ν) ha hb hd fun ω => h.frame ν ha hb hd ω fun n => hc g n ω

theorem Track.ratio {n : ℕ} {N b e : ℝ} (h : g.Track n N b e) :
    (1+g.R/g.δ)^2 ≤ (1+10^11)^2 * (n:ℝ)^6 := by
  have hn := cast_large h.large
  have hp : 0 < (n:ℝ) := by linarith only [hn]
  have hN := h.positive
  have he : g.R / g.δ = 10^11*(n:ℝ)^3 := by
    rw [h.radius,h.guard,h.width,Crown.depth]
    field_simp
    ring
  rw [he,show (6:ℕ) = 3*2 from rfl,pow_mul,← mul_pow]
  have hh : 1 ≤ (n:ℝ)^3 := one_le_pow₀ (by linarith only [hn])
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hh]) _

theorem exists_track_contact (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : Layout} {n : ℕ} {N b e : ℝ},
      g.Track n N b e → ∀ {A B D : Set ℂ}, Window A → Window B → Window D →
      g.Split A B D →
      (∫ ω, cmi (planeEntropy ν) (sites ω A) (sites ω B) (sites ω D) ∂law) ≤
        C*(n:ℝ)^6 + 2*excess (planeEntropy ν) (Crown.depth n N) (2*Crown.depth n N) := by
  obtain ⟨C,hC,hc⟩ := exists_crown_contact ν
  refine ⟨C*(1+10^11)^2,by positivity,?_⟩
  intro g n N b e ht A B D ha hb hd h
  rw [mul_assoc C,← ht.width]
  exact (hc g ha hb hd h).trans (add_le_add (mul_le_mul_of_nonneg_left ht.ratio hC.le) le_rfl)

end UniqueCFT.Geometry.Crown.Layout
end
