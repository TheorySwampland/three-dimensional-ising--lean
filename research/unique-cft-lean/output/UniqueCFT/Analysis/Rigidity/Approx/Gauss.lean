module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Positivity

/-! Convergent series as a subring of formal series. Finite sums
allow shrinking and substitution without a topological convention
for the coefficient ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ : Type} {f g : MvPowerSeries σ ℂ}
    {w v : (σ →₀ ℕ) →+ ℕ} {r s C D : ℝ}

def Bound (f : MvPowerSeries σ ℂ) (w : (σ →₀ ℕ) →+ ℕ) (r C : ℝ) : Prop :=
  ∀ t : Finset (σ →₀ ℕ), (∑ d ∈ t, ‖coeff d f‖ * r ^ w d) ≤ C

def Conv (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ r > (0:ℝ), ∃ C : ℝ, Bound f Finsupp.degree r C

def weight (n : ℕ) : (Option σ →₀ ℕ) →+ ℕ :=
  Finsupp.weight (fun i : Option σ => i.elim 1 (fun _ => n+1))

theorem Bound.nonneg (h : Bound f w r C) : 0 ≤ C := by
  simpa using h ∅

theorem Bound.mono (h : Bound f w r C) (hs : 0 ≤ s) (hr : s ≤ r) :
    Bound f w s C := by
  intro t
  exact (Finset.sum_le_sum fun d _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hr (w d)) (norm_nonneg _)).trans (h t)

theorem Bound.raise (h : Bound f w r C) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hv : ∀ d, w d ≤ v d) : Bound f v r C := by
  intro t
  exact (Finset.sum_le_sum fun d _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' (hv d)) (norm_nonneg _)).trans (h t)

theorem Bound.add (h : Bound f w r C) (k : Bound g w r D) (hr : 0 ≤ r) :
    Bound (f+g) w r (C+D) := by
  intro t
  refine le_trans ?_ (add_le_add (h t) (k t))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr _)

theorem Bound.neg (h : Bound f w r C) : Bound (-f) w r C := by
  intro t
  simpa using h t

theorem Conv.bound (h : Conv f) : ∃ r ∈ Set.Ioc (0:ℝ) 1, ∃ C, Bound f Finsupp.degree r C := by
  obtain ⟨r,hr,C,h⟩ := h
  exact ⟨min 1 r,⟨lt_min one_pos hr,min_le_left _ _⟩,C,h.mono (by positivity) (min_le_right _ _)⟩

theorem Conv.add (h : Conv f) (k : Conv g) : Conv (f+g) := by
  obtain ⟨r,hr,C,h⟩ := h
  obtain ⟨s,hs,D,k⟩ := k
  have hc := lt_min hr hs
  exact ⟨min r s,hc,C+D,(h.mono hc.le (min_le_left _ _)).add
    (k.mono hc.le (min_le_right _ _)) hc.le⟩

theorem Conv.neg (h : Conv f) : Conv (-f) := by
  obtain ⟨r,hr,C,h⟩ := h
  exact ⟨r,hr,C,h.neg⟩

end UniqueCFT.Rigidity.Approx
end
