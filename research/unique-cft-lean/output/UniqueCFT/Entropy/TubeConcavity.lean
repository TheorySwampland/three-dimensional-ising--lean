module

public import UniqueCFT.Analysis.ConcaveArm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A lower bound and midpoint concavity suffice for concavity. This allows
the use of an exact overlap law without having to assume regularity of a
quantum entropy under shape deformations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set

/-- Nonnegative midpoint-concave functions on a convex set are concave.
The Jensen gap on each chord is bounded below. The midpoint estimates
improve that lower bound to half its value. -/
theorem concaveOn_of_midpoint_nonneg {U : Set ℝ} {f : ℝ → ℝ}
    (hc : Convex ℝ U) (hp : ∀ x ∈ U, 0 ≤ f x)
    (hm : ∀ x ∈ U, ∀ y ∈ U, f x + f y ≤ 2 * f ((x + y) / 2)) :
    ConcaveOn ℝ U f := by
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  let gap (s t : ℝ) := f (s * x + t * y) - (s * f x + t * f y)
  let G := {z : ℝ | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ gap s t = z}
  have hmem (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : gap s t ∈ G :=
    ⟨s,t,hs,ht,hst,rfl⟩
  have hn : G.Nonempty := ⟨_, hmem a b ha hb hab⟩
  have hbd : BddBelow G := by
    refine ⟨-(f x + f y), ?_⟩
    rintro _ ⟨s,t,hs,ht,hst,rfl⟩
    have hz := hp _ (hc hx hy hs ht hst)
    simp only [smul_eq_mul] at hz
    have hsx := mul_le_of_le_one_left (hp _ hx) (show s ≤ 1 by linarith)
    have hty := mul_le_of_le_one_left (hp _ hy) (show t ≤ 1 by linarith)
    unfold gap
    linarith
  have hi : sInf G / 2 ≤ sInf G := by
    refine le_csInf hn ?_
    rintro _ ⟨s,t,hs,ht,hst,rfl⟩
    rcases le_total s t with h | h
    · have h₁ : 0 ≤ 2 * s := by linarith
      have h₂ : 0 ≤ 2 * t - 1 := by linarith
      have h₃ : 2 * s + (2 * t - 1) = 1 := by linarith
      have hb := csInf_le hbd (hmem _ _ h₁ h₂ h₃)
      have hh := hm _ (hc hx hy h₁ h₂ h₃) _ hy
      simp only [smul_eq_mul] at hh
      rw [show (2 * s * x + (2 * t - 1) * y + y) / 2 = s * x + t * y by ring] at hh
      unfold gap at *
      linarith
    · have h₁ : 0 ≤ 2 * s - 1 := by linarith
      have h₂ : 0 ≤ 2 * t := by linarith
      have h₃ : 2 * s - 1 + 2 * t = 1 := by linarith
      have hb := csInf_le hbd (hmem _ _ h₁ h₂ h₃)
      have hh := hm _ (hc hx hy h₁ h₂ h₃) _ hx
      simp only [smul_eq_mul] at hh
      rw [show ((2 * s - 1) * x + 2 * t * y + x) / 2 = s * x + t * y by ring] at hh
      unfold gap at *
      linarith
  have hz : 0 ≤ sInf G := by linarith
  exact sub_nonneg.mp (hz.trans (csInf_le hbd (hmem a b ha hb hab)))

/-- For a nonnegative cost on a half-line, decreasing increments imply
concavity all the way up to the initial endpoint. -/
theorem concaveOn_of_decreasing_increment {f : ℝ → ℝ}
    (hp : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hd : ∀ x u v, 0 ≤ x → 0 ≤ u → 0 ≤ v →
      f x + f (x + u + v) ≤ f (x + u) + f (x + v)) :
    ConcaveOn ℝ (Ici 0) f := by
  apply concaveOn_of_midpoint_nonneg (convex_Ici _) hp
  have hm (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      f x + f y ≤ 2 * f ((x + y) / 2) := by
    have hv : 0 ≤ (y - x) / 2 := by linarith
    have hi := hd x _ _ hx hv hv
    rwa [show x + (y - x) / 2 + (y - x) / 2 = y by ring,
      show x + (y - x) / 2 = (x + y) / 2 by ring, ← two_mul] at hi
  intro x hx y hy
  rcases le_total x y with h | h
  · exact hm x y hx h
  · rw [add_comm (f x), add_comm x]
    exact hm y x hy h

end UniqueCFT.Entropy.Sweep
end
