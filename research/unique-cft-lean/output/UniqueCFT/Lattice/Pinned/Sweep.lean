module

public import UniqueCFT.Lattice.Pinned.Square
public import UniqueCFT.Lattice.PlaneConvergence
public import UniqueCFT.Entropy.SweepSample

/-! Uniform constants over all observation frames.

The local hypothesis fixes a rectangle and its frame before passing to
large boxes. Thus the large-box threshold need not be uniform over all
translations. The remote target may still grow with the box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Partition
open Entropy.Sweep Filter QFTModel.Ising3D

/-- Constants are common to all rotations, translations, and aspect ratios.
Only the threshold for the box size can depend on the chosen geometry. -/
def PlaneRectangleDomination (C d₀ : ℝ) : Prop :=
  ∀ (ω : Circle × ℂ) (x y l t d : ℝ), 0 ≤ l → 0 ≤ t → 0 < max l t → 0 < d → d₀ ≤ d →
    ∀ᶠ n in atTop, planeRectangleAt n (position ω) C x y l t d

open MeasureTheory

theorem sweep_average_difference_le (S : Finset Sweep.Site → ℝ)
    {A B F : Set ℂ} (ha : Window A) (hb : Window B) (hf : Window F)
    {c : ℝ} (h : ∀ ω, S (sites ω A) + S (sites ω B) - S (sites ω F) ≤ c) :
    average S A + average S B - average S F ≤ c := by
  have h₁ := integrable_sites S ha
  have h₂ := integrable_sites S hb
  have h₃ := integrable_sites S hf
  have hi : Integrable (fun ω => S (sites ω A) + S (sites ω B)) Sweep.law := h₁.add h₂
  unfold Sweep.average
  rw [← integral_add h₁ h₂, ← integral_sub hi h₃]
  exact (integral_mono (hi.sub h₃) (integrable_const c) h).trans_eq (by simp)

variable {C d₀ : ℝ}

theorem sweepSquareBound_of_product
    (h : ∀ ω : Circle × ℂ, ∀ᶠ n in atTop, planeSquareProductBound n (position ω) C d₀) :
    ∀ ω : Circle × ℂ, ∀ᶠ n in atTop,
      SquareBound (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n)) (position ω) C d₀ :=
  fun ω => (h ω).mono fun _ hn => planeSquareBound_of_product hn

theorem PlaneRectangleDomination.of_uniform
    (h : ∀ ω : Circle × ℂ, ∀ᶠ n in atTop, planeRectangleProductBound n (position ω) C d₀) :
    PlaneRectangleDomination C d₀ := by
  intro ω x y l t d hl ht hm hd hd₀
  exact (h ω).mono fun _ hn => hn x y l t d hl ht hm hd hd₀

variable {P Q K : Finset PlaneSite} {ω : Circle × ℂ} {x y l t d : ℝ}

/-- Fixed separated regions are obtained by convergence of three ordinary
finite-region entropies. -/
theorem planeCmi_rectangle_le (ν : CriticalState)
    (h : ∀ᶠ n in atTop, planeRectangleAt n (position ω) C x y l t d)
    (hd : Disjoint P Q) (hP : ∀ i ∈ P, InRectangle x y l t (position ω i))
    (hQ : ∀ i ∈ Q, Outside x y l t d (position ω i)) :
    cmi (planeEntropy ν) P ∅ Q ≤ C * (1 + max l t / d) := by
  apply le_of_tendsto (tendsto_planeBoxCmi ν P ∅ Q)
  filter_upwards [h, tendsto_planeBox.eventually (eventually_ge_atTop P),
    tendsto_planeBox.eventually (eventually_ge_atTop Q)] with n hn hp hq
  exact planeRectangleAt.unpinned hn hp hq hd hP hQ

/-- In the exterior estimate the second region is the *entire* complement
of the buffer within each box. Purity removes it before taking the limit. -/
theorem planeExterior_rectangle_le (ν : CriticalState)
    (h : ∀ᶠ n in atTop, planeRectangleAt n (position ω) C x y l t d)
    (hk : P ⊆ K) (hP : ∀ i ∈ P, InRectangle x y l t (position ω i))
    (hQ : ∀ i ∉ K, Outside x y l t d (position ω i)) :
    planeEntropy ν P + planeEntropy ν K - planeEntropy ν (K \ P) ≤ C * (1 + max l t / d) := by
  apply planeEntropy_exterior_le ν hk
  filter_upwards [h, tendsto_planeBox.eventually (eventually_ge_atTop P)] with n hn hp
  exact planeRectangleAt.unpinned hn hp Finset.sdiff_subset
    (disjoint_sdiff_self_right.mono_left hk) hP fun i hi => hQ i (Finset.mem_sdiff.mp hi).2

end UniqueCFT
end
