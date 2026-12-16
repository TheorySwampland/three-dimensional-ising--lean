module

public import UniqueCFT.Conformal.Pressure.Opening.Capture
public import UniqueCFT.Entropy.Pulse.Affine
public import UniqueCFT.Geometry.Pulse.Short.AffineRest

/-! Recovering both testing algebras by compact remote profiles. In
one sign the opposite wedge grows from within. In the other sign the
ordinary wedge grows with the same rectangular hole throughout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short.AffineRemote

open Geometry.Wedge Entropy.Pressure.Budget Entropy.PulseWord.Algebra Set Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {w : ℝ} {g : Profile} {k : ℕ → Profile} {K : Set Point}

private theorem neg_bound
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |k n x-g x| ≤ ε*(1+x^2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |(-k n) x-(-g) x| ≤ ε*(1+x^2) := by
  intro ε hε
  filter_upwards [he ε hε] with n hn
  intro x
  simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (g x) (k n x)] using hn x

theorem compact_opposite_capture
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |k n x-g x| ≤ ε*(1+x^2))
    (hk : IsCompact K) (hs : K ⊆ opposite g) :
    ∀ᶠ n in atTop, K ⊆ opposite (k n) := by
  have ht : reflect '' K ⊆ region (-g) := image_subset_iff.mpr hs
  filter_upwards [compact_capture (g := fun n => -k n) (neg_bound he)
    (hk.image continuous_reflect) ht] with n hn
  exact image_subset_iff.mp hn

theorem compact_rest_capture
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |k n x-g x| ≤ ε*(1+x^2))
    (hk : IsCompact K) (hs : K ⊆ leftover w g) :
    ∀ᶠ n in atTop, K ⊆ leftover w (k n) := by
  filter_upwards [compact_capture he hk (hs.trans inter_subset_left)] with n hn
  exact subset_inter hn (hs.trans inter_subset_right)

variable (h : AffineRemote w g) (N : Net H)

include h

theorem higher (hg : 0 ≤ g) :
    ∃ k : ℕ → Profile, (∀ n, Remote w (k n)) ∧ (∀ n, 0 ≤ k n) ∧
      (∀ n, k n ≤ g) ∧ N.alg (opposite g) ≤ limitHull (fun n => N.alg (opposite (k n))) := by
  obtain ⟨k,hk,hm,_,he⟩ := h.truncate
  exact ⟨k,hk,fun n x => le_trans (le_min le_rfl (hg x)) (hm n x).1,
    fun n x => (hm n x).2.trans (max_le (hg x) le_rfl),Entropy.Pulse.capture_positive N he⟩

theorem lower (hg : g ≤ 0) :
    ∃ k : ℕ → Profile, (∀ n, Remote w (k n)) ∧ (∀ n, g ≤ k n) ∧
      (∀ n, k n ≤ 0) ∧ N.alg (leftover w g) ≤ limitHull (fun n => N.alg (leftover w (k n))) := by
  obtain ⟨k,hk,hm,_,he⟩ := h.truncate
  exact ⟨k,hk,fun n x => le_trans (le_min (hg x) le_rfl) (hm n x).1,
    fun n x => (hm n x).2.trans (max_le le_rfl (hg x)),Entropy.Pulse.capture_negative N w he⟩

end UniqueCFT.Geometry.Pulse.Short.AffineRemote
end
