module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic
import Mathlib.Tactic.Linarith

/-! Given any family of pinching tests at strictly ordered times,
one common tail is a sequence of ordered words. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter UniqueCFT QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open OPE.Buffered.Magnetic
open scoped Topology

variable {n : ℕ} {X : Config 2 n}

/-- The prescribed tests, with only a common finite prefix discarded. -/
theorem ordered_tail (hX : Ordered X) (f : Fin n → ℕ → RealTest)
    (hf : ∀ i, Joint.Pinches (X i) (f i)) :
    ∃ N : ℕ, ∃ u : ℕ → OrderedTest n, Narrows X u ∧ ∀ k i, (u k).f i = f i (k+N) := by
  have hnear (i : Fin n) (r : ℝ) (hr : 0 < r) :
      ∀ᶠ k in atTop, ∀ x ∈ tsupport ⇑(f i k), |x 0 - X i 0| ≤ r := by
    filter_upwards [hf i r hr] with k hk x hx
    have hd := Metric.mem_closedBall.mp (closure_minimal hk.support Metric.isClosed_closedBall hx)
    simpa only [Real.dist_eq] using (dist_le_pi_dist x (X i) 0).trans hd
  have hc : ∀ᶠ k in atTop, ∀ i, HasCompactSupport ⇑(f i k) :=
    eventually_all.mpr fun i => (hf i 1 one_pos).mono fun _ hk => hk.hasCompactSupport
  have hp : ∀ᶠ k in atTop, ∀ i, ∀ x ∈ tsupport ⇑(f i k), 0 < x 0 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [hnear i _ (half_pos (hX.1 i))] with k hk x hx
    linarith only [hX.1 i, (abs_le.mp (hk x hx)).1]
  have ho : ∀ᶠ k in atTop, ∀ i j, i < j → ∀ x ∈ tsupport ⇑(f i k),
      ∀ y ∈ tsupport ⇑(f j k), x 0 < y 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hgap : X i 0 < X j 0 := hX.2 hij
      have hr : 0 < (X j 0 - X i 0) / 3 := by linarith only [hgap]
      filter_upwards [hnear i _ hr, hnear j _ hr] with k h₁ h₂ _ x hx y hy
      linarith only [hgap, (abs_le.mp (h₁ x hx)).2, (abs_le.mp (h₂ y hy)).1]
    exact Eventually.of_forall fun _ h' => (hij h').elim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.and (hp.and ho))
  have hn (k : ℕ) := hN (k+N) (Nat.le_add_left _ _)
  refine ⟨N, fun k => ⟨fun i => f i (k+N), (hn k).1, (hn k).2.1, (hn k).2.2⟩,
    ?_, fun _ _ => rfl⟩
  intro i r hr
  exact (tendsto_add_atTop_nat N).eventually (hf i r hr)

end StressTensor.IsingIII.RadialSpin.Intrinsic
