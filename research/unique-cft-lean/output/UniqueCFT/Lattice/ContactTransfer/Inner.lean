module

public import UniqueCFT.Lattice.Strip.Window.Box
public import UniqueCFT.Entropy.Contact.Gain
import Mathlib.Tactic.Linarith

/-! The positive term of an interior contact probe needs only recovery.
In particular, no product domination is required on the union of the
disk and the left test. Finiteness is supplied by a fixed matrix factor
inside the right test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open Kosaki Mutual PulseWord.Algebra QFTModel.Ising3D

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B X Y : VonNeumannAlgebra H} {P : ℕ → Pair} {y : ℝ}

theorem Recovers.mono (hi : Recovers P Ω A B) (hx : X ≤ A) (hy : Y ≤ B) :
    Recovers P Ω X Y := by
  intro φ hφ b
  obtain ⟨ψ,m,hψ,hm,he⟩ := hi φ hφ b
  exact ⟨ψ,m,hψ,hm,fun u => he (u.enlarge hx hy)⟩

theorem lower_info_of_finite {m : ℕ → ℕ} (hf : FiniteInfo Ω A B)
    (hi : InnerTrials (fun n => (P n).joint (m n)) Ω A B)
    (hy : y < mutualInfo Ω A B) :
    ∀ᶠ n in atTop, y < info ((P n).joint (m n)) := by
  have hρ := fun n => (P n).positive (m n)
  have hr := fun n => (P n).trace_one (m n)
  have ht := product_tests hρ hr
  have hl := ht.inner_integrand ((hi.comparison hρ).le_liminf hρ hr)
  have hε : 0 < (mutualInfo Ω A B - y) / 2 := by linarith
  filter_upwards [eventually_integral_ge_of_liminf ht.integrable hf ht.positive hl hε] with n hn
  change mutualInfo Ω A B - _ ≤ relativeEntropy _ _ at hn
  rw [info_eq_relativeEntropy (hρ n) (hr n)]
  linarith only [hn,hy]

theorem Recovers.lower_of_finite (hi : Recovers P Ω A B) (ν : CriticalState)
    (hf : FiniteInfo Ω A B) (hy : y < mutualInfo Ω A B) :
    ∀ᶠ n in atTop, y < (P n).cost ν := by
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  choose b hb using fun n => eventually_atTop.mp
    (Metric.tendsto_nhds.mp ((P (φ n)).tendsto_cost ν) _ (sub_pos.mpr hz))
  obtain ⟨ψ,m,_,hm,ht⟩ := hi φ hφ b
  obtain ⟨n,hn'⟩ := (lower_info_of_finite (P := fun n => P (φ (ψ n)))
    (m := m) hf ht hz').exists
  have hd := hb _ _ (hm n)
  rw [Real.dist_eq] at hd
  apply hbad (ψ n)
  linarith only [hn',(abs_lt.mp hd).2]

theorem Recovers.lower_matrix (hi : Recovers P Ω A B) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (ha : Apart A B) (hx : Factor X) (hx' : X ≤ A)
    (hy : y < mutualInfo Ω X B) :
    ∀ᶠ n in atTop, y < (P n).cost ν :=
  (hi.mono hx' le_rfl).lower_of_finite ν (hx.integrable hΩ (ha.mono hx' le_rfl)) hy

/-- Uniform bounds on the infinite-plane information already suffice to
obtain integrability. No simultaneous product estimate on all the finite
Gibbs boxes is needed for this one-sided assertion. -/
theorem Recovers.integrable_of_cost (hi : Recovers P Ω A B) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) {C : ℝ} (hc : ∀ᶠ n in atTop, (P n).cost ν ≤ C) :
    FiniteInfo Ω A B := by
  obtain ⟨φ,hφ,hbound⟩ := extraction_of_frequently_atTop hc.frequently
  choose b hb using fun n => eventually_atTop.mp
    (((P (φ n)).tendsto_cost ν).eventually_lt_const
      (show (P (φ n)).cost ν < C + 1 by linarith [hbound n]))
  obtain ⟨ψ,m,_,hm,ht⟩ := hi φ hφ b
  have hρ := fun n => (P (φ (ψ n))).positive (m n)
  have hr := fun n => (P (φ (ψ n))).trace_one (m n)
  apply (product_tests hρ hr).integrableOn_limit
    ((integrand_continuous hΩ A B).aestronglyMeasurable measurableSet_Ioi)
    (fun _ ht => resolvent_lower hΩ A B ht) ((ht.comparison hρ).le_liminf hρ hr) (C := C+1)
  apply Eventually.of_forall
  intro n
  exact (info_eq_relativeEntropy (hρ n) (hr n)).ge.trans (hb _ _ (hm n)).le

end UniqueCFT.StripWindow
end
