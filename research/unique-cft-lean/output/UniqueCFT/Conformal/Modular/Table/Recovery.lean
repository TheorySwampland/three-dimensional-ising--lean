module

public import UniqueCFT.Conformal.Modular.Table.Diagonal
public import UniqueCFT.Entropy.WordVacuum
public import UniqueCFT.Entropy.WordJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The interior reserve permits a genuine exhaustion of the larger
corner by matrix factors containing a prescribed smaller matrix.
The recovery bound on an interior operator is independent of the corner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Filter Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {P Q X : VonNeumannAlgebra H} {p q x : ℕ → VonNeumannAlgebra H}

/-- Constant matrix exhaustion of a finite factor. -/
theorem constant_matrix (h : Factor X) : Matrices atTop (fun _ : ℕ => X) X := by
  refine ⟨fun _ => h, fun _ => le_rfl, ?_⟩
  exact fun _ hx => Approx.constant (fun _ => hx)

/-- The small matrix is chosen after the probe, so the lower entropy
term can be recovered to any prescribed tolerance. -/
theorem lower_matrix (hΩ : ‖Ω‖ = 1) (hp : Matrices atTop p P) (hx : Matrices atTop x X)
    (hap : Apart P X) :
    ∃ y : ℕ → VonNeumannAlgebra H, Matrices atTop y P ∧
      (∀ n, ∃ k, y n = p k) ∧ ∀ n, mutualInfo Ω (x n) P ≤
        mutualInfo Ω (x n) (y n) + 1 / ((n : ℝ) + 1) := by
  have h (n : ℕ) : ∃ m, n ≤ m ∧ mutualInfo Ω (x n) P ≤
      mutualInfo Ω (x n) (p m) + 1 / ((n : ℝ) + 1) := by
    have ht := (hp.inner Ω).mutual_tendsto hΩ (hx.factor n) (hap.symm.mono (hx.subset n) le_rfl)
    have hb := ht.eventually_const_lt (sub_lt_self _ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    obtain ⟨m, hm, hh⟩ := ((eventually_ge_atTop n).and hb).exists
    exact ⟨m, hm, by linarith only [hh]⟩
  choose r hr hi using h
  exact ⟨p ∘ r, hp.comp (tendsto_atTop_mono hr tendsto_id), fun n => ⟨r n, rfl⟩, hi⟩

variable [TopologicalSpace.SeparableSpace H]

/-- Kaplansky recovery with a uniform norm bound. No dependence on the
chosen sequence of matrix factors occurs in the constant. -/
theorem test_recovery (hp : Matrices atTop p P) (Ω : H)
    {A : H →L[ℂ] H} (ha : A ∈ P) :
    ∃ f : ℕ → H →L[ℂ] H, (∀ n, f n ∈ p n) ∧ (∀ n, ‖f n‖ ≤ ‖A‖ * 3) ∧
      Tendsto (fun n => f n Ω) atTop (𝓝 (A Ω)) := by
  have hg : Generated p P := fun _ hx => Set.subset_centralizer_centralizer (hp.recover _ hx)
  obtain ⟨f, hf, hb, ht⟩ := recovery_of_uniform (S := p) (a := A) tendsto_id
    (by positivity : 0 ≤ ‖A‖ * 3) (hg.uniform ha)
  exact ⟨f, hf, hb, (ht Ω).1⟩

/-- Each finite interior test may be held fixed throughout a full
matrix exhaustion of the larger corner. -/
theorem upper_matrix (v : Vacuum Ω) (hpq : P ≤ Q) (hq : Approximable Q)
    (hc : Cyclic Q.commutant Ω) (p : Interior Ω P) (n : ℕ) :
    ∃ q : ℕ → VonNeumannAlgebra H,
      Matrices atTop q Q ∧ ∀ m, p.seq n ≤ q m := by
  have : Nontrivial H := ⟨Ω, 0, by intro h; simpa [h] using v.unit⟩
  obtain ⟨L, hl, hlp, hL⟩ := p.reserve n
  have hsub := (p.matrix.subset n).trans hpq
  have hf := p.matrix.factor n
  have hr := v.recovery.relative v.modular hq hc hf hsub
    (hL.mono (le_meet.mpr ⟨hl.trans hpq, hlp⟩))
  obtain ⟨Y, hY⟩ := hr
  have hs : Apart (meet Q (p.seq n).commutant) (p.seq n) := (le_meet.mp le_rfl).2
  have ht : Tendsto (fun m : ℕ => (m, m)) atTop atTop :=
    tendsto_atTop.mpr fun z => (eventually_ge_atTop (max z.1 z.2)).mono fun _ hm =>
      ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
  have hm := (hY.product (constant_matrix hf) hs).comp ht
  rw [hf.join_relative hsub] at hm
  exact ⟨_, hm, fun _ => le_join_right _ _⟩

end UniqueCFT.Modular.Table
end
