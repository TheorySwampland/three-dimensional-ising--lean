module

public import UniqueCFT.Lattice.Strip.Window.Average
public import UniqueCFT.Lattice.Strip.Window.Box
public import UniqueCFT.Lattice.Strip.Window.Scale
import Mathlib.Tactic.Linarith

/-! Averaged finite-window information from comparison of local tests.

At a fixed frame, use a strictly intermediate rectangle to compare the
two scales. Recovering the outer algebra in a further enlarged window
proves integrability, without assuming that nearby continuum algebras
agree. Only after these comparisons do we integrate over the frames. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Sweep Kosaki PulseWord.Algebra QFTModel.Ising3D

/-- The physical lower rectangle expressed in the lattice coordinate frame. -/
def Panels.left (p : Panels) (a : Circle) : Set ℂ := (rotation a) ⁻¹' p.first 1

/-- The physical upper rectangle expressed in the lattice coordinate frame. -/
def Panels.right (p : Panels) (a : Circle) : Set ℂ := (rotation a) ⁻¹' p.second 1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The two localization inputs. The grid origin stays within its cell.
The angular coordinate is unrestricted. No limit of entropies or
continuum finiteness assertion is included. -/
structure Trials (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (K : ℕ → ℝ) : Prop where
  unit : ‖Ω‖ = 1
  inner : ∀ (ω : Circle × ℂ), ω.2 ∈ cell → ∀ {p q : Panels}, p.Inside q →
    Recovers (fun n => q.sample ω (K n)) Ω (M (p.left ω.1)) (M (p.right ω.1))
  outer : ∀ (ω : Circle × ℂ), ω.2 ∈ cell → ∀ {p q : Panels}, p.Inside q →
    Locates (fun n => p.sample ω (K n)) Ω (M (q.left ω.1)) (M (q.right ω.1))

/-- The continuum comparison needed at the actual observation frames. -/
def Values (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (J : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (p : Panels) (a : Circle),
    mutualInfo Ω (M (p.left a)) (M (p.right a)) = J p.depth p.length p.gap

variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {J : ℝ → ℝ → ℝ → ℝ}
  {N K : ℕ → ℝ} {p q : Panels} {ω : Circle × ℂ} {y : ℝ}

namespace Trials

theorem integrable (h : Trials Ω M K) (ν : CriticalState) (hK : Tendsto K atTop atTop)
    (p : Panels) (hω : ω.2 ∈ cell) :
    IntegrableOn (integrand (resolvent Ω (M (p.left ω.1)) (M (p.right ω.1)))) (Set.Ioi 0) := by
  have he : 0 < p.gap / 4 := by linarith only [p.gap_pos]
  have hg : 2 * (p.gap / 4) < p.gap := by linarith only [p.gap_pos]
  obtain ⟨_, hb⟩ := (p.grow _ he hg).controlled ν hK (fun _ => ω)
  exact (h.inner ω hω (p.inside_grow he hg)).integrable h.unit hb

theorem sample_upper (h : Trials Ω M K) (ν : CriticalState)
    (hm : Matched N K) (hpq : p.Inside q) (hω : ω.2 ∈ cell)
    (hy : mutualInfo Ω (M (q.left ω.1)) (M (q.right ω.1)) < y) :
    ∀ᶠ n in atTop, (p.sample ω (N n)).cost ν < y := by
  obtain ⟨h₁, h₂⟩ := hpq.middle
  obtain ⟨_, hb⟩ := (p.middle q).controlled ν hm.target (fun _ => ω)
  have hu := upper_of_integrable ν h.unit hb (h.outer ω hω h₂)
    (h.integrable ν hm.target q hω) hy
  filter_upwards [h₁.cost_mono ν hm, hu] with n hn hu'
  exact (hn ω).trans_lt hu'

theorem sample_lower (h : Trials Ω M K) (ν : CriticalState)
    (hm : Matched N K) (hpq : p.Inside q) (hω : ω.2 ∈ cell)
    (hy : y < mutualInfo Ω (M (p.left ω.1)) (M (p.right ω.1))) :
    ∀ᶠ n in atTop, y < (q.sample ω (N n)).cost ν := by
  obtain ⟨h₁, h₂⟩ := hpq.middle
  obtain ⟨_, hb⟩ := (p.middle q).controlled ν hm.target (fun _ => ω)
  have hl := lower ν h.unit hb (h.inner ω hω h₁) hy
  filter_upwards [h₂.cost_mono ν hm.symm, hl] with n hn hl'
  exact hl'.trans_le (hn ω)

/-- The upper inequality only needs an upper comparison for this single
enlarged continuum rectangle, uniformly over angles. -/
theorem mean_upper (h : Trials Ω M K) (ν : CriticalState)
    (hm : Matched N K) (hpq : p.Inside q) {u : ℝ}
    (hv : ∀ a, mutualInfo Ω (M (q.left a)) (M (q.right a)) ≤ u) (hy : u < y) :
    ∀ᶠ n in atTop, (∫ ω, (p.sample ω (N n)).cost ν ∂Sweep.law) < y := by
  obtain ⟨B, hb⟩ := p.sample_bound ν hm.source
  apply average_upper (M := B) (fun n => p.integrable ν (N n))
    (hb.mono fun _ hn => ae_of_all _ hn) _ hy
  intro z hz
  exact ae_mem_cell.mono fun ω hω => h.sample_upper ν hm hpq hω ((hv ω.1).trans_lt hz)

/-- The lower inequality needs only nonnegativity for domination. -/
theorem mean_lower (h : Trials Ω M K) (ν : CriticalState)
    (hm : Matched N K) (hpq : p.Inside q) {u : ℝ}
    (hv : ∀ a, u ≤ mutualInfo Ω (M (p.left a)) (M (p.right a))) (hy : y < u) :
    ∀ᶠ n in atTop, y < ∫ ω, (q.sample ω (N n)).cost ν ∂Sweep.law := by
  apply average_lower (M := 0) (fun n => q.integrable ν (N n))
    (.of_forall fun n => ae_of_all _ fun ω => (q.sample ω (N n)).cost_nonneg ν) _ hy
  intro z hz
  exact ae_mem_cell.mono fun ω hω => h.sample_lower ν hm hpq hω (hz.trans_le (hv ω.1))

end Trials

end UniqueCFT.StripWindow
end
