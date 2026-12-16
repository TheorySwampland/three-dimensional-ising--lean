module

public import UniqueCFT.Lattice.SignedPivot.Row
import UniqueCFT.Lattice.Fusion.Leg.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform control of the normalized potentials and the total
two-ghost source mass, before taking infinite-volume limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D (NormalizationTest RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit hiding RealTest
open IsingI.BoxHit (density density_pos)

variable {ν : CriticalState} {n m D N L : ℕ} {C ε : ℝ} {f g : RealTest}


private theorem cube_majorant (hc : 1 ≤ C) :
    2*C + C^2 ≤ 10*C^3 ∧ C^2 ≤ 10*C^3 ∧ C^3 ≤ 10*C^3 := by
  have h₂ : C ≤ C^2 := by simpa using (pow_le_pow_right₀ hc (show 1 ≤ 2 by decide))
  have h₃ := pow_le_pow_right₀ hc (show 2 ≤ 3 by decide)
  constructor
  · linarith only [h₂, h₃, hc]
  constructor <;> linarith only [h₂, h₃, hc]

private theorem LegBounds.last_row (l : LegBounds ν n m D N C ε) (p : NormalizationTest)
    (hg : Mixing.WindowTest (1/2) 1 g) (hc : 1 ≤ C)
    (ht : ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m))
    (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) (hzL : z ∈ box L) :
    (∑ y, boxDose ν p m g L y *
      (Grid.graph (box L)).corr Finset.univ (atSite L z) y) ≤ C^2 * Real.sqrt (density ν m) := by
  apply outer_row p hg l.outer_pos hc ht
  rw [atSite_val hzL]
  exact l.endBound i z hz

theorem LegBounds.potential (l : LegBounds ν n m D N C ε) (p : NormalizationTest)
    (hf : Mixing.WindowTest 2 3 f) (hg : Mixing.WindowTest (1/2) 1 g)
    (hc : 1 ≤ C) (he : ε ≤ 1) {L : ℕ}
    (hs : ∑ x, boxDose ν p n f L x ≤ C / Real.sqrt (density ν n))
    (ht : ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m))
    (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) (hzL : z ∈ box L) :
    Real.sqrt (density ν n) * ghostPotential (Grid.graph (box L))
      (boxDose ν p n f L) (boxDose ν p m g L) (atSite L z) / spinCorrelation ν z ≤
      10 * C^3 := by
  have hz' := spin_pos ν z
  have ha := Real.sqrt_pos.mpr (density_pos ν l.inner_pos)
  have h₁ := l.inner_row p hf he hs i z hz hzL
  have h₂ := l.last_row p hg hc ht i z hz hzL
  have h₃ := (div_le_one hz').mp ((l.far i z hz).trans he)
  refine le_trans ?_ (cube_majorant hc).1
  rw [div_le_iff₀ hz']
  simp only [ghostPotential, add_mul, Finset.sum_add_distrib, mul_add]
  refine add_le_add h₁ ((mul_le_mul_of_nonneg_left h₂ ha.le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)

theorem LegBounds.outer_potential (l : LegBounds ν n m D N C ε) (p : NormalizationTest)
    (_hf : Mixing.WindowTest 2 3 f) (hg : Mixing.WindowTest (1/2) 1 g)
    (hc : 1 ≤ C) (_he : ε ≤ 1) {L : ℕ}
    (_hs : ∑ x, boxDose ν p n f L x ≤ C / Real.sqrt (density ν n))
    (ht : ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m))
    (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) (hzL : z ∈ box L) :
    ghostPotential (Grid.graph (box L)) 0 (boxDose ν p m g L) (atSite L z) /
      Real.sqrt (density ν m) ≤ 10 * C^3 := by
  refine le_trans ?_ (cube_majorant hc).2.1
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (density_pos ν l.outer_pos))]
  simp only [ghostPotential, Pi.zero_apply, zero_add]
  exact l.last_row p hg hc ht i z hz hzL

theorem LegBounds.ghost_mass (l : LegBounds ν n m D N C ε) (p : NormalizationTest)
    (hf : Mixing.WindowTest 2 3 f) (hg : Mixing.WindowTest (1/2) 1 g)
    (hc : 1 ≤ C) (_he : ε ≤ 1) {L : ℕ}
    (hs : ∑ x, boxDose ν p n f L x ≤ C / Real.sqrt (density ν n))
    (ht : ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m)) :
    Real.sqrt (density ν n) * (ghost (Grid.graph (box L))
      (boxDose ν p n f L) (boxDose ν p m g L) (boxDose_nonneg ν p hf n L)
      (boxDose_nonneg ν p hg m L)).corr Finset.univ (.inr false) (.inr true) /
      Real.sqrt (density ν m) ≤ 10 * C^3 := by
  have ha := Real.sqrt_pos.mpr (density_pos ν l.inner_pos)
  have hb := Real.sqrt_pos.mpr (density_pos ν l.outer_pos)
  have h := ghost_bound (Grid.graph (box L)) _ _
    (boxDose_nonneg ν p hf n L) (boxDose_nonneg ν p hg m L) Finset.univ
  rw [lifted_univ] at h
  refine le_trans ?_ (cube_majorant hc).2.2
  rw [div_le_iff₀ hb]
  refine le_trans (mul_le_mul_of_nonneg_left h ha.le) ?_
  have ht' : ∑ x, ∑ y, boxDose ν p n f L x * boxDose ν p m g L y *
      (Grid.graph (box L)).corr Finset.univ x y ≤
      (∑ x, boxDose ν p n f L x) * (C^2 * Real.sqrt (density ν m)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    by_cases hx : boxDose ν p n f L x = 0
    · rw [hx, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left
      (outer_row p hg l.outer_pos hc ht x (l.pair x.val (boxDose_near p hf l.inner_pos hx)))
      (boxDose_nonneg ν p hf n L x)
  refine le_trans (mul_le_mul_of_nonneg_left ht' ha.le) ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀' ha).mp hs)
    (by positivity : 0 ≤ C^2 * Real.sqrt (density ν m))).trans_eq (by ring)

end UniqueCFT.Fusion
end
