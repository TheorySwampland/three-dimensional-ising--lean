module

public import UniqueCFT.Lattice.Fusion.Terminal
public import UniqueCFT.Lattice.Mixing.Block
public import NonGaussianQFT.Current.Pairing
public import NonGaussianQFT.Current.HitSwitch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The determinant of the two cross-pair correlations is bounded by
the truncated even four-point function. Repeated endpoints are allowed.
The switching deficit is at most twice either cross-pair product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent IsingI.Harnack Fusion Mixing

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : Graph V E)

def four (a c b d : V) : ℝ :=
  g.Z Finset.univ (pair a c + pair b d) / g.Z Finset.univ 0

theorem four_average (a c b d : V) :
    four g a c b d = DSS.average (coupling g) 0 (fun σ =>
      (DSS.sgn (σ a) * DSS.sgn (σ c)) * (DSS.sgn (σ b) * DSS.sgn (σ d))) := by
  have he : g.edges Finset.univ = Finset.univ := by ext; simp
  rw [four, g.Z_pair_pair_div_eq_expectation, he]
  simp only [DSS.average, DSS.part, mass_coupling, FiniteSpin.expectation,
    FiniteSpin.numerator, FiniteSpin.monomial_zero, mul_one,
    FiniteSpin.monomial_add, RandomCurrent.monomial_single]
  congr! 3

theorem joined_le (D : Finset V) (a b c d : V) :
    g.joinedMass D a b c d ≤ g.Z D (pair a b) * g.Z D (pair c d) := by
  rw [Graph.joinedMass, ← g.two_const_one D (pair a b) (pair c d)]
  exact g.two_mono_of_source (fun _ _ _ _ => by split <;> norm_num)

theorem determinant_le (a c b d : V) :
    |g.corr Finset.univ a b * g.corr Finset.univ c d -
      g.corr Finset.univ c b * g.corr Finset.univ a d| ≤
        four g a c b d - g.corr Finset.univ a c * g.corr Finset.univ b d := by
  let D : Finset V := Finset.univ
  have h₁ := (g.deficit_eq D a b c d).trans_le
    (mul_le_mul_of_nonneg_left (joined_le g D a b c d) (by norm_num))
  have h₂ := (g.deficit_eq D a d c b).trans_le
    (mul_le_mul_of_nonneg_left (joined_le g D a d c b) (by norm_num))
  have hc (x y : V) : pair x y = pair y x := by unfold pair; ac_rfl
  have hp (x y z : V) : pair a x + pair y z = pair a y + pair x z := by unfold pair; ac_rfl
  rw [Graph.deficit, hp b c d, hc b c] at h₁
  rw [Graph.deficit, hp d c b, hc d b, hc d c] at h₂
  have hZ := g.Z_pos D
  change |g.corr D a b * g.corr D c d - g.corr D c b * g.corr D a d| ≤
    g.Z D (pair a c + pair b d) / g.Z D 0 - g.corr D a c * g.corr D b d
  rw [abs_le]
  unfold Graph.corr
  constructor <;> field_simp <;> linarith only [h₁, h₂]

end UniqueCFT.SignedPivot
end
