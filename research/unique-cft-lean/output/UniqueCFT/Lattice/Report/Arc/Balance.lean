module

public import UniqueCFT.Lattice.Report.Arc.Product
public import UniqueCFT.Lattice.Report.Arc.Divergence
public import UniqueCFT.Lattice.Report.Seam.Cell
import Mathlib.Tactic.Abel

/-! The two families of truncated conditional covariances. The fine
weight is allowed to depend on the position inside a cell. This keeps
the fine cutoff in its original lattice coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null
open scoped TensorProduct

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def weigh (w : Site →₀ ℝ) (f : Site → E) : E :=
  ∑ z ∈ w.support, w z • f z

theorem weigh_zero (w : Site →₀ ℝ) : weigh w (fun _ => (0:E)) = 0 := by
  simp [weigh]

theorem weigh_map (L : E →ₗ[ℝ] F) (w : Site →₀ ℝ) (f : Site → E) :
    L (weigh w f) = weigh w (fun z => L (f z)) := by
  simp only [weigh,map_sum,map_smul]

theorem weigh_add (w : Site →₀ ℝ) (f g : Site → E) :
    weigh w (fun z => f z + g z) = weigh w f + weigh w g := by
  simp only [weigh,smul_add,Finset.sum_add_distrib]

theorem weigh_sub (w : Site →₀ ℝ) (f g : Site → E) :
    weigh w (fun z => f z - g z) = weigh w f - weigh w g := by
  simp only [weigh,smul_sub,Finset.sum_sub_distrib]

theorem weigh_sum {ι : Type} (w : Site →₀ ℝ) (s : Finset ι) (f : Site → ι → E) :
    weigh w (fun z => ∑ i ∈ s, f z i) = ∑ i ∈ s, weigh w (fun z => f z i) := by
  simp only [weigh,Finset.smul_sum]
  exact Finset.sum_comm

abbrev Local (B Y : Type) [CommRing B] [Algebra ℝ B] := B ⊗[ℝ] ↥(localized Y)

variable {B Y : Type} [CommRing B] [Algebra ℝ B]

def insertions (V : Local B Y) (χ : Site →₀ ℝ) :=
  weigh χ (fun z => shiftA B Y z V)

def balance (n : ℕ) (R : Module.End B (Local B Y)) (U : Site → Local B Y → Local B Y)
    (V I J : Local B Y) (χ : Site →₀ ℝ) (ζ : Site → Site →₀ ℝ) :=
  (∑ s ∈ Seam.cell n 0, weigh (ζ s) (fun z =>
    R (prod B Y J (shiftA B Y (n • z+s) V)) -
      prod B Y (R J) (shiftA B Y z (R (shiftA B Y s V))))) +
    weigh χ (fun z => U z J - prod B Y (R J) (shiftA B Y z I))

def transported (n : ℕ) (R : Module.End B (Local B Y)) (V I : Local B Y) :=
  R (∑ s ∈ Seam.cell n 0, shiftA B Y s V) + I

theorem weigh_linear {H : Type} [AddCommGroup H] [Module B H] [Module ℝ H] [IsScalarTower ℝ B H]
    (L : Local B Y →ₗ[B] H) (w : Site →₀ ℝ) (f : Site → Local B Y) :
    L (weigh w f) = weigh w (fun z => L (f z)) :=
  weigh_map (L.restrictScalars ℝ) w f

theorem prod_insertions (J V : Local B Y) (χ : Site →₀ ℝ) :
    prod B Y J (insertions V χ) = weigh χ (fun z => prod B Y J (shiftA B Y z V)) :=
  weigh_linear (prod B Y J) _ _

end UniqueCFT.Report.Arc
end
