module

public import UniqueCFT.Analysis.Rigidity.Newton.Tracks

/-! A finite family of interior angular tracks controlling a scalar
function on an interval. The same degree controls both the distance
to the tracks and the growth under a change of radius. The constants
are independent of the allowed distortion K. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Follows (B : Finset (Track E)) (K : ℝ) (y : E) (r u : ℝ) (z : E) (s w : ℝ) : Prop :=
  ∀ b ∈ B, |w-b (z,s)| ≤ K*|u-b (y,r)|

structure Pattern (f : (E × ℝ) × ℝ → ℝ) (a : E) (L U : ℝ) (m : ℕ) where
  B : Finset (Track E)
  branch : ∀ b ∈ B, Branch b a
  inside : ∀ b ∈ B, b (a,0) ∈ Ioo L U
  estimates : ∃ C ≥ (1:ℝ), ∃ δ > (0:ℝ),
    ∀ y ∈ ball a δ, ∀ r ∈ Ioc (0:ℝ) δ, ∀ u ∈ Icc L U,
    (∃ b ∈ B, |u-b (y,r)|^m ≤ C*|f ((y,r),u)|) ∧
    ∀ z ∈ ball a δ, ∀ s ∈ Ioc (0:ℝ) r, ∀ w ∈ Icc L U,
    ∀ K ≥ (1:ℝ), Follows B K y r u z s w → |f ((z,s),w)| ≤ C*K^m*|f ((y,r),u)|

end UniqueCFT.Rigidity.Newton
end
