module

public import StressTensor.Lower.Detection

/-! Nonzero readings adapted to radial inversion at the unit sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {μ : FieldLaw} {Δ R : ℝ} {B : Insertion μ} {w : ℝ → Ambient μ}

theorem detect_vector (hm : Magnetic μ Δ) (hl : Linear B) (ho : ShearOrbit B w)
    (hr : Reads B) (hR : 0 < R) :
    ∃ f g : RealTest, Exterior (2 * R) f g ∧ ⟪w R, hm.vector f g⟫ ≠ 0 := by
  obtain ⟨f,g,he,hx⟩ := detect_pair hm hl ho hr hR
  exact ⟨f, g, he, by rw [hm.vector_pair]; exact hx⟩

theorem unit_vector (hm : Magnetic μ Δ) (hl : Linear B) (ho : ShearOrbit B w)
    (hr : Reads B) :
    ∃ f g : RealTest, Exterior 1 f g ∧ ⟪w 1, hm.vector f g⟫ ≠ 0 := by
  obtain ⟨f,g,he,hx⟩ := detect_vector hm hl ho hr one_pos
  have hs : outside (2 * 1) ⊆ outside 1 :=
    fun _ h => lt_trans (by norm_num : (1 : ℝ) < 2 * 1) h
  exact ⟨f, g, ⟨he.compact_f, he.compact_g, he.nonneg_f, he.nonneg_g,
    he.outside_f.trans hs, he.outside_g.trans hs, he.disjoint⟩, hx⟩

end StressTensor.Lower
end
