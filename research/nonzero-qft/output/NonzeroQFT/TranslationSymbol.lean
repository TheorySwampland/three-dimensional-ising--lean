module

public import NonzeroQFT.SpectralTubeIntegral
public import NonzeroQFT.SpectralPacketUncompact

/-! The real translations as bounded functions on the coordinate energy–momentum cone. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory
open scoped BoundedContinuousFunction NNReal

/-- A nonnegative real time and an arbitrary real transverse displacement. -/
abbrev RealTranslation := ℝ≥0 × EuclideanSpace ℝ (Fin 2)

/-- The three complex coordinates of a real translation. -/
def realTranslationPoint (g : RealTranslation) : Fin 3 → ℂ :=
  ![((g.1 : ℝ) : ℂ), (g.2 0 : ℝ), (g.2 1 : ℝ)]

theorem realTranslationPoint_margin (g : RealTranslation) :
    coordinateTubeMargin 0 (realTranslationPoint g) = (g.1 : ℝ) := by
  simp [coordinateTubeMargin_zero, realTranslationPoint]

/-- The real translation character in the cone's uniform norm. -/
def realTranslationSymbol (g : RealTranslation) : coordinateSpectralCone →ᵇ ℂ :=
  spectralTubeMultiplier (realTranslationPoint g)

/-- Evaluation in the same physical angular-frequency convention as the packet transform. -/
theorem realTranslationSymbol_apply (g : RealTranslation) (q : coordinateSpectralCone) :
    realTranslationSymbol g q = packetEnergyFourierKernel g.1 g.2 q.val := by
  rw [realTranslationSymbol, spectralTubeMultiplier_apply ((realTranslationPoint_margin g).symm ▸ g.1.property)]
  unfold packetEnergyFourierKernel spectralTubeExponent
  apply congrArg Complex.exp
  simp [realTranslationPoint, spectralGenerator, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_two]
  ring

@[simp] theorem realTranslationSymbol_zero : realTranslationSymbol 0 = 1 := by
  ext q
  simp [realTranslationSymbol_apply, packetEnergyFourierKernel]

theorem realTranslationSymbol_add (g h : RealTranslation) :
    realTranslationSymbol (g + h) = realTranslationSymbol g * realTranslationSymbol h := by
  ext q
  simp only [FunLike.coe_mul, Pi.mul_apply, realTranslationSymbol_apply,
    packetEnergyFourierKernel, ← Complex.exp_add, Prod.fst_add, Prod.snd_add, NNReal.coe_add,
    inner_add_right, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
  ring_nf

/-- Gram products have the sum of the two times and the difference of spatial positions. -/
theorem realTranslationSymbol_gram (g h : RealTranslation) (q : coordinateSpectralCone) :
    star (realTranslationSymbol g q) * realTranslationSymbol h q =
      packetEnergyFourierKernel ((g.1 : ℝ) + h.1) (h.2 - g.2) q.val := by
  simp only [realTranslationSymbol_apply, packetEnergyFourierKernel, Complex.star_def,
    ← Complex.exp_conj, ← Complex.exp_add, map_add, map_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I, inner_sub_right, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_mul]
  ring_nf

theorem norm_realTranslationSymbol_le_one (g : RealTranslation) :
    ‖realTranslationSymbol g‖ ≤ 1 := norm_spectralTubeMultiplier_le_one _

/-- The domain of the uniform extension of the real polynomial symbol calculus. -/
abbrev translationSymbolSpan : Submodule ℂ (coordinateSpectralCone →ᵇ ℂ) :=
  (Submodule.span ℂ (Set.range realTranslationSymbol)).topologicalClosure

theorem realTranslationSymbol_mem (g : RealTranslation) : realTranslationSymbol g ∈ translationSymbolSpan :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, rfl⟩)

end NonzeroQFT
end
