module

public import UniqueCFT.Observation.MaskMirrorJoint

/-! The finite list of sites recording a pattern need not be invariant
under a reflection through a displaced center. Change variables on the
full spin law instead, and project to the same finite pattern marginal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {I T : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace T] {ρ : Measure T} {π : T → I} {f : T → T} {w : I → ℝ}

namespace Mixture

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q : I → E}

theorem density_pattern (hw : ∀ i, 0 ≤ w i) (hπ : MeasurePreserving π ρ (finiteLaw w))
    (P : I → E) (y : E) :
    density w P y = ∫ t, Gaussian.kernel (P (π t)) y ∂ρ := by
  have hm : Measurable (fun i => Gaussian.kernel (P i) y) := measurable_of_finite _
  rw [← integral_map hπ.aemeasurable hm.aestronglyMeasurable, hπ.map_eq, integral_finiteLaw hw]
  rfl

/-- It suffices that the original and transformed spin configurations
have the same finite marginal. No permutation of its labels is assumed. -/
theorem density_isometry_of_law (hw : ∀ i, 0 ≤ w i)
    (hπ : MeasurePreserving π ρ (finiteLaw w)) (hf : MeasurePreserving (π ∘ f) ρ (finiteLaw w))
    (U : E →ₗᵢ[ℝ] E) (h : ∀ t, P (π (f t)) = U (Q (π t))) (y : E) :
    density w P (U y) = density w Q y := by
  rw [density_pattern hw hf, density_pattern hw hπ]
  simp only [Function.comp_apply, h, Gaussian.kernel_isometry]

theorem logContrast_exchange_of_law (hw : ∀ i, 0 ≤ w i)
    (hπ : MeasurePreserving π ρ (finiteLaw w)) (hf : MeasurePreserving (π ∘ f) ρ (finiteLaw w))
    (U : E →ₗᵢ[ℝ] E) (hP : ∀ t, P (π (f t)) = U (Q (π t)))
    (hQ : ∀ t, Q (π (f t)) = U (P (π t))) (y : E) :
    logContrast w P Q (U y) = -logContrast w P Q y := by
  rw [logContrast, density_isometry_of_law hw hπ hf U hP, density_isometry_of_law hw hπ hf U hQ,
    logContrast, neg_sub]

theorem logContrast_even_of_law (hw : ∀ i, 0 ≤ w i)
    (hπ : MeasurePreserving π ρ (finiteLaw w)) (hf : MeasurePreserving (π ∘ f) ρ (finiteLaw w))
    (hP : ∀ t, P (π (f t)) = -P (π t)) (hQ : ∀ t, Q (π (f t)) = -Q (π t)) (y : E) :
    logContrast w P Q (-y) = logContrast w P Q y := by
  let U := (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toLinearIsometry
  have hp : density w P (-y) = density w P y :=
    density_isometry_of_law hw hπ hf U (P := P) (Q := P) hP y
  have hq : density w Q (-y) = density w Q y :=
    density_isometry_of_law hw hπ hf U (P := Q) (Q := Q) hQ y
  rw [logContrast, hp, hq, logContrast]

end Mixture

namespace Tiling.MaskedContrast

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
    {N M K R : ℕ} {s : Scale} {Δ : ℝ} {a : Fin 3} {b : Space} {p : ↥(grid N K)}
    {V : Submodule ℝ (WindowSignal N M p)} [FiniteDimensional ℝ V]
    {σ : T → Index → ℝ} {A : T → V} {P Q : I → V}
    {D : MaskedContrast N M K (T × W × W)}
    {H : ∀ S, StableMask V ((gridMask N M K).region S)} {U : V →ₗᵢ[ℝ] W}

theorem chart_even_joint_law (hD : D.ReadsChart H U A P Q w)
    (hw : ∀ i, 0 ≤ w i) (hπ : MeasurePreserving π ρ (finiteLaw w))
    (hA : RepresentsInput N M R p σ (fun t => (A t).val))
    (hP : RepresentsChart N M R p Δ b σ (fun t => (P (π t)).val))
    (hQ : RepresentsChart N M R p Δ (-b) σ (fun t => (Q (π t)).val))
    (hf : MeasurePreserving (π ∘ f) ρ (finiteLaw w)) (he : ∀ t, σ (f t) = -σ t) (x : T × W × W) :
    D.correctedIncrement p (f x.1, negateNoisePair W x.2) = D.correctedIncrement p x := by
  apply hD.even f (hA.flip f he)
  exact Mixture.logContrast_even_of_law hw hπ hf
    (fun t => Subtype.ext (hP.flip f he t)) (fun t => Subtype.ext (hQ.flip f he t))

theorem chart_odd_joint_law (hD : D.ReadsChart H U A P Q w)
    (hN : s.N = N) (hM : s.M = M) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hR : 0 < R) (hd : 4 * N ∣ R)
    (hb : sqLength b = s.h ^ 2) (ha : flipAxis a b = -b)
    (ho : p.val.2 ∈ ordinary N M p.val.1)
    (hw : ∀ i, 0 ≤ w i) (hπ : MeasurePreserving π ρ (finiteLaw w))
    (hA : RepresentsInput N M R p σ (fun t => (A t).val))
    (hP : RepresentsChart N M R p Δ b σ (fun t => (P (π t)).val))
    (hQ : RepresentsChart N M R p Δ (-b) σ (fun t => (Q (π t)).val))
    (m : StableMirror V (reflect a (width N p.val.1) p.val.2))
    (hf : MeasurePreserving (π ∘ f) ρ (finiteLaw w))
    (he : ∀ t j, σ (f t) (mirrorIndex a (evenIndex (centerLabel N R p.val.1 p.val.2)) j) = σ t j)
    (x : T × W × W) :
    D.correctedIncrement p (f x.1, liftNoisePair U m.isometry x.2) =
      -D.correctedIncrement p x := by
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  have hex := RepresentsChart.mirror (P := P ∘ π) (Q := Q ∘ π)
    hN hM hL hsmall hR hd hb ha hP hQ m f he
  exact hD.odd hn ho m f (hA.mirror hn hR hd m f he)
    (Mixture.logContrast_exchange_of_law hw hπ hf m.action (fun t => (hex t).1)
      (fun t => (hex t).2)) x

end Tiling.MaskedContrast

end UniqueCFT.Observation
end
