module

public import UniqueCFT.Field.Spectrum.Total

/-! The Gram matrix of the compact ordered vectors is the reflected
moment matrix of the given Euclidean field law. Both zero-degree faces
are included. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace ComplexConjugate

variable {n m : ℕ} {μ : FieldLaw} {E : Euclidean 2} {R : WightmanFamily 2}

def reflectedTests (u : OrderedTest n) (v : OrderedTest m) : Fin (n+m) → RealTest :=
  Fin.append (fun i => reflectTest (u.f i)) v.f

theorem reflected_product_apply (u : OrderedTest n) (v : OrderedTest m) (x : Config 2 (n+m)) :
    (SchwartzNPoint.osConjTensorProduct (product u) (product v)) x =
      ((∏ i, reflectedTests u v i (x i) : ℝ) : ℂ) := by
  rw [SchwartzNPoint.osConjTensorProduct, SchwartzMap.tensorProduct_apply,
    SchwartzNPoint.osConj_apply, product_apply, product_apply, Complex.conj_ofReal,
    Fin.prod_univ_add, Complex.ofReal_mul]
  simp only [reflectedTests, Fin.append_left, Fin.append_right, reflectTest_apply]
  rfl

theorem Pair.inner_word (h : Pair E R) (hE : IsSchwingerFamilyOf μ E)
    (u : OrderedTest n) (v : OrderedTest m) :
    ⟪h.word u,h.word v⟫_ℂ = (mixedMoment μ (reflectedTests u v) : ℂ) := by
  obtain ⟨M,hM,_,he,_⟩ := hE
  obtain ⟨_,φ,hφ,hm⟩ := hM _ (reflectedTests u v)
  have ht : SchwartzNPoint.osConjTensorProduct (product u) (product v) = φ :=
    SchwartzMap.ext fun x => (reflected_product_apply u v x).trans (hφ x).symm
  have hv := VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion
    (product u) (product v) (product_support u).2 (product_support v).2
  rw [word, word, h.inner_ket, source_inner]
  let F := SchwartzNPoint.osConjTensorProduct (product u) (product v)
  let T := ZeroDiagonalSchwartz.ofClassical F
  have h₁ : (toOS E).S (n+m) T = M (n+m) T.val := he (n+m) T
  have h₂ : T.val = φ := (ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes F hv).trans ht
  exact h₁.trans ((congrArg (M (n+m)) h₂).trans hm)

theorem Pair.inner_word_integral (h : Pair E R) (hE : IsSchwingerFamilyOf μ E)
    {θ : TemperedField → TemperedField} (hθ : ∀ ω f, θ ω f = ω (reflectTest f))
    (u : OrderedTest n) (v : OrderedTest m) :
    ⟪h.word u,h.word v⟫_ℂ = ∫ ω, conj (u.eval (θ ω)) * v.eval ω ∂μ.toMeasure := by
  rw [h.inner_word hE, mixedMoment, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    simp only [reflectedTests, OrderedTest.eval, hθ, Complex.conj_ofReal,
      Fin.prod_univ_add, Fin.append_left, Fin.append_right, Complex.ofReal_mul]

end UniqueCFT.GNS.Spectrum.Wick
end
