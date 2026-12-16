module

public import UniqueCFT.Conformal.DistributionProduct

/-! The Ward identity for products of field evaluations gives exactly
the weak identity for the separated kernels of that same field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {n : ℕ} {μ : FieldLaw} {Δ : ℝ} {K : CorrelationKernel}

/-- A real product test whose closed support avoids collisions pairs
the mixed moment directly against the separated kernel. -/
theorem integral_wardProduct (hK : RepresentsSeparatedMoments μ K)
    {f : Fin n → RealTest} (hc : HasCompactSupport (wardProduct f))
    (hd : ∀ x ∈ tsupport (wardProduct f), Function.Injective x) :
    Integrable (fun x => K n x * wardProduct f x) volume ∧
      (∫ x, K n x * wardProduct f x) = mixedMoment μ f := by
  obtain ⟨M, hm, hk⟩ := hK
  obtain ⟨_, t, ht, htM⟩ := hm n f
  have hs : tsupport (t : Config 2 n → ℂ) = tsupport (wardProduct f) := by
    unfold tsupport
    congr 1
    ext x
    simp only [Function.mem_support, ht, wardProduct, Complex.ofReal_ne_zero]
  have htc : HasCompactSupport (t : Config 2 n → ℂ) := by
    rw [HasCompactSupport, hs]
    exact hc
  have htd : Disjoint (tsupport (t : Config 2 n → ℂ)) (coincidenceLocus 2 n) := by
    rw [hs, Set.disjoint_left]
    rintro x hx ⟨i, j, hij, h⟩
    exact hij (hd x hx h)
  obtain ⟨hi, he⟩ := (hk n).2 t htc htd
  have hid : (fun x => (K n x : ℂ) * t x) = fun x => ((K n x * wardProduct f x : ℝ) : ℂ) := by
    funext x
    rw [ht, wardProduct, Complex.ofReal_mul]
  rw [hid] at hi he
  refine ⟨?_, Complex.ofReal_injective ?_⟩
  · simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hi.re
  · rw [← integral_complex_ofReal, ← he, htM]

/-- Integrating the variation of the joint test gives the sum of mixed moments
with one varied test. Each pairing has the same disjoint time supports. -/
theorem integral_jointWardVariation (hK : RepresentsSeparatedMoments μ K)
    {f g : Fin n → RealTest} (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (ht : TimeSeparatedTest f) (hg : ∀ i x, g i x = timeWardVariation Δ (f i) x) :
    (∫ x, K n x * jointWardVariation Δ (wardProduct f) x) =
      ∑ i, mixedMoment μ (Function.update f i (g i)) := by
  have htest (i : Fin n) := integral_wardProduct hK
    (hasCompactSupport_wardProduct (hasCompactSupport_update hf hg i))
    (fun _ hx => (ht.update hg i).injective hx)
  simp_rw [jointWardVariation_eq_sum hg, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => (htest i).1]
  exact Finset.sum_congr rfl fun i _ => (htest i).2

/-- The moment and kernel equations are equivalent at each order. -/
theorem smearedTimeWardAt_iff_weak (hK : RepresentsSeparatedMoments μ K) (Δ : ℝ) (n : ℕ) :
    SmearedTimeWardAt Δ μ n ↔ WeakTimeWardAt Δ K n := by
  constructor
  · intro h f hf ht
    choose g hg using fun i => exists_timeWardVariation Δ (f i) (hf i)
    rw [integral_jointWardVariation hK hf ht hg]
    exact h f hf ht g hg
  · intro h f hf ht g hg
    rw [← integral_jointWardVariation hK hf ht hg]
    exact h f hf ht

theorem SmearedTimeWard.weak (h : SmearedTimeWard Δ μ)
    (hK : RepresentsSeparatedMoments μ K) : WeakTimeWard Δ K :=
  fun n => (smearedTimeWardAt_iff_weak hK Δ n).mp (h n)

end UniqueCFT
end
