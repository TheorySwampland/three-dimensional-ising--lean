module

public import StressTensor.IsingIII.RealTime.Chain.Recognition

/-! The magnetic reconstruction restricts to the canonical endomorphisms
of the polynomial GNS domain. Their ordered products recover the given
Wightman distributions on products of real Schwartz tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open QFTInfra.WightmanAxiom

variable (R : WightmanFamily 2)

theorem polynomial_span :
    GNS.domain R = Submodule.span ℂ (Set.range (GNS.vector R)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨u, rfl⟩
    induction u using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | single v c =>
      rw [GNS.Family.lift_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  · rintro _ ⟨v, rfl⟩
    exact GNS.vector_mem R v

theorem polynomial_smooth : GNS.domain R ≤ domain R := by
  rw [polynomial_span, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  exact GNS.vector_smooth R Diamond.time v

theorem polynomial_translate (t : ℝ) {x : GNS.space R} (hx : x ∈ GNS.domain R) :
    (evolution R).U t x ∈ GNS.domain R := by
  suffices GNS.domain R ≤ (GNS.domain R).comap ((evolution R).U t).toLinearMap from this hx
  conv_lhs => rw [polynomial_span]
  rw [Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  change (GNS.timeGroup R Diamond.time).U t (GNS.vector R v) ∈ GNS.domain R
  rw [GNS.timeGroup_vector]
  exact GNS.vector_mem R _

variable {R} {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) {p : NormalizationTest} (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p)

/-- Equality on the whole algebraic domain, including arbitrary
linear combinations and null relations. -/
theorem magnetic_extends : (GNS.family R).Extends
    (fun f => magneticField h ha M (complexify f)) := by
  intro f x
  apply (GNS.family R).eq_of_vector_inner
  intro v
  have he := (magneticMatrix_hermitian h ha M).pair (complexify f)
    (GNS.vector_smooth R Diamond.time v) (polynomial_smooth R x.property)
  rw [Oscillation.conjugate_complexify] at he
  change ⟪GNS.vector R v, magneticField h ha M (complexify f) x.val⟫_ℂ =
    ⟪GNS.vector R v, (GNS.field R f x).val⟫_ℂ
  rw [magneticField, he]
  change ⟪magneticField h ha M (complexify f) (GNS.vector R v), x.val⟫_ℂ = _
  rw [magnetic_word, ← GNS.field_vector R f v]
  exact GNS.field_symmetric R _ _ _

theorem magnetic_product (u v : List RealTest) :
    u.foldr (fun f => magneticField h ha M (complexify f)) (GNS.vector R v) =
      GNS.vector R (u ++ v) := by
  induction u with
  | nil => rfl
  | cons f u ih => rw [List.foldr_cons, ih, magnetic_word, List.cons_append]

theorem magnetic_vacuum (u : List RealTest) :
    u.foldr (fun f => magneticField h ha M (complexify f)) (GNS.vacuum R) = GNS.vector R u := by
  simpa only [GNS.vacuum, List.append_nil] using magnetic_product h ha M u []

theorem magnetic_wightman {n : ℕ} (f : Fin n → RealTest) (g : Test 2 n)
    (hg : ∀ x, g x = ∏ i, (f i (x i) : ℂ)) :
    ⟪GNS.vacuum R, (List.ofFn f).foldr
      (fun q => magneticField h ha M (complexify q)) (GNS.vacuum R)⟫_ℂ = R.W n g := by
  rw [magnetic_vacuum]
  exact GNS.vacuum_moment R f g hg

end StressTensor.IsingIII.RealTime.Chain
end
