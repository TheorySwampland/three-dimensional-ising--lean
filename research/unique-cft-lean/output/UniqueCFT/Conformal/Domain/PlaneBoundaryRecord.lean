module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryWord
public import UniqueCFT.Conformal.Domain.PlaneBoundaryProjection

/-! Identifying the reflected pairing with the plane multiplier by
bounded truncation. The estimate is needed only on the right vector,
which is separated from the inserted field by a positive heat gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Entropy.Planar Coupling
open Diamond.Domain.Magnetic.Plane (Product Estimate Reading truncate)
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace ComplexConjugate Topology

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {n m : ℕ} {b : ℝ} {E : Euclidean 2} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Plane μ)

include D in
theorem Plane.record_product (u : OrderedTest n) (v : OrderedTest m)
    {q : Lp ℝ 2 μ.toMeasure} (hq : AEStronglyMeasurable[globalGerm] q μ.toMeasure)
    {y : Space globalGerm μ.toMeasure} (hy : Product q (record hμ ⟨m,v⟩) y) :
    reflectedReading hμ u v q = ⟪record hμ ⟨n,u⟩,y⟫_ℂ := by
  let Y := fun ω : TemperedField => ∏ i, ω (reflectedTests u v i)
  have hh (Q : TemperedField → ℝ) :
      (↑(∫ ω, Q ω * Y ω ∂μ.toMeasure) : ℂ) =
        ∫ ω, conj (u.eval (D.θ ω)) * ((Q ω : ℂ) * v.eval ω) ∂μ.toMeasure := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Y, OrderedTest.eval, reflectedTests, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right, D.eval, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [reflectedReading_eq hμ D.eval _ _ (EventuallyEq.rfl (f := (q : TemperedField → ℝ))),
    ← hh]
  have ht := truncated_pair_limit (q := q) (field_product_memLp hμ (reflectedTests u v))
  have hu := (Complex.continuous_ofReal.tendsto _).comp ht
  refine tendsto_nhds_unique hu ((tendsto_const_nhds.inner (𝕜 := ℂ)
    (hy.truncate_limit hq)).congr fun k => ?_)
  exact (D.bounded_record hμ u v hq k).symm.trans (hh _).symm

variable (h : Pair E R) (hE : IsSchwingerFamilyOf μ E)
    {F : Reading globalGerm μ.toMeasure}
    (P : Estimate F (D.receiving hμ h hE))

include P in
theorem Plane.word_matrix {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (s : ℝ) (hb : 0 < b) (u : OrderedTest n) (v : OrderedTest m) :
    reflectedReading hμ u (shiftWord hb.le v) (F.value f s) =
      ⟪h.word u, F.field (D.identification hμ h hE) f s
        ((timeHeat R).T b (h.word v))⟫_ℂ := by
  have hp := P.product (D.transfer hμ h hE) hf s
    (Diamond.Domain.Magnetic.mem_core (timeHeat R) hb (h.word v))
  have hv := D.identification_word hμ h hE (shiftWord hb.le v)
  rw [h.word_heat] at hv
  rw [hv] at hp
  rw [← (D.identification hμ h hE).inner_map_map, D.identification_word]
  exact D.record_product hμ _ _ (F.measurable f s) hp

end UniqueCFT.GNS.Spectrum.Wick
end
