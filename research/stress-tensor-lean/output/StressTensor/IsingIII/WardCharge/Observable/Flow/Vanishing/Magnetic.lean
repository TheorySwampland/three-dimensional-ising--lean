module

public import StressTensor.IsingIII.WardCharge.Observable.Reading
public import StressTensor.IsingIII.WardCharge.Conformal.Basic
public import UniqueCFT.Conformal.Radial.Ball
import StressTensor.IsingIII.WardCharge.Conformal.Total
import StressTensor.IsingIII.WardCharge.Mixed
import StressTensor.IsingIII.WardCharge.Surface.Geometry
import UniqueCFT.Conformal.Flow

/-! The smeared conformal strain pairs to zero against separated
magnetic windows enclosed by its constant plateau. The same argument
includes the empty magnetic product. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial (inside)
open scoped Topology
open ConformalCharge (Generator strainWindow)
open UniqueCFT (wardProduct tsupport_wardProduct)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- On the support of the product, every magnetic position has the same
cutoff value. The separated charge formula identifies the integrand
after integration by parts with the total charge, which vanishes. -/
theorem interior_smeared_zero (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {r : ℝ} {χ : RealTest} (hc : HasCompactSupport ⇑χ)
    (h₁ : ∀ u, radius u ≤ 2 * r → χ u = 1) (g : Generator)
    {m : ℕ} {f : Fin m → RealTest} (hf : IsCompactFamily f)
    (hu : ∀ i, tsupport ⇑(f i) ⊆ inside (2 * r))
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) :
    T.smeared m (strainWindow g χ) f = 0 := by
  have hinj (y : Config 2 m) (hy : y ∈ tsupport (wardProduct f)) :
      Function.Injective y := by
    have hs := tsupport_wardProduct f hy
    intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (hd i j hn) (hs i) (he.symm ▸ hs j)
  rw [Conformal.smeared_window hT.smearedLimit hf g hc,
    hT.ward m f hf _ (Conformal.field_compact g hc),
    ← (integral_action hT.magnetic hf hinj Δ (Conformal.field g χ hc)).2]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  dsimp only [Pi.zero_apply]
  by_cases hy : y ∈ tsupport (wardProduct f)
  · have hs : IsSeparated (Fin.elim0 : Config 2 0) y :=
      separated_iff.mpr ⟨fun i => Fin.elim0 i, hinj y hy, fun i => Fin.elim0 i⟩
    have he (i : Fin m) : (χ : Point 2 → ℝ) =ᶠ[𝓝 (y i)] fun _ => 1 := by
      have hi : radius (y i) < 2 * r := hu i (tsupport_wardProduct f hy i)
      exact ((Surface.radius_continuous.tendsto _).eventually_lt_const hi).mono
        fun u h' => h₁ u h'.le
    have hw := Conformal.separated_window hs (fun i => Fin.elim0 i) (fun i => ⟨1, he i⟩) g
    obtain ⟨c, hne, hU⟩ := calibrated_pair h hℓ hC hT
    rw [← Conformal.charge_action hT g hc (hinj y hy) hw,
      Conformal.total_zero hT hU hne hs hc (fun i => Fin.elim0 i) he, zero_mul]
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

end StressTensor.IsingIII.WardCharge.Observable.Flow
end
