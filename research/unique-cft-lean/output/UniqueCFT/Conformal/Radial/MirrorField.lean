module

public import UniqueCFT.Conformal.Radial.Parity
public import UniqueCFT.Lattice.Reserve.Window
public import UniqueCFT.Analysis.Signed.Definition
import NonzeroQFT.Magnetization

/-! On every mesh the two field parities are exactly the corresponding
lattice operations. For bounded continuous cylinders the first-moment
comparison is closed under weak convergence of field laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Gap

open Coupling Coupling.Reserve MeasureTheory Filter Signed
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum)

theorem spin_field (ν : CriticalState) (p : NormalizationTest) (b : ℝ)
    (σ : SpinConfiguration) :
    normalizedMagnetization ν p b (fun i => !σ i) = -normalizedMagnetization ν p b σ := by
  have h : rawMagnetization b (fun i => !σ i) = -rawMagnetization b σ := by
    unfold rawMagnetization
    rw [← tsum_neg]
    refine tsum_congr fun i => ?_
    have hv : spinValue (fun j => !σ j) i = -spinValue σ i := by
      cases h : σ i <;> norm_num [spinValue,h]
    rw [spinAtom,spinAtom,hv,mul_neg,neg_smul]
  rw [normalizedMagnetization,normalizedMagnetization,h,smul_neg]

theorem central_field (ν : CriticalState) (p : NormalizationTest) {b : ℝ} (hb : 0 < b)
    (σ : SpinConfiguration) :
    normalizedMagnetization ν p b (fun i => σ (-i)) =
      Radial.central.sample (normalizedMagnetization ν p b σ) := by
  ext f
  rw [Rigid.sample_apply]
  change (normalization ν p b)⁻¹ * rawMagnetization b (fun i => σ (-i)) f =
    (normalization ν p b)⁻¹ * rawMagnetization b σ (Radial.central.pull f)
  have ht (τ : SpinConfiguration) (g : RealTest) : rawMagnetization b τ g =
      ∑' i, b^3 * spinValue τ i * g (latticePoint b i) :=
    rawMagnetization_apply_eq_tsum hb τ g
  rw [ht,ht]
  apply congrArg ((normalization ν p b)⁻¹ * ·)
  let e : Site ≃ Site := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  rw [← e.tsum_eq (fun i => b^3 * spinValue σ i * Radial.central.pull f (latticePoint b i))]
  refine tsum_congr fun i => ?_
  change _ = b^3 * spinValue σ (-i) * Radial.central.pull f (latticePoint b (-i))
  have hx : latticePoint b (-i) = -latticePoint b i := by
    funext j
    simp [latticePoint]
  rw [Rigid.pull_apply,central_apply,hx,neg_neg]
  rfl

def FieldEven (F : TemperedField → ℝ) : Prop := ∀ ω, F (-ω) = F ω

def FieldOdd (F : TemperedField → ℝ) : Prop :=
  ∀ ω, F (Radial.central.sample ω) = -F ω

open QFTInfra.Foundation

theorem pair_limit {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {C : ℝ}
    {U V : Set (Point 2)} {F H : TemperedField → ℝ} (hf : Window U F) (hh : Window V H)
    (h : ∀ᶠ n in atTop, Pair ν.val.toMeasure C
      (F ∘ normalizedMagnetization ν p (a n)) (H ∘ normalizedMagnetization ν p (a n))) :
    Pair μ.toMeasure C F H := by
  obtain ⟨f,hf'⟩ := hf.bounded
  obtain ⟨g,hg'⟩ := hh.bounded
  obtain ⟨u,hu⟩ := hf.abs.bounded
  obtain ⟨v,hv⟩ := hh.abs.bounded
  have ht := ((tendsto_integral hμ (f*g)).sub
    ((tendsto_integral hμ f).mul (tendsto_integral hμ g))).abs
  have hs := ((tendsto_integral hμ u).const_mul C).mul (tendsto_integral hμ v)
  simp only [mul_apply,← hf',← hg',← hu,← hv] at ht hs
  exact le_of_tendsto_of_tendsto ht hs h

end UniqueCFT.Radial.Gap
end
