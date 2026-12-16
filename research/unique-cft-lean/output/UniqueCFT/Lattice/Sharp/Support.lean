module

public import UniqueCFT.Lattice.Mixing.Test
public import QFTModel.Ising3D.Definition
import NonzeroQFT.SelectionSupport
import NonzeroQFT.Magnetization

/-! A compact test reads only a finite set of spins, all at physical
locations in its support. No enlargement of the support is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open QFTModel.Ising3D Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (exists_box_of_hasCompactSupport rawMagnetization_apply_eq_tsum)

theorem exists_spin_local (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (ha : 0 < a)
    {f : RealTest} (hf : HasCompactSupport ⇑f) :
    ∃ T : Finset Site, (∀ i ∈ T, latticePoint a i ∈ tsupport ⇑f) ∧
      SpinLocal T (fun σ => normalizedMagnetization ν p a σ f) := by
  classical
  obtain ⟨R, hR⟩ := exists_box_of_hasCompactSupport ha hf
  refine ⟨(box R).filter fun i => f (latticePoint a i) ≠ 0,
    fun _ hi => subset_tsupport _ (Finset.mem_filter.mp hi).2, ?_⟩
  intro σ τ he
  have h (ω : SpinConfiguration) : rawMagnetization a ω f =
      ∑' i, a^3 * spinValue ω i * f (latticePoint a i) := rawMagnetization_apply_eq_tsum ha ω f
  change (normalization ν p a)⁻¹ * rawMagnetization a σ f =
    (normalization ν p a)⁻¹ * rawMagnetization a τ f
  rw [h, h]
  refine congrArg (_ * ·) (tsum_congr fun i => ?_)
  by_cases hi : f (latticePoint a i) = 0
  · simp [hi]
  · have hb : i ∈ box R := by_contra fun hn => hi (hR i hn)
    rw [spinValue, spinValue, he _ (Finset.mem_filter.mpr ⟨hb, hi⟩)]

end UniqueCFT.Coupling

end
