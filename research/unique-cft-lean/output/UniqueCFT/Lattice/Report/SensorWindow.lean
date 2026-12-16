module

public import UniqueCFT.Lattice.Report.Sensor
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionSupport

/-! Finite magnetic windows give supported reports on the critical lattice.
One fixed resampling operation preserves both this support and continuity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Sensor

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rawMagnetization_apply_eq_tsum exists_box_of_hasCompactSupport)
open scoped Classical

variable {A I : Type*} [Fintype A] [Fintype I] {a : ℝ} {s t : Finset Site}
  (ν : CriticalState) (p : NormalizationTest)
  (f : I → RealTest) (K : (I → ℝ) → Law A)
  (hc : ∀ u, Continuous fun z => (K z).mass u)

/-- A private randomized response to finitely many linear readings. -/
def windows : Sensor A where
  read ω := K (fun i => ω (f i))
  continuous u := (hc u).comp (continuous_pi fun i => continuous_eval_const (f i))

omit [Fintype I] in
theorem supported_windows (ha : 0 < a) (hf : ∀ i x, x ∉ s → f i (latticePoint a x) = 0) :
    (windows f K hc).Supported ν p a s := by
  intro σ τ h
  apply congrArg K
  funext i
  change (normalization ν p a)⁻¹ * rawMagnetization a σ (f i) =
    (normalization ν p a)⁻¹ * rawMagnetization a τ (f i)
  have hraw (ρ : SpinConfiguration) : rawMagnetization a ρ (f i) =
      ∑' x, a ^ 3 * spinValue ρ x * f i (latticePoint a x) :=
    rawMagnetization_apply_eq_tsum ha ρ (f i)
  rw [hraw σ, hraw τ]
  apply congrArg ((normalization ν p a)⁻¹ * ·)
  apply tsum_congr
  intro x
  by_cases hx : x ∈ s
  · simp only [spinValue, h x hx]
  · simp only [hf i x hx, mul_zero]

theorem exists_supported_windows (ha : 0 < a)
    (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ)) :
    ∃ s : Finset Site, (windows f K hc).Supported ν p a s := by
  choose n hn using fun i => exists_box_of_hasCompactSupport ha (hf i)
  refine ⟨Finset.univ.biUnion (fun i => box (n i)), supported_windows ν p f K hc ha ?_⟩
  exact fun i x hx => hn i x (fun h => hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))

variable {ν p} {F : Sensor A}

theorem Supported.mono (h : F.Supported ν p a s) (hst : s ⊆ t) :
    F.Supported ν p a t :=
  fun σ τ hστ => h σ τ fun x hx => hστ x (hst hx)

def repair (F : Sensor A) (r : Repair A) : Sensor ↥r.keep where
  read ω := r.apply (F.read ω)
  continuous b := by
    have hw : Continuous (fun ω => (F.read ω).weight r.keep) :=
      continuous_finsetSum _ fun u _ => F.continuous u
    exact (continuous_const.mul (F.continuous b.val)).add
      ((continuous_const.sub (continuous_const.mul hw)).mul continuous_const)

theorem Supported.repair (h : F.Supported ν p a s) (r : Repair A) :
    (F.repair r).Supported ν p a s :=
  fun σ τ hστ => congrArg r.apply (h σ τ hστ)

theorem repair_law (F : Sensor A) (r : Repair A) (μ : FieldLaw) :
    (F.repair r).law μ = r.apply (F.law μ) := by
  have hi : Integrable (fun ω => (F.read ω).weight r.keep) μ.toMeasure :=
    integrable_finsetSum _ fun u _ => F.integrable μ u
  have hw : (∫ ω, (F.read ω).weight r.keep ∂μ.toMeasure) = (F.law μ).weight r.keep :=
    integral_finsetSum _ fun u _ => F.integrable μ u
  ext b
  simp only [law, repair, Repair.apply]
  rw [integral_add ((F.integrable μ b.val).const_mul (1 - r.fresh))
    (((integrable_const (1 : ℝ)).sub' (hi.const_mul (1 - r.fresh))).mul_const _),
    integral_const_mul, integral_mul_const,
    integral_sub (integrable_const _) (hi.const_mul (1 - r.fresh)), integral_const_mul, hw]
  simp [law]

end UniqueCFT.Report.Sensor
end
