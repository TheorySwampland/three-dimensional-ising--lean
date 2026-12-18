module

public import StressTensor.Cone.Mollifier
public import StressTensor.Cone.Vanishing

/-! At contact, the smoothed orbit-pair products have zero limiting
matrix element between the two sphere states. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory UniqueCFT.Radial UniqueCFT.Transfer StressTensor.Shear StressTensor.Orbit
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ t R : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y : Space μ} {r : Realization ν p b μ} {seed : Seed}
    {k : ℕ} {d : Fin k → Fin 4} {f : Fin k → Point 2 → ℝ}

def border (hs : IsScaleCovariant μ Δ) (t : ℝ) (x y : Space μ) (ω : TemperedField) : ℝ :=
  move hs t x.val ω * y.val ω

theorem border_measurable (hs : IsScaleCovariant μ Δ) (t : ℝ) (x y : Space μ) :
    AEStronglyMeasurable (border hs t x y) μ.toMeasure :=
  (Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)

theorem border_bound (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y) (t : ℝ) :
    ∃ B : ℝ, ∀ᵐ ω ∂μ.toMeasure, |border hcf.1 t x y ω| ≤ B := by
  obtain ⟨C,hC,h⟩ := mode_bound hμ hcf.1 3
  refine ⟨(C*‖x‖)*(C*‖y‖),?_⟩
  filter_upwards [move_ae hcf.1 t x.val,
    (sample_preserving hcf.1 t).quasiMeasurePreserving.ae (h x hx.2),h y hy.2] with ω he hu hv
  rw [border,abs_mul,he]
  exact mul_le_mul hu hv (abs_nonneg _) (mul_nonneg hC.le (norm_nonneg _))

theorem border_integral (hs : IsScaleCovariant μ Δ) (t : ℝ) (x y : Space μ)
    (J : TemperedField → ℝ) :
    (∫ ω, border hs t x y ω * J ω ∂μ.toMeasure) = sandwich hs t x y J := by
  simp only [border,sandwich,mul_assoc,mul_comm (y.val _) (J _)]

theorem smooth_limit_zero (hL : Loading r seed) (hP : Products μ seed)
    (hl : Exclusion hμ hcf.1) (ht : 0 ≤ t)
    (hx : x ∈ sectionAtThree hμ hcf (chamberCone hμ r Δ)) (hy : Lowest hμ hcf y)
    (hd : Dual (sectionAtThree hμ hcf (chamberCone hμ r Δ)) y) (ho : ⟪x,y⟫ = 0)
    (hR : 0 < R) (hw : ∀ i, Window (d i) R (f i))
    (hf : ∀ i, tsupport (f i) ⊆ outside (Real.exp (-t)) ∩ inside 1)
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i) (hs' : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, border hcf.1 t x y ω *
      ∏ i, smoothSum seed (s n) (hs n) (d i) R (f i) ω ∂μ.toMeasure) atTop (𝓝 0) := by
  choose J _ hJ using fun i => hL (hw i)
  obtain ⟨hJ',hp⟩ := hP hR hw hJ
  have hmid := Middle.prod (F := J) Finset.univ fun i _ =>
    (hJ i).middle (hw i) hL hcf.1 (hf i)
  have he := hp s hs hs' _ (border_measurable hcf.1 t x y) (border_bound hx.2 hy t)
  rw [border_integral,hmid.vanish hJ' hl ht hx hy hd ho] at he
  exact he

end StressTensor.Cone
end
