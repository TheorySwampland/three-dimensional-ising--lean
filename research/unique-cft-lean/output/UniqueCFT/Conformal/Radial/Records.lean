module

public import UniqueCFT.Conformal.Radial.Chart
public import UniqueCFT.Conformal.Kelvin.Local

/-! The spherical chart on samples and records. Pullback identifies
the inside with positive time and the outside with negative time.
The apparent pole on the negative side carries no extra information. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Chart

open MeasureTheory Filter Set QFTInfra.Foundation Coupling Entropy.Planar
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {φ : TemperedField ≃ᵐ TemperedField} {U V : Set (Point 2)}

def sample (φ : TemperedField ≃ᵐ TemperedField) : TemperedField ≃ᵐ TemperedField :=
  (first.sample.trans φ).trans last.sample

variable (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : MeasurePreserving φ μ.toMeasure μ.toMeasure) (h : Kelvin.Reads μ Δ φ)

include hμ hm

theorem preserving : MeasurePreserving (sample φ) μ.toMeasure μ.toMeasure :=
  (last.preserving hμ).comp (hm.comp (first.preserving hμ))

def pull (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : MeasurePreserving φ μ.toMeasure μ.toMeasure) :
    Ambient μ →ₗᵢ[ℝ] Ambient μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (sample φ) (preserving hμ hm)

def push (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : MeasurePreserving φ μ.toMeasure μ.toMeasure) :
    Ambient μ →ₗᵢ[ℝ] Ambient μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (sample φ).symm ((preserving hμ hm).symm _)

theorem pull_push (x : Ambient μ) : pull hμ hm (push hμ hm x) = x := by
  let e := (preserving hμ hm)
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ e).trans
    ((e.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving x (e.symm _))).trans ?_)
  exact Eventually.of_forall fun ω => congrArg x ((sample φ).symm_apply_apply ω)

include h

theorem adapts (hs : ∀ {x}, first.motion x ≠ 0 → (point x ∈ V ↔ x ∈ U)) :
    Adapted μ.toMeasure (localField U) (localField V) (sample φ) := by
  have ht : Adapted μ.toMeasure (localField (first.motion.symm ⁻¹' U))
      (localField (last.motion ⁻¹' V)) φ := by
    apply h.local_record hμ hm
    intro x hx hn
    let y := first.motion.symm (Kelvin.inv x)
    have hy : first.motion y = Kelvin.inv x := first.motion.apply_symm_apply _
    apply (hs (x := y) (by rw [hy]; exact mt Kelvin.inv_eq_zero.mp hn)).mp
    rwa [point,hy,Kelvin.inv_inv]
  have ha := Adapted.of_measurable (μ := μ.toMeasure)
    (first.sample_local (first.motion.symm ⁻¹' U))
  rw [show first.motion ⁻¹' (first.motion.symm ⁻¹' U) = U by ext; simp] at ha
  exact (Adapted.of_measurable (last.sample_local V)).comp
    (ht.comp ha (first.preserving hμ)) (hm.comp (first.preserving hμ))

theorem adapts_back (he : φ.symm = φ)
    (hs : ∀ {x}, first.motion x ≠ 0 → (point x ∈ V ↔ x ∈ U)) :
    Adapted μ.toMeasure (localField V) (localField U) (sample φ).symm := by
  have ht : Adapted μ.toMeasure (localField (last.motion ⁻¹' V))
      (localField (first.motion.symm ⁻¹' U)) φ.symm := by
    rw [he]
    apply h.local_record hμ hm
    intro x hx hn
    have hy : first.motion (first.motion.symm x) = x := first.motion.apply_symm_apply _
    have hh := (hs (x := first.motion.symm x) (by rwa [hy])).mpr hx
    rwa [point,hy] at hh
  have ha := Adapted.of_measurable (μ := μ.toMeasure)
    (last.sample_symm_local (last.motion ⁻¹' V))
  rw [show last.motion.symm ⁻¹' (last.motion ⁻¹' V) = V by ext; simp] at ha
  exact (Adapted.of_measurable (first.sample_symm_local U)).comp
    (ht.comp ha ((last.preserving hμ).symm _))
      ((hm.symm _).comp ((last.preserving hμ).symm _))

theorem pull_local (hs : ∀ {x}, first.motion x ≠ 0 → (point x ∈ V ↔ x ∈ U))
    {x : Ambient μ} (hx : x ∈ localSpace μ V) : pull hμ hm x ∈ localSpace μ U :=
  (adapts hμ hm h hs).local_lp (preserving hμ hm) hx

theorem push_local (he : φ.symm = φ)
    (hs : ∀ {x}, first.motion x ≠ 0 → (point x ∈ V ↔ x ∈ U))
    {x : Ambient μ} (hx : x ∈ localSpace μ U) : push hμ hm x ∈ localSpace μ V :=
  (adapts_back hμ hm h he hs).local_lp ((preserving hμ hm).symm _) hx

end UniqueCFT.Radial.Chart
end
