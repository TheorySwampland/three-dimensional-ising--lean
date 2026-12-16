module

public import UniqueCFT.Entropy.Pulse.ThinWindow
public import UniqueCFT.Entropy.Pulse.Antiunitary

/-!
# Transport of a vanishing shallow-window charge

The two test algebras can be arbitrary subalgebras of the moving
windows. The transport also allows a fixed reflection, so that the
same estimate covers the two signs of a rectangular comparison.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge PulseWord.Algebra Sweep Set Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {L m : ℝ} {U : VonNeumannAlgebra H}
    {ι : Type*} {l : Filter ι} {e : ι → ℝ} {X Y : ι → VonNeumannAlgebra H}

theorem ThinControl.tendsto_motion (h : ThinControl Ω M)
    (v : Vacuum Ω) (hp : PlanarLocal M) (hm : 0 < m) (hl : 2*m < L)
    (he : Tendsto e l (𝓝[>] (0:ℝ)))
    (u : ι → Motion H) (hv : ∀ i, u i Ω = Ω)
    (hu : ∀ i, conjugate (u i) (M (above 0)).commutant = U)
    (hX : ∀ᶠ i in l, X i ≤ conjugate (u i) (M (shallowWindow L m (e i))))
    (hY : ∀ᶠ i in l, Y i ≤ conjugate (u i) (M (outerWindow L m (e i)))) :
    Tendsto (fun i => chargeAt Ω U (join U (X i)) (Y i)) l (𝓝 0) := by
  obtain ⟨_,_,d⟩ := h
  have h₁ := hX.mono fun i hi =>
    (conjugate_mono (u i)⁻¹ hi).trans_eq (conjugate_inv _ _)
  have h₂ := hY.mono fun i hi =>
    (conjugate_mono (u i)⁻¹ hi).trans_eq (conjugate_inv _ _)
  refine ((d hm hl).tendsto v hp he h₁ h₂).congr' (Eventually.of_forall ?_)
  intro i
  have hc (A : VonNeumannAlgebra H) : conjugate (u i) (conjugate (u i)⁻¹ A) = A := by
    rw [← conjugate_mul,mul_inv_cancel,conjugate_one]
  rw [← chargeAt_fixed (u i) v.unit (hv i),conjugate_join,hu,hc,hc]

theorem tendsto_reflected_pair (hΩ : ‖Ω‖ = 1) (J : Conjugation H) (hv : J.act Ω = Ω)
    (h : Tendsto (fun i => chargeAt Ω (J.image U) (join (J.image U) (J.image (X i)))
      (J.image (Y i))) l (𝓝 0)) :
    Tendsto (fun i => chargeAt Ω U (join U (X i)) (Y i)) l (𝓝 0) := by
  refine h.congr' (Eventually.of_forall ?_)
  intro i
  simpa only [J.image_join,hv] using J.charge_eq hΩ U (join U (X i)) (Y i)

end UniqueCFT.Entropy.Pulse
end
