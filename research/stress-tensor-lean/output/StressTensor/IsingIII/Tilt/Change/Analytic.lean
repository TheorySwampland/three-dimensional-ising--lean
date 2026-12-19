module

public import StressTensor.IsingIII.Tilt.Branch.Seed
public import StressTensor.IsingIII.Tilt.Continue.Disk
public import StressTensor.IsingIII.Tilt.Germ.Main
public import StressTensor.IsingIII.Tilt.Reading.Main

/-! At one strictly ordered configuration the real boost laws continue
jointly in angle and positions. For each such angle, real analyticity
on the connected separated configuration space removes the original
neighborhood restriction on the positions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open OPE.Buffered.Tube (point branchValue chamber Compatible chamber_open chamber_convex
  chamber_wick branchValue_holomorphic reorder_differentiable)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (ExtendsStress IsContinuation SeparatedKernel)
variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {W : JointDistribution 2 Λ} {n : ℕ} {l : Fin n → Λ}
    {v : Circle}
variable {K : SeparatedKernel Λ} {U : ℝ → H ≃ₗᵢ[ℂ] H} {s : Fin n → Channel Λ}

theorem Action.strict (ha : Action J v U l s) (hr : J.Represents W)
    (hs : JointSpectralSupport W) (hp : ∀ t, J.Preserves (U t)) (hK : IsContinuation W K)
    {X : Config 2 n} (hx : ∀ i, 0 < X i 0) (hm : StrictMono (fun i => X i 0)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ Y in 𝓝 X,
      K n l Y = evaluate s ((t : ℂ) * Complex.I) (fun k => K n k (rotate v t ∘ Y)) := by
  have hZ : wickRotate X ∈ forwardTube 2 n :=
    chamber_wick (π := Equiv.refl (Fin n)) hx hm
  obtain ⟨r, hr₀, hg⟩ := shifted_analytic W s v
  have he := continue_disk (UniqueCFT.Tube.isOpen_tube n) (move_continuous v)
    hr₀ hg (ha.real hr hs hp) hZ (by rwa [move_zero])
  have hi : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const Complex.I
  have hc : Continuous (fun t : ℝ => rotate v t ∘ X) :=
    continuous_pi fun i => rotate_continuous v (X i)
  have hv : Tendsto (fun t : ℝ => rotate v t ∘ X) (𝓝 0) (𝓝 X) := by
    have h₀ : rotate v 0 ∘ X = X := funext fun i => rotate_zero v (X i)
    simpa only [h₀] using hc.tendsto 0
  have hX := (open_strict n).mem_nhds (show (∀ i, 0 < X i 0) ∧
    StrictMono (fun i => X i 0) from ⟨hx, hm⟩)
  filter_upwards [hi.eventually he, hv hX] with t ht ht'
  have hR : Continuous (fun Y : Config 2 n => rotate v t ∘ Y) :=
    continuous_pi fun i => (rotate_linear v t).continuous.comp (continuous_apply i)
  have hw : Tendsto (wickRotate : Config 2 n → ComplexConfig 2 n) (𝓝 X) (𝓝 (wickRotate X)) :=
    (UniqueCFT.Tube.wickLinear n).continuous.tendsto X
  filter_upwards [hX, hR.continuousAt.preimage_mem_nhds ((open_strict n).mem_nhds ht'),
    hw.eventually ht] with Y hy hy' hyz
  refine (strict_reading hs hK l hy.1 hy.2).trans (hyz.trans ?_)
  unfold shifted
  rw [vertical]
  exact congrArg (evaluate s ((t : ℂ) * Complex.I))
    (funext fun k => (strict_reading hs hK k hy'.1 hy'.2).symm)

/-- The angle is fixed before choosing any separated configuration. -/
theorem Action.separated (ha : Action J v U l s) (hr : J.Represents W)
    (hs : JointSpectralSupport W) (hp : ∀ t, J.Preserves (U t)) (hK : IsContinuation W K) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ Y : Config 2 n, Function.Injective Y →
      K n l Y = evaluate s ((t : ℂ) * Complex.I) (fun k => K n k (rotate v t ∘ Y)) := by
  obtain ⟨X, hx, hm⟩ := exists_strict n
  have hX : Function.Injective X := fun _ _ he => hm.injective (congrFun he 0)
  filter_upwards [ha.strict hr hs hp hK hx hm] with t ht
  exact germ_rotation hK l (fun (a : ∀ i, Fin (s i).m) i => (s i).k (a i))
    (fun a => ∏ i, (s i).d (a i) ((t : ℂ) * Complex.I)) v t hX ht

end StressTensor.IsingIII.Tilt
end
