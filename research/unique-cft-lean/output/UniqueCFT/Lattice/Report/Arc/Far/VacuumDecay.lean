module

public import UniqueCFT.Lattice.Report.Arc.Far.VacuumPower
public import UniqueCFT.Lattice.Report.Arc.Far.Vacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keeping the excess over the fourth power gives a moment of
the spatial radius in addition to absolute convergence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Rigidity.Profile Radial Resampling
open scoped TensorProduct Classical

set_option synthInstance.maxSize 4096

variable {B Y V W : Type} [CommRing B] [Algebra ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {a e : ℝ} {n p : ℕ}
    {ℓ : Local B Y →ₗ[B] B} {J : V →ₗ[ℝ] Local B Y} {U : W →ₗ[ℝ] Local B Y}

theorem vacuum_four (l : B →ₗ[ℝ] ℝ) (ha : 1 < a) (he : 3 ≤ e)
    (hA : PowerEstimate n p a A) (hE : PowerEstimate n p e E)
    (h : Scheme n (Rigidity.Profile.radial (Fin 3)) (coupling A E (ContinuousLinearEquiv.refl ℝ ℝ))
      (Profile.table (meanToMark ℓ) (markToMean l) J U)) (x : V) (y : W) :
    Beyond 4 (fun z : Site => l (ℓ (prod B Y (J x) (shiftA B Y z (U y))))) := by
  let P : (V →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ y).comp (ContinuousLinearMap.apply ℝ (W →L[ℝ] ℝ) x)
  obtain ⟨K,hK,hk⟩ := Profile.far h hA hE (vacuum_power n p)
    (s := (4+a+e)/2) (by linarith) (by linarith) P
  refine ⟨(4+a+e)/2,by linarith,K,hK,fun z hz => ?_⟩
  have hh := hk z hz
  change ‖Profile.table (meanToMark ℓ) (markToMean l) J U z x y‖ ≤ _ at hh
  rwa [Profile.table_apply,markToMean_apply] at hh

theorem Beyond.weight {F : Site → ℝ} (h : Beyond 4 F) :
    Beyond 3 (fun z => ‖realPoint z‖ * F z) := by
  obtain ⟨s,hs,C,hC,hf⟩ := h
  refine ⟨s-1,by linarith,C,hC,fun z hz => ?_⟩
  have hp := zero_lt_one.trans_le hz
  rw [norm_mul,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left (hf z hz) hp.le).trans_eq ?_
  rw [show -(s-1) = -s+1 by ring,Real.rpow_add_one hp.ne',mul_comm,mul_assoc]

variable [FiniteDimensional ℝ B] [Fintype Y] {b : Null.Base B} {w : Weight} {u : Y}
    {q : B ⊗[ℝ] Space Y} {R : Module.End B (Local B Y)} {φ ψ : Y → Y}
    {H : ℝ → Type} [∀ e, AddCommGroup (H e)] [∀ e, Module B (H e)]
    {L : ∀ e, Local B Y →ₗ[B] H e} {M : ∀ e, H e →ₗ[B] Local B Y}
    {Z : Local B Y}

theorem Spectrum.vacuum (h : Spectrum b w u q L M)
    (hℓ : StationaryLaw b w u q R φ ψ ℓ) (hφ : Function.Involutive φ)
    (hq : RegularEnergy w u q) (hv : ScalarDensity ℓ φ ψ Z)
    (hz : ∀ X, (tableSpin φ).baseChange B X = X → ℓ X = 0 → ∀ e ≤ 1, L e X = 0)
    (hV : ∀ e < 3, L e Z = 0)
    (hp : ∀ (l : B →ₗ[ℝ] ℝ), ∀ e > 1, ∀ d ≥ 3, ∀ x y,
      Beyond 4 (fun z : Site => l (ℓ (prod B Y (M e x) (shiftA B Y z (M d y))))))
    (J : Local B Y) (l : B →ₗ[ℝ] ℝ) :
    Beyond 4 (fun z : Site => l (ℓ (prod B Y J (shiftA B Y z Z)))) := by
  obtain ⟨X,hX,h₀,he⟩ := centered_test hℓ hφ hv J
  have hm : ∀ F ∈ extended b w u q, meanToMark ℓ F = 0 := by
    intro F hF
    simp [meanToMark,hℓ.kill F hF]
  have hu (A W : Local B Y) :
      sample (meanToMark ℓ) (markToMean l) A W =
        fun z => l (ℓ (prod B Y A (shiftA B Y z W))) := by
    funext z
    rw [sample,pairAt,markToMean_apply]
  have hs := h.double hℓ.meanContinuous.scalar hm hq (markToMean l) (hz X hX h₀) hV
    (r := 4) (fun e he d hd x y => by rw [hu]; exact hp l e he d hd x y)
  rw [hu] at hs
  simp_rw [he] at hs
  exact hs

end UniqueCFT.Report.Arc.Far
end
