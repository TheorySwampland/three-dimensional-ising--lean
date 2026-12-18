module

public import StressTensor.Ward.Deviation

/-! Exactly one local leg. After canceling the spin-only reading, the
survivor is the cell paired with the genuine detector noise in that leg.
All other factors are ordinary spin readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine (noisy strength)
open StressTensor.Contact (reading reading_local)
open UniqueCFT.Mixing (SpinLocal)
open scoped RealInnerProductSpace

variable {D E : Finset Site} {m s : ℕ} (ν : CriticalState) (hd : E ⊆ D)
  (hs : 0 < s) (o : Site) (A : Tensor)

theorem magnetic_local (D : Finset Site) (v : Fin m → Site → ℝ) :
    SpinLocal D (magnetic D v) := Contact.local_product fun _ _ => reading_local _ _

include hd hs

theorem lone_integral (w : Site → ℝ) (hw : ∀ x ∈ D, x ∉ E → w x = 0)
    (σ : SpinConfiguration) :
    (∫ u, noisy ν E s o A σ u *
      ⟪detector E (strength ν s) w, u.1 + Affine.rawSignal E (strength ν s) σ⟫ ∂noise E) =
      noiseLeg ν E s o A w σ + Affine.anchored ν E s o A σ * reading D w σ := by
  have he : reading E w σ = reading D w σ := by
    exact Finset.sum_subset hd (fun x hx he => by rw [hw x hx he,zero_mul])
  have hb (x : Site) (_ : x ∈ E) : strength ν s x ≠ 0 :=
    (Affine.strength_pos ν s hs x).ne'
  have hU : Integrable (noisy ν E s o A σ) (noise E) :=
    (fluctuation_memLp _ _ _ _ _ _ _ _).integrable (by norm_num)
  have hu : (∫ u, noisy ν E s o A σ u ∂noise E) = Affine.anchored ν E s o A σ :=
    fluctuation_mean _ _ _ _ _ _ _ _
  simp only [inner_add_right, detector_inner E _ w hb, he, mul_add]
  rw [integral_add (noiseLeg_integrable ν E s o A w σ) (hU.mul_const _),
    integral_mul_const,hu]
  rfl

theorem deviation_lone (v : Fin m → Site → ℝ) (i : Fin m)
    (hi : ∀ x ∈ D, x ∉ E → v i x = 0) (hv : ∀ j, j ≠ i → ∀ x ∈ E, v j x = 0) :
    deviation ν hd s o A v =
      ∫ σ, noiseLeg ν E s o A (v i) σ *
        (∏ j ∈ Finset.univ.erase i, reading D (v j) σ) ∂ν.val.toMeasure := by
  have hP : SpinLocal D (fun σ => ∏ j ∈ Finset.univ.erase i, reading D (v j) σ) :=
    Contact.local_product fun j _ => reading_local _ _
  have h₁ := ((noiseLeg_local ν E s o A (v i)).product hP).integrable ν.val
  have h₂ := ((Affine.anchored_local ν E s o A).product (magnetic_local D v)).integrable ν.val
  rw [deviation_eq ν hd s o A hs, sub_eq_iff_eq_add, ← integral_add h₁ h₂]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let U := noisy ν E s o A σ
  have hm : Measurable U := fluctuation_measurable _ _ _ _ _ _ _ _
  have he := peel_noise hd U hm v i hi hv (strength ν s)
    (fun x _ => (Affine.strength_pos ν s hs x).ne') σ
  refine he.trans ?_
  unfold U
  rw [lone_integral ν hd hs o A _ hi σ,add_mul]
  dsimp only [magnetic]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => reading D (v j) σ)
    (Finset.mem_univ i), mul_assoc]

end StressTensor.Ward
end
