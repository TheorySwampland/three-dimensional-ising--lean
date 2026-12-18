module

public import StressTensor.Ward.Peel
public import StressTensor.Affine.Restriction
public import StressTensor.Local.Update
public import StressTensor.Mirror.Noise.Leg

/-! Subtract the conditional noise mean of the anchored cell. This
removes precisely its entire spin-only reading, with no loss from the
zeroth or first magnetic moments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine (CouplingSpace spinLaw noisy strength)
open UniqueCFT.Observation (L2Bound noiseMean)

variable {D E : Finset Site} {m : ℕ}

def lifted (ν : CriticalState) (hd : E ⊆ D) (s : ℕ) (o : Site) (A : Tensor)
    : CouplingSpace D → ℝ := Affine.centered ν E (strength ν s) (Affine.velocity A o) 0
      (Affine.label E s o) (Affine.origin E s o) ∘ Affine.restrictPair hd

def centeredNoise (ν : CriticalState) (hd : E ⊆ D) (s : ℕ) (o : Site) (A : Tensor)
    (p : CouplingSpace D) := lifted ν hd s o A p - Affine.anchored ν E s o A p.1

def deviation (ν : CriticalState) (hd : E ⊆ D) (s : ℕ) (o : Site) (A : Tensor)
    (v : Fin m → Site → ℝ) :=
  ∫ p, centeredNoise ν hd s o A p * probes D (strength ν s) v p ∂spinLaw ν D

variable (ν : CriticalState) (hd : E ⊆ D) (s : ℕ) (o : Site) (A : Tensor)

theorem lifted_memLp : MemLp (lifted ν hd s o A) 2 (spinLaw ν D) :=
  (Affine.centered_lp ν E (strength ν s) (Affine.velocity A o) 0 (Affine.label E s o)
    (Affine.origin E s o)).comp_measurePreserving (Affine.restrictPair_preserving hd ν)

theorem spin_memLp : MemLp (fun p : CouplingSpace D => Affine.anchored ν E s o A p.1)
    2 (spinLaw ν D) :=
  ((Affine.anchored_local ν E s o A).memLp_two ν.val).comp_measurePreserving measurePreserving_fst

theorem centeredNoise_memLp : MemLp (centeredNoise ν hd s o A) 2 (spinLaw ν D) :=
  (lifted_memLp ν hd s o A).sub (spin_memLp ν s o A)

theorem centeredNoise_bound {B : ℝ}
    (hu : L2Bound (spinLaw ν E) (fun p => noisy ν E s o A p.1 p.2) B) :
    L2Bound (spinLaw ν D) (centeredNoise ν hd s o A) (B+B) := by
  have he : noiseMean (noise E) (fun p : CouplingSpace E => noisy ν E s o A p.1 p.2) =
      Affine.anchored ν E s o A := funext fun _ => fluctuation_mean _ _ _ _ _ _ _ _
  have hv := Affine.noiseMean_bound (μ := ν.val.toMeasure) (Γ := noise E) hu
  rw [he] at hv
  exact (hu.comp (Affine.restrictPair_preserving hd ν)).sub (hv.comp measurePreserving_fst)

theorem anchored_integral (v : Fin m → Site → ℝ) :
    anchored ν hd s o (affine o A) v =
      ∫ p, lifted ν hd s o A p * probes D (strength ν s) v p ∂spinLaw ν D :=
  (integral_prod _ ((lifted_memLp ν hd s o A).integrable_mul
    (probes_l2 ν D (strength ν s) v))).symm

theorem deviation_eq (hs : 0 < s) (v : Fin m → Site → ℝ) :
    deviation ν hd s o A v = anchored ν hd s o (affine o A) v -
      ∫ σ, Affine.anchored ν E s o A σ * magnetic D v σ ∂ν.val.toMeasure := by
  let Q := probes D (strength ν s) v
  let J (p : CouplingSpace D) := Affine.anchored ν E s o A p.1
  have hq := probes_l2 ν D (strength ν s) v
  have h₁ : Integrable (fun p => lifted ν hd s o A p * Q p) (spinLaw ν D) :=
    (lifted_memLp ν hd s o A).integrable_mul hq
  have h₂ : Integrable (fun p => J p * Q p) (spinLaw ν D) := (spin_memLp ν s o A).integrable_mul hq
  rw [deviation,anchored_integral]
  simp only [centeredNoise,sub_mul]
  rw [integral_sub h₁ h₂]
  congr 1
  unfold spinLaw
  rw [integral_prod _ h₂,← probes_mean (b := strength ν s)
    (fun x _ => (Affine.strength_pos ν s hs x).ne') v]
  exact integral_congr_ae (.of_forall fun σ => integral_const_mul (μ := noise D)
    (Affine.anchored ν E s o A σ) (fun w => Q (σ,w)))

theorem deviation_exterior (hs : 0 < s) (v : Fin m → Site → ℝ) (hv : ∀ j x, x ∈ E → v j x = 0) :
    deviation ν hd s o A v = 0 := by
  rw [deviation_eq ν hd s o A hs, anchored, truncated_exterior _ _ _ _ _ _ _
    (fun x _ => (Affine.strength_pos ν s hs x).ne') hv]
  exact sub_self _

theorem deviation_difference (v w : Fin m → Site → ℝ) :
    deviation ν hd s o A v - deviation ν hd s o A w =
      ∑ i, deviation ν hd s o A (changed v w i) := by
  let U := centeredNoise ν hd s o A
  let Q := probes D (strength ν s) (m := m)
  have hi (t : Fin m → Site → ℝ) :
      Integrable (fun p => U p * Q t p) (spinLaw ν D) :=
    (centeredNoise_memLp ν hd s o A).integrable_mul (probes_l2 ν D _ t)
  unfold deviation
  rw [← integral_sub (hi v) (hi w),← integral_finsetSum _ (fun i _ => hi (changed v w i))]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [Q,probes,← mul_sub,observed_difference,Finset.mul_sum]

end StressTensor.Ward
end
