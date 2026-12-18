module

public import StressTensor.Ward.SpinSum
public import StressTensor.Ward.Quadratic.Assembly

/-! Finite error estimate with the exact lattice geometry. Its three
summands will have different limits. The last one is a sum of signed
odd magnetic readings, each still paired with the exterior spins. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (physicalBox TestBound enclosure coarseSide coarseCutoff coarse affineCut)
open StressTensor.Affine (strength spinLaw)
open StressTensor.Affine.Locality (RawShrink)
open UniqueCFT.Observation (L2Bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

variable {ν : CriticalState} {s m : ℕ} {a R M N B C F G K h ω : ℝ}
    {z : ℝ → NormalizationFactor} {H : Point 2 → Tensor} {f : Fin m → RealTest}

theorem finite_comparison (hw : TestBound H f R K)
    (ha : 0 < a) (hs : 0 < s) (hM : 1 ≤ M)
    (hside : s = coarseSide h a⁻¹) (hcut : M = coarseCutoff ω h)
    (ht : a*enclosure s M ≤ 1)
    (hb : ∀ A : Tensor, (∀ i j, |A i j| ≤ K) → RawShrink ν A s 1 1 N B)
    (hu : ∀ x ∈ physicalBox R a,
      L2Bound (spinLaw ν (translate x (Affine.domain s M)))
        (Affine.noisyCell ν s M x (H (latticePoint a x))) F)
    (hp : L2Bound (spinLaw ν (physicalBox (2*R) a))
      (probes (physicalBox (2*R) a) (strength ν s) (weights z a f)) G)
    (he : Envelope ν (physicalBox (2*R) a) s (m+1) a (ceiling a (z a) K) C) :
    let D := physicalBox (2*R) a
    let T := physicalBox R a
    |grid ν z f (2*R) (physical H) h a - affineCut ν z (coarse ν ω h) H f 0 a| ≤
      (s:ℝ)^(-3:ℝ) * T.card * (B * G * M^(-N)) +
      ((s:ℝ)^(-3:ℝ) * T.card * (crowded m F C * ((a*enclosure s M)^(9/4:ℝ))^2) +
      (s:ℝ)^(-3:ℝ) * ∑ x ∈ T, ∑ i, |solo ν D (translate x (Affine.domain s M)) s x
        (H (latticePoint a x)) (weights z a f) (enclosure s M) i|) := by
  intro D T
  have hR := hw.radius
  have hR' : 1 ≤ 2*R := by linarith
  have hT : T ⊆ D := by
    intro x hx
    exact Contact.mem_physicalBox ha
      ((Contact.norm_physicalBox ha (zero_le_one.trans hR) hx).trans (by linarith))
  have hh : a*s ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (enclosure_ge s hM)) ha.le).trans ht
  have ht' := hw.tensor_off ha
  have hx := uncut_eq ν z ω h (Quadratic.covers hw a ha) ht'
  dsimp only at hx
  rw [← hside,← hcut] at hx
  rw [grid,← hside,hx,averaged_eq ν z a f hs (offsets_inside hR' ha hh) hT _
    (fun x hh => physical_off (ht' x hh)),centeredSum]
  apply sum_error (by positivity)
  intro x hxt
  exact center_error hs hM (enclosed hR ha ht x hxt) (enclosure_fits hR ha ht)
    (inner_observation hR ha hxt) ht (hb _ (hw.tensor _)) (hu _ hxt) hp he
    (fun i y _ => mesh_bound ha z hw.magnetic i y)

end StressTensor.Ward
end
