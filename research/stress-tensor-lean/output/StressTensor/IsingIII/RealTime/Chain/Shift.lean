module

public import StressTensor.IsingIII.RealTime.Chain.Boundary
public import StressTensor.IsingIII.RealTime.Word.Translation
public import StressTensor.IsingIII.RealTime.Oscillation.Field.Actual

/-! Real displacements at the magnetic tube boundary. Relative positions
shift the individual tests. The first translation disappears between
vacuum vectors and the displacement after the last test is unrestricted
in the closed tube. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped Topology SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) {p : NormalizationTest} (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p)
    {n : ℕ}

theorem magnetic_vector_translate (f : Fin (n+1) → RealTest) (q : Config 2 (n+1))
    {z : Fin (n+1) → Tube.PointC} (hz : ∀ i, z i ∈ Tube.closed)
    (hg : ∀ i : Fin (n+1), ∀ hi : i.val+1 < n+1,
      z i = Tube.realPoint (q ⟨i.val+1, hi⟩ - q i)) :
    GNS.translation R (q 0) (Word.vector (fun _ => magneticMatrix h ha M)
      (fun i => complexify (f i)) z) =
      GNS.vector R (List.ofFn fun i => GNS.shift (q i) (f i)) := by
  rw [Word.translate_vector _ _ q (w := 0) (fun _ => magneticMatrix_spatial h ha M)
    hz (fun _ => Tube.closed_zero) (fun i hi => by rw [hg i hi, Pi.zero_apply, add_zero])]
  simp_rw [← Oscillation.complexify_shift]
  exact magnetic_vector_zero h ha M _

theorem magnetic_scalar_translate (f : Fin n → 𝓢(Point 2, ℂ)) (q : Config 2 n)
    {z : Fin n → Tube.PointC} (hz : ∀ i, z i ∈ Tube.closed)
    (hg : ∀ i : Fin n, ∀ hi : i.val+1 < n, z i = Tube.realPoint (q ⟨i.val+1, hi⟩ - q i)) :
    Word.scalar (fun _ => magneticMatrix h ha M) f z =
      R.W n (SchwartzMap.productTensor fun i => (f i).compSubConstCLM ℂ (q i)) := by
  rw [Word.translate_scalar _ _ q (w := 0) (fun _ => magneticMatrix_spatial h ha M)
    hz (fun _ => Tube.closed_zero) (fun i hi => by rw [hg i hi, Pi.zero_apply, add_zero])]
  exact magnetic_scalar_zero h ha M _

theorem magnetic_scalar_shift (f : Fin n → 𝓢(Point 2, ℂ)) (q : Config 2 (n+1)) :
    Word.scalar (fun _ => magneticMatrix h ha M) f
      (fun i => Tube.realPoint (q i.succ - q i.castSucc)) =
      R.W n (SchwartzMap.productTensor fun i => (f i).compSubConstCLM ℂ (q i.castSucc)) :=
  magnetic_scalar_translate h ha M f (fun i => q i.castSucc)
    (fun _ => Tube.real_closed _) (fun _ _ => rfl)

/-- Joint limits of the tests and of the complex displacements, with
all letters evaluated in the same original Wightman family. -/
theorem magnetic_boundary {ι : Type*} {l : Filter ι} (q : Config 2 (n+1))
    {u : ι → Fin n → 𝓢(Point 2, ℂ)} {f : Fin n → 𝓢(Point 2, ℂ)}
    {w : ι → Fin n → Tube.PointC} (hu : Tendsto u l (𝓝 f))
    (hw : Tendsto w l (𝓝 (fun i => Tube.realPoint (q i.succ - q i.castSucc))))
    (hc : ∀ᶠ t in l, ∀ i, w t i ∈ Tube.closed) :
    Tendsto (fun t => Word.scalar (fun _ => magneticMatrix h ha M) (u t) (w t)) l
      (𝓝 (R.W n (SchwartzMap.productTensor fun i => (f i).compSubConstCLM ℂ (q i.castSucc)))) := by
  rw [← magnetic_scalar_shift h ha M f q]
  exact Word.joint_scalar _ (fun _ => Tube.real_closed _) hu hw hc

end StressTensor.IsingIII.RealTime.Chain
end
