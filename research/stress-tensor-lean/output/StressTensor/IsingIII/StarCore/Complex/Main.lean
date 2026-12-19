module

public import StressTensor.IsingIII.StarCore.Complex.Pair
public import StressTensor.IsingIII.StarCore.Magnetic.Main

/-! Complex linear combinations preserve the commutant pairing on the
given domain. Splitting a complex smearing into real and imaginary parts
therefore gives a local magnetic slot without identifying its closure. -/

@[expose] public section
namespace StressTensor.IsingIII.StarCore

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace ComplexConjugate

variable {Label : Type*} {σ : Label} {f g : SchwartzMap (Point 2) ℂ}
    {O : Set (Point 2)}

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E Label} {M : VonNeumannAlgebra E}

theorem LocalSlot.add (hf : LocalSlot J M (σ, f)) (hg : LocalSlot J M (σ, g)) :
    LocalSlot J M (σ, f + g) := by
  refine localSlot_iff_pair.mpr fun ξ η B hB => ?_
  simp only [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left, inner_add_right]
  exact congrArg₂ (· + ·) (localSlot_iff_pair.mp hf ξ η B hB) (localSlot_iff_pair.mp hg ξ η B hB)

theorem LocalSlot.smul (hf : LocalSlot J M (σ, f)) (c : ℂ) :
    LocalSlot J M (σ, c • f) := by
  have hconj : JointField.conjugate (c • f) = conj c • JointField.conjugate f :=
    SchwartzMap.ext fun x => map_mul (starRingEnd ℂ) c (f x)
  refine localSlot_iff_pair.mpr fun ξ η B hB => ?_
  simp only [hconj, map_smul, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_left,
    inner_smul_right]
  exact congrArg (conj c * ·) (localSlot_iff_pair.mp hf ξ η B hB)

/-- Real local slots on the same region suffice for every complex test
supported there. Both projections shrink topological support. -/
theorem complex_slot
    (hr : ∀ u : RealTest, Edge.Supported O u → LocalSlot J M (magneticLetter σ u))
    (hc : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ O) : LocalSlot J M (σ, f) := by
  have hp (L : ℂ →L[ℝ] ℝ) :
      LocalSlot J M (σ, JointField.complexify (SchwartzMap.postcompCLM L f)) := by
    have ht : tsupport ⇑(SchwartzMap.postcompCLM L f) ⊆ tsupport ⇑f :=
      tsupport_comp_subset (map_zero L) f
    exact hr _ ⟨hc.isCompact.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hs⟩
  have he : f = JointField.complexify (SchwartzMap.postcompCLM Complex.reCLM f) +
      Complex.I • JointField.complexify (SchwartzMap.postcompCLM Complex.imCLM f) := by
    apply SchwartzMap.ext
    intro x
    change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  rw [he]
  exact (hp Complex.reCLM).add ((hp Complex.imCLM).smul Complex.I)

end

variable {R : WightmanFamily 2} {J : JointField 2 (GNS.space R) Label}
    {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}

/-- A compact complex magnetic test supplies both the original and the
formal adjoint action in a local relation for the original algebra. -/
theorem complex_magnetic_slot (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular)
    (hm : Magnetic J σ) (hc : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ O) :
    LocalSlot J (Edge.localAlg R O) (σ, f) :=
  complex_slot (fun _ hu => (magnetic_original h hJ hm hu).localSlot hJ) hc hs

end StressTensor.IsingIII.StarCore
