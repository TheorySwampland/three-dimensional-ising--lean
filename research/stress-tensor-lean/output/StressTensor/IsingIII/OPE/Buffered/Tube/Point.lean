module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Joint
public import UniqueCFT.Conformal.Tube.Boundary
public import OSReconstruction.Wightman.Reconstruction.WickRotation.RToEForwardTube

/-! Joint vacuum words in the forward tube. The single-cut identity
is obtained by factoring the exponential on the physical spectrum.
Both sides therefore use exactly the same test on that spectrum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube

theorem cone (n : ℕ) : IsCone (ForwardConeFlat 2 n) :=
  fun y hy t ht => forwardConeFlat_isCone 2 n t ht y hy

theorem flatten_mem {z : Position n} (hz : z ∈ forwardTube 2 n) :
    flattenCLEquiv n (2+1) z ∈ SCV.TubeDomain (ForwardConeFlat 2 n) := by
  rw [← forwardTube_flatten_eq_tubeDomain]
  rw [IsingI.forwardTube_eq] at hz
  exact ⟨z,hz,rfl⟩

/-- A Schwartz representative of the exponential on the dual cone. -/
def packet (z : Position n) : SchwartzMap (Momentum n) ℂ :=
  multiDimPsiZExt (ForwardConeFlat 2 n) (forwardConeFlat_isOpen 2 n)
    (forwardConeFlat_convex 2 n) (cone n) (rToEForwardConeFlat_salient n)
    (flattenCLEquiv n (2+1) z)

theorem packet_apply {z : Position n} (hz : z ∈ forwardTube 2 n)
    {p : Momentum n} (hp : p ∈ DualConeFlat (ForwardConeFlat 2 n)) :
    packet z p = Complex.exp (Complex.I * ∑ i, flattenCLEquiv n (2+1) z i * (p i : ℂ)) :=
  multiDimPsiZExt_apply_of_mem_dualCone _ _ _ _ _ _ (flatten_mem hz) hp

/-- Evaluation of a spacetime distribution inside the absolute forward tube. -/
def point (V : Test 2 n →L[ℂ] H) (z : Position n) : H :=
  V (test n (packet z))

theorem point_eq_value (V : Test 2 n →L[ℂ] H) (z : Position n) :
    point V z = value (ForwardConeFlat 2 n) (forwardConeFlat_isOpen 2 n)
      (forwardConeFlat_convex 2 n) (cone n) (rToEForwardConeFlat_salient n)
      (V.comp (test n)) (flattenCLEquiv n (2+1) z) := rfl

theorem point_differentiableOn [CompleteSpace H] (V : Test 2 n →L[ℂ] H) :
    DifferentiableOn ℂ (point V) (forwardTube 2 n) :=
  (value_differentiableOn _ (forwardConeFlat_isOpen 2 n) (forwardConeFlat_convex 2 n)
    (cone n) (rToEForwardConeFlat_salient n) (V.comp (test n))).comp
    (flattenCLEquiv n (2+1)).differentiable.differentiableOn (fun _ hz => flatten_mem hz)

/-- A complex translation is allowed whenever the translated joined
word lies in the absolute tube. Total momentum vanishes on its spectrum. -/
theorem point_inner {V : Test 2 n →L[ℂ] H} {U : Test 2 m →L[ℂ] H}
    {D : Test 2 (n+m) →L[ℂ] ℂ}
    (hg : ∀ F G, ⟪V F,U G⟫_ℂ = D (F.conjTensorProduct G))
    (hs : HasFourierSupportIn (section43WightmanSpectralRegion 2 (n+m))
      (osiiCanonicalFrequencyDistribution D))
    {z : Position n} {w : Position m} {c : Fin 3 → ℂ}
    (hz : z ∈ forwardTube 2 n) (hw : w ∈ forwardTube 2 m)
    (hc : splice z w c ∈ forwardTube 2 (n+m)) :
    ⟪point V z, point U w⟫_ℂ = point D (splice z w c) := by
  rw [point, point, hg, ← productTest_apply_distribution]
  change _ = osiiCanonicalFrequencyDistribution D (packet _)
  apply hasFourierSupportIn_eqOn hs
  intro p hp
  obtain ⟨hl,hr⟩ := split_spectrum (n := n) (m := m) hp
  rw [productTest_apply, packet_apply hz hl, packet_apply hw hr,
    packet_apply hc hp.1, phase_splice z w c hp]

variable [CompleteSpace H] {Label : Type*} {J : JointField 2 H Label}
    {W : JointDistribution 2 Label} (hJ : J.IsRegular) (hW : J.Represents W)

/-- Joint-field cut formula for arbitrary ordered lists, including empty ones. -/
theorem joint_point_inner (hs : JointSpectralSupport W) (l : Fin n → Label) (k : Fin m → Label)
    {z : Position n} {w : Position m} {c : Fin 3 → ℂ}
    (hz : z ∈ forwardTube 2 n) (hw : w ∈ forwardTube 2 m)
    (hc : splice z w c ∈ forwardTube 2 (n+m)) :
    ⟪point (distribution hJ hW l) z, point (distribution hJ hW k) w⟫_ℂ =
      point (W (n+m) (pairLabels J l k)) (splice z w c) :=
  point_inner (distribution_gram hJ hW l k) (joint_spectrum hs _ _) hz hw hc

#check @point_differentiableOn
#print axioms point_differentiableOn
#check @point_inner
#print axioms point_inner
#check @joint_point_inner
#print axioms joint_point_inner

end StressTensor.IsingIII.OPE.Buffered.Tube
end
