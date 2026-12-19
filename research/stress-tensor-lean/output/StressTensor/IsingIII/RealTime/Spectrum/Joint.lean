module

public import StressTensor.IsingIII.RealTime.Spectrum.Orbit
public import StressTensor.IsingIII.RealTime.Spectrum.Cone.Support
public import StressTensor.IsingIII.RealTime.Joint.Field
public import OSReconstruction.Wightman.SpectralEquivalence

/-! Spectral support for all mixed words. Diagonal translation
invariance removes the first point. Translation of a suffix is then
exactly translation in one reduced variable. The corresponding
negative-frequency test vanishes by positivity of the original
magnetic translation representation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Spectrum

open Filter MeasureTheory FourierTransform
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped FourierTransform InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

theorem invariant (P : Fin n → PointMatrix R) (hP : ∀ j, (P j).Spatial)
    (a : Point 2) (F G : Test 2 n) (he : ∀ x, G x = F (fun j => x j + a)) :
    Word.realDistribution P F = Word.realDistribution P G := by
  have ht : G = F.compSubConstCLM ℂ (fun _ => -a) := by
    ext x
    rw [he, SchwartzMap.compSubConstCLM_apply]
    congr 1
    funext j
    exact (sub_neg_eq_add (x j) a).symm
  have hd := Word.distribution_translate P (fun _ => -a) hP
    (z := 0) (w := 0) (fun _ => Tube.closed_zero) (fun _ => Tube.closed_zero)
    (fun _ _ => by ext j; simp [Tube.realPoint])
  rw [ht]
  exact DFunLike.congr_fun hd F

theorem tail_slot (i : Fin n) (a : Point 2) (j : Fin (n+1)) (hj : j.val+1 < n+1) :
    slot i.castSucc a j = Tube.realPoint
      (GNS.tailShift (n := n+1) (i.val+1) a ⟨j.val+1,hj⟩ - GNS.tailShift (i.val+1) a j) +
      (0 : Fin (n+1) → Tube.PointC) j := by
  rw [slot,Pi.zero_apply,add_zero]
  rcases lt_trichotomy j.val i.val with h | h | h
  · have hn : j ≠ i.castSucc := fun he => h.ne (congrArg Fin.val he)
    simp only [GNS.tailShift, hn, ite_false, Nat.succ_lt_succ h,
      h.trans (Nat.lt_succ_self _), ite_true, sub_self]
    ext k
    simp [Tube.realPoint]
  · have he : j = i.castSucc := Fin.ext h
    simp [GNS.tailShift, he]
  · have hn : j ≠ i.castSucc := fun he => h.ne (congrArg Fin.val he).symm
    have h₀ : ¬ j.val < i.val+1 := Nat.not_lt.mpr h
    have h₁ : ¬ j.val+1 < i.val+1 := Nat.not_lt.mpr (Nat.le_succ_of_le h)
    simp only [GNS.tailShift, hn, ite_false, h₀, h₁, sub_self]
    ext k
    simp [Tube.realPoint]

variable (P : Fin (n+1) → PointMatrix R) (hP : ∀ j, (P j).Spatial)
    (hH : ∀ j, (P j).Hermitian)

include hP

theorem suffix (i : Fin n) (e : Point 2) (t : ℝ) (G : Test 2 (n+1)) :
    orbit P i.castSucc e t G = Word.realDistribution P
      (G.compSubConstCLM ℂ (GNS.tailShift (i.val+1) (t • e))) := by
  have hd := Word.distribution_translate P (GNS.tailShift (i.val+1) (t • e)) hP
    (w := 0) (slot_closed i.castSucc (t • e)) (fun _ => Tube.closed_zero)
    (tail_slot i (t • e))
  exact DFunLike.congr_fun hd G

theorem factor :
    ∃ w : Test 2 n →L[ℂ] ℂ, ∀ G : Test 2 (n+1),
      Word.realDistribution P G = w (diffVarReduction 2 n G) :=
  exists_diffVar_distribution_fixed 2 n (Word.realDistribution P).continuous
    ⟨map_add _,map_smul _⟩ (invariant P hP)

include hH

theorem negative (w : Test 2 n →L[ℂ] ℂ)
    (hw : ∀ G : Test 2 (n+1), Word.realDistribution P G = w (diffVarReduction 2 n G)) :
    Cone.Negative w := by
  intro i e he f hf g
  let G := sectionOf 2 n (normalizedBasepointBump 2) g
  have hG : diffVarReduction 2 n G = g :=
    diffVarReduction_sectionOf 2 n _ (integral_normalizedBasepointBump 2) g
  have hshift (t : ℝ) : diffVarReduction 2 n
      (G.compSubConstCLM ℂ (GNS.tailShift (i.val+1) (t • e))) =
      g.compSubConstCLM ℂ (t • jump i e) := by
    apply SchwartzMap.ext
    intro ξ
    have hj : jump i (t • e) = t • jump i e := by
      funext j
      by_cases h : j = i <;> simp [jump,h]
    change integrateBasepoint (G.compSubConstCLM ℝ (GNS.tailShift (i.val+1) (t • e))) ξ = _
    rw [integrateBasepoint_shift, hj, SchwartzMap.compSubConstCLM_apply]
    exact DFunLike.congr_fun hG _
  have ht := orbit_negative P i.castSucc e hH he f hf G
  simpa only [suffix P hP, hw, hshift] using ht

theorem support :
    ∃ w : Test 2 n →L[ℂ] ℂ,
      (∀ F : Test 2 (n+1), ∃ g : Test 2 n,
        (∀ ξ, g ξ = integrateBasepoint F ξ) ∧ Word.realDistribution P F = w g) ∧
      (∀ φ : Test 2 n, (∀ p, φ p ≠ 0 → ∃ i, p i ∉ closedFutureCone 2) →
        w (fourierTest φ) = 0) := by
  obtain ⟨w,hw⟩ := factor P hP
  exact ⟨w,fun F => ⟨_,fun _ => rfl,hw F⟩,Cone.reduced_support w (negative P hP hH w hw)⟩

end StressTensor.IsingIII.RealTime.Spectrum

namespace StressTensor.IsingIII.RealTime

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT UniqueCFT.GNS.Spectrum
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) {n : ℕ}

/-- The same tests and the same field matrices at every arity. -/
def wightman : JointDistribution 2 Label :=
  fun _ l => Word.realDistribution fun i => D.letter M (l i)

theorem joint_represents : (D.joint M).Represents (D.wightman M) := by
  intro n l f g hg
  have he : g = SchwartzMap.productTensor f := by
    ext x
    rw [hg,SchwartzMap.productTensor_apply]
  rw [he,wightman, Word.realDistribution_product, D.joint_word]
  rfl

theorem joint_spectral : JointSpectralSupport (D.wightman M) :=
  fun _ l => Spectrum.support (fun i => D.letter M (l i))
    (fun _ => D.letter_spatial M _) (fun _ => D.letter_hermitian M _)

theorem wightman_magnetic (n : ℕ) :
    ⇑(D.wightman M n (fun _ => none)) = R.W n :=
  Word.magnetic_realDistribution h ha M n

theorem wightman_translate (l : Fin n → Label) (a : Point 2) (F G : Test 2 n)
    (he : ∀ x, G x = F (fun j => x j + a)) :
    D.wightman M n l F = D.wightman M n l G :=
  Spectrum.invariant _ (fun _ => D.letter_spatial M _) a F G he

end Source
end StressTensor.IsingIII.RealTime
end
