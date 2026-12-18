module

public import StressTensor.Contact.CoarseSlot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reconstruct all bounded values of a variable symmetric trace-free
matrix test at a fixed pair of scales. Both choices of cutoff remain
available at each lattice center. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)
open StressTensor.Unit (Channel diagonalTest faceTest permute)
open StressTensor.Measurement (shear symmetricProbe)
open StressTensor.Agreement
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {F G : Score} {ω h R L M a ε : ℝ} {m n t : ℕ} {w : Fin m → Site → ℝ}
    {A : Tensor} {H : Point 2 → Tensor} {f : Fin m → RealTest}

theorem AtSlot.rotate (hs : AtSlot ν z m L M ε a t (F A a⁻¹) (G A a⁻¹))
    (hf : LinearScore F) (hg : LinearScore G) (b : Cube) (hb : ∀ i, b.reverse i = false) :
    AtSlot ν z m L M ε a t (F (permute b A) a⁻¹) (G (permute b A) a⁻¹) := by
  intro n hn hn' w hw
  rw [hf.rotate b hb,hg.rotate b hb]
  exact hs n hn hn' _ (hw.rotate b)

theorem at_matrix (hf : LinearScore F) (hg : LinearScore G)
    (hc : ∀ j : Channel, AtSlot ν z m L M ε a t (F j.polarization a⁻¹) (G j.polarization a⁻¹))
    (hn : 1 ≤ a*(n:ℝ)) (hn' : a*(n:ℝ) ≤ L) (hw : Packet w a (z a : ℝ) M)
    (hA : ∀ i k, |A i k| ≤ M) (ha : A.IsSymm) (ht : A.trace = 0) :
    |readingCut ν (F A a⁻¹) w n t - readingCut ν (G A a⁻¹) w n 0| ≤ 10*M*(ε*a^3) := by
  have hd : AtSlot ν z m L M ε a t (F shear a⁻¹) (G shear a⁻¹) := hc .bond
  have hs : AtSlot ν z m L M ε a t (F (symmetricProbe 1) a⁻¹) (G (symmetricProbe 1) a⁻¹) :=
    hc .face
  have he (i j : Fin 3) (hij : i ≠ j) :
      AtSlot ν z m L M ε a t (F (diagonalTest i j) a⁻¹) (G (diagonalTest i j) a⁻¹) ∧
      AtSlot ν z m L M ε a t (F (faceTest i j) a⁻¹) (G (faceTest i j) a⁻¹) := by
    obtain ⟨b,hb,hi,hj⟩ := Mirror.axes hij
    have hx := hd.rotate hf hg b hb
    have hy := hs.rotate hf hg b hb
    rw [Unit.permute_diagonal,hi,hj] at hx
    rw [Unit.permute_face,hi,hj] at hy
    exact ⟨hx,hy⟩
  obtain ⟨h₁,h₄⟩ := he 0 2 (by decide)
  obtain ⟨h₂,h₅⟩ := he 1 2 (by decide)
  have h₃ := (he 0 1 (by decide)).2
  let q := hf.reading_linear ν a⁻¹ w n t - hg.reading_linear ν a⁻¹ w n 0
  exact five_tests q (zero_lt_one.trans_le hw.constant) hA ha ht (h₁ n hn hn' w hw)
    (h₂ n hn hn' w hw) (h₃ n hn hn' w hw) (h₄ n hn hn' w hw) (h₅ n hn hn' w hw)

def centerFactor (R M : ℝ) := 10*M*(2*R+1)^3

theorem centerFactor_pos (hR : 1 ≤ R) (hM : 1 ≤ M) : 0 < centerFactor R M := by
  have := zero_lt_one.trans_le hR
  have := zero_lt_one.trans_le hM
  unfold centerFactor
  positivity

theorem coarse_center (hw : TestBound H f R M) (hf : IsCompactFamily f)
    (hH : IsTensorTest H) (ht : ∀ x, (H x).trace = 0) (ha : 0 < a) (ha' : a ≤ 1)
    (hε : 0 < ε) (ρ : ℝ) (hc : ∀ j : Channel,
      AtSlot ν z m (2*R+1) M ε a ⌈ρ/a⌉₊ ((coarse ν ω h j.polarization).value a⁻¹)
        (source ℓ j.polarization)) :
    |smearedMoment ν z ℓ a H f - affineCut ν z (coarse ν ω h) H f ρ a| ≤
      ε * centerFactor R M := by
  have hv := coarse_covariant ν ω h
  have hR := hw.radius
  have hm := zero_lt_one.trans_le hw.constant
  obtain ⟨hn,hn'⟩ := outerSize_bound ha ha' hR
  rw [abs_sub_comm,affine_sum ν z hv ha hw,rawCut_zero_sum ν z ℓ ha hH hf hw,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ physicalBox R a, 10*M*(ε*a^3) := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [raw_centered ν z ℓ ha hw hx]
      exact at_matrix (cell_score hv) (template_score ℓ) hc hn hn' (translated_packet z x ha hw)
        (hw.tensor _) (hH.2.1 _) (ht _)
    _ = ε * (10*M*(((physicalBox R a).card:ℝ)*a^3)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (physical_box_volume ha ha' (zero_le_one.trans hR)) (by positivity)) hε.le

end StressTensor.Contact
end
