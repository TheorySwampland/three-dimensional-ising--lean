module

public import StressTensor.IsingIII.Generation.Wedge.Basic
import StressTensor.IsingIII.RealTime.Separate.Geometry
import StressTensor.IsingIII.RealTime.Transverse.Geometry
import UniqueCFT.Conformal.Spectrum.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A compression of the same operator in every enclosing wedge gives
a single lift. An intermediate wedge suffices even for antiparallel
normals, since its opposite meets both given opposite wedges. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Wedge

open UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open RealTime.Schur (region opposite)
open StressTensor.IsingIII.RealTime
open Metric

/-- Signed spatial coordinate along the outward unit normal. -/
private def depth (e : Circle) (x : Point 2) : ℝ :=
  (e : ℂ).im * x 2 - (e : ℂ).re * x 1

private def arm (e : Circle) (t : ℝ) : Point 2 :=
  ![0, -t * (e : ℂ).re, t * (e : ℂ).im]

private def alignment (e f : Circle) : ℝ :=
  (e : ℂ).re * (f : ℂ).re + (e : ℂ).im * (f : ℂ).im

private theorem depth_add (e : Circle) (x y : Point 2) :
    depth e (x + y) = depth e x + depth e y := by
  simp only [depth, Pi.add_apply]
  ring

private theorem depth_arm (e f : Circle) (t : ℝ) :
    depth e (arm f t) = t * alignment e f := by
  change (e : ℂ).im * (t * (f : ℂ).im) - (e : ℂ).re * (-t * (f : ℂ).re) = _
  unfold alignment
  ring

private theorem self_alignment (e : Circle) : alignment e e = 1 :=
  SpatialRotation.length e

private theorem alignment_comm (e f : Circle) : alignment e f = alignment f e := by
  unfold alignment
  ring

private theorem alignment_neg (e f : Circle) : alignment e (-f) = -alignment e f := by
  simp only [alignment, show ((-f : Circle) : ℂ) = -(f : ℂ) from rfl,
    Complex.neg_re, Complex.neg_im]
  ring

private theorem depth_neg (e : Circle) (x : Point 2) : depth (-e) x = -depth e x := by
  simp only [depth, show ((-e : Circle) : ℂ) = -(e : ℂ) from rfl,
    Complex.neg_re, Complex.neg_im]
  ring

private theorem in_region {e : Circle} {b x : Point 2}
    (hx : depth e x + |x 0 - b 0| < depth e b) : x ∈ region e b := by
  obtain ⟨u, rfl⟩ := (Schur.motion e b).surjective x
  simp only [depth, ← Transverse.normal_height, Transverse.motion_height,
    Transverse.motion_time, add_sub_cancel_right] at hx
  have hu : |u 0| < u 1 := by linarith only [hx]
  exact ⟨u, Modular.Bisognano.wedge_mem.mpr hu, rfl⟩

private theorem in_opposite {e : Circle} {b x : Point 2}
    (hx : depth e b + |x 0 - b 0| < depth e x) : x ∈ opposite e b := by
  rw [Separate.opposite_eq]
  apply in_region
  rw [depth_neg, depth_neg]
  linarith only [hx]

/-- The orientation can be fixed before choosing the translation. -/
theorem enclosing {K : Set (Point 2)} (hK : IsCompact K) (e : Circle) :
    ∃ b : Point 2, K ⊆ region e b := by
  have ht : Continuous (fun x : Point 2 => depth e x + |x 0|) := by
    unfold depth
    fun_prop
  obtain ⟨C, hC⟩ := (hK.image ht).bddAbove
  refine ⟨arm e (C + 1), fun x hx => in_region ?_⟩
  have hh : depth e x + |x 0| ≤ C := hC ⟨x, hx, rfl⟩
  rw [depth_arm, self_alignment, mul_one, show arm e (C + 1) 0 = 0 from rfl, sub_zero]
  exact hh.trans_lt (lt_add_one _)

/-- A perpendicular normal has two possible signs. Choose the sign
giving nonnegative scalar product with the other prescribed normal. -/
private theorem bridge (e f : Circle) :
    ∃ g : Circle, 0 ≤ alignment e g ∧ 0 ≤ alignment f g := by
  let g : Circle := ⟨Complex.I * (e : ℂ), mem_sphere_zero_iff_norm.mpr
    (by rw [norm_mul, Complex.norm_I, Circle.norm_coe, one_mul])⟩
  have he : alignment e g = 0 := by
    unfold alignment
    rw [show (g : ℂ) = Complex.I * (e : ℂ) from rfl, Complex.I_mul_re, Complex.I_mul_im]
    ring
  rcases le_total 0 (alignment f g) with h | h
  · exact ⟨g, he.ge, h⟩
  exact ⟨-g, by simpa only [alignment_neg, he, neg_zero] using (le_refl (0 : ℝ)),
    by rw [alignment_neg]; exact neg_nonneg.mpr h⟩

/-- Far enough on the sum of the outward normals, both opposite wedge
inequalities are strict, independently of the two translations. -/
private theorem overlap {e f : Circle} (ha : 0 ≤ alignment e f) (b c : Point 2) :
    (opposite e b ∩ opposite f c).Nonempty := by
  let T := max (depth e b + |b 0|) (depth f c + |c 0|) + 1
  let t := T / (1 + alignment e f)
  let x := arm e t + arm f t
  have ht : t * (1 + alignment e f) = T :=
    div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg zero_lt_one ha).ne'
  have h₀ : x 0 = 0 := by change (0 : ℝ) + 0 = 0; exact zero_add _
  have he : depth e x = T := by
    unfold x
    rw [depth_add, depth_arm, depth_arm, self_alignment, ← mul_add, ht]
  have hf : depth f x = T := by
    unfold x
    rw [add_comm, depth_add, depth_arm, depth_arm, self_alignment,
      alignment_comm f e, ← mul_add, ht]
  refine ⟨x, in_opposite ?_, in_opposite ?_⟩
  · rw [h₀, zero_sub, abs_neg, he]
    exact (le_max_left _ _).trans_lt (lt_add_one _)
  · rw [h₀, zero_sub, abs_neg, hf]
    exact (le_max_right _ _).trans_lt (lt_add_one _)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {P : GNS.space R →L[ℂ] GNS.space R}

/-- Every operator from the wedge commutes with the algebra localized
in any smaller part of its opposite. -/
private theorem commutes (h : IsMagneticCFTLimit ν z μ R Δ)
    {e : Circle} {b : Point 2} {O : Set (Point 2)} (hs : O ⊆ opposite e b)
    {B : GNS.space R →L[ℂ] GNS.space R} (hB : B ∈ Edge.localAlg R (region e b)) :
    B ∈ (Edge.localAlg R O).commutant := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro Y hY
  have hy := Edge.localAlg_mono R hs hY
  rw [← Schur.duality h e b] at hy
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hy B hB).symm

/-- Vacuum agreement determines both operators on the dense orbit
of the algebra localized in the common open part of the opposites. -/
theorem eq_of_overlap (h : IsMagneticCFTLimit ν z μ R Δ)
    {e f : Circle} {b c : Point 2} (hn : (opposite e b ∩ opposite f c).Nonempty)
    {B D : GNS.space R →L[ℂ] GNS.space R}
    (hB : B ∈ Edge.localAlg R (region e b)) (hD : D ∈ Edge.localAlg R (region f c))
    (he : B (GNS.vacuum R) = D (GNS.vacuum R)) : B = D := by
  have hc := Modular.Bisognano.cyclic_localAlg (Wick.actualPair h.2.1.reconstruction)
    ((Schur.open_opposite e b).inter (Schur.open_opposite f c)) hn
  exact hc.ext (commutes h Set.inter_subset_left hB) (commutes h Set.inter_subset_right hD)
    (fun _ _ => by rw [he])

/-- The same bounded lift works in every enclosing wedge. Compactness
is used to include the set in a wedge with the intermediate direction. -/
theorem lifts (h : IsMagneticCFTLimit ν z μ R Δ)
    (hp : P (GNS.vacuum R) = GNS.vacuum R) (hc : Compresses R P) : Lifts R P := by
  intro A K hK hA
  obtain ⟨b, hb⟩ := enclosing hK 1
  obtain ⟨B, hB, hn, hcomm, hcomp⟩ := hc 1 b A (hA 1 b hb)
  refine ⟨B, hn, hcomm, hcomp, ?_⟩
  have vacuum {Y : GNS.space R →L[ℂ] GNS.space R}
      (hy : ∀ x, Y (P x) = P (A (P x))) : Y (GNS.vacuum R) = P (A (GNS.vacuum R)) := by
    simpa only [hp] using hy (GNS.vacuum R)
  intro f c hKf
  obtain ⟨g, hg, hg'⟩ := bridge 1 f
  obtain ⟨d, hd⟩ := enclosing hK g
  obtain ⟨C, hC, _, _, hc'⟩ := hc g d A (hA g d hd)
  obtain ⟨D, hD, _, _, hd'⟩ := hc f c A (hA f c hKf)
  have h₁ := eq_of_overlap h (overlap hg b d) hB hC ((vacuum hcomp).trans (vacuum hc').symm)
  have h₂ := eq_of_overlap h (overlap hg' c d) hD hC ((vacuum hd').trans (vacuum hc').symm)
  rwa [h₁.trans h₂.symm]

end StressTensor.IsingIII.Generation.Wedge
end
