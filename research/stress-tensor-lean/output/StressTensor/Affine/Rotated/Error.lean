module

public import StressTensor.Affine.Rotated.Recenter
public import StressTensor.Affine.Rotated.Index.Near

/-! The retained Taylor row uses the translated local domain. A missed
pair either vanishes by support or has the full distant-row decay. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Report.Response (size size_nonneg)
open UniqueCFT.Sharp (amplitude)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Exchange

variable {ν : CriticalState} {A : Tensor} {s b k : ℕ} {B c J R κ K C : ℝ} {ρ : RealTest}
    {x y : Site} {G : Reading} {T : Finset Site}

private theorem three_losses (hr : 0 < R) (hB : 0 ≤ B) (hJ : 0 ≤ J) (c κ : ℝ) (s : ℕ) :
    let W := pairConstant B c J * pairLoss R s s κ
    B * ((s:ℝ)/R)^10 ≤ W ∧ B * (c⁻¹)^10 * ((s:ℝ)/R)^10 ≤ W ∧
      J * (R/s) * (s:ℝ)^(-κ) ≤ W := by
  dsimp only [pairConstant, pairLoss]
  have hc : 0 ≤ B * (c⁻¹)^10 := by positivity
  have hf : 0 ≤ R/s * (s:ℝ)^(-κ) := by positivity
  have he : 0 ≤ ((s:ℝ)/R)^10 := by positivity
  rw [mul_assoc J]
  exact ⟨mul_le_mul (by linarith) (le_add_of_nonneg_right hf) he (by positivity),
    mul_le_mul (by linarith) (le_add_of_nonneg_right hf) he (by positivity),
    mul_le_mul (by linarith) (le_add_of_nonneg_left he) hf (by positivity)⟩

variable (f : Rotated.Frame s)

def Moving (ν : CriticalState) (A : Tensor) (R J κ : ℝ) : Prop :=
  ∀ (x y : Site), x ∈ box ⌊R/3⌋₊ → y ∈ box ⌊R/3⌋₊ →
    size ν (f.cross ν (outerBox R) (amplitude ν s) x y (fun _ => velocity A x y)) ≤
      J * (R/s) * (s:ℝ)^(-κ)

theorem error_entry (h : Widths R s s) (a : Radius b R s k c)
    (he : Exterior ν K R) (hK : 0 ≤ K) (hd : f.Decay ν A B)
    (hf : PairDistant ν A R s s c B (f.model h.odd.pos) (axes h.odd.pos le_rfl) .grid)
    (hj : f.Moving ν A R J κ) (hJ : 0 ≤ J) (hc : WindowBound ρ C)
    (hi : ∀ p ∈ tsupport (ρ : Point 2 → ℝ), ‖p‖ < 1/8)
    (hT : Outside R T) (hg : SpinLocal T G)
    (hy : y ∈ Exchange.footprint (outerBox R) s) (hx : x ∈ f.footprint (outerBox R)) :
    |f.term ν A ρ R G x y - f.retained ν ρ A R G k x y| ≤
      3*C*K*pairConstant B c J * pairLoss R s s κ * size ν G := by
  let W := pairConstant B c J * pairLoss R s s κ
  have hw : 0 ≤ W := mul_nonneg (pairConstant_nonneg hd.nonneg hJ c) (pairLoss_nonneg h.pos _ _ _)
  have hC := hc.nonneg
  have hG := size_nonneg ν G
  have hz := weight_le hc R x
  have hu := weight_le hc R y
  have hh {F : Reading} (hl : SpinLocal (outerBox R) F) (hp : size ν F ≤ W) :
      |pairing ν F G| ≤ K * W * size ν G :=
    (he T hT _ _ hl hg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) hG)
  rw [show 3*C*K*pairConstant B c J * pairLoss R s s κ * size ν G =
    3*C*(K*W*size ν G) by unfold W; ring]
  by_cases hw' : x ∈ innerBox R ∨ y ∈ innerBox R
  · have hx' := f.footprint_inside h hx
    have hy' := Exchange.footprint_inside h.pos h.odd.pos h.small hy
    obtain ⟨h₁,h₂,h₃⟩ := three_losses h.pos hd.nonneg hJ c κ s
    by_cases ho : latticeRadius (x-y) ≤ k*s
    · have hcore := a.near_core h.pos hw' ho
      have hsmall : SpinLocal (outerBox R)
          (shiftReading y (f.row ν (box (4*k*s)) (amplitude ν s) A (x-y))) :=
        ((f.cross_local ν (box (4*k*s)) (amplitude ν s) (x-y) 0 (velocity A 0)).shift y).mono
          (a.translated_fits h.pos hcore)
      have hu' : |Exchange.weight ρ R x - Exchange.weight ρ R y| ≤ 2*C :=
        (abs_sub _ _).trans ((add_le_add hz hu).trans_eq (two_mul _).symm)
      have hbig := f.cross_local ν (outerBox R) (amplitude ν s) x y (velocity A y)
      have ha := hh (hbig.sub hsmall) ((f.recenter hd h a hcore ho).trans h₂)
      have hb := hh (f.cross_local _ _ _ _ _ _) ((hj x y hx' hy').trans h₃)
      rw [retained, ite_eq_left ⟨hcore,ho⟩, f.term_split x y ν A ρ R hg,
        add_sub_right_comm, ← mul_sub, ← pairing_sub ν hbig hsmall hg]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul hu' ha (abs_nonneg _) (by positivity))
        (mul_le_mul hz hb (abs_nonneg _) hC)).trans_eq (by ring)
    have hfar : c*R ≤ (latticeRadius (x-y):ℝ) :=
      a.distant.trans (by exact_mod_cast (not_le.mp ho).le)
    have hf' (z) (hz' : z ∈ ({x,y} : Finset Site)) :=
      hh (f.cross_local ν (outerBox R) (amplitude ν s) x y (velocity A z))
        ((hf x y hx' hy' hw' hfar z hz').trans h₁)
    rw [retained, ite_eq_right (fun h => ho h.2), sub_zero, f.term_pair x y ν A ρ R hg]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul hz (hf' x (by simp)) (abs_nonneg _) hC)
      (mul_le_mul hu (hf' y (by simp)) (abs_nonneg _) hC)).trans ?_
    linarith [show 0 ≤ C*(K*W*size ν G) by positivity]
  push Not at hw'
  have hx0 := weight_vanish h.pos hi hw'.1
  have hy0 := weight_vanish h.pos hi hw'.2
  simp only [f.term_pair x y ν A ρ R hg, retained, hx0, hy0, zero_mul,
    sub_zero, ite_self, abs_zero]
  positivity

end StressTensor.Affine.Rotated.Frame
end
