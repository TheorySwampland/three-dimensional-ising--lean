module

public import StressTensor.Affine.Exchange.Near
public import StressTensor.Affine.Exchange.Localized

/-! Error for one physical pair before summing over the two center
meshes. Every term tested against the exterior cylinder is supported
on the original observation box. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Report.Response (size size_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

def pairLoss (R : ℝ) (s t : ℕ) (κ : ℝ) :=
  ((t:ℝ)/R)^10 + R/t * (s:ℝ)^(-κ)

def pairConstant (B c J : ℝ) := B + B * (c⁻¹)^10 + J

def Moving (ν : CriticalState) (A : Tensor) (R : ℝ) (s t : ℕ) (J κ : ℝ) : Prop :=
  ∀ (m : Mode) (x y : Site), x ∈ box ⌊R/3⌋₊ → y ∈ box ⌊R/3⌋₊ →
    size ν (mixed ν m (outerBox R) s t x y (fun _ => velocity A x y)) ≤
      J * (R/t) * (s:ℝ)^(-κ)

variable {ν : CriticalState} {A : Tensor} {s t b k : ℕ} {B c J R κ K C : ℝ} {ρ : RealTest}
    {x y : Site} {G : Reading} {T : Finset Site}

theorem pairLoss_nonneg (hr : 0 < R) (s t : ℕ) (κ : ℝ) : 0 ≤ pairLoss R s t κ := by
  unfold pairLoss
  positivity

theorem pairConstant_nonneg (hB : 0 ≤ B) (hJ : 0 ≤ J) (c : ℝ) : 0 ≤ pairConstant B c J := by
  unfold pairConstant
  positivity

private theorem trio (hr : 0 < R) (hB : 0 ≤ B) (hJ : 0 ≤ J) (c κ : ℝ) (s t : ℕ) :
    let W := pairConstant B c J * pairLoss R s t κ
    B * ((t:ℝ)/R)^10 ≤ W ∧ B * (c⁻¹)^10 * ((t:ℝ)/R)^10 ≤ W ∧
      J * (R/t) * (s:ℝ)^(-κ) ≤ W := by
  dsimp only [pairConstant, pairLoss]
  have hc : 0 ≤ B * (c⁻¹)^10 := by positivity
  have hf : 0 ≤ R/t * (s:ℝ)^(-κ) := by positivity
  have he : 0 ≤ ((t:ℝ)/R)^10 := by positivity
  rw [mul_assoc J]
  exact ⟨mul_le_mul (by linarith) (le_add_of_nonneg_right hf) he (by positivity),
    mul_le_mul (by linarith) (le_add_of_nonneg_right hf) he (by positivity),
    mul_le_mul (by linarith) (le_add_of_nonneg_left he) hf (by positivity)⟩

theorem weight_le (hc : WindowBound ρ C) (R : ℝ) (x : Site) : |weight ρ R x| ≤ C :=
  hc.value _

theorem weight_vanish (hr : 0 < R)
    (hi : ∀ p ∈ tsupport (ρ : Point 2 → ℝ), ‖p‖ < 1/8) (hx : x ∉ innerBox R) :
    weight ρ R x = 0 := not_ne_iff.mp (mt (support_inner hr hi) hx)

theorem error_entry (h : Widths R s t) (a : Radius b R t k c)
    (he : Exterior ν K R) (hK : 0 ≤ K) (hd : Decay ν A s t B) (hf : Distant ν A R s t c B)
    (hj : Moving ν A R s t J κ) (hJ : 0 ≤ J) (hc : WindowBound ρ C)
    (hi : ∀ p ∈ tsupport (ρ : Point 2 → ℝ), ‖p‖ < 1/8)
    (hT : Outside R T) (hg : SpinLocal T G) (m : Mode)
    (hy : y ∈ footprint (outerBox R) t) (hx : x ∈ m.rows (outerBox R) s t y) :
    |term ν ρ A R m s t G x y - retained ν ρ A R m s t G k x y| ≤
      3*C*K*pairConstant B c J * pairLoss R s t κ * size ν G := by
  let W := pairConstant B c J * pairLoss R s t κ
  have hw : 0 ≤ W := mul_nonneg (pairConstant_nonneg hd.nonneg hJ c) (pairLoss_nonneg h.pos _ _ _)
  have hC := hc.nonneg
  have hG := size_nonneg ν G
  have hz := weight_le hc R x
  have hu := weight_le hc R y
  have hh {F : Reading} (hl : SpinLocal (outerBox R) F) (hp : size ν F ≤ W) :
      |pairing ν F G| ≤ K * W * size ν G :=
    (he T hT _ _ hl hg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) hG)
  rw [show 3*C*K*pairConstant B c J * pairLoss R s t κ * size ν G =
    3*C*(K*W*size ν G) by unfold W; ring]
  by_cases hw' : x ∈ innerBox R ∨ y ∈ innerBox R
  · have hx' := h.rows_inside m hy hx
    have hy' := footprint_inside h.pos h.odd'.pos h.small' hy
    obtain ⟨h1,h2,h3⟩ := trio h.pos hd.nonneg hJ c κ s t
    by_cases ho : latticeRadius (x-y) ≤ k*t
    · have hcore := a.near_core h.pos hw' ho
      have hsmall : SpinLocal (outerBox R)
          (shiftReading y (entry ν m (box (4*k*t)) s t A (x-y))) :=
        ((mixed_local ν m (box (4*k*t)) s t (x-y) 0 (velocity A 0)).shift y).mono
          (a.translated_fits h.pos hcore)
      have hu' : |weight ρ R x - weight ρ R y| ≤ 2*C :=
        (abs_sub _ _).trans ((add_le_add hz hu).trans_eq (two_mul _).symm)
      have hbig := mixed_local ν m (outerBox R) s t x y (velocity A y)
      have ha := hh (hbig.sub hsmall) ((hd.recenter h a m hcore hx ho).trans h2)
      have hb := hh (mixed_local _ _ _ _ _ _ _ _) ((hj m x y hx' hy').trans h3)
      rw [retained, ite_eq_left ⟨hcore,ho⟩, mainTerm, term_split ν A m x y ρ R s t hg,
        add_sub_right_comm, ← mul_sub, ← pairing_sub ν hbig hsmall hg]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      exact (add_le_add (mul_le_mul hu' ha (abs_nonneg _) (by positivity))
        (mul_le_mul hz hb (abs_nonneg _) hC)).trans_eq (by ring)
    have hfar : c*R ≤ (latticeRadius (x-y):ℝ) :=
      a.distant.trans (by exact_mod_cast (not_le.mp ho).le)
    have hf' (z) (hz : z ∈ ({x,y} : Finset Site)) :=
      hh (mixed_local ν m (outerBox R) s t x y (velocity A z))
        ((hf m x y hx' hy' hw' (rows_divisible m hx) hfar z hz).trans h1)
    rw [retained, ite_eq_right (fun h => ho h.2), sub_zero, term_pair ν A m x y ρ R s t hg]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul hz (hf' x (by simp)) (abs_nonneg _) hC)
      (mul_le_mul hu (hf' y (by simp)) (abs_nonneg _) hC)).trans ?_
    linarith [show 0 ≤ C*(K*W*size ν G) by positivity]
  push Not at hw'
  have hx0 := weight_vanish h.pos hi hw'.1
  have hy0 := weight_vanish h.pos hi hw'.2
  simp only [term_pair ν A m x y ρ R s t hg, retained, mainTerm, hx0, hy0, zero_mul,
    sub_zero, ite_self, abs_zero]
  positivity

end StressTensor.Affine.Exchange
end
