module

public import StressTensor.Affine.Truncate
public import StressTensor.Affine.Limit

/-! Relate the two full observations to the two independent cutoffs.
The uniform error at this stage is relative to the first absolute
moment of an arbitrary exterior function, as in the finite-window proof. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Observation (integral_abs_le_of_sq)
open UniqueCFT.Report.Response (size size_nonneg)
open scoped Topology

variable {ν : CriticalState} {ρ : RealTest} {A : Tensor} {η κ r c R M L : ℝ}
    {s t : ℕ}

def FullComparison (ν : CriticalState) (ρ : RealTest) (A : Tensor) (η κ : ℝ) : Prop :=
  ∃ K r c : ℝ, 0 ≤ K ∧ 0 < c ∧
    ∀ R s t M L, Admissible r c R s t M L → ∀ T, Outside R T →
      ∀ G, SpinLocal T G → |full ν ρ A R t G - full ν ρ A R s G| ≤
        K * (((t:ℝ)/R)^η + (R/t)^4 * (s:ℝ)^(-κ)) * size ν G

def cut (ν : CriticalState) (ρ : RealTest) (A : Tensor) (G : SpinConfiguration → ℝ)
    (R : ℝ) (s : ℕ) (M : ℝ) := probe ν ρ R s G (cropped ν s M A)

def CutComparison (ν : CriticalState) (ρ : RealTest) (A : Tensor) (η κ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ B r c : ℝ, 0 ≤ B ∧ 0 < c ∧
    ∀ R s t M L, Admissible r c R s t M L → ∀ T, Outside R T →
      ∀ G, SpinLocal T G → |cut ν ρ A G R t L - cut ν ρ A G R s M| ≤
        B * loss η κ N R s t M L * size ν G

theorem Admissible.radius_le (h : Admissible r c R s t M L) : 64 * (t:ℝ) ≤ R := by
  linarith only [mul_le_mul_of_nonneg_left h.cutoff' (Nat.cast_nonneg t : 0 ≤ (t:ℝ)), h.fits']

theorem Admissible.s_le (h : Admissible r c R s t M L) : (s:ℝ) ≤ R :=
  h.ordered.trans (by linarith only [h.radius_le, Nat.cast_nonneg t (α := ℝ)])

theorem Admissible.weaken {r' c' : ℝ} (h : Admissible r c R s t M L)
    (hr : r' ≤ r) (hc : c ≤ c') : Admissible r' c' R s t M L :=
  { h with large := hr.trans h.large, small := h.small.trans hc }

theorem loss_nonneg (η κ : ℝ) (N : ℕ) (h : Admissible r c R s t M L) :
    0 ≤ loss η κ N R s t M L := by
  have hp := zero_le_one.trans h.radius
  have hm := (by norm_num : (0:ℝ) ≤ 4).trans h.cutoff
  have hl := (by norm_num : (0:ℝ) ≤ 4).trans h.cutoff'
  unfold loss
  positivity

theorem Admissible.volume (h : Admissible r c R s t M L) :
    (R/s)^3 ≤ 27 * (R/t)^3 := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast h.odd.pos
  have ht := hs.trans_le h.ordered
  have hp := zero_le_one.trans h.radius
  have hd : R/s ≤ 3 * (R/t) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hs ht]
    linarith only [mul_le_mul_of_nonneg_left h.comparable hp]
  exact (pow_le_pow_left₀ (by positivity) hd 3).trans_eq (by rw [mul_pow]; norm_num)

theorem cut_comparison (hc : CropBound ν A) (hf : FullComparison ν ρ A η κ) :
    CutComparison ν ρ A η κ := by
  intro N
  obtain ⟨K,r,c,hK,hc',hfull⟩ := hf
  obtain ⟨B,hB,hcrop⟩ := hc N
  obtain ⟨n,hn⟩ := eventually_atTop.mp hcrop
  obtain ⟨J,hJ,he⟩ := exists_exterior ν
  obtain ⟨r',hr'⟩ := eventually_atTop.mp he
  have hp := cost_nonneg ρ hJ.le
  refine ⟨K + 27 * cost ρ J * B, max r (max n r'), c, by positivity, hc', ?_⟩
  intro R s t M L h T ht G hg
  have hr := le_trans (le_max_right _ _) h.large
  have hs : n ≤ s := Nat.cast_le.mp (le_trans (le_max_left _ _) hr)
  have hs' : n ≤ t := hs.trans (Nat.cast_le.mp h.ordered)
  have hu := hr' R (((le_max_right _ _).trans hr).trans h.s_le)
  have hR := zero_lt_one.trans_le h.radius
  have hm := (by norm_num : (0:ℝ) < 4).trans_le h.cutoff
  have hl := (by norm_num : (0:ℝ) < 4).trans_le h.cutoff'
  have ha := crop_le (A := A) ρ h.radius hJ.le hu ht hg hm.le h.fits
    (mul_nonneg hB (Real.rpow_nonneg hm.le _)) (hn _ hs h.odd R M h.cutoff h.fits)
  have hb := crop_le (A := A) ρ h.radius hJ.le hu ht hg hl.le h.fits'
    (mul_nonneg hB (Real.rpow_nonneg hl.le _)) (hn _ hs' h.odd' R L h.cutoff' h.fits')
  have hw := hfull R s t M L (h.weaken (le_max_left _ _) le_rfl) T ht G hg
  have hG := size_nonneg ν G
  rw [abs_sub_comm] at hb
  unfold cut
  refine (abs_sub_le _ (full ν ρ A R t G) _).trans
    ((add_le_add hb ((abs_sub_le _ (full ν ρ A R s G) _).trans (add_le_add hw ha))).trans ?_)
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hG
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.volume hp)
    (show 0 ≤ B * M ^ (-(N:ℝ)) by positivity)
  have h₁ : 0 ≤ K * ((R/t)^3 * (M ^ (-(N:ℝ)) + L ^ (-(N:ℝ)))) := by positivity
  have h₂ : 0 ≤ cost ρ J * B * (((t:ℝ)/R)^η + (R/t)^4 * (s:ℝ)^(-κ)) := by positivity
  have h₃ : 0 ≤ cost ρ J * (R/t)^3 * (B * L ^ (-(N:ℝ))) := by positivity
  unfold loss
  linarith only [hv,h₁,h₂,h₃]

end StressTensor.Affine
end
