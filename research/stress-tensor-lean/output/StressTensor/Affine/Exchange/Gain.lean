module

public import StressTensor.Affine.Exchange.Parity
public import UniqueCFT.Lattice.Mixing.Ratio
import UniqueCFT.Lattice.BubbleFinal

/-! Power estimates for arbitrary local coefficient readings. The strict
exponent p>1 is extracted from the critical lattice, independently of the
window and of any weak limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory UniqueCFT.Mixing
open UniqueCFT.Report.Response (size size_nonneg)
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le
  axialCorrelation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open IsingI.BoxHit (density density_pos)

structure Gain (ν : CriticalState) (b : ℕ) (K p : ℝ) : Prop where
  factor : 2 ≤ b
  pos : 0 < K
  exponent : 1 < p
  upper : p < 3/2
  plain : ∀ (o : Site) (r R : ℕ), 0 < r → b*r ≤ R →
    ∀ (T : Finset Site), (∀ i ∈ T, R ≤ latticeRadius (i-o)) →
    ∀ F G : Reading, SpinLocal (translate o (box r)) F → SpinLocal T G →
    EvenSpin F → (∫ σ, F σ ∂ν.val.toMeasure) = 0 →
    |pairing ν F G| ≤ K * ((r : ℝ) / R) ^ p * size ν F * size ν G
  odd : ∀ (o : Site) (r R : ℕ), 0 < r → b*r ≤ R →
    ∀ (T : Finset Site), (∀ i ∈ T, R ≤ latticeRadius (i-o)) →
    ∀ F G : Reading, SpinLocal (translate o (box r)) F → SpinLocal T G →
    EvenSpin F → InversionOdd o F →
    |pairing ν F G| ≤ K * ((r : ℝ) / R) ^ (p+1) * size ν F * size ν G

theorem exists_gain (ν : CriticalState) : ∃ (b : ℕ) (K p : ℝ), Gain ν b K p := by
  obtain ⟨A,hA,hd⟩ := exists_density_ratio_axial ν
  obtain ⟨p,m,B,hp,hpm,hm,hB,hpow⟩ := UniqueCFT.TwoPoint.axial_sliding_power ν
  obtain ⟨b,K,hb,hK,hplain⟩ := exists_even_exterior ν
  obtain ⟨b',J,hb',hJ,hodd⟩ := exists_even_odd_exterior ν
  have hscale {r R : ℕ} (hr : 0 < r) (hR : max b b' * r ≤ R) :
      0 < (r : ℝ) / R ∧ density ν R / density ν r ≤ A * B * ((r : ℝ)/R) ^ p := by
    have hrR := (Nat.le_mul_of_pos_left r (by omega : 0 < max b b')).trans hR
    have hR' := hr.trans_le hrR
    have h := (hpow r R (by exact_mod_cast hr) (by exact_mod_cast hrR)).2
    rw [Nat.floor_natCast, Nat.floor_natCast] at h
    rw [mul_assoc]
    exact ⟨by positivity, (hd _ _ hr hR').trans (mul_le_mul_of_nonneg_left h hA.le)⟩
  have hbox (o : Site) (r : ℕ) (x : Site) (hx : x ∈ translate o (box r)) :
      latticeRadius (x-o) ≤ r := mem_box_iff_latticeRadius_le.mp (mem_translate.mp hx)
  refine ⟨max b b', max (K * (A*B)) (3*J * (A*B)), p,
    hb.trans (le_max_left _ _), lt_max_of_lt_left (by positivity), hp, hpm.trans hm, ?_, ?_⟩
  · intro o r R hr hR T hT F G hf hg he hc
    have h := hplain o r R hr ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hR)
      _ T (hbox o r) hT F G hf hg he
    rw [hc, zero_mul, sub_zero] at h
    obtain ⟨hpos,hscale'⟩ := hscale hr hR
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (size_nonneg ν F)) (size_nonneg ν G))
    exact (mul_le_mul_of_nonneg_left hscale' hK.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _))
  · intro o r R hr hR T hT F G hf hg he ho
    have hR' : b'*r ≤ R := (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hR
    have hR0 := hr.trans_le ((Nat.le_mul_of_pos_left r (by omega : 0 < b')).trans hR')
    have hdens := div_nonneg (density_pos ν hR0).le (density_pos ν hr).le
    obtain ⟨hpos,hscale'⟩ := hscale hr hR
    have h := inversion_estimate ν (C := J * ((r : ℝ) / R) * (density ν R / density ν r))
      (by positivity) hf hg he ho (fun i U hu => hodd o r R hr hR' i _ _ (hbox o r) hT U G hu hg)
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (size_nonneg ν F)) (size_nonneg ν G))
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hscale' (mul_nonneg hJ.le hpos.le)) (by norm_num : (0:ℝ) ≤ 3)).trans
    rw [Real.rpow_add_one hpos.ne']
    exact (le_of_eq (by ring : 3 * (J * ((r : ℝ)/R) * (A * B * ((r : ℝ)/R)^p)) =
        3*J * (A*B) * (((r : ℝ)/R)^p * ((r : ℝ)/R)))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end StressTensor.Affine.Exchange
end
