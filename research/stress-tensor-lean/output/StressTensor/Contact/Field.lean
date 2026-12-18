module

public import StressTensor.Contact.Moment
public import UniqueCFT.Lattice.Report.Response.Block.Mean
import NonzeroQFT.InsertionFiniteWick
import NonzeroQFT.WickGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed magnetic windows in a lattice cube. The variance bound is
the critical susceptibility estimate. Positive and negative parts of
the weights are treated separately by the exact finite-spin Wick bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory UniqueCFT.Mixing UniqueCFT.Report.Response
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (criticalBeta_nonneg hasFreeBoxWickBound)

variable {ν : CriticalState} {F G : Observable} {k r : ℕ} {u : ℝ} {S : Finset Site}

private theorem diff_power (a b : ℝ) (k : ℕ) :
    ((a-b)^k)^2 ≤ (2^k)^2 * ((a^k)^2 + (b^k)^2) := by
  have hm := (abs_sub a b).trans (show |a| + |b| ≤ 2 * max |a| |b| by
    rw [two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..))
  have he := pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) k) (pow_le_pow_left₀ (abs_nonneg _) hm k) 2
  rw [mul_pow, mul_pow, max_pow_of_nonneg (abs_nonneg _) (abs_nonneg _),
    max_pow_of_nonneg (by positivity) (by positivity), ← abs_pow (a-b) k, ← abs_pow a k, ← abs_pow b k,
    sq_abs, sq_abs, sq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _)))
    (sq_nonneg _))

theorem Level.sub (hk : 0 < k) (hf : Level ν F k u) (hg : Level ν G k u) :
    Level ν (fun σ => F σ - G σ) k (4 * u) := by
  obtain ⟨S,hS⟩ := hf.support
  obtain ⟨T,hT⟩ := hg.support
  have hl := (hS.mono (Finset.subset_union_left (s₂ := T))).sub (hT.mono Finset.subset_union_right)
  have hu := hf.nonneg
  refine ⟨⟨_,hl⟩,by positivity,?_⟩
  have hi := (hf.mem k).integrable_sq
  have hj := (hg.mem k).integrable_sq
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hi.add hj).const_mul (((2:ℝ)^k)^2)) (Filter.Eventually.of_forall fun σ =>
      diff_power (F σ) (G σ) k)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hj]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf.power hg.power) (sq_nonneg _)).trans ?_
  have h₂ : (2:ℝ) ≤ (2^k)^2 := by
    rw [← pow_mul]
    exact le_self_pow₀ (by norm_num) (Nat.mul_ne_zero hk.ne' (by decide : (2:ℕ) ≠ 0))
  rw [← two_mul,show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_pow,mul_pow,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)) (sq_nonneg _)

def reading (S : Finset Site) (w : Site → ℝ) (σ : SpinConfiguration) :=
  ∑ x ∈ S, w x * spinValue σ x

theorem reading_local (S : Finset Site) (w : Site → ℝ) : SpinLocal S (reading S w) :=
  fun _ _ h => Finset.sum_congr rfl fun x hx => by simp only [spinValue,h x hx]

def FieldBound (ν : CriticalState) (k : ℕ) (C : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ S ⊆ box r, ∀ B : ℝ, 0 ≤ B → ∀ w : Site → ℝ,
    (∀ i ∈ S, |w i| ≤ B) → Level ν (reading S w) k (C * (B * (r:ℝ)^3 * arm ν r))

private theorem positive_bound (ν : CriticalState) (hk : 0 < k) :
    ∃ C > 0, ∀ r : ℕ, 0 < r → ∀ S ⊆ box r, ∀ B : ℝ, 0 ≤ B → ∀ w : Site → ℝ,
      (∀ i ∈ S, 0 ≤ w i) → (∀ i ∈ S, |w i| ≤ B) →
        Level ν (reading S w) k (C * (B * (r:ℝ)^3 * arm ν r)) := by
  obtain ⟨A,hA,ha⟩ := Block.exists_window_bound ν
  let J := Real.sqrt ((k*2).factorial : ℝ)
  let D := max 1 J
  have hd : 1 ≤ D := le_max_left ..
  have hd' := zero_lt_one.trans_le hd
  refine ⟨D * (2 * Real.sqrt A), by positivity, ?_⟩
  intro r hr S hs B hB w hw hw'
  let V := B * (r:ℝ)^3 * arm ν r
  have hp := arm_pos ν r
  have hv : 0 ≤ V := by unfold V; positivity
  have hvar : (∫ σ, (reading S w σ)^2 ∂ν.val.toMeasure) ≤ (Real.sqrt A * V)^2 := by
    refine (ha r hr S hs B hB w hw').trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hA.le]
    unfold V
    rw [mul_pow, arm_sq ν r]
    ring
  have h := (hasFreeBoxWickBound criticalBeta_nonneg).hasSpinWickBound ν.property
  have hm := h.finite_smeared_moment_le S w hw (k*2) (by positivity) hvar
  refine ⟨⟨S,reading_local S w⟩, by positivity, ?_⟩
  simp only [← pow_mul]
  apply hm.trans
  have hj : J ≤ D^(k*2) := (le_max_right _ _).trans
    (le_self_pow₀ hd (Nat.mul_ne_zero hk.ne' (by decide : (2:ℕ) ≠ 0)))
  exact (mul_le_mul_of_nonneg_left hj (by positivity :
    0 ≤ (2 * (Real.sqrt A * V)) ^ (k*2))).trans_eq (by
      rw [← mul_pow]
      change _ = (D * (2 * Real.sqrt A) * V) ^ (k*2)
      ring)

theorem field_bound (ν : CriticalState) (hk : 0 < k) : ∃ C > 0, FieldBound ν k C := by
  obtain ⟨C,hC,h⟩ := positive_bound ν hk
  refine ⟨4*C,by positivity,?_⟩
  intro r hr S hs B hB w hw
  have hp := h r hr S hs B hB (fun i => max (w i) 0)
    (fun i _ => le_max_right ..) (fun i hi => by
      rw [abs_of_nonneg (le_max_right ..)]
      exact max_le ((le_abs_self _).trans (hw i hi)) hB)
  have hn := h r hr S hs B hB (fun i => max (-w i) 0)
    (fun i _ => le_max_right ..) (fun i hi => by
      rw [abs_of_nonneg (le_max_right ..)]
      exact max_le ((neg_le_abs _).trans (hw i hi)) hB)
  have he : reading S w = fun σ => reading S (fun i => max (w i) 0) σ -
      reading S (fun i => max (-w i) 0) σ := by
    funext σ
    simp only [reading, ← Finset.sum_sub_distrib, ← sub_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show max (w i) 0 - max (-w i) 0 = w i by
      rcases le_total (w i) 0 with a|a
      · rw [max_eq_right a, max_eq_left (neg_nonneg.mpr a), zero_sub, neg_neg]
      rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),sub_zero]]
  rw [he,mul_assoc 4 C]
  exact hp.sub hk hn

end StressTensor.Contact
end
