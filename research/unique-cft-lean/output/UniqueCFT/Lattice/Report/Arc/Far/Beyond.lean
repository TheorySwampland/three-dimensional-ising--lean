module

public import UniqueCFT.Lattice.Report.Arc.Band
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds strictly beyond a given power. The loss of exponent may
depend on the real coordinate. Finite sums still admit a common
positive margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Rigidity.Profile
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {d : ℝ} {f g : Site → E}

def Beyond (d : ℝ) (f : Site → E) : Prop :=
  ∃ s > d, ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Site, 1 ≤ ‖realPoint z‖ →
    ‖f z‖ ≤ K*‖realPoint z‖^(-s)

theorem Beyond.weaken {s t K : ℝ} (hst : t ≤ s) (hK : 0 ≤ K)
    (hh : ∀ z : Site, 1 ≤ ‖realPoint z‖ → ‖f z‖ ≤ K*‖realPoint z‖^(-s))
    (z : Site) (hz : 1 ≤ ‖realPoint z‖) : ‖f z‖ ≤ K*‖realPoint z‖^(-t) :=
  (hh z hz).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hz (neg_le_neg hst)) hK)

theorem Beyond.zero (d : ℝ) (E : Type*) [NormedAddCommGroup E] :
    Beyond d (fun _ => (0:E)) :=
  ⟨d+1,lt_add_one d,0,le_rfl,fun _ _ => by rw [norm_zero,zero_mul]⟩

theorem Beyond.add (hf : Beyond d f) (hg : Beyond d g) :
    Beyond d (fun z => f z + g z) := by
  obtain ⟨s,hs,K,hK,hf⟩ := hf
  obtain ⟨t,ht,L,hL,hg⟩ := hg
  refine ⟨min s t,lt_min hs ht,K+L,add_nonneg hK hL,fun z hz => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (weaken (min_le_left s t) hK hf z hz)
    (weaken (min_le_right s t) hL hg z hz))

theorem Beyond.sum {ι : Type*} {S : Finset ι} {f : ι → Site → E}
    (hf : ∀ i ∈ S, Beyond d (f i)) :
    Beyond d (fun z => ∑ i ∈ S, f i z) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero d E
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem Beyond.control {C : ℝ} {v : Site → F} (hf : Beyond d f) (hc : 0 ≤ C)
    (he : ∀ z, ‖v z‖ ≤ C*‖f z‖) : Beyond d v := by
  obtain ⟨s,hs,K,hK,h⟩ := hf
  refine ⟨s,hs,C*K,mul_nonneg hc hK,fun z hz => ?_⟩
  rw [mul_assoc]
  exact (he z).trans (mul_le_mul_of_nonneg_left (h z hz) hc)

theorem Beyond.natural {m : ℕ} {f : Site → ℝ} {C : ℝ} (hm : d < m)
    (hc : 0 ≤ C) (h : ∀ z, (1+(latticeRadius z:ℝ))^m * |f z| ≤ C) : Beyond d f := by
  refine ⟨m,hm,C,hc,fun z hz => ?_⟩
  rw [Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,←div_eq_mul_inv,
    le_div_iff₀' (pow_pos (zero_lt_one.trans_le hz) m),Real.norm_eq_abs,real_norm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_left zero_le_one) m) (abs_nonneg _)).trans (h z)

theorem Beyond.ward (hf : Beyond 3 f) :
    ∃ c > (0:ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Site, 1 < ‖realPoint z‖ →
      ‖f z‖ ≤ K/‖realPoint z‖^(3+c) := by
  obtain ⟨s,hs,K,hK,h⟩ := hf
  refine ⟨s-3,sub_pos.mpr hs,K,hK,fun z hz => ?_⟩
  rw [show 3+(s-3)=s by ring,div_eq_mul_inv,← Real.rpow_neg (norm_nonneg _)]
  exact h z hz.le

end UniqueCFT.Report.Arc.Far
end
