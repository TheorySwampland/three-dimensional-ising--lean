module

public import UniqueCFT.Conformal.Modular.Table.Long
public import UniqueCFT.Entropy.WordPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite net bound with the signed cost of the modified profile.
Only one cut of the unmodified word enters the gain. The other
internal merges have nonnegative costs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Entropy.PulseWord
open scoped ENNReal

variable {d : Path → Path → ℝ} {I : Path → ℝ} {h b : ℝ} {F : ℝ → ℝ} {m : ℕ}

def baseRate (d : Path → Path → ℝ) (I : Path → ℝ) (h : ℝ) (F : ℝ → ℝ) :=
  F (4*h) / (4*h) + Path.net d I (Path.pulses period) / (4*h)

theorem rate_le (p : Path.Fixed d I F h b) (hh : 0 < h) (hm : 0 < m) {a J : ℝ}
    (he : a ≤ J - I (long m) + d (first m) (tail m)) :
    a / (4*m*h) ≤ baseRate d I h F + J / (4*m*h) := by
  have hu := p.flat.upper p.merge p.replace p.growth hh m hm
  rw [← long_eq] at hu
  have hx : d (first m) (tail m) ≤ cost d (long m) :=
    p.merge.le_cost_append (first m) (tail m)
  have hz : 0 < (4:ℝ)*m*h := by positivity
  have ht : (a - J)/(4*m*h) ≤ (cost d (long m) - I (long m))/(4*m*h) :=
    div_le_div_of_nonneg_right (by linarith only [he,hx]) hz.le
  rw [sub_div,sub_div] at ht
  unfold baseRate
  linarith only [hu,ht]

/-- Select one finite charge without converting an infinite observation
to zero. The marked index can depend on the whole testing algebra. -/
theorem exists_small {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    {a : ι → ℝ≥0∞} {w : ℝ≥0∞} (hw : w ≠ ⊤) (ha : ∑ i ∈ t, a i ≤ w)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : w.toReal ≤ t.card * δ) :
    ∃ i ∈ t, a i ≤ ENNReal.ofReal δ := by
  have hf (i : ι) (hi : i ∈ t) : a i ≠ ⊤ :=
    ne_top_of_le_ne_top hw ((Finset.single_le_sum (fun _ _ => zero_le) hi).trans ha)
  have he := (ENNReal.toReal_mono hw ha).trans h
  rw [ENNReal.toReal_sum hf] at he
  by_contra! hn
  have hl (i : ι) (hi : i ∈ t) : δ < (a i).toReal :=
    (ENNReal.toReal_ofReal hδ).symm.trans_lt
      ((ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hf i hi)).mpr (hn i hi))
  have hx := Finset.sum_lt_sum_of_nonempty ht hl
  rw [Finset.sum_const, nsmul_eq_mul] at hx
  exact not_lt.mpr he hx

theorem per_copy {w L C δ n : ℝ} (hL : 0 < L) (hC : 0 < C)
    (hδ : 0 ≤ δ) (hc : L ≤ n*C) (hu : w/L ≤ δ/C) : w ≤ n*δ := by
  have ht := (div_le_div_iff₀ hL hC).mp hu
  apply le_of_mul_le_mul_right _ hC
  exact ht.trans ((mul_le_mul_of_nonneg_left hc hδ).trans_eq (by ring))

end UniqueCFT.Modular.Table.Tile
end
