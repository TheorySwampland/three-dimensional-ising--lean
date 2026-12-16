module

public import UniqueCFT.Lattice.Report.Automatic

/-! A fixed modulus of continuity for all the one-site conditional
probabilities of a protocol, including along every allowed orbit. The
same modulus controls replacement by a finite exterior record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D
open Instrument (conditioned changeRatio)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {i : Site} {x y : Site → P.menu.A}

namespace Protocol

variable (P : Protocol ν p)

def tail (n : ℕ) : ℝ :=
  (1 + Fintype.card P.menu.A : ℝ) * (Reach.budget 0 (box n) (box n) / (P.menu.floor/2))

theorem tail_nonneg (n : ℕ) : 0 ≤ P.tail n :=
  mul_nonneg (by positivity) (div_nonneg (Reach.budget_nonneg _ _ _) (half_pos P.menu.pos).le)

theorem tail_geometric : ∀ᶠ n in atTop,
    P.tail n ≤ (1 + Fintype.card P.menu.A : ℝ) *
      ((216 * (2:ℝ)^6 * (3/4:ℝ)^n) / (P.menu.floor/2)) :=
  (Reach.eventually_geometric 0).mono fun _ he => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right he (half_pos P.menu.pos).le) (by positivity)

theorem tendsto_tail : Tendsto P.tail atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall P.tail_nonneg) P.tail_geometric
  simpa only [mul_zero,zero_div] using
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num)).const_mul (216 * (2:ℝ)^6)).div_const (P.menu.floor/2)).const_mul
      (1 + Fintype.card P.menu.A : ℝ)

end Protocol

namespace Allowed

variable (W : Allowed P s)

theorem finite_tail {S T : Finset Site}
    (hs : i ∉ S) (ht : i ∉ T) (hS : (around i n).erase i ⊆ S)
    (hT : (around i n).erase i ⊆ T) (hxy : ∀ j ∈ (around i n).erase i, x j = y j)
    (b : P.menu.A) :
    |(conditioned W.copies ν.val S x (W.copies i)).mass b -
      (conditioned W.copies ν.val T y (W.copies i)).mass b| ≤ P.tail n := by
  have := W.pos
  apply Law.ratio_bound _ _ b _ b
  intro c
  rw [← Instrument.changeRatio_eq, ← Instrument.changeRatio_eq]
  apply (le_div_iff₀' (half_pos P.menu.pos)).mpr
  exact W.admissible.compare (by positivity) (inv_mul_cancel₀ (by positivity))
    P.positive (P.width.trans (P.buffer.trans P.inside))
    (by have := Reach.rate_pos; positivity) W.applies.2.1 hs ht hS hT x y hxy b c
    (half_pos P.menu.pos) (fun _ => W.lower _ _)

theorem tail {S : Finset Site} (hs : i ∉ S) (hS : (around i n).erase i ⊆ S)
    (hxy : ∀ j ∈ (around i n).erase i, x j = y j) (b : P.menu.A) :
    |(conditioned W.copies ν.val S x (W.copies i)).mass b -
      (W.conditional i y).mass b| ≤ P.tail n := by
  let E := ExteriorBox.cube i
  apply le_of_tendsto ((tendsto_const_nhds.sub (W.limit i E y b)).abs)
  exact (E.eventually_contains n).mono fun k hk => W.finite_tail hs (E.avoids k) hS hk hxy b

theorem variation (hxy : ∀ j ∈ (around i n).erase i, x j = y j) (b : P.menu.A) :
    |(W.conditional i x).mass b - (W.conditional i y).mass b| ≤ P.tail n := by
  let E := ExteriorBox.cube i
  apply le_of_tendsto (((W.limit i E x b).sub tendsto_const_nhds).abs)
  exact (E.eventually_contains n).mono fun k hk => W.tail (E.avoids k) hk hxy b

end Allowed
end UniqueCFT.Report
end
