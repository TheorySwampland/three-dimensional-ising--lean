module

public import UniqueCFT.Lattice.Report.Arc.Wide.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bulk displacements are much smaller than the available outer
radius. The finite trial can be replaced by its infinite posterior
for a clipped reading, with a uniform summable error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical

variable {Y : Type} {n M : ℕ} {F : Row Y} {R : Module.End ℝ ↥(localized Y)}

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

theorem pair_reduce {a b u v t C D : ℝ} (ht : 0 ≤ t)
    (ha : t*|a-u| ≤ C) (hb : t*|b-v| ≤ C) (hh : t*|u-v| ≤ D) :
    t*|a-b| ≤ 2*C+D := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_sub_le a u b) ht
  have h₂ := mul_le_mul_of_nonneg_left (abs_sub_le u v b) ht
  rw [abs_sub_comm b v] at hb
  linarith only [h₁,h₂,ha,hb,hh]

theorem scaled_weight {t s x C : ℝ} (ht : 0 ≤ t) (h : t ≤ s)
    (hx : s^5 * |x| ≤ C) : t^5 * |x| ≤ C :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h _) (abs_nonneg _)).trans hx

theorem bulk (hg : Posterior.growth F) (hc : Continuous R)
    (hs : ∀ i : Site, ∀ v, R (shiftMap Y (n • i) v) = shiftMap Y i (R v))
    (hn : 0 < n) (hM : 0 < M) (ha : Accurate F R M) (a : Y) (f : ↥(localized Y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℕ) (i : Site), 2*M*(n*latticeRadius i+1) ≤ j →
      ∀ x e : Site → Y, length (latticeRadius i)^5 *
        |F j x e (shiftMap Y (n • i) f).val -
          F j (Function.update x 0 a) e (shiftMap Y (n • i) f).val| ≤ K := by
  have hf : 0 ≤ Null.gauge 0 f := apply_nonneg _ _
  obtain ⟨C,hC,h⟩ := ha.scale (Null.gauge 0 f+1) (by positivity)
  obtain ⟨D,hD,hd⟩ := clip_cost a f hg (Nat.cast_nonneg (α := ℝ) (2*M))
  obtain ⟨p,A,hA,hr⟩ := gauge_of_continuous hc 5
  have hg' : 0 ≤ Null.gauge p f := apply_nonneg _ _
  refine ⟨2*D+(2*C+2^(5+1)*(A*Null.gauge p f)),by positivity,?_⟩
  intro j i hj x e
  let m := j/(2*M)
  have h₁ := length_div (show 0 < 2*M by positivity) j
  obtain ⟨h₂,h₃⟩ := (bulk_size hM hj).resolve_right hn.ne'
  have hw := length_mono h₃
  have hq := length_pos (latticeRadius i)
  let u := n • i
  have hb : M*(latticeRadius u + m + 1) ≤ j := by
    rw [show latticeRadius u = n*latticeRadius i from Seam.radius_mul n i]
    exact h₂
  have hx (z : Site → Y) := scaled_weight hq.le hw (hd j m h₁ u z e)
  have hy (z : Site → Y) := scaled_weight hq.le hw
    (h j _ hb z e (clipped a f m u) (clipped_reads a f m u) (clipped_bound a f m u))
  refine pair_reduce (pow_nonneg hq.le _) (hx x) (hx _) ?_
  refine pair_reduce (pow_nonneg hq.le _) (hy x) (hy _) ?_
  rw [clipped,hs]
  exact (gauge_shift_change 5 (R (boxCut a m f)) i x a).trans
    (mul_le_mul_of_nonneg_left ((hr _).trans
      (mul_le_mul_of_nonneg_left (Separation.gauge_cut a m p f) hA)) (by positivity))

end UniqueCFT.Report.Arc.Wide
end
