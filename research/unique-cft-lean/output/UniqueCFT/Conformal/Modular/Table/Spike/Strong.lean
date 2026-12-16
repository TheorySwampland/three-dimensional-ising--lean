module

public import UniqueCFT.Conformal.Modular.Table.Spike.Cost
public import UniqueCFT.Geometry.Wedge.Corner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The positive flow of a shrinking spike converges strongly to the
identity, without any regularity in the translation parameter. A
single finite-energy vector near infinitely many translated vectors
suffices for each tolerance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Spike

open Geometry.Wedge Entropy.Pressure UniqueCFT.Modular.Inclusion Filter Set
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {f : ℕ → Profile} {w : ℕ → ℝ} {B : ℝ}

omit [CompleteSpace H] in
private theorem distance_le (U : Motion H) (x y : H) :
    dist (U x) x ≤ 2 * dist x y + dist (U y) y := by
  have h := dist_triangle (U x) (U y) x
  rw [U.isometry.dist_eq] at h
  linarith only [h,dist_triangle_right (U y) x y]

variable [TopologicalSpace.SeparableSpace H]

theorem Narrow.strong (p : Narrow f w B) (D : CutData K.system) (t : ℝ) :
    StrongLimit (fun n => K.system.flow (f n) t) atTop 1 := by
  intro x
  change Tendsto (fun n => K.system.flow (f n) t x) atTop (𝓝 x)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let u (a : ℝ) := K.system.weyl.op (-a) 0 x
  have hδ : 0 < ε/8 := by positivity
  obtain ⟨z,hz⟩ := cluster u hδ
  have hc : Direction (const B) := ⟨fun _ => p.nonneg,continuous_const,B, fun _ => le_rfl⟩
  obtain ⟨y,hzy,hy⟩ := bounded_cost K hc z hδ
  let L := 2 * |t| * (cost (directionAxis K (const B)) y).toReal
  obtain ⟨M,hM⟩ := exists_nat_gt (L / (ε/2)^2)
  obtain ⟨s,hs,hcard⟩ := hz.exists_subset_card_eq M
  filter_upwards [p.copies s] with n hn
  by_contra! h
  have haux (a : ℝ) (ha : a ∈ s) :
      (ε/2)^2 ≤ dist (K.system.flow (Entropy.Pressure.translate a (f n)) t y) y ^ 2 := by
    have hua : dist (u a) z < ε/8 := hs ha
    have ht := distance_le (K.system.flow (Entropy.Pressure.translate a (f n)) t) (u a) y
    have he : dist (K.system.flow (Entropy.Pressure.translate a (f n)) t (u a)) (u a) =
        dist (K.system.flow (f n) t x) x := dist_move _ (p.direction n) _ _ _
    rw [he] at ht
    exact pow_le_pow_left₀ (by positivity) (by
      linarith only [h,ht,hua,hzy,dist_triangle (u a) z y]) _
  have he := (Finset.sum_le_sum haux).trans (sum_displacement D
    (fun a _ => (p.direction n).translate a) hc hn hy t)
  rw [Finset.sum_const,nsmul_eq_mul,hcard] at he
  exact not_le_of_gt ((div_lt_iff₀ (by positivity : 0 < (ε/2)^2)).mp hM) he

end UniqueCFT.Modular.Table.Spike
end
