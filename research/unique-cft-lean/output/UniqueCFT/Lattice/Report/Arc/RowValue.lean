module

public import UniqueCFT.Lattice.Report.Arc.RowCost
public import UniqueCFT.Lattice.Report.Arc.RowTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Existence and quantitative locality of the limit. Comparing to
the row at the last common radius controls both uniform variation and
independence of any fixed exterior used in the original rows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Regular

open QFTModel.Ising3D Null Filter
open scoped Classical Topology

variable {Y : Type} (a : Y) {M : ℕ} {F : Row Y} (h : Regular M F)

include h

theorem anchor_limit (f : ↥(localized Y)) (x : Site → Y) :
    Tendsto (fun j => F j x (fun _ => a) f.val) atTop (𝓝 (rowValue a F f x)) := by
  obtain ⟨q,K,_,hc⟩ := h.weighted a 2
  exact tendsto_nhds_limUnder
    (power_limit (C := K*Null.gauge q f) fun n => hc n x (fun _ => a) (fun _ => a) f)

theorem rapid_tail (p : ℕ) : ∃ q : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (j : ℕ) (x e : Site → Y) (f : ↥(localized Y)),
      (1+(j:ℝ))^p * |F j x e f.val - rowValue a F f x| ≤ K * Null.gauge q f := by
  obtain ⟨q,C,hC,hc⟩ := h.weighted a (p+2)
  refine ⟨q,C*∑' n, spare n,mul_nonneg hC (tsum_nonneg spare_pos),?_⟩
  intro j x e f
  exact (row_tail (p := p) e (h.anchor_limit a f x)
    (fun k _ b c => hc k x b c f)).trans_eq (mul_right_comm _ _ _)

theorem row_tendsto (f : ↥(localized Y)) (x e : Site → Y) :
    Tendsto (fun j => F j x e f.val) atTop (𝓝 (rowValue a F f x)) := by
  obtain ⟨q,K,_,hc⟩ := h.rapid_tail a 1
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K*Null.gauge q f)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) ht
  rw [Real.dist_eq,← mul_div_assoc,mul_one,le_div_iff₀' (by positivity),add_comm (j:ℝ)]
  simpa only [pow_one] using hc j x e f

theorem probe_bound (p : ℕ) : ∃ q : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (f : ↥(localized Y)) (z : Probe Y), z.weight^p * |z.read (rowValue a F f)| ≤
      K * Null.gauge q f := by
  obtain ⟨q,K,hK,ht⟩ := h.rapid_tail a p
  obtain ⟨d,C,hC,hg⟩ := h.growth
  refine ⟨q,C+2*K,by positivity,?_⟩
  intro f z
  let e : Site → Y := fun _ => a
  have hq : 0 ≤ Null.gauge q f := apply_nonneg _ _
  cases z with
  | point x =>
    have hh := scale_bound (F 0 x e) (by positivity) (hg 0 x e) hq (gauge_point q f)
    have hu := ht 0 x e f
    simp only [Nat.cast_zero,add_zero,one_pow,one_mul,mul_one] at hh hu
    simp only [Probe.weight,one_pow,one_mul,Probe.point_apply]
    have hx := abs_sub_le (rowValue a F f x) (F 0 x e f.val) 0
    rw [sub_zero,sub_zero,abs_sub_comm (rowValue _ _ _ _)] at hx
    linarith only [hh,hu,hx,mul_nonneg hK hq]
  | variation m x y he =>
    have hh : F m x e f.val = F m y e f.val := h.localAt m e f.val x y he
    have hx := abs_sub_le (rowValue a F f x) (F m x e f.val) (rowValue a F f y)
    rw [abs_sub_comm (rowValue _ _ _ x) (F m x e f.val)] at hx
    have hu := ht m x e f
    rw [hh] at hx hu
    rw [Probe.weight,Probe.variation_apply]
    refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (1+(m:ℝ))^p)).trans ?_
    rw [mul_add]
    exact (add_le_add hu (ht m y e f)).trans (by linarith only [mul_nonneg hC hq])

end UniqueCFT.Report.Arc.Regular
end
