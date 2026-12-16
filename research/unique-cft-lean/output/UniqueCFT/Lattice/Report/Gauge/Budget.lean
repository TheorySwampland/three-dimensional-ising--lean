module

public import UniqueCFT.Lattice.Report.Gauge.Screen
public import UniqueCFT.Lattice.Report.ReverseDecay
import Mathlib.Analysis.Normed.Group.Tannery
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summable control for replacing an arbitrary finite collection of
letters. Distances in the second application are divided by a fixed
multiple of the block ratio, chosen before the truncation radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n k j s : ℕ} {z i : Site} {I J T S U : Finset Site}
    {F G X Y : Reading} {r C ρ ε δ m t : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)

def depth (n : ℕ) (z : Site) := latticeRadius z / n - 2

def loss (n : ℕ) (z : Site) := 3 * flux (depth n z)

theorem loss_nonneg (n : ℕ) (z : Site) : 0 ≤ loss n z :=
  mul_nonneg (by norm_num) (flux_nonneg _)

theorem depth_bound (hn : 0 < n) (z : Site) : latticeRadius z ≤ n * (depth n z + 3) := by
  have he : latticeRadius z / n < depth n z + 3 := by unfold depth; omega
  rw [Nat.div_lt_iff_lt_mul hn,mul_comm] at he
  exact he.le

private theorem shells (n : ℕ) (R : ℕ → ℝ)
    (hr : ∀ k, 0 ≤ R k) (he : ∀ᶠ k in atTop, R k ≤ 216 * (2:ℝ)^6 * (3/4:ℝ)^k) :
    Summable (fun k => (2*((n*(k+3):ℕ):ℝ)+1)^3 * (3 * R k)) := by
  have hp := summable_pow_mul_geometric_of_norm_lt_one 3
    (show ‖(3/4:ℝ)‖ < 1 by norm_num)
  refine (hp.mul_left ((8*(n:ℝ)+1)^3 * (3 * (216 * 2^6)))).of_norm_bounded_eventually_nat ?_
  filter_upwards [he,eventually_ge_atTop 1] with k h hk
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (by norm_num) (hr k)))]
  have hk' : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hb : 2*((n*(k+3):ℕ):ℝ)+1 ≤ (8*(n:ℝ)+1)*k := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hb 3)
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3))
    (mul_nonneg (by norm_num) (hr k)) (by positivity)).trans_eq ?_
  ring

private theorem by_radius (n : ℕ) (R : ℕ → ℝ) (hr : ∀ k, 0 ≤ R k)
    (hs : Summable (fun k => (2*((n*(k+3):ℕ):ℝ)+1)^3 * (3 * R k))) :
    Summable (fun u : (Σ k : ℕ, ↥(box (n * (k+3)))) => 3 * R u.1) := by
  apply (summable_sigma_of_nonneg (fun _ => mul_nonneg (by norm_num) (hr _))).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,hs.congr fun k => ?_⟩
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [show ((box (n*(k+3))).card : ℝ) =
    (2*((n*(k+3):ℕ):ℝ)+1)^3 from box_card_cast _]

private theorem radial (hn : 0 < n) (R : ℕ → ℝ) (hr : ∀ k, 0 ≤ R k)
    (he : ∀ᶠ k in atTop, R k ≤ 216 * (2:ℝ)^6 * (3/4:ℝ)^k) :
    Summable (fun z => 3 * R (depth n z)) := by
  let X := Σ k : ℕ, ↥(box (n * (k+3)))
  have hs := by_radius n R hr (shells n R hr he)
  let i : Site → X := fun z => ⟨depth n z,⟨z,mem_box_iff_latticeRadius_le.mpr
    (depth_bound hn z)⟩⟩
  exact hs.comp_injective (show Function.Injective i from
    fun _ _ he => congrArg (fun u : X => u.2.val) he)

theorem loss_summable (hn : 0 < n) : Summable (loss n) :=
  radial hn flux flux_nonneg (Reach.eventually_geometric 0)

def charge (n : ℕ) (t : ℝ) := ∑' z, min (loss n z) t

theorem charge_nonneg (n : ℕ) (ht : 0 ≤ t) : 0 ≤ charge n t :=
  tsum_nonneg fun z => le_min (loss_nonneg n z) ht

theorem charge_summable (hn : 0 < n) (ht : 0 ≤ t) :
    Summable (fun z => min (loss n z) t) :=
  .of_nonneg_of_le (fun z => le_min (loss_nonneg n z) ht)
    (fun _ => min_le_left _ _) (loss_summable hn)

theorem charge_limit (hn : 0 < n) : Tendsto (charge n) (𝓝[≥] 0) (𝓝 0) := by
  have hp (z : Site) : Tendsto (fun t : ℝ => min (loss n z) t) (𝓝[≥] 0) (𝓝 0) := by
    simpa only [id_eq,min_eq_right (loss_nonneg n z)] using
      (tendsto_const_nhds (x := loss n z)).min
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0) (a := (0:ℝ))))
  have hb : ∀ᶠ t : ℝ in 𝓝[≥] 0, ∀ z : Site, ‖min (loss n z) t‖ ≤ loss n z := by
    filter_upwards [self_mem_nhdsWithin] with t ht z
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (loss_nonneg _ _) ht)]
    exact min_le_left _ _
  unfold charge
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f := fun t z => min (loss n z) t) (loss_summable hn) hp hb

theorem fine_limit (hn : 0 < n) :
    Tendsto (fun j => charge (2*n) (3 * flux j)) atTop (𝓝 0) := by
  exact (charge_limit (show 0 < 2*n by omega)).comp (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (Reach.budget_limit 0).const_mul (3:ℝ),
      .of_forall fun j => mul_nonneg (by norm_num) (flux_nonneg j)⟩)

end UniqueCFT.Report.Gauge
end
