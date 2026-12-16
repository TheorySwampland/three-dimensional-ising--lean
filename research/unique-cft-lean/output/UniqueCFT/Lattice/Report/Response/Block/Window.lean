module

public import UniqueCFT.Lattice.Report.Response.Block.Panel
import NonzeroQFT.Magnetization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replace each compact test by its value at the fine cell center.
The resulting error is of order one over the block ratio in L². -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Seam (cell)
open scoped NNReal Topology

def weight (n : ℕ) (f : RealTest) (i : Site) := f (latticePoint (n:ℝ)⁻¹ i)

def supBound (f : RealTest) := SchwartzMap.seminorm ℝ 0 0 f

def slope (f : RealTest) : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 1 f, apply_nonneg _ _⟩

def weightError (s n : ℕ) (f : RealTest) (x : Site) :=
  weight n f (owner s x) - weight (s*n) f x

def meshError (ν : CriticalState) (s n : ℕ) (f : RealTest) (σ : SpinConfiguration) :=
  (((s*n : ℕ) : ℝ)^3 * arm ν (s*n))⁻¹ * ∑ x ∈ panel s n, weightError s n f x * spinValue σ x

def field (ν : CriticalState) (n : ℕ) (f : RealTest) (σ : SpinConfiguration) :=
  (arm ν n)⁻¹ * rawMagnetization (n:ℝ)⁻¹ σ f

variable {ν : CriticalState} {s n : ℕ} {A r : ℝ} {f : RealTest}

theorem weight_le (n : ℕ) (f : RealTest) (i : Site) : |weight n f i| ≤ supBound f :=
  SchwartzMap.norm_le_seminorm ℝ f _

theorem test_lipschitz (f : RealTest) : LipschitzWith (slope f) f := by
  apply lipschitzWith_of_nnNorm_fderiv_le f.differentiable
  intro x
  change ‖fderiv ℝ f x‖ ≤ SchwartzMap.seminorm ℝ 0 1 f
  simpa only [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 1 x

theorem weightError_le (hs : 0 < s) (hn : 0 < n) (f : RealTest) (x : Site) :
    |weightError s n f x| ≤ (slope f : ℝ) * (1 / (2*n : ℝ)) := by
  rw [weightError,weight,weight,abs_sub_comm,← Real.dist_eq]
  exact ((test_lipschitz f).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (site_close hs hn (owner_mem hs x)) (slope f).property)

theorem meshError_local (ν : CriticalState) (s n : ℕ) (f : RealTest) :
    SpinLocal (panel s n) (meshError ν s n f) := by
  intro σ τ h
  unfold meshError
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun x hx => by simp only [spinValue,h x hx])

theorem meshError_second (ha : WindowBound ν A) (hs : 0 < s) (hn : 0 < n) (f : RealTest) :
    (∫ σ, (meshError ν s n f σ)^2 ∂ν.val.toMeasure) ≤
      A * ((slope f : ℝ) * (1/(2*n:ℝ)))^2 := by
  have hp := arm_pos ν (s*n)
  have hu := ha _ (Nat.mul_pos hs hn) _ (panel_subset s hn)
    ((slope f : ℝ) * (1/(2*n:ℝ))) (by positivity)
    (weightError s n f) (fun x _ => weightError_le hs hn f x)
  unfold meshError
  simp only [mul_pow, integral_const_mul, inv_pow]
  rw [inv_mul_le_iff₀ (by positivity), arm_sq]
  exact hu.trans_eq (by ring)

theorem eventual_margin (hr : r < 1/2) :
    ∀ᶠ n : ℕ in atTop, r + 1/(2*n:ℝ) < 1/2 := by
  have h : Tendsto (fun n : ℕ => (1:ℝ)/(2*n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
  simpa only [add_zero] using (h.const_add r).eventually_lt_const
    (show r + 0 < 1/2 by rwa [add_zero])

theorem field_eq (ν : CriticalState) (hs : 0 < s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (σ : SpinConfiguration) :
    field ν (s*n) f σ = (((s*n:ℕ):ℝ)^3 * arm ν (s*n))⁻¹ *
      ∑ x ∈ panel s n, weight (s*n) f x * spinValue σ x := by
  have hp : 0 < ((s*n:ℕ):ℝ)⁻¹ := by positivity
  have hw (x : Site) (hx : x ∉ panel s n) : f (latticePoint ((s*n:ℕ):ℝ)⁻¹ x) = 0 := by
    by_contra he
    apply hx
    apply panel_of_inside hs hn hr
    simpa only [Metric.mem_closedBall,dist_zero_right] using hf (subset_tsupport _ he)
  unfold field
  rw [rawMagnetization_apply_eq_tsum hp σ f, tsum_eq_sum (s := panel s n)]
  · simp only [weight,inv_pow,mul_inv,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro x hx
    rw [hw x hx,mul_zero]

end UniqueCFT.Report.Response.Block
end
