module

public import UniqueCFT.Analysis.Rigidity.Profile.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Pure derivative bounds for the weighted kernel on a moving
window, with the growth power independent of derivative order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter
open scoped ContDiff Topology

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ} {δ : Gap ι} {C : V ≃L[ℝ] V}
    {f : Grid ι → V} {L : ℝ}

theorem Scheme.window_bound (h : Scheme b δ C f) (hs : Stable δ L) (B : ℕ → ℝ) :
    ∃ (Q : ℕ) (E : ℕ → ℝ), (∀ p, 0 ≤ E p) ∧
    ∀ n (ε R : ℝ) (v : Vector → Point ι) (g : Vector → ℝ),
      0 < ε → 1 ≤ R → 1 ≤ (b:ℝ)^n * ε → Window δ v g B ε R →
      ∀ (p : ℕ) (x : Vector) (i : Fin 3),
      ‖iteratedDeriv p (fun t : ℝ => g (x+t • Pi.single i 1) •
        kernel b C f (v (x+t • Pi.single i 1))) 0‖ ≤
        E p * (((b:ℝ)^n)^Q * (2*R)^Q) / ε^p := by
  obtain ⟨Q,hQ⟩ := h.axis_bound hs
  choose D hd hD using hQ
  let F := fun p => ∑ j, D p j
  let E := Quadrature.productCost B F
  refine ⟨Q,E,Quadrature.productCost_nonneg B F,?_⟩
  intro n ε R v g he hR he' w p x i
  have hb := base_pos h.base
  have hr := zero_lt_one.trans_le hR
  have hc : ContDiff ℝ ∞ (fun t : ℝ => x+t • Pi.single i 1) := by fun_prop
  rcases w.cases x with ⟨_,hv,hx⟩ | hx
  · obtain ⟨j,hj⟩ := w.axis i
    have hu : v x ∈ δ.region := he.trans_le hx
    have hk : ContDiffAt ℝ ∞ (fun t : ℝ => kernel b C f (v x+t • Pi.single j 1)) 0 := by
      apply ContDiffAt.comp (g := kernel b C f) (f := fun t : ℝ => v x+t • Pi.single j 1)
      · simp only [zero_smul,add_zero]
        exact h.smooth.contDiffAt (δ.region_open.mem_nhds hu)
      · fun_prop
    have hh : 1 ≤ (b:ℝ)^n * δ.val (v x) :=
      he'.trans (mul_le_mul_of_nonneg_left hx (pow_nonneg hb.le _))
    have hh' : size (v x) ≤ 2 * R := by unfold size; linarith
    simp_rw [hj x]
    refine Quadrature.product_bound he (by positivity) (w.smooth.comp hc).contDiffAt hk
      (fun k => w.bound k i x) (fun k => ?_) p
    refine (hD k j n (v x) hh).trans ?_
    have hd' : D k j ≤ F k := Finset.single_le_sum (f := D k)
      (fun i _ => hd k i) (Finset.mem_univ j)
    have hz := size_pos (v x)
    have hd₀ := hd k j
    have hF := hd₀.trans hd'
    rw [←mul_assoc]
    gcongr
  have hx' : (fun t : ℝ => g (x+t • Pi.single i 1) •
      kernel b C f (v (x+t • Pi.single i 1))) =ᶠ[𝓝 0] fun _ => 0 := by
    have ht : Tendsto (fun t : ℝ => x+t • Pi.single i 1) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul,add_zero] using hc.continuous.tendsto 0
    filter_upwards [ht.eventually hx] with t ht'
    simp only [ht',zero_smul]
  rw [hx'.iteratedDeriv_eq p,iteratedDeriv_fun_const_zero,norm_zero]
  have : 0 ≤ E p := Quadrature.productCost_nonneg B F p
  positivity

end UniqueCFT.Rigidity.Profile
end
