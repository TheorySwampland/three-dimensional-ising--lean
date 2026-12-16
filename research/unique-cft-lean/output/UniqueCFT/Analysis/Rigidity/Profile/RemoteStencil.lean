module

public import UniqueCFT.Analysis.Rigidity.Profile.RemoteGap
public import UniqueCFT.Analysis.Rigidity.Profile.Sampling
public import UniqueCFT.Analysis.Rigidity.Profile.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate a distant extra point from its neighboring separated
grid values. The growth exponent in the remote position is fixed
before the interpolation order is chosen. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set Filter
open scoped ContDiff

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {S : Set (Config ι)} {b : ℕ} {C : V ≃L[ℝ] V}
    {f : Grid (Option ι × Fin 3) → V}

theorem Scheme.remote_stencil (h : Scheme b (separation (Option ι)) C f)
    (hS : IsCompact S) (hδ : S ⊆ (separation ι).region) :
    ∃ Q : ℕ, ∀ p : ℕ, ∃ M R : ℝ, 0 ≤ M ∧ 1 ≤ R ∧ ∀ n (x : Config ι), x ∈ S →
      ∀ z : Vector, R ≤ (b:ℝ)^n → R ≤ ‖z‖ → ∀ L : ℝ, 0 ≤ L →
        (∀ u : Grid (Option ι × Fin 3), dist (site b n u) (extend x z) ≤ 1 →
          (b:ℝ)^n ≤ ((separation (Option ι)).val (realPoint u))^2 →
          ‖kernel b C f (site b n u)‖ ≤ L) →
        ‖kernel b C f (extend x z)‖ ≤ M*L+M*‖z‖^Q/((b:ℝ)^n)^p := by
  obtain ⟨Q,hQ⟩ := h.axis_bound (separation_stable _)
  obtain ⟨a,U,ha,ha',hU,hu⟩ := remote_gap hS hδ
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/a) (base_one h.base)
  have hm' := ((div_lt_iff₀ ha).mp hm).le
  have hb := base_pos h.base
  refine ⟨Q,fun p => ?_⟩
  choose K hK hk using hQ p
  let B := ∑ i, K i
  let D := B*((b:ℝ)^m)^Q*3^Q/a^p
  let A := amplification p (Fintype.card (Option ι × Fin 3))
  let R := max U (max (1/a^2) (2*((p:ℝ)+1)/a))
  have hA : 0 < A := amplification_pos _ _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => hK _
  have hD : 0 ≤ D := by unfold D; positivity
  have hR : 1 ≤ R := hU.trans (le_max_left _ _)
  refine ⟨max A (A*D),R,le_max_of_le_left hA.le,hR,fun n x hx z hn hz L hL hgrid => ?_⟩
  have hp := pow_pos hb n
  have h₁ := (le_max_right U _).trans hn
  have h₂ := (le_max_left _ _).trans h₁
  have h₃ := (div_le_iff₀ ha).mp ((le_max_right _ _).trans h₁)
  have ht : ((p:ℝ)+1)*((b:ℝ)^n)⁻¹ ≤ a/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith only [h₃]
  have hw := hu x hx z ((le_max_left U _).trans hz)
  have he (y : Config (Option ι))
      (hy : dist y (extend x z) ≤ ((p:ℝ)+1)*((b:ℝ)^n)⁻¹) :
      ContDiffAt ℝ ∞ (kernel b C f) y ∧ ∀ i,
        ‖iteratedDeriv p (fun t : ℝ => kernel b C f (y+t • Pi.single i 1)) 0‖ ≤ D*‖z‖^Q := by
    obtain ⟨hg,hs⟩ := hw y (hy.trans ht)
    refine ⟨h.smooth.contDiffAt ((separation (Option ι)).region_open.mem_nhds (ha.trans_le hg)),
      fun i => ?_⟩
    have hi : K i ≤ B := Finset.single_le_sum (f := K) (fun _ _ => hK _) (Finset.mem_univ i)
    have hg' := hm'.trans (mul_le_mul_of_nonneg_left hg (pow_nonneg hb.le m))
    refine (hk i m y hg').trans ?_
    have hki := hK i
    have hv := size_pos y
    refine (div_le_div₀ (by positivity) (mul_le_mul
      (mul_le_mul_of_nonneg_right hi (by positivity)) (pow_le_pow_left₀ hv.le hs Q)
      (by positivity) (by positivity)) (by positivity : 0 < a^p)
      (pow_le_pow_left₀ ha.le hg p)).trans_eq ?_
    unfold D
    rw [mul_pow]
    ring
  have hj (u : Grid (Option ι × Fin 3))
      (hy : dist (((b:ℝ)^n)⁻¹ • realPoint u) (extend x z) ≤ ((p:ℝ)+1)*((b:ℝ)^n)⁻¹) :
      ‖kernel b C f (((b:ℝ)^n)⁻¹ • realPoint u)‖ ≤ L := by
    rw [realPoint_site h.base n,inv_smul_smul₀ hp.ne'] at hy ⊢
    exact hgrid u (hy.trans (ht.trans (by linarith only [ha'])))
      (remote_grid h.base n ha h₂ u (hw _ (hy.trans ht)).1)
  have hd := sample_bound (f := kernel b C f) (p := p) (x := extend x z)
    (inv_pos.mpr hp) hL (by positivity : 0 ≤ D*‖z‖^Q)
    (fun y hy => (he y hy).1) (fun y hy => (he y hy).2) hj
  refine hd.trans ?_
  calc
    _ = A*L+(A*D)*‖z‖^Q/((b:ℝ)^n)^p := by
      rw [inv_pow,div_eq_mul_inv]
      unfold A
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) (by positivity))

end UniqueCFT.Rigidity.Profile
end
