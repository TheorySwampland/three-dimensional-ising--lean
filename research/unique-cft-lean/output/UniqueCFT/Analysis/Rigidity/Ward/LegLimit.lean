module

public import UniqueCFT.Analysis.Rigidity.Ward.LegError
public import UniqueCFT.Analysis.Rigidity.Ward.Step
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Evaluating the one-leg identity at the negative logarithmic
lattice scale moves the cutoff to the relative radius. Only the
conjugated calibration error remains. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Real
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →L[ℝ] E} {D Γ S : F →L[ℝ] F} {J : ℝ → F →L[ℝ] F}
    {p δ : E →L[ℝ] F} (hp : ∀ x, p (A x) = D (p x)) (hJ : Flux D J S)
    (hQ : ∀ t x, twist A D (δ + Γ.comp p) t x = (δ + Γ.comp p) x + J t (p x))

include hp hJ hQ

theorem calibrated_twist (P : F →L[ℝ] F) (s t : ℝ) (x : E) :
    flow D t (P (p (flow A (-t) x)) + δ (flow A (-t) x)) -
        ((δ + Γ.comp p) x + J (s-t) (p x)) =
      flow D t ((P - J s - Γ) (flow D (-t) (p x))) := by
  have he := hQ (-t) x
  rw [twist_apply,neg_neg,add_apply,ContinuousLinearMap.comp_apply,flow_intertwine hp] at he
  have hv := hJ.add (-t) s (p x)
  rw [twist_apply,neg_neg] at hv
  rw [flow_intertwine hp,show s-t = -t+s by ring,hv,←add_assoc,←he,
    sub_apply,sub_apply,map_add,map_add,map_sub,map_sub]
  abel

variable {s : ℕ → ℝ} {n : ℕ → ℕ} {α c M N : ℝ} {P : ℕ → F →L[ℝ] F}

theorem calibrated_twist_decay (hD : IsNilpotent D) (τ : ℝ) (hn : Tendsto n atTop atTop)
    (ha : 0 < α) (hs : ∀ᶠ k in atTop, n k * α ≤ s k)
    (hc : 0 < c) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hP : ∀ᶠ k in atTop, ‖P k - J (s k) - Γ‖ ≤
      M/(exp (s k))^c + N*(exp (s k))^(-1/2:ℝ)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x : E,
      ‖flow D (n k*τ) (P k (p (flow A (-(n k*τ)) x)) + δ (flow A (-(n k*τ)) x)) -
        ((δ + Γ.comp p) x + J (s k-n k*τ) (p x))‖ ≤ C*q^(n k)*‖p x‖ := by
  obtain ⟨r,hr,hr',he⟩ := calibration_decay ha hc hM hN hs
  obtain ⟨q,hq,hq'⟩ := exists_between hr'
  obtain ⟨C,hC,h⟩ := conjugate_decay hD τ (R := fun k => P k - J (s k) - Γ)
    hn hr hq (add_nonneg hM hN) (by
      filter_upwards [hP,he] with k hk hk'
      exact hk.trans hk')
  refine ⟨q,hr.trans hq,hq',C,hC,?_⟩
  filter_upwards [h] with k hk x
  rw [calibrated_twist hp hJ hQ]
  exact hk (p x)

theorem calibrated_twist_limit (hD : IsNilpotent D) (τ : ℝ) (hn : Tendsto n atTop atTop)
    (ha : 0 < α) (hs : ∀ᶠ k in atTop, n k * α ≤ s k)
    (hc : 0 < c) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hP : ∀ᶠ k in atTop, ‖P k - J (s k) - Γ‖ ≤
      M/(exp (s k))^c + N*(exp (s k))^(-1/2:ℝ)) (x : E) :
    Tendsto (fun k => flow D (n k*τ)
        (P k (p (flow A (-(n k*τ)) x)) + δ (flow A (-(n k*τ)) x)) -
      ((δ + Γ.comp p) x + J (s k-n k*τ) (p x))) atTop (𝓝 0) := by
  obtain ⟨q,hq,hq',C,_,h⟩ := calibrated_twist_decay hp hJ hQ hD τ hn ha hs hc hM hN hP
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').comp hn).const_mul C).mul_const
    ‖p x‖
  rw [mul_zero,zero_mul] at ht
  exact squeeze_zero_norm' (h.mono fun _ hk => hk x) ht

end UniqueCFT.Rigidity.Ward
end
