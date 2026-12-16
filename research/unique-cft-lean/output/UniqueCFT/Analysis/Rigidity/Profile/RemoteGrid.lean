module

public import UniqueCFT.Analysis.Rigidity.Profile.ConfigMap
public import UniqueCFT.Analysis.Rigidity.Profile.Grid
public import UniqueCFT.Analysis.Rigidity.Profile.Separation
public import UniqueCFT.Analysis.Rigidity.Profile.RemoteScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform estimates at every interpolation node within one unit
of an exterior configuration. The column for the distinguished point
remains far from all retained coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [Fintype ι] {x : Config ι} {z : Vector}
    {b n Q m : ℕ} {D ε R : ℝ} {y : Config (Option ι)}

theorem remote_near (hR : 1 ≤ R) (hx : ‖x‖ ≤ R-1) (hz : 2+2*R ≤ ‖z‖)
    (hy : dist y (extend x z) ≤ 1) :
    ‖drop y‖ ≤ R ∧ 1+2*R ≤ ‖place y none‖ ∧ ‖z‖ ≤ 2*‖place y none‖ ∧
    size y ≤ 2*‖z‖ := by
  have hd : dist (drop y) x ≤ 1 := by
    refine le_trans ?_ hy
    exact (dist_pi_le_iff (dist_nonneg (x := y) (y := extend x z))).mpr
      fun k => dist_le_pi_dist y (extend x z) (some k.1,k.2)
  have hw : dist (place y none) z ≤ 1 := (place_dist_le _ _ none).trans hy
  have hu : ‖z‖ ≤ ‖place y none‖ + 1 := by
    linarith only [le_trans (abs_norm_sub_norm_le (place y none) z) hw,
      neg_le_abs (‖place y none‖-‖z‖)]
  refine ⟨?_,by linarith,by linarith,?_⟩
  · linarith only [(norm_sub_norm_le (drop y) x),show ‖drop y-x‖ ≤ 1 by
      rwa [←dist_eq_norm],hx]
  have hl := norm_sub_norm_le y (extend x z)
  rw [extend_norm,max_eq_right (by linarith : ‖x‖ ≤ ‖z‖),←dist_eq_norm] at hl
  unfold size
  linarith

theorem remote_extent (hb : 2 ≤ b) (hn : (b:ℝ) ≤ (b:ℝ)^n)
    (hz : ‖z‖ ≤ ((b:ℝ)^n)^m) {u : Grid (Option ι × Fin 3)}
    (hu : size (site b n u) ≤ 2*‖z‖) :
    extent u ≤ ((b:ℝ)^n)^(m+2) := by
  have hh := (base_one hb).le.trans hn
  have hh' : 2 ≤ (b:ℝ)^n := (show (2:ℝ) ≤ b by exact_mod_cast hb).trans hn
  refine (extent_of_scale hh u (realPoint_site hb _ u)).trans ?_
  rw [pow_succ,pow_succ]
  refine mul_le_mul_of_nonneg_right (hu.trans ?_) (zero_le_one.trans hh)
  rw [mul_comm]
  exact mul_le_mul hz hh' zero_le_two (by positivity)

variable [DecidableEq ι] [Nontrivial ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {C : V ≃L[ℝ] V} {f : Grid (Option ι × Fin 3) → V}

theorem Scheme.remote_grid (h : Scheme b (separation (Option ι)) C f)
    (hR : 1 ≤ R) (hD : 0 < D) (he : 0 < ε) {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ k y u, ‖site b k y‖ ≤ R → 1+2*R ≤ ‖site b k u‖ →
      ‖normalized C f k (extendGrid y u)‖ ≤ K*((b:ℝ)^k)^Q/‖site b k u‖^(D+ε))
    (hm : (Q:ℝ) ≤ (m:ℝ)*(ε/2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n x z, ‖x‖ ≤ R-1 → 2+2*R ≤ ‖z‖ →
      (b:ℝ) ≤ (b:ℝ)^n → ((b:ℝ)^n)^m ≤ ‖z‖ → ‖z‖ ≤ ((b:ℝ)^n)^(2*m) →
      ∀ u : Grid (Option ι × Fin 3), dist (site b n u) (extend x z) ≤ 1 →
        (b:ℝ)^n ≤ ((separation (Option ι)).val (realPoint u))^2 →
        ‖kernel b C f (site b n u)‖ ≤ B/‖z‖^(D+ε/2) := by
  obtain ⟨B,hB,hb⟩ := h.rapid (2*m+2) 2 (2*m*(0+⌈D+ε/2⌉₊))
  refine ⟨B+K*2^(D+ε),by positivity,?_⟩
  intro n x z hx hz hn hl hr u hy hd
  have hh := (base_one h.base).le.trans hn
  have hp : 0 < (b:ℝ)^n := zero_lt_one.trans_le hh
  have ht : 1 ≤ ‖z‖ := (one_le_pow₀ hh).trans hl
  have hw := zero_lt_one.trans_le ht
  have hδ : 1 ≤ (separation (Option ι)).val (realPoint u) := by
    have hv : 0 ≤ (separation (Option ι)).val (realPoint u) :=
      le_separation_iff.mpr fun _ _ _ => dist_nonneg
    nlinarith only [hh,hd,hv]
  obtain ⟨hx',hz',hv,hs⟩ := remote_near hR hx hz hy
  have ht' := hu n (dropGrid u) (placeGrid u none) hx' hz'
  rw [extendGrid_dropGrid,site_placeGrid] at ht'
  have hf := hb n u (remote_extent h.base hn hr hs) hδ hd
  rw [dist_comm,dist_eq_norm] at hf
  rw [add_div]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (hf.trans ?_)
    (ht'.trans (remote_site hh hK hD he hm hl hv)))
  have hv' := remote_order (j := 0) (D := D+ε/2) hh ht hr
  rw [pow_zero,one_mul] at hv'
  exact div_le_div_of_nonneg_left hB (by positivity) hv'

end UniqueCFT.Rigidity.Profile
end
