module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform short-distance expansion at arbitrary real positions.
The grid comparison only has to hold in a slightly enlarged band at
the scale chosen for the pair. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Set Filter
open scoped Topology ContDiff

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : ι} {x : Config ι} {s : Vector} {S : Set (Config ι)} {F : Config (Option ι) → V}
    {b d M : ℕ}

theorem Samples.result (ha : Samples b d M S i F) (hb : 2 ≤ b) (hd : 0 < d)
    (hf : Bounds b S i F) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ x ∈ S, ∀ s : Vector,
      0 < ‖s‖ → ‖s‖ < r → ‖F (insertAt i x s)‖ ≤ K*‖s‖^M := by
  obtain ⟨Q,hQ⟩ := hf
  let p := (d+1)*Q + d*M
  obtain ⟨r,D,hr,hD,hf⟩ := hQ p
  obtain ⟨u,K,hu,hK,hs⟩ := ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.and
    ((tendsto_pow_atTop_atTop_of_one_lt (base_one hb)).eventually
      (eventually_ge_atTop (4*((p:ℝ)+1)))))
  obtain ⟨r₀,hr₀,hk⟩ := choose_scale hb hd N
  let A := amplification p (Fintype.card (Option ι × Fin 3))
  have hA : 0 < A := amplification_pos _ _
  refine ⟨min r₀ (min r u/2),A*(K+D*2^p),lt_min hr₀
    (half_pos (lt_min hr hu)),by positivity,?_⟩
  intro x hx s hs' hδ
  obtain ⟨k,hk,h₁,h₂⟩ := hk _ hs' (hδ.le.trans (min_le_left _ _))
  obtain ⟨hz,hp⟩ := hN k hk
  let H := (b:ℝ)^level d k
  let T := (b:ℝ)^k
  have hH : 0 < H := pow_pos (base_pos hb) _
  have hT : 0 < T := pow_pos (base_pos hb) _
  have h₂' : (1:ℝ) ≤ T/2 := by
    change 4*((p:ℝ)+1) ≤ T at hp
    linarith only [hp,Nat.cast_nonneg (α := ℝ) p]
  have hm : 2*‖s‖ ≤ min r u := by
    linarith only [(lt_min_iff.mp hδ).2]
  let Y := insertAt i x s
  let D' := D*H^Q/(T/2/H)^p
  have h₃ (y : Config (Option ι)) (hy : dist y Y ≤ ((p:ℝ)+1)*H⁻¹) :
      ContDiffAt ℝ ∞ F y ∧ ∀ j,
        ‖iteratedDeriv p (fun t : ℝ => F (y+t • Pi.single j 1)) 0‖ ≤ D' := by
    obtain ⟨hl,hr',hv,_⟩ := stencil_range hp hH h₁ h₂ hm hy
    obtain ⟨h₄,h₅⟩ := hf (level d k) x hx y (hl.trans (min_le_left _ _))
      (hr'.trans (min_le_left _ _)) (h₂'.trans hv)
    have he : T/2/H ≤ radius i y := (div_le_iff₀' hH).mpr hv
    exact ⟨h₄,fun j => (h₅ j).trans (div_le_div_of_nonneg_left
      (by positivity : 0 ≤ D*H^Q) (by positivity : 0 < (T/2/H)^p)
      (pow_le_pow_left₀ (by positivity) he _))⟩
  have h₆ (z : Grid (Option ι × Fin 3)) (hy : dist (H⁻¹ • realPoint z) Y ≤ ((p:ℝ)+1)*H⁻¹) :
      ‖F (H⁻¹ • realPoint z)‖ ≤ K/T^(d*M) := by
    obtain ⟨hl,_,hv,hw⟩ := stencil_range hp hH h₁ h₂ hm hy
    have he : H⁻¹ • realPoint z = site b (level d k) z := by
      funext j
      exact (div_eq_inv_mul _ _).symm
    rw [he] at hl hv hw ⊢
    exact hz x hx z (hl.trans (min_le_right _ _)) hv hw
  have h₇ := sample_bound (f := F) (x := Y) (p := p) (inv_pos.mpr hH)
    (by positivity : 0 ≤ K/T^(d*M)) (by unfold D'; positivity : 0 ≤ D')
    (fun y hy => (h₃ y hy).1) (fun y hy => (h₃ y hy).2) h₆
  have ht : (T^d)⁻¹ ≤ ‖s‖ := by
    have hv : T ≤ T^(d+1)*‖s‖ := by rw [←level_pow]; exact h₁
    rw [pow_succ',mul_assoc] at hv
    exact (inv_le_iff_one_le_mul₀' (pow_pos hT d)).mpr ((le_mul_iff_one_le_right hT).mp hv)
  have h₈ : (T^(d*M))⁻¹ ≤ ‖s‖^M := by
    rw [pow_mul,←inv_pow]
    exact pow_le_pow_left₀ (by positivity) ht _
  refine h₇.trans ?_
  unfold D'
  rw [cost_eq (d := d) (M := M) rfl hT (level_pow b d k),←add_div,div_eq_mul_inv,←mul_assoc]
  exact mul_le_mul_of_nonneg_left h₈ (by positivity)

end UniqueCFT.Rigidity.Profile.Short
end
