module

public import UniqueCFT.Geometry.Wedge.Ray
import Mathlib.Tactic.FunProp

/-!
# Four moving corners with no exact ratio at finite index

Both left motions and both right motions may vary. The comparison
of distances survives the matrix limit, the geometric limit and
finally approximation by vectors of the two cyclic test orbits.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge.Corner

open Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ω : H} {η : ℕ → ℕ → ℝ}

private theorem distance_of_four {Y C Q P : ℕ → H} {y c q p e : H}
    (hy : Tendsto Y atTop (𝓝 y)) (hc : Tendsto C atTop (𝓝 c))
    (hq : Tendsto Q atTop (𝓝 q)) (hp : Tendsto P atTop (𝓝 p))
    (hv : Vanishing η) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ j in atTop, Four Ω (Y j) (C j) (Q j) (P j) e K (η j)) :
    dist y c ≤ dist q p + 2 * dist c e := by
  have hδ (δ : ℝ) (hδ : 0 < δ) : dist y c ≤ dist q p + 2 * dist c e + K * δ := by
    refine le_of_tendsto_of_tendsto (hy.dist hc)
      (((hq.dist hp).add (tendsto_const_nhds.mul (hc.dist tendsto_const_nhds))).add
        tendsto_const_nhds) ?_
    filter_upwards [h,hv δ hδ] with j hj hd
    obtain ⟨Y',C',Q',P',hy',hc',hq',hp',hw⟩ := hj
    exact Comparison.le (Ω := Ω) (η := η j) (d := dist (Q j) (P j))
      ⟨Y',C',_,hy',hc',hq'.dist hp',hw⟩ hk hd
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht' := (ht.const_mul K).const_add (dist q p + 2 * dist c e)
  rw [mul_zero,add_zero] at ht'
  exact ge_of_tendsto ht' (eventually_mem_nhdsWithin.mono hδ)

theorem ratio_of_four {Y C Q P : ℕ → Motion H} {y c q p : Motion H} {D E : Set H}
    (hy : StrongLimit Y atTop y) (hc : StrongLimit C atTop c)
    (hq : StrongLimit Q atTop q) (hp : StrongLimit P atTop p)
    (hd : Dense D) (he : Dense E) (hv : Vanishing η)
    (h : ∀ x ∈ D, ∀ z ∈ D, ∀ e ∈ E, ∃ K, 0 ≤ K ∧ ∀ᶠ j in atTop,
      Four Ω (Y j x) (C j z) (Q j x) (P j z) e K (η j)) :
    y⁻¹ * c = q⁻¹ * p := by
  have h₀ (x : H) (hx : x ∈ D) (z : H) (hz : z ∈ D) : dist (y x) (c z) ≤ dist (q x) (p z) := by
    have h₁ : c z ∈ {e | dist (y x) (c z) ≤ dist (q x) (p z) + 2 * dist (c z) e} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop)) (he (c z))
      intro e he'
      obtain ⟨K,hk,hK⟩ := h x hx z hz e he'
      exact distance_of_four (hy x) (hc z) (hq x) (hp z) hv hk hK
    simpa using h₁
  have h₁ (x z : H) : dist (y x) (c z) ≤ dist (q x) (p z) := by
    refine closure_minimal (t := {a | dist (y a) (c z) ≤ dist (q a) (p z)})
      ?_ (isClosed_le (by fun_prop) (by fun_prop)) (hd x)
    intro a ha
    exact closure_minimal (t := {b | dist (y a) (c b) ≤ dist (q a) (p b)})
      (h₀ a ha) (isClosed_le (by fun_prop) (by fun_prop)) (hd z)
  ext z
  apply y.injective
  have hh := h₁ (q.symm (p z)) z
  rw [q.apply_symm_apply,dist_self] at hh
  change y (y.symm (c z)) = y (q.symm (p z))
  rw [y.apply_symm_apply]
  exact (dist_le_zero.mp hh).symm

end UniqueCFT.Geometry.Wedge.Corner
end
