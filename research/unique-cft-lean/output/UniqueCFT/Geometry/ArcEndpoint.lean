module

public import UniqueCFT.Geometry.ArcRolling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The small tangent disks continue to the two retained circular
segments. Rotating the normal away from the patch can only increase
the distance to its four-arc trace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

open Set Metric Real

variable {G : CapGraph} {R r a m d : ℝ} {q p u v : Plane}

private theorem endpoint_change (hu : Up u) (hv : Up v) (hd : 0 ≤ d)
    (hp : p = d • u) (hs : |q.2-p.2| ≤ |q.1-p.1|)
    (hx : (q.1-p.1)*(v.1-u.1) ≤ 0) : dot q v ≤ dot q u := by
  have hy := mul_le_mul hs (hv.chord hu) (abs_nonneg _) (abs_nonneg _)
  rw [← abs_mul,← abs_mul,abs_of_nonpos hx] at hy
  have hn : dot p v ≤ dot p u := by
    rw [hp,dot_smul,dot_smul,show dot u u = 1 from hu.unit]
    exact mul_le_mul_of_nonneg_left (dot_le_one hu.unit hv.unit) hd
  unfold dot at hn ⊢
  linarith only [hn,(le_abs_self _).trans hy]

theorem radial_norm (hu : square u = 1) (hd : 0 ≤ d) :
    ‖asComplex (d • u)‖ = d := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hd,Complex.sq_norm]
  change square (d • u) = _
  rw [square_smul,hu,mul_one]

private theorem wall_bound (h : Patch G R r a) (hd : 0 ≤ d)
    (hu : Up u) (hm : 0 ≤ m) (he : G.T + m ≤ d ∨ d + m ≤ G.T)
    (hc : Clear (d • u) m (chain R r a)) :
    ∀ z ∈ G.wall, m ≤ dist z (asComplex (d • u)) := by
  rintro z (⟨x,hx,rfl⟩|⟨hz,_⟩)
  · have hs : x ∈ Prod.fst '' chain R r a := by
      rw [(h.tiny.graph h.outer h.inner).1.extent,← h.endx]
      exact hx
    obtain ⟨p,hp,rfl⟩ := hs
    rw [show G.edge p.1 = asComplex p by exact Complex.ext rfl (h.trace p hp)]
    exact away hm (hc hp)
  have ha := dist_triangle z (asComplex (d • u)) 0
  have hb := dist_triangle (asComplex (d • u)) z 0
  rw [dist_comm _ z] at hb
  rw [dist_zero_right,dist_zero_right,hz,radial_norm hu.unit hd] at ha hb
  rcases he with he|he <;> linarith only [he,ha,hb]

theorem Patch.start_exterior (h : Patch G R r a) (hu : Up u) (hx : u.1 ≤ 0)
    (hm : 0 < m) (hR : 2*m ≤ R) (hr : 2*m ≤ r) :
    ball (asComplex ((G.T+m) • u)) m ⊆ G.bodyᶜ := by
  have hd := add_pos G.pos hm
  have hp : p₀ R r a = G.T • n₀ a := by rw [h.radius,p₀]
  have hc : Clear ((G.T+m) • u) m (chain R r a) := by
    intro q hq
    obtain ⟨v,ht,_⟩ := (h.estimate (by linarith only [hm] : 0 ≤ 2*m) hR hr).split q hq
    have hh := endpoint_change h.tiny.up₀ hu G.pos.le hp
      (ht.slope.trans (le_abs_self _)) (mul_nonpos_of_nonneg_of_nonpos ht.ordered
        (by simpa [n₀] using hx))
    rw [square_sub_comm]
    apply radial_clear hd.le hu.unit h.tiny.up₀.unit hh
    have he := ht.from_start hm.le
    rw [hp,← add_smul] at he
    rwa [square_sub_comm] at he
  rcases CapGraph.one_side (wall_bound h hd.le hu hm.le (.inl le_rfl) hc) with he|he
  · have hp' := he (mem_ball_self hm)
    rw [G.outside (.inl (show (G.T+m)*u.1 ≤ 0 from mul_nonpos_of_nonneg_of_nonpos hd.le hx)),
      radial_norm hu.unit hd.le] at hp'
    linarith only [hp',hm]
  exact he

theorem Patch.exit_interior (h : Patch G R r a) (hu : Up u) (hx : (n₄ a).1 < u.1)
    (hm : 0 < m) (hR : 2*m ≤ R) (hr : 2*m ≤ r) :
    ball (asComplex ((G.T-m) • u)) m ⊆ G.body := by
  have hd : 0 < G.T-m := by linarith only [h.radius,hR,h.inner,hm]
  have hp : p₄ R r a = G.T • n₄ a := by rw [h.radius,closure]
  have hc : Clear ((G.T-m) • u) m (chain R r a) := by
    intro q hq
    obtain ⟨v,_,ht⟩ := (h.estimate (by linarith only [hm] : 0 ≤ 2*m) hR hr).split q hq
    have hh := endpoint_change h.tiny.up₄ hu G.pos.le hp
      (q := q) (by rw [abs_sub_comm,abs_sub_comm q.1]; exact ht.slope.trans (le_abs_self _))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sub_nonneg.mp ht.ordered)) (sub_nonneg.mpr hx.le))
    rw [square_sub_comm]
    apply radial_clear hd.le hu.unit h.tiny.up₄.unit hh
    have he := ht.to_end hm.le
    rw [hp,← sub_smul] at he
    rwa [square_sub_comm] at he
  rcases CapGraph.one_side (wall_bound h hd.le hu hm.le (.inr (by linarith only)) hc)
    with he|he
  · exact he
  have hb : G.b < G.T*u.1 := by
    rw [h.endx,hp,Prod.smul_fst,smul_eq_mul]
    exact mul_lt_mul_of_pos_left hx G.pos
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hm (sub_pos.mpr hb))
  obtain ⟨htm,htr⟩ := lt_min_iff.mp ht'
  have ht₀ : 0 < G.T-t := by linarith only [hd,htm]
  have hv : asComplex ((G.T-t) • u) ∈ ball (asComplex ((G.T-m) • u)) m := by
    rw [mem_ball,← sq_lt_sq₀ dist_nonneg hm.le,dist_sq,← sub_smul,square_smul,hu.unit,mul_one]
    exact sq_lt_sq' (by linarith only [htm,hm]) (by linarith only [ht])
  exfalso
  apply he hv
  have hy : G.b ≤ (G.T-t)*u.1 := by
    linarith only [htr,mul_le_of_le_one_right ht.le ((le_abs_self _).trans hu.bounded.1)]
  rw [G.outside (.inr hy),radial_norm hu.unit ht₀.le]
  exact sub_lt_self _ ht

end UniqueCFT.Geometry.FourArc
end
