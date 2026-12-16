module

public import UniqueCFT.Geometry.ArcWall

/-! The sign of a supporting arc places its entire open disk on the
correct side of the cap. The test point is displaced vertically by less
than both a quarter of the disk height and the vertical radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.CapGraph

open Metric Set

variable {g : CapGraph} {p c n : Plane} {s : ℝ}

private theorem contact (h : p.1 ∈ Icc 0 g.b) (hh : g.height p.1 = p.2) :
    |p.1| < g.T / 2 ∧ g.T / 2 ≤ p.2 := by
  have hx : |p.1| < g.T / 2 := by rw [abs_of_nonneg h.1]; linarith [g.pos,g.short,h.2]
  exact ⟨hx, hh ▸ (g.height_range hx.le).1⟩

theorem positive_disk (hs : 0 < s) (hn : Up n) (hc : c = p - s • n)
    (h : p.1 ∈ Icc 0 g.b) (hh : g.height p.1 = p.2)
    (hw : ∀ z ∈ g.wall, s ≤ dist z (asComplex c)) :
    ball (asComplex c) s ⊆ g.body := by
  rcases one_side hw with hu | hu
  · exact hu
  obtain ⟨hx, hy⟩ := contact h hh
  obtain ⟨d, hd, he⟩ := exists_between (lt_min (mul_pos hs hn.pos)
    (show (0 : ℝ) < g.T / 4 by linarith [g.pos]))
  obtain ⟨hd', ht⟩ := lt_min_iff.mp he
  let q : Plane := (p.1,p.2-d)
  have hq : asComplex q ∈ g.strip := ⟨hx, show 0 < p.2-d by linarith [g.pos]⟩
  have hb : asComplex q ∈ ball (asComplex c) s := by
    rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hs.le, dist_sq, hc]
    have heq : square (q - (p - s • n)) = s ^ 2 * square n + d * (d - 2 * (s*n.2)) := by
      simp only [q, square, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    rw [heq, hn.unit, mul_one, add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg hd (by linarith)
  exfalso
  apply hu hb
  rw [g.on_strip hq]
  change p.2-d < g.height p.1
  rw [hh]
  linarith

theorem negative_disk (hs : 0 < s) (hn : Up n) (hc : c = p - (-s) • n)
    (h : p.1 ∈ Icc 0 g.b) (hh : g.height p.1 = p.2)
    (hw : ∀ z ∈ g.wall, s ≤ dist z (asComplex c)) :
    ball (asComplex c) s ⊆ g.bodyᶜ := by
  rcases one_side hw with hu | hu
  · obtain ⟨hx, hy⟩ := contact h hh
    let d := s * n.2
    have hd : 0 < d := mul_pos hs hn.pos
    let q : Plane := (p.1,p.2+d)
    have hq : asComplex q ∈ g.strip := ⟨hx, show 0 < p.2+d by linarith [g.pos]⟩
    have hb : asComplex q ∈ ball (asComplex c) s := by
      rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hs.le, dist_sq, hc]
      have heq : square (q - (p - (-s) • n)) = s ^ 2 * square n - d ^ 2 := by
        simp only [q, d, square, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        ring
      rw [heq, hn.unit, mul_one]
      exact sub_lt_self _ (sq_pos_of_pos hd)
    have hh' : p.2+d < g.height p.1 := (g.on_strip hq).mp (hu hb)
    linarith
  exact hu

end UniqueCFT.Geometry.CapGraph
end
