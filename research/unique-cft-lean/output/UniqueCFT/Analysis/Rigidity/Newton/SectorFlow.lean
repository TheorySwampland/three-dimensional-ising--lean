module

public import UniqueCFT.Analysis.Rigidity.Newton.SectorSquare
public import UniqueCFT.Analysis.Rigidity.Newton.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local contraction in one closed square sector and a path to the
zero set at fixed tangential parameter. Only the first path needs to
vary Lipschitz continuously with the initial point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Sector

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

def centered (a : E) (v : E × (ℝ × ℝ) → ℝ) (x : E × (ℝ × ℝ)) :=
  v (a+x.1,x.2)

def Escape (v : E × (ℝ × ℝ) → ℝ) (y : E) (x : ℝ × ℝ) (r C α : ℝ) : Prop :=
  ∃ q : ℝ → ℝ × ℝ, q 0 = x ∧ v (y,q 1) = 0 ∧
    (∀ t ∈ Icc (0:ℝ) 1, ‖q t‖ ≤ r ∧ v (y,q t) ≤ C*v (y,x)) ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖q s - q t‖ ≤ C*(v (y,x))^α*|s-t|

structure Flow [NormedSpace ℝ E] (i : Sector) (v : E × (ℝ × ℝ) → ℝ) where
  δ : ℝ
  C : ℝ
  α : ℝ
  pos : 0 < δ
  one : 1 ≤ C
  power : α ∈ Ioc (0:ℝ) 1
  path : ℝ → E → ℝ → ℝ → ℝ × ℝ
  norm : ∀ y : E, ‖y‖ < δ → ∀ r ∈ Icc (0:ℝ) δ, ∀ u ∈ Icc (-1:ℝ) 1,
    ∀ t ∈ Icc (0:ℝ) 1, ‖path t y r u‖ = t*r
  finish : ∀ y r u, path 1 y r u = i.point r u
  height : ∀ y : E, ‖y‖ < δ → ∀ r ∈ Icc (0:ℝ) δ, ∀ u ∈ Icc (-1:ℝ) 1,
    ∀ t ∈ Icc (0:ℝ) 1, v (t • y,path t y r u) ≤ C*v (y,i.point r u)
  speed : ∀ y : E, ‖y‖ < δ → ∀ r ∈ Icc (0:ℝ) δ, ∀ u ∈ Icc (-1:ℝ) 1,
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖path s y r u - path t y r u‖ ≤ C*max ‖y‖ r*|s-t|
  space : ∀ y : E, ‖y‖ < δ → ∀ r ∈ Icc (0:ℝ) δ, ∀ u ∈ Icc (-1:ℝ) 1,
    ∀ z : E, ‖z‖ < δ → ∀ d ∈ Icc (0:ℝ) δ, ∀ w ∈ Icc (-1:ℝ) 1,
    ∀ t ∈ Icc (0:ℝ) 1,
      ‖path t y r u - path t z d w‖ ≤ C*max ‖y-z‖ ‖i.point r u-i.point d w‖
  side : ∀ y : E, ‖y‖ < δ → ∀ r ∈ Icc (0:ℝ) δ, ∀ u ∈ Icc (-1:ℝ) 1,
    ∀ t ∈ Icc (0:ℝ) 1, ‖path t y r u - t • i.point r u‖ ≤ C*(r*(1-|u|))
  escape : ∀ y : E, ‖y‖ < δ → ∀ r ∈ Icc (0:ℝ) δ, ∀ u ∈ Icc (-1:ℝ) 1,
    ∀ β ∈ Ioc (0:ℝ) α, Escape v y (i.point r u) r C β

variable {v : E × (ℝ × ℝ) → ℝ} {a y z : E} {K R r u t : ℝ}
    {B : Finset (Track E)} (h : Regular B a R K) (i : Sector)

def drift (t : ℝ) (y z : E) (r u : ℝ) :=
  i.point (t*r) (h.map (a+y,r) (a+z,t*r) u)

theorem drift_one (y : E) (r u : ℝ) : drift h i 1 y y r u = i.point r u := by
  rw [drift,one_mul,h.map_id]

theorem drift_zero (ht : t*r = 0) : drift h i t y z r u = 0 := by
  rw [drift,ht,zero_point]

theorem drift_args (hy : ‖y‖ < R) (hz : ‖z‖ < R) (hr : r ∈ Icc (0:ℝ) R)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : 0 < t*r) :
    Domain a R (a+y,r) ∧ Domain a R (a+z,t*r) ∧ t*r ≤ r := by
  have he := mul_le_of_le_one_left hr.1 ht.2
  exact ⟨⟨by simpa [mem_ball] using hy,hp.trans_le he,hr.2⟩,
    ⟨by simpa [mem_ball] using hz,hp,he.trans hr.2⟩,he⟩

theorem drift_norm (hy : ‖y‖ < R) (hz : ‖z‖ < R) (hr : r ∈ Icc (0:ℝ) R)
    (hu : u ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖drift h i t y z r u‖ = t*r := by
  rcases (mul_nonneg ht.1 hr.1).eq_or_lt with he|hp
  · rw [drift_zero h i he.symm,norm_zero,he]
  obtain ⟨hf,hg,hh⟩ := drift_args (a := a) hy hz hr ht hp
  exact i.point_norm hp.le (h.map_mem hf hg hh hu)

theorem drift_side (hy : ‖y‖ < R) (hz : ‖z‖ < R) (hr : r ∈ Icc (0:ℝ) R)
    (hu : u ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖drift h i t y z r u - t • i.point r u‖ ≤ (K+1)*(r*(1-|u|)) := by
  rw [smul_point,drift,i.point_angle (mul_nonneg ht.1 hr.1)]
  have hn := sub_nonneg.mpr (abs_le.mpr hu : |u| ≤ 1)
  have hk := zero_le_one.trans h.one
  rcases (mul_nonneg ht.1 hr.1).eq_or_lt with he|hp
  · rw [← he,zero_mul]
    exact mul_nonneg (by linarith only [hk]) (mul_nonneg hr.1 hn)
  obtain ⟨hf,hg,hh⟩ := drift_args (a := a) hy hz hr ht hp
  obtain ⟨c,hc,he⟩ : ∃ c : ℝ, (fun _ => c) ∈ B ∧ |u-c| = 1-|u| := by
    rcases le_total 0 u with he|he
    · exact ⟨1,h.top,by rw [abs_of_nonpos (sub_nonpos.mpr hu.2),abs_of_nonneg he,neg_sub]⟩
    exact ⟨-1,h.bottom,by rw [abs_of_nonneg (sub_nonneg.mpr hu.1),abs_of_nonpos he]; ring⟩
  have hb : |h.map (a+y,r) (a+z,t*r) u-c| ≤ K*|u-c| := h.map_track hf hg hh hu hc
  have hl := abs_sub_le (h.map (a+y,r) (a+z,t*r) u) c u
  rw [abs_sub_comm c u,he] at hl
  rw [he] at hb
  refine (mul_le_mul hh (show |h.map (a+y,r) (a+z,t*r) u-u| ≤ (K+1)*(1-|u|) from
    by linarith only [hb,hl]) (abs_nonneg _) hr.1).trans_eq ?_
  ring

end UniqueCFT.Rigidity.Newton.Sector
end
