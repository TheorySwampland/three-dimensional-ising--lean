module

public import UniqueCFT.Analysis.Rigidity.Newton.SectorFlow
import Mathlib.Tactic.Linarith

/-! Restricting the comparison, short path and interpolation estimates
to the same neighborhood. At the central face the residual vanishes,
so the comparison extends to zero by direct evaluation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Sector

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

structure Data (i : Sector) (v : E × (ℝ × ℝ) → ℝ) (a : E) where
  B : Finset (Track E)
  R : ℝ
  K : ℝ
  C : ℝ
  D : ℝ
  α : ℝ
  radius : R ≤ 1
  regular : Regular B a R K
  price : 1 ≤ C
  cost : 1 ≤ D
  power : α ∈ Ioc (0:ℝ) 1
  nonneg : ∀ x, 0 ≤ v x
  zero : ∀ y : E, ‖y‖ < R → v (a+y,0) = 0
  compare : ∀ y : E, ‖y‖ < R → ∀ r ∈ Ioc (0:ℝ) R, ∀ u ∈ Icc (-1:ℝ) 1,
    ∀ z : E, ‖z‖ < R → ∀ s ∈ Ioc (0:ℝ) r, ∀ w ∈ Icc (-1:ℝ) 1,
    (∀ b ∈ B, |w-b (a+z,s)| ≤ max K (1+D)*|u-b (a+y,r)|) →
    v (a+z,i.point s w) ≤ C*v (a+y,i.point r u)
  short : ∀ y : E, ‖y‖ < R → ∀ r ∈ Ioc (0:ℝ) R, ∀ u ∈ Icc (-1:ℝ) 1,
    r ≤ D*v (a+y,i.point r u)^α ∨
      ∃ b ∈ B, v (a+y,i.point r (b (a+y,r))) = 0 ∧
        |u-b (a+y,r)| ≤ D*v (a+y,i.point r u)^α ∧
        ∀ c ∈ B, |u-b (a+y,r)| ≤ D*|u-c (a+y,r)|

variable {v : E × (ℝ × ℝ) → ℝ} {a y z : E} {i : Sector} {r u t : ℝ}

theorem data [NormedSpace ℝ E] (hv : ∀ x, 0 ≤ v x) (hz : ∀ᶠ y in 𝓝 a, v (y,0) = 0)
    (p : Targets (i.slice v) a (-1) 1) {R K : ℝ} (h : Regular p.B a R K) :
    Nonempty (Data i v a) := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp hz
  obtain ⟨D,hD,α,hα,d,hd,hs⟩ := p.short
  obtain ⟨C,hC,e,he',hc⟩ := p.compare (max K (1+D)) (h.one.trans (le_max_left _ _))
  let ρ := min 1 (min R (min δ (min d e)))
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min h.pos (lt_min hδ (lt_min hd he')))
  have hρ' : ρ ≤ 1 ∧ ρ ≤ R ∧ ρ ≤ δ ∧ ρ ≤ d ∧ ρ ≤ e := by
    simpa only [le_min_iff,ρ] using (le_refl ρ)
  obtain ⟨hl,hR,hδ',hd',he''⟩ := hρ'
  have hw {y : E} (hy : ‖y‖ < ρ) : dist (a+y) a < ρ := by simpa using hy
  refine ⟨⟨p.B,ρ,K,C,D,α,hl,h.restrict hρ hR,hC,hD,hα,hv,fun _ hy =>
    he ((hw hy).trans_le hδ'),?_,?_⟩⟩
  · intro y hy r hr u hu z hz' s hs' w hq hh
    have hi := hc (a+y) ((hw hy).trans_le he'') r ⟨hr.1,hr.2.trans he''⟩ u hu
      (a+z) ((hw hz').trans_le he'') s hs' w hq hh
    simpa only [slice,abs_of_nonneg (hv _)] using hi
  intro y hy r hr u hu
  have ht := hs (a+y) ((hw hy).trans_le hd') r ⟨hr.1,hr.2.trans hd'⟩ u hu
  simpa only [slice,abs_of_nonneg (hv _)] using ht

namespace Data

variable (p : Data i v a)

theorem drift_height (hy : ‖y‖ < p.R) (hz : ‖z‖ < p.R) (hr : r ∈ Icc (0:ℝ) p.R)
    (hu : u ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    v (a+z,drift p.regular i t y z r u) ≤ p.C * v (a+y,i.point r u) := by
  rcases (mul_nonneg ht.1 hr.1).eq_or_lt with he|hp
  · rw [drift_zero _ _ he.symm,p.zero z hz]
    exact mul_nonneg (zero_le_one.trans p.price) (p.nonneg _)
  obtain ⟨hf,hg,hh⟩ := drift_args (a := a) hy hz hr ht hp
  exact p.compare y hy r hf.2 u hu z hz (t*r) ⟨hp,hh⟩ _ (p.regular.map_mem hf hg hh hu)
    (fun _ hb => (p.regular.map_track hf hg hh hu hb).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))

end Data
end UniqueCFT.Rigidity.Newton.Sector
end
