module

public import UniqueCFT.Analysis.Rigidity.Newton.Window
public import UniqueCFT.Analysis.Rigidity.Newton.Face
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the angular cutoff outside every root of the face polynomial.
The rescaling identity continues to hold at arbitrarily large reduced
angles provided the original angle is small. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter Polynomial Hadamard
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E]
    {a : E} {m : ℕ} {f g : (E × ℝ) × ℝ → ℝ}

theorem Window.near {p q k : ℕ} {M ρ : ℝ} (h : Window f g a p q k M ρ) :
    ∀ᶠ b in 𝓝 a, Window f g b p q k M ρ := by
  obtain ⟨A,hA,δ,hδ,he⟩ := h.bounds
  filter_upwards [ball_mem_nhds a (half_pos hδ)] with b hb
  refine ⟨h.p_pos,h.q_pos,h.large,h.width,A,hA,δ/2,half_pos hδ,?_⟩
  intro y hy t ht
  have hh : y ∈ ball a δ := mem_ball.mpr ((dist_triangle _ b _).trans_lt (by
    linarith only [mem_ball.mp hy,mem_ball.mp hb]))
  exact he y hh t ⟨ht.1,ht.2.trans (half_le_self hδ.le)⟩

namespace Data.Scale

variable [NormedSpace ℝ E] {d : Data f a m} (s : d.Scale)

theorem face_nonzero : s.face ≠ 0 := by
  obtain ⟨i,hi,hne⟩ := s.factor_nonzero
  intro h
  exact hne (by rw [← s.face_lower hi,h,coeff_zero])

theorem endpoints : ∀ᶠ M in atTop, s.reduced ((a,0),-M) ≠ 0 ∧ s.reduced ((a,0),M) ≠ 0 := by
  obtain ⟨C,hC⟩ := ((Polynomial.finite_setOfPred_isRoot s.face_nonzero).image
    (fun x : ℝ => |x|)).bddAbove
  filter_upwards [eventually_gt_atTop C] with M hM
  have hn (u : ℝ) (hu : M ≤ |u|) : s.reduced ((a,0),u) ≠ 0 := by
    rw [s.eval_face]
    exact fun h => hM.not_ge (hu.trans (hC ⟨u,h,rfl⟩))
  exact ⟨hn _ (by rw [abs_neg]; exact le_abs_self M),hn _ (le_abs_self M)⟩

theorem unscaled :
    ∃ ε > (0:ℝ), ∀ y ∈ ball a ε, ∀ t ∈ Ioc (0:ℝ) ε, ∀ u : ℝ, |u| ≤ ε →
      |f ((y,t^s.p),u)| = (t^s.q)^(m+1) * |s.reduced ((y,t),u/t^s.q)| := by
  let T := fun z : (E × ℝ) × ℝ => ((z.1.1,z.1.2^s.p),z.2)
  have hc : Continuous T := ((continuous_fst.fst).prodMk
    ((continuous_fst.snd).pow s.p)).prodMk continuous_snd
  have ht : Tendsto T (𝓝 ((a,0),0)) (𝓝 ((a,0),0)) :=
    hc.tendsto' _ _ (by simp only [T,zero_pow s.p_pos.ne'])
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff_ball.mp (ht.eventually d.expansion)
  refine ⟨ε/2,half_pos hε,?_⟩
  intro y hy t h u hu
  have hv : ((y,t),u) ∈ ball ((a,(0:ℝ)),(0:ℝ)) ε := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff,
      Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_pos h.1]
    exact ⟨⟨(mem_ball.mp hy).trans (half_lt_self hε),h.2.trans_lt (half_lt_self hε)⟩,
      hu.trans_lt (half_lt_self hε)⟩
  have hr : s.rescale ((y,t),u/t^s.q) = ((y,t^s.p),u) := by
    simp only [rescale,mul_div_cancel₀ _ (pow_pos h.1 s.q).ne']
  have eq := s.identity ((y,t),u/t^s.q) (by rw [hr]; exact he _ hv)
  rw [hr,pow_mul] at eq
  rw [eq,abs_mul,abs_of_pos (pow_pos (pow_pos h.1 s.q) (m+1))]

end Data.Scale
end UniqueCFT.Rigidity.Newton
end
