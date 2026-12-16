module

public import UniqueCFT.Lattice.Loop.ContactTightShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two large-circle inequalities both improve under contraction
towards the midpoint. The gain from the distance to each circle pays
for the change in the affine allowance at the joining line. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Tight

open Set Metric Curve Reverse Narrow Filter
open scoped Classical Topology

variable {m L ρ r x y D t : ℝ} {o i b : Bool} {z : ℂ} {A : Set Bool}

theorem slack_scale (hρ : 0 < ρ) (ht : t ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    t * slack ρ x - (1-t)*ρ/2 ≤ slack ρ (t*x) := by
  rw [slack,slack,abs_mul,abs_of_pos ht.1]
  rcases le_total 0 (|x|-ρ/2) with h|h
  · rw [max_eq_right h]
    exact le_trans (by linarith only) (le_max_right _ _)
  rw [max_eq_left h,mul_zero]
  exact le_trans (by linarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) hρ.le]) (le_max_left _ _)

theorem height_near (hρ : 0 < ρ) (hD : 8*ρ ≤ D) (hx : |x| ≤ 2*ρ) (hy : 0 ≤ y)
    (he : D^2 ≤ value ρ x y) : D-ρ < y := by
  have hb : slack ρ x ≤ 2*ρ :=
    max_le (by linarith only [hρ]) (by linarith only [hρ,hx])
  have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at ht
  by_contra! hn
  rw [value] at he
  linarith only [ht,he,pow_le_pow_left₀ hy hn 2,mul_le_mul_of_nonneg_left hb hρ.le,
    mul_le_mul_of_nonneg_right hD hρ.le,sq_pos_of_pos hρ]

theorem improve (hρ : 0 < ρ) (ht : t ∈ Ioo (0:ℝ) 1) (hD : 8*ρ ≤ D)
    (hx : |x| ≤ 2*ρ) (hy : |y-(D+ρ)| ≤ 2*ρ)
    (hf : D^2 ≤ value ρ x y) :
    D^2 < value ρ (t*x) (t*y-(t-1)*(D+ρ)) := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h₁ h₂
  have hd : x^2+(y-(D+ρ))^2 < (D+ρ)^2-D^2-ρ^2/2 := by
    linarith only [mul_le_mul_of_nonneg_right hD hρ.le,h₁,h₂,sq_pos_of_pos hρ]
  have hu : t*(x^2+(y-(D+ρ))^2) < (D+ρ)^2-D^2-ρ^2/2 :=
    (mul_le_of_le_one_left (by positivity) ht.2.le).trans_lt hd
  rw [value] at hf ⊢
  linarith only [mul_le_mul_of_nonneg_left (slack_scale hρ ht x) hρ.le,
    mul_le_mul_of_nonneg_left hf ht.1.le,
    mul_lt_mul_of_pos_left hu (sub_pos.mpr ht.2)]

def middle (m L ρ : ℝ) (o : Bool) :=
  (rotation (normalFrame m)).symm (Complex.mk 0 (orient o (L+ρ)))

theorem side_move (m L ρ t : ℝ) (o : Bool) (z : ℂ) :
    side m (t • z-(t-1) • middle m L ρ o) = t*side m z := by
  simp only [side,middle,map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply,Complex.sub_re,
    Complex.smul_re,smul_eq_mul,mul_zero,sub_zero]

theorem sign_mul (i : Bool) (x t : ℝ) : orient i (t*x) = t*orient i x := by
  cases i <;> simp [orient]

theorem height_move (m L ρ t : ℝ) (o : Bool) (z : ℂ) :
    height m o (t • z-(t-1) • middle m L ρ o) = t*height m o z-(t-1)*(L+ρ) := by
  simp only [height,← radial_eq,middle,map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply,
    Complex.sub_im,Complex.smul_im,smul_eq_mul]
  cases o <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false]; ring

theorem high_move (m L ρ t : ℝ) (o b : Bool) (z : ℂ) :
    high m L ρ o b (t • z-(t-1) • middle m L ρ o) =
      t*high m L ρ o b z-(t-1)*(radius L ρ b+ρ) := by
  cases b <;> simp only [high,radius,height_move,ite_true,Bool.false_eq_true,ite_false]; ring

theorem close (hz : z ∈ closure (shape m L ρ o A)) :
    (∀ i, orient i (side m z) ≤ width ρ A i) ∧ |height m o z-L| ≤ 4*ρ ∧
    ∀ b, radius L ρ b ^ 2 ≤ value ρ (side m z) (high m L ρ o b z) := by
  refine ⟨fun i => ?_,?_,fun b => ?_⟩
  · exact closure_minimal (s := shape m L ρ o A)
      (fun _ h => (h.1 i).le) (isClosed_le ((lines_side m).sign i).cont
        (continuous_const (y := width ρ A i))) hz
  · exact closure_minimal (s := shape m L ρ o A)
      (fun _ h => h.2.1.le) (isClosed_le ((lines_height m o).shift L).abs.cont
        (continuous_const (y := 4*ρ))) hz
  exact closure_minimal (s := shape m L ρ o A)
    (fun _ h => (h.2.2 b).le) (isClosed_le (continuous_const (y := radius L ρ b ^ 2))
      (value_cont m L ρ o b)) hz

theorem shape_move (s : Size L ρ r) (m : ℝ) (o : Bool) (A : Set Bool)
    (ht : t < 1) (hp : 0 < t) (hz : z ∈ closure (shape m L ρ o A)) :
    t • z-(t-1) • middle m L ρ o ∈ shape m L ρ o A := by
  obtain ⟨h₁,h₂,h₃⟩ := close hz
  have hx : |side m z| ≤ 2*ρ :=
    abs_le.mpr ⟨neg_le.mp ((h₁ true).trans (width_bds s.pos _ _).2),
      (h₁ false).trans (width_bds s.pos _ _).2⟩
  have hy (b : Bool) : radius L ρ b - ρ < high m L ρ o b z := by
    apply height_near s.pos (s.lower b) hx _ (h₃ b)
    cases b <;> simp only [high,ite_true,ite_false,Bool.false_eq_true] <;>
      linarith only [(abs_le.mp h₂).1,(abs_le.mp h₂).2,s.range.1,s.small,s.pos]
  have hl : L-ρ < height m o z := hy false
  have hu : 10*ρ-ρ < L+12*ρ-height m o z := hy true
  refine ⟨fun i => ?_,?_,fun b => ?_⟩
  · rw [side_move,sign_mul]
    exact (mul_le_mul_of_nonneg_left (h₁ i) hp.le).trans_lt
      (mul_lt_of_lt_one_left ((half_pos s.pos).trans_le (width_bds s.pos _ _).1) ht)
  · rw [height_move]
    exact abs_lt.mpr (by constructor <;> linarith only
      [mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 hp.le,
       mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 hp.le,mul_lt_mul_of_pos_right ht s.pos])
  rw [side_move,high_move]
  apply improve s.pos ⟨hp,ht⟩ (s.lower b) hx _ (h₃ b)
  cases b <;> simp only [high,radius,ite_true,ite_false,Bool.false_eq_true] <;>
    exact abs_le.mpr (by constructor <;> linarith only [hl,hu])

theorem shape_inset (s : Size L ρ r) (m : ℝ) (o : Bool) (A : Set Bool) :
    Inset (shape m L ρ o A) (middle m L ρ o) := by
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 from self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with t ht hp z hz
  exact shape_move s m o A ht hp hz

end UniqueCFT.Entropy.Sweep.ArcLoop.Tight
end
