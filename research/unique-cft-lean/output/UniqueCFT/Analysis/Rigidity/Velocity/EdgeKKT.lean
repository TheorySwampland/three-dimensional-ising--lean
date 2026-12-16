module

public import UniqueCFT.Analysis.Rigidity.Velocity.EdgeLength
public import UniqueCFT.Analysis.Rigidity.Velocity.EdgeForce
public import UniqueCFT.Analysis.Rigidity.Velocity.Project
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Extremal finite configurations for an increment bound. The
weights are symmetric and supported on pairs attaining the optimal
Lipschitz ratio. The force at each point is an inward normal to its
own target. One bounded target suffices for attainment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Edge

open Set Finset
open scoped RealInnerProductSpace Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {x w : ι → E} {S : ι → Set E} {p : ι → ι → ℝ} {D L m : ℝ}

structure Extremal (x : ι → E) (S : ι → Set E) (D : ℝ) (w : ι → E)
    (p : ι → ι → ℝ) : Prop where
  pos : 0 < D
  point : ∀ i,w i ∈ S i
  bound : ∀ i j, ‖w i-w j‖ ≤ D * ‖x i-x j‖
  nonneg : ∀ i j,0 ≤ p i j
  symmetric : ∀ i j,p i j = p j i
  total : (∑ i,∑ j,p i j) = 2
  diagonal : ∀ i,p i i = 0
  active : ∀ i j,0 < p i j → ‖w i-w j‖ = D*‖x i-x j‖
  normal : ∀ i,∀ u ∈ S i,0 ≤ ⟪force p w i,u-w i⟫

theorem locked [Nonempty ι] (hx : Function.Injective x) (hc : ∀ i, Convex ℝ (S i))
    (hw : ∀ i,w i ∈ S i) (hd : 0 < length x w)
    (hm : ∀ z : ι → E,(∀ i,z i ∈ S i) → length x w ≤ length x z) :
    ∃ p : ι → ι → ℝ, Extremal x S (length x w) w p := by
  let D := length x w
  let r i j := if i=j then (1:ℝ) else (D*‖x i-x j‖)^2
  have hr (i j) : r i j = r j i := by
    simp only [r,eq_comm (a := i) (b := j),norm_sub_rev (x i) (x j)]
  have he (i j) : ‖w i-w j‖^2 ≤ r i j := by
    by_cases hij : i=j
    · simp [r,hij]
    rw [show r i j = (D*‖x i-x j‖)^2 from ite_eq_right hij]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd.le (norm_nonneg _))).mpr
      (controlled hx w i j)
  have hl : ¬∃ z : ι → E, (∀ i,z i ∈ S i) ∧ ∀ i j, ‖z i-z j‖^2 < r i j := by
    rintro ⟨z,hz,h⟩
    apply (hm z hz).not_gt
    apply length_lt hx hd
    intro i j hij
    have hh := h i j
    rw [show r i j = (D*‖x i-x j‖)^2 from ite_eq_right hij] at hh
    exact (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hd.le (norm_nonneg _))).mp hh
  obtain ⟨p,hp,hs,ht,ha,hmin⟩ := energy_weights hc hw he hr hl
  have hdiag i : p i i = 0 := by
    by_contra hn
    have h := ha i i (lt_of_le_of_ne (hp i i) (Ne.symm hn))
    simp [r] at h
  refine ⟨p,hd,hw,controlled hx w,hp,hs,ht,hdiag,?_,normal hs hc hw hmin⟩
  intro i j hij
  have hne : i ≠ j := by rintro rfl; exact hij.ne' (hdiag _)
  have h := ha i j hij
  rw [show r i j = (D*‖x i-x j‖)^2 from ite_eq_right hne] at h
  exact (controlled hx w i j).antisymm
    ((sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg _)) (norm_nonneg _)).mp h.ge)

theorem extremal [FiniteDimensional ℝ E] (hx : Function.Injective x)
    (hc : ∀ i, Convex ℝ (S i)) (hs : ∀ i,IsClosed (S i)) (hn : ∀ i,(S i).Nonempty)
    (h₀ : ∃ i,Bornology.IsBounded (S i)) (hd : 0 ≤ D)
    (h : ¬∃ w : ι → E,(∀ i,w i ∈ S i) ∧ ∀ i j,‖w i-w j‖ ≤ D*‖x i-x j‖) :
    ∃ B > D,∃ (w : ι → E) (p : ι → ι → ℝ), Extremal x S B w p := by
  let : Nonempty ι := ⟨h₀.choose⟩
  obtain ⟨w,hw,hm⟩ := optimal hx hs hn h₀
  have hb : D < length x w := by
    by_contra! he
    exact h ⟨w,hw,fun i j => (controlled hx w i j).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩
  exact ⟨_,hb,w,locked hx hc hw (hd.trans_lt hb) hm⟩

def shift (L : ℝ) (x : ι → E) (S : ι → Set E) (i : ι) : Set E :=
  {u | u + L • x i ∈ S i}

theorem increment_extremal [FiniteDimensional ℝ E] (hx : Function.Injective x)
    (hc : ∀ i, Convex ℝ (S i)) (hs : ∀ i,IsClosed (S i)) (hn : ∀ i,(S i).Nonempty)
    (h₀ : ∃ i,Bornology.IsBounded (S i)) (hd : m ≤ L)
    (h : ¬∃ v : ι → E,(∀ i,v i ∈ S i) ∧ ∀ i j,Increment L m (x i) (x j) (v i) (v j)) :
    ∃ B > L-m,∃ (w : ι → E) (p : ι → ι → ℝ), Extremal x (shift L x S) B w p := by
  apply extremal hx _ _ _ _ (sub_nonneg.mpr hd)
  · rintro ⟨w,hw,he⟩
    refine h ⟨fun i => w i+L • x i,hw,fun i j => ?_⟩
    unfold Increment
    rw [add_sub_add_comm,← smul_sub,add_sub_cancel_right]
    exact he j i
  · intro i u hu v hv a b ha hb he
    change a • u+b • v+L • x i ∈ S i
    rw [show a • u+b • v+L • x i = a • (u+L • x i)+b • (v+L • x i) by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul]]
    exact hc i hu hv ha hb he
  · exact fun i => (hs i).preimage (continuous_id'.add continuous_const)
  · intro i
    obtain ⟨v,hv⟩ := hn i
    exact ⟨v-L • x i,by simpa [shift] using hv⟩
  obtain ⟨i,hi⟩ := h₀
  obtain ⟨r,hr⟩ := hi.subset_closedBall (0:E)
  refine ⟨i,(Metric.isBounded_iff_subset_closedBall (-(L • x i))).mpr ⟨r,fun u hu => ?_⟩⟩
  rw [Metric.mem_closedBall,dist_eq_norm,sub_neg_eq_add]
  exact mem_closedBall_zero_iff.mp (hr hu)

end UniqueCFT.Rigidity.Velocity.Edge
end
