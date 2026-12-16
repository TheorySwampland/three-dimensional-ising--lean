module

public import UniqueCFT.Analysis.Rigidity.Velocity.BallCertificate
public import UniqueCFT.Analysis.Rigidity.Velocity.IncrementVariance
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! If a monotone velocity assigned at finitely many points cannot be
extended to one further point with a prescribed linear test, a convex
combination of the former points obstructs it. The obstruction retains
the full variance gain from allowing larger residual slopes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Nonempty ι] {L m D₀ a : ℝ} {x v : ι → E} {y : E} {g : E →L[ℝ] ℝ}

theorem Increment.ball_peak (g : E →L[ℝ] ℝ) (u : E) {r : ℝ} (hr : 0 ≤ r) :
    ∃ w : E, ‖w-u‖ ≤ r ∧ g w = g u + ‖g‖*r := by
  by_cases he : g = 0
  · exact ⟨u,by simpa using hr,by simp [he]⟩
  let z := (InnerProductSpace.toDual ℝ E).symm g
  have hn : ‖z‖ = ‖g‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map _
  have hz : g z = ‖g‖^2 := by
    rw [← InnerProductSpace.toDual_symm_apply]
    change ⟪z,z⟫ = _
    rw [real_inner_self_eq_norm_sq,hn]
  have hne := norm_ne_zero_iff.mpr he
  refine ⟨u+(r/‖g‖) • z,?_,?_⟩
  · rw [add_sub_cancel_left,norm_smul_of_nonneg (div_nonneg hr (norm_nonneg _)),hn,
      div_mul_cancel₀ _ hne]
  rw [map_add,map_smul,smul_eq_mul,hz]
  field_simp

theorem Increment.closed_obstruction {S : Set E} (hc : Convex ℝ S) (hs : IsClosed S)
    (hd : 0 ≤ D₀) (he : D₀ ≤ L-m)
    (hi : ∀ i j, ‖v j-v i-L • (x j-x i)‖ ≤ D₀*‖x j-x i‖)
    (h : ¬∃ w ∈ S, ∀ i, Increment L m (x i) y (v i) w) :
    ∃ p : ι → ℝ, (∀ i,0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ w ∈ S, (L-m)^2*‖y-∑ i,p i • x i‖^2 +
        ((L-m)^2-D₀^2)*(∑ i,p i*‖x i-∑ j,p j • x j‖^2) <
          ‖w-((∑ i,p i • v i)+L • (y-∑ i,p i • x i))‖^2 := by
  let c i := v i + L • (y - x i)
  let r i := (L-m)*‖y - x i‖
  have hr i : 0 ≤ r i := mul_nonneg (hd.trans he) (norm_nonneg _)
  have ht : ¬∃ w ∈ S, ∀ i, ‖w-c i‖ ≤ r i := by
    rintro ⟨w,hw,h'⟩
    refine h ⟨w,hw,fun i => ?_⟩
    simpa only [c,r,sub_add_eq_sub_sub,Increment] using h' i
  obtain ⟨p,hn,hp,hq⟩ := ball_certificate hc hs hr ht
  have hb (i j : ι) : ‖c i-c j‖ ≤ D₀*‖x i-x j‖ := by
    rw [show c i-c j = v i-v j-L • (x i-x j) by unfold c; module]
    exact hi j i
  have hu := variance_lip hp hn hd hb
  have hbar : (∑ i,p i • c i) = (∑ i,p i • v i)+L • (y-∑ i,p i • x i) := by
    simp only [c,smul_add,sum_add_distrib,smul_comm (p _) L,← smul_sum,smul_sub,
      sum_sub_distrib,← sum_smul,hp,one_smul]
  refine ⟨p,hn,hp,fun w hw => ?_⟩
  have hh := hq w hw
  have hsum : (∑ i,p i*(r i)^2) = (L-m)^2 * (∑ i,p i*‖y-x i‖^2) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by unfold r; rw [mul_pow,mul_left_comm]
  rw [hsum,variance hp x,variance hp c,hbar] at hh
  rw [hbar] at hu
  linarith only [hu,hh]

theorem increment_obstruction (hd : 0 ≤ D₀) (he : D₀ ≤ L-m)
    (hi : ∀ i j, ‖v j-v i-L • (x j-x i)‖ ≤ D₀*‖x j-x i‖)
    (h : ¬∃ w, a ≤ g w ∧ ∀ i, Increment L m (x i) y (v i) w) :
    ∃ p : ι → ℝ, (∀ i,0 ≤ p i) ∧ (∑ i,p i) = 1 ∧
      g ((∑ i,p i • v i)+L • (y-∑ i,p i • x i)) + ‖g‖ * Real.sqrt
        ((L-m)^2*‖y-∑ i,p i • x i‖^2 +
          ((L-m)^2-D₀^2)*(∑ i,p i*‖x i-∑ j,p j • x j‖^2)) < a := by
  obtain ⟨p,hn,hp,ht⟩ := Increment.closed_obstruction
    (convex_halfSpace_ge g.isLinear a) (isClosed_le continuous_const g.continuous) hd he hi h
  refine ⟨p,hn,hp,?_⟩
  let u := (∑ i,p i • v i)+L • (y-∑ i,p i • x i)
  let d := (L-m)^2*‖y-∑ i,p i • x i‖^2 +
    ((L-m)^2-D₀^2)*(∑ i,p i*‖x i-∑ j,p j • x j‖^2)
  have hd' : 0 ≤ d := add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hd (hd.trans he)).mpr he))
      (sum_nonneg fun i _ => mul_nonneg (hn i) (sq_nonneg _)))
  obtain ⟨w,hw,hg⟩ := Increment.ball_peak g u (Real.sqrt_nonneg d)
  by_contra! h'
  have hw' : a ≤ g w := hg.symm ▸ h'
  have hv := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg d)).mpr hw
  rw [Real.sq_sqrt hd'] at hv
  exact (ht w hw').not_ge hv

end UniqueCFT.Rigidity.Velocity
end
