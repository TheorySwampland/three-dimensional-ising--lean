module

public import UniqueCFT.Analysis.Rigidity.Velocity.FiberCost
public import UniqueCFT.Analysis.Rigidity.Velocity.RefineShape
public import UniqueCFT.Analysis.Rigidity.Chain.Relax
public import UniqueCFT.Analysis.Rigidity.Chain.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! An arbitrary monotone reference field can be corrected in one
fixed direction. Each pair may choose its own corrections. The scalar
envelope then makes these corrections consistent on the entire set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Fiber

open Set
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {e x y : E} {k m C : ℝ} {U : E → E} {F : E → ℝ}

def Along (S : Set E) (U : E → E) (k : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, k * ‖y-x‖^2 ≤ ⟪y-x,U y-U x⟫

theorem along_add (hu : Along S U m) (hk : 0 ≤ k) {v : E → ℝ}
    (hv : ∀ x ∈ S, ∀ y ∈ S, ⟪e,x⟫ < ⟪e,y⟫ →
      v x - v y ≤ cost (fun z => ⟪e,z⟫) k x y) :
    Along S (fun x => U x + v x • e) (m-k) := by
  have hh (x) (hx : x ∈ S) (y) (hy : y ∈ S) (h : ⟪e,x⟫ < ⟪e,y⟫) :
      (v x-v y)*⟪y-x,e⟫ ≤ k*‖y-x‖^2 := by
    have ht := hv x hx y hy h
    rw [cost,← mul_div_assoc] at ht
    rw [real_inner_comm,inner_sub_right]
    exact (le_div_iff₀ (sub_pos.mpr h)).mp ht
  intro x hx y hy
  have ht : (v x-v y)*⟪y-x,e⟫ ≤ k*‖y-x‖^2 := by
    rcases lt_trichotomy ⟪e,x⟫ ⟪e,y⟫ with h|h|h
    · exact hh x hx y hy h
    · rw [real_inner_comm,inner_sub_right,h,sub_self,mul_zero]
      exact mul_nonneg hk (sq_nonneg _)
    · have h₀ := hh y hy x hx h
      rwa [← neg_sub y x,inner_neg_left,norm_neg,← neg_sub (v x) (v y),neg_mul_neg] at h₀
  rw [add_sub_add_comm,← sub_smul,inner_add_right,real_inner_smul_right]
  linarith only [hu x hx y hy,ht]

structure Slices (S : Set E) (U : E → E) (e : E) (k : ℝ) (K : E → Set E) : Prop where
  meets : ∀ x ∈ S, ∃ t : ℝ, U x + t • e ∈ K x
  pair : ∀ x ∈ S, ∀ y ∈ S, 0 < ⟪e,y-x⟫ →
    ∃ a b : ℝ, U x + a • e ∈ K x ∧ U y + b • e ∈ K y ∧
      (a-b)*⟪e,y-x⟫ ≤ k*‖y-x‖^2

private theorem strip (he : ‖e‖ = 1) {W : Set E} (hc : IsCompact W)
    (u : E) : IsCompact {t : ℝ | u + t • e ∈ W} := by
  have h : Continuous (fun t : ℝ => u + t • e) := continuous_const.add
    (continuous_id.smul continuous_const)
  obtain ⟨r,hr⟩ := hc.isBounded.exists_norm_le
  apply (isCompact_Icc (a := -(r+‖u‖)) (b := r+‖u‖)).of_isClosed_subset
    (hc.isClosed.preimage h)
  intro t ht
  have hu := (norm_sub_le (u + t • e) u).trans (add_le_add_left (hr _ ht) _)
  rw [add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs] at hu
  exact abs_le.mp hu

theorem lift {K : E → Set E} (he : ‖e‖ = 1) (hk : 0 ≤ k)
    (hu : Along S U m) (hK : ∀ x, IsCompact (K x)) (hc : ∀ x, Convex ℝ (K x))
    (hs : Slices S U e k K) :
    ∃ W : E → E, (∀ x ∈ S, W x ∈ K x) ∧ Along S W (m-k) := by
  let T (x : E) := {t : ℝ | U x + t • e ∈ K x}
  have h (x : E) (hx : x ∈ S) : (T x).Nonempty := hs.meets x hx
  have h₀ (x : E) : IsCompact (T x) := strip he (hK x) (U x)
  choose! l hl hl' using fun x hx => (h₀ x).exists_isMinOn (h x hx) continuousOn_id
  choose! u hu₀ hu' using fun x hx => (h₀ x).exists_isMaxOn (h x hx) continuousOn_id
  have h₁ (x : E) (hx : x ∈ S) : l x ≤ u x := hl' x hx (hu₀ x hx)
  have hp (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) (hxy : ⟪e,x⟫ < ⟪e,y⟫) :
      l x - u y ≤ cost (fun z => ⟪e,z⟫) k x y := by
    obtain ⟨a,b,ha,hb,hab⟩ := hs.pair x hx y hy (by rw [inner_sub_right]; exact sub_pos.mpr hxy)
    rw [cost,← mul_div_assoc]
    rw [inner_sub_right] at hab
    exact (sub_le_sub (show l x ≤ a from hl' x hx ha) (show b ≤ u y from hu' y hy hb)).trans
      ((le_div_iff₀ (sub_pos.mpr hxy)).mpr hab)
  obtain ⟨v,hv,hm⟩ := envelope hk h₁ hp
  refine ⟨_,?_,along_add hu hk hm⟩
  intro x hx
  have ht : Convex ℝ (T x) := by
    intro a ha b hb c d hp hq heq
    have hh := hc x (show U x + a • e ∈ K x from ha) (show U x + b • e ∈ K x from hb) hp hq heq
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,heq,one_smul,
      smul_smul,smul_smul,← add_smul] at hh
    exact hh
  exact ht.ordConnected.out (hl x hx) (hu₀ x hx) (hv x hx)

theorem mild [FiniteDimensional ℝ E] (he : ‖e‖ = 1) (hk : 0 ≤ k)
    (hu : Along S U m) (hm : k ≤ m + 1/4)
    (hs : Slices S U e k (body F C)) : Chain.MildSpeed S F C := by
  obtain ⟨W,hW,hw⟩ := lift he hk hu (body_compact F C) (body_convex F C) hs
  intro n p hp
  refine ⟨fun i => -W (p i),fun i hi => ?_,fun i hi => ?_⟩
  · obtain ⟨ha,hb,hc⟩ := hW _ (hp i hi)
    rw [norm_neg,inner_neg_right,map_neg,neg_div]
    exact ⟨ha,neg_le_neg ((half_le_self (sq_nonneg _)).trans hb),neg_nonpos.mpr hc⟩
  · rw [neg_sub_neg,← neg_sub (W (p (i+1))) (W (p i)),inner_neg_right]
    linarith only [hw _ (hp i hi.le) _ (hp _ hi),mul_le_mul_of_nonneg_right hm
      (sq_nonneg ‖p (i+1)-p i‖)]

end UniqueCFT.Rigidity.Velocity.Fiber
end
