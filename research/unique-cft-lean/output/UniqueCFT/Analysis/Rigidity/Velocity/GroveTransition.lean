module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveBase
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveHelly
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectLevel
import Mathlib.Tactic.Ring

/-! Every admissible value at a parent supplies an affine fit on
the whole fivefold ball of children. A failure would give one
violated parent test by finite-dimensional separation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {H : E → Set (E × ℝ)} {n B : ℕ} {q δ r : ℝ} {x u : E}

theorem leaf (hu : u ∈ K S H B q δ 0 r x) (h : E × ℝ) (hh : h ∈ H x) :
    0 ≤ ⟪h.1,u⟫+h.2+δ*r*‖h.1‖ := by
  rw [add_assoc,add_comm h.2]
  apply hu
  rw [test]
  exact ⟨1,zero_le_one,h,hh,(one_smul _ _).symm,by rw [one_mul]⟩

variable [FiniteDimensional ℝ E]

theorem fit (hb : Module.finrank ℝ E + 1 ≤ B) (hd : 0 ≤ δ) (hr : 0 < r)
    (hu : u ∈ K S H B q δ (n+1) r x) :
    ∃ w, ‖u-w‖ ≤ δ*r ∧ ∀ y ∈ S, ‖y-x‖ ≤ 5*r →
      (-Real.log r) • (y-x)+w ∈ K S H B q δ n (q*r) y := by
  let I := {z : E × E × ℝ // z.1 ∈ S ∧ ‖z.1-x‖ ≤ 5*r ∧
    test S H B q δ n (q*r) z.1 z.2.1 z.2.2}
  let y (i : I) := i.val.1
  let g (i : I) := i.val.2.1
  let a (i : I) := i.val.2.2
  let T (i : I) := (-Real.log r) • (y i-x)
  let c (i : I) := a i+⟪g i,T i⟫
  suffices he : ∃ w, ‖u-w‖ ≤ δ*r ∧ ∀ i : I, 0 ≤ ⟪g i,w⟫+c i by
    obtain ⟨w,hw,h⟩ := he
    refine ⟨w,hw,fun z hz hd l b hl => ?_⟩
    let i : I := ⟨(z,l,b),hz,hd,hl⟩
    rw [inner_add_right,add_comm _ b,← add_assoc,add_comm _ ⟪l,w⟫]
    exact h i
  by_contra hh
  obtain ⟨j,t,ht,ht'⟩ := certificate (g := g) (a := c) hb (mul_nonneg hd hr.le) hh
  let f (i : Fin B) := t i • g (j i)
  let A := (∑ i, (t i*a (j i)+⟪f i,T (j i)⟫))+δ*r*‖∑ i,f i‖
  have hp : test S H B q δ (n+1) r x (∑ i,f i) A := by
    rw [test]
    refine ⟨y ∘ j,f,fun i => t i * a (j i),fun i => ?_,rfl,rfl⟩
    exact ⟨(j i).property.1,(j i).property.2.1,((j i).property.2.2).smul (ht i)⟩
  apply ht'.not_ge
  refine (hu _ _ hp).trans_eq ?_
  unfold A
  rw [sum_inner,← add_assoc,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    dsimp only [f,c]
    rw [real_inner_smul_left,real_inner_smul_left]
    ring

theorem transition (hb : Module.finrank ℝ E + 1 ≤ B) (hd : 0 ≤ δ) (hr : 0 < r) :
    Pass.transition S (K S H B q δ (n+1) r) (K S H B q δ n (q*r)) (-Real.log r) δ := by
  refine ⟨fun _ _ => closed _ _ _ _ _ _ _ _,fun _ _ => convex _ _ _ _ _ _ _ _,r,hr,?_⟩
  intro z _ v hv
  obtain ⟨w,hw,hh⟩ := fit hb hd hr hv
  exact ⟨w,hw,fun y hy hy' => hh y hy hy'.le⟩

end UniqueCFT.Rigidity.Velocity.Grove
end
