module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveChart
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveClock
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveDisplacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joining the lists of child tests. The clock has empty intervals
between children. Their width pays for the discrepancy between two
branches at a split. The distinguished leaf in the first child then
provides a common velocity for the whole group. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {H : E → Set (E × ℝ)} {B : ℕ} {D δ r q : ℝ} {x : E}
    {y h : Fin B → E} {b : Fin B → ℝ}

theorem join (hB : 0 < B) (hr : 0 < r) (hq : 0 < q) (hq' : q ≤ 1/4)
    (hb : 4*(B:ℝ)*q ≤ 1) (hD : 0 ≤ D) (hδ : 2*(B:ℝ)*D ≤ δ*q)
    (hy : ∀ j, ‖y j-x‖ ≤ 5*r)
    (U : ∀ j, Chart S H B D δ (q*r) (y j) (h j) (b j)) :
    Nonempty (Chart S H B D δ r x (∑ j, h j)
      ((∑ j, (b j + ⟪h j,(-Real.log r) • (y j-x)⟫)) + δ*r*‖∑ j, h j‖)) := by
  let I := Σ j, (U j).I
  let t := fun j => (-Real.log r) • (y j-x)
  let p := fun i : I => (U i.1).p i.2
  let A := fun i : I => (U i.1).A i.2 + t i.1
  let z := fun i : I => clock B r i.1 ((U i.1).z i.2)
  let i₀ : I := ⟨⟨0,hB⟩,(U ⟨0,hB⟩).first⟩
  have ht (i : I) : z i ∈ Icc (0:ℝ) (2*B*r) :=
    clock_mem hr hq hb i.1 ((U i.1).time i.2)
  have hl (i : I) : ‖p i-x‖ ≤ 10*r ∧ ‖A i-(-Real.log r) • (p i-x)‖ ≤ 20*r :=
    next_offset hr hq hq' (hy i.1) ((U i.1).loc i.2) ((U i.1).affine i.2)
  have he (i j : I) : ‖p i-p j‖ ≤ 20*|z i-z j| ∧
      ‖A i-A j-LogBound.frequency (p i-p j) • (p i-p j)‖ ≤ 500*|z i-z j| := by
    obtain ⟨i,u⟩ := i
    obtain ⟨j,v⟩ := j
    by_cases hij : i = j
    · subst j
      simp only [p,A,z,clock_same,add_sub_add_right_eq_sub]
      exact ⟨(U i).travel u v,(U i).error u v⟩
    have hd := clock_gap hr hq hb hij ((U i).time u) ((U j).time v)
    obtain ⟨h₁,h₂⟩ := pair_offset hr (hl ⟨i,u⟩).1 (hl ⟨j,v⟩).1
      (hl ⟨i,u⟩).2 (hl ⟨j,v⟩).2
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hd (by norm_num)),
      h₂.trans (mul_le_mul_of_nonneg_left hd (by norm_num))⟩
  let _ : ∀ j, Fintype (U j).I := fun j => (U j).finite
  refine ⟨⟨I,inferInstance,i₀,p,A,z,fun i => (U i.1).site i.2,
    fun i => (hl i).1,fun i => (hl i).2,ht,fun i j => (he i j).1,fun i j => (he i j).2,?_⟩⟩
  intro V hv hV u hu
  refine pay ?_ hu
  have hh (j : Fin B) : 0 ≤ ⟪h j,V i₀ + t j⟫ + b j := by
    let W := fun k : (U j).I => V ⟨j,k⟩ + t j
    apply (U j).read W
    · intro k c hc
      rw [show W k + (U j).A k = V ⟨j,k⟩ + A ⟨j,k⟩ by
        simp only [W,A,add_assoc,add_comm (t j)]]
      exact hv ⟨j,k⟩ c hc
    · intro k l
      simpa only [W,z,add_sub_add_right_eq_sub,clock_same] using hV ⟨j,k⟩ ⟨j,l⟩
    let i : I := ⟨j,(U j).first⟩
    have hz : |z i₀-z i| ≤ 2*B*r := abs_le.mpr
      ⟨by linarith only [(ht i₀).1,(ht i).2],by linarith only [(ht i₀).2,(ht i).1]⟩
    rw [show W (U j).first = V i + t j from rfl,add_sub_add_right_eq_sub]
    exact (hV i₀ i).trans ((mul_le_mul_of_nonneg_left hz hD).trans
      (by linarith only [mul_le_mul_of_nonneg_right hδ hr.le]))
  rw [sum_inner,← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun j _ => by
    simpa only [inner_add_right,add_assoc,add_comm (b j),t] using hh j

end UniqueCFT.Rigidity.Velocity.Grove
end
