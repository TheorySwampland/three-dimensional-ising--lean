module

public import UniqueCFT.Lattice.Report.Spatial.Action
public import NonzeroQFT.HankelBump

/-! A common nonnegative test is obtained by summing the entire
orbit of one bump, followed by normalization of its integral.
The original bump need not be invariant under axis permutations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Action

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Metric Coupling
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Classical

variable {G : Type} [Group G] [Fintype G] (g : Action G) {r : ℝ}

def sumTest (f : RealTest) : RealTest := ∑ a : G, (g.motion a).rigid.pull f

theorem sumTest_apply (f : RealTest) (x : Point 2) :
    g.sumTest f x = ∑ a : G, f ((g.motion a).rigid.motion x) := by
  simp only [sumTest,sum_apply,Rigid.pull_apply]

theorem sumTest_invariant (f : RealTest) (a : G) :
    (g.motion a).rigid.pull (g.sumTest f) = g.sumTest f := by
  ext x
  rw [Rigid.pull_apply,sumTest_apply,sumTest_apply]
  exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun b => (congrArg f (g.mul b a x)).symm

theorem sumTest_large {f : RealTest} (h : IsUnitBumpAt f 0 r) (x : Point 2) :
    f x ≤ g.sumTest f x := by
  rw [sumTest_apply]
  have hh := Finset.single_le_sum (s := Finset.univ)
    (f := fun a => f ((g.motion a).rigid.motion x)) (fun _ _ => h.nonneg _) (Finset.mem_univ 1)
  rwa [g.one] at hh

theorem sumTest_support {f : RealTest} (h : IsUnitBumpAt f 0 r) :
    Function.support ⇑(g.sumTest f) ⊆ closedBall 0 r := by
  intro x hx
  by_contra hn
  apply hx
  rw [sumTest_apply]
  apply Finset.sum_eq_zero
  intro a _
  apply Function.notMem_support.mp
  intro he
  apply hn
  simpa only [mem_closedBall,dist_zero_right,g.norm] using h.support he

theorem exists_unit (hr : 0 < r) : ∃ f, IsUnitBumpAt f 0 r ∧
    ∀ a : G, (g.motion a).rigid.pull f = f := by
  let f := unitBumpTest 0 r hr
  have h : IsUnitBumpAt f 0 r := isUnitBumpAt_unitBumpTest _ _ _
  let v := ∫ x, g.sumTest f x
  have hp : 0 < v := zero_lt_one.trans_le (h.mass.symm.le.trans
    (integral_mono f.integrable (g.sumTest f).integrable (g.sumTest_large h)))
  refine ⟨v⁻¹ • g.sumTest f,⟨fun x => ?_,?_,?_⟩,fun a => ?_⟩
  · exact mul_nonneg (inv_pos.mpr hp).le ((h.nonneg x).trans (g.sumTest_large h x))
  · change (∫ x, v⁻¹ * g.sumTest f x) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hp.ne'
  · intro x hx
    apply g.sumTest_support h
    intro he
    apply hx
    change v⁻¹ * g.sumTest f x = 0
    rw [he,mul_zero]
  rw [map_smul,sumTest_invariant]

theorem exists_test : ∃ p : NormalizationTest, ∃ r : ℝ, r < 1/2 ∧
    tsupport ⇑p.test ⊆ closedBall 0 r ∧
    ∀ a : G, (g.motion a).rigid.pull p.test = p.test := by
  obtain ⟨f,h,hg⟩ := g.exists_unit (by norm_num : (0:ℝ) < 1/4)
  have hf : f ≠ 0 := by
    intro he
    have hh := h.mass
    rw [he] at hh
    simp at hh
  exact ⟨⟨f,h.nonneg,hf⟩,1/4,by norm_num,closure_minimal h.support isClosed_closedBall,hg⟩

end UniqueCFT.Report.Spatial.Action
end
