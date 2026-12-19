module

public import StressTensor.IsingIII.DoubleCone.Basic

/-! Local real test functions and their linear operations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Window

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology ContDiff

/-- A real Schwartz test whose closed support is compact and contained in O. -/
def Local (O : Set (Point 2)) (f : RealTest) : Prop :=
  HasCompactSupport (f : Point 2 → ℝ) ∧ tsupport (f : Point 2 → ℝ) ⊆ O

namespace Local

variable {O P : Set (Point 2)} {f g : RealTest} {x : Point 2}

theorem mono (hf : Local O f) (h : O ⊆ P) : Local P f :=
  ⟨hf.1, hf.2.trans h⟩

theorem outside (hf : Local O f) (hx : x ∉ O) : (f : Point 2 → ℝ) =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hf.2 h)

theorem eq_zero (hf : Local O f) (hx : x ∉ O) : f x = 0 :=
  (hf.outside hx).eq_of_nhds

/-- Local tests are determined by their values on their common region. -/
theorem ext (hf : Local O f) (hg : Local O g) (he : ∀ x ∈ O, f x = g x) : f = g := by
  refine SchwartzMap.ext fun x => ?_
  by_cases hx : x ∈ O
  · exact he x hx
  rw [hf.eq_zero hx, hg.eq_zero hx]

theorem zero (O : Set (Point 2)) : Local O 0 := by
  refine ⟨HasCompactSupport.zero, ?_⟩
  change tsupport (0 : Point 2 → ℝ) ⊆ O
  rw [tsupport_zero]
  exact Set.empty_subset _

theorem add (hf : Local O f) (hg : Local O g) : Local O (f + g) :=
  ⟨hf.1.add hg.1, (tsupport_add ⇑f ⇑g).trans (Set.union_subset hf.2 hg.2)⟩

theorem sub (hf : Local O f) (hg : Local O g) : Local O (f - g) :=
  ⟨hf.1.sub hg.1, (tsupport_sub ⇑f ⇑g).trans (Set.union_subset hf.2 hg.2)⟩

theorem smul (hf : Local O f) (c : ℝ) : Local O (c • f) := by
  have hs : Function.support (⇑(c • f) : Point 2 → ℝ) ⊆ tsupport ⇑f := by
    intro x hx
    apply subset_tsupport
    exact fun he => hx (by simp [smul_apply, show f x = 0 from he])
  exact ⟨hf.1.mono' hs, (closure_minimal hs (isClosed_tsupport _)).trans hf.2⟩

theorem sum {ι : Type*} {s : Finset ι} {F : ι → RealTest}
    (hF : ∀ i ∈ s, Local O (F i)) : Local O (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero O
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem univ_sum {ι : Type*} [Fintype ι] {F : ι → RealTest}
    (hF : ∀ i, Local O (F i)) : Local O (∑ i, F i) :=
  sum fun i _ => hF i

end Local

end StressTensor.IsingIII.DoubleCone.Window
end
