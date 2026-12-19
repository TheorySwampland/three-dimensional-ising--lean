module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Separation.Exchange
public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Main
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Two orders at a spacelike side wall. Local commutativity acts on
the original joint tests. The resulting equality of the two relative
distributions gives identical boundary values with the exterior points
kept strictly in the tube. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Separation

open Filter Set Metric QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open scoped Topology SchwartzMap InnerProductSpace
open MeasureTheory OPE.Buffered.Tube QFTInfra.Foundation.Tube

variable {n : ℕ} {E Label : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E Label} {W : JointDistribution 2 Label}
    {g : 𝓢(Point 2, ℂ)} {z : Position n}

theorem compact_split (j : Fin (n+1)) (i : Fin n) {f : Test 2 n}
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    HasCompactSupport ⇑(splitTest j i f g) := by
  let A := fun p : Config 2 n × Point 2 =>
    (j.insertNth (p.1 i + p.2) p.1 : Config 2 (n+1))
  have hc : Continuous A := by
    apply continuous_pi
    intro k
    cases k using Fin.succAboveCases j
    · simp only [A,Fin.insertNth_apply_same]
      fun_prop
    · simp only [A,Fin.insertNth_apply_succAbove]
      fun_prop
  apply HasCompactSupport.of_support_subset_isCompact ((hf.isCompact.prod hg.isCompact).image hc)
  intro y hy
  change splitTest j i f g y ≠ 0 at hy
  rw [splitTest_apply] at hy
  refine ⟨(y ∘ j.succAbove, y j - y (j.succAbove i)),
    ⟨subset_tsupport _ (left_ne_zero_of_mul hy),subset_tsupport _ (right_ne_zero_of_mul hy)⟩,?_⟩
  simp only [A,Function.comp_apply,add_sub_cancel]
  exact Fin.insertNth_self_removeNth j y

theorem support_split (j : Fin (n+1)) (i : Fin n) (f : Test 2 n) (g : 𝓢(Point 2, ℂ)) :
    ∀ y ∈ tsupport ⇑(splitTest j i f g), y j - y (j.succAbove i) ∈ tsupport ⇑g := by
  let d := fun y : Config 2 (n+1) => y j - y (j.succAbove i)
  have hc : Continuous d := (continuous_apply _).sub (continuous_apply _)
  have hs : Function.support ⇑(splitTest j i f g) ⊆ d ⁻¹' tsupport ⇑g := by
    intro y hy
    change splitTest j i f g y ≠ 0 at hy
    rw [splitTest_apply] at hy
    exact subset_tsupport _ (right_ne_zero_of_mul hy)
  exact fun _ hy => closure_minimal hs ((isClosed_tsupport _).preimage hc) hy

theorem reorder_split (j k : Fin (n+1)) (i : Fin n) (f : Test 2 n) (g : 𝓢(Point 2, ℂ)) :
    reorder j k (splitTest j i f g) = splitTest k i f g := by
  apply SchwartzMap.ext
  intro x
  rw [reorder_apply,relocate_apply,splitTest_apply,splitTest_apply,
    Fin.insertNth_comp_succAbove, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rfl

/-- Insert the extra component on the specified side of the marked slot. -/
def branch (W : JointDistribution 2 Label) (l : Fin n → Label)
    (a : Label) (i : Fin n) (b : Bool) : Test 2 (n+1) →L[ℂ] ℂ :=
  W (n+1) ((slot b i).insertNth a l)

/-- Equality as functionals of all exterior variables. The correlation
between the inserted test and its anchor is retained. -/
theorem relative_eq (hJ : J.IsLocal) (hw : J.Represents W)
    (l : Fin n → Label) (a : Label) (i : Fin n)
    (hg : HasCompactSupport ⇑g) (hs : ∀ w ∈ tsupport ⇑g, Minkowski.Spacelike w) :
    relative (branch W l a i false) false i g =
      relative (branch W l a i true) true i g := by
  apply ContinuousLinearMap.ext
  intro f
  have hc := isClosed_eq (relative (branch W l a i false) false i g).continuous
    (relative (branch W l a i true) true i g).continuous
  refine hc.closure_subset_iff.mpr ?_ (SchwartzMap.dense_hasCompactSupport f)
  intro u hu
  have h := exchange hJ hw i a l (compact_split i.castSucc i hu hg) (fun y hy => by
    have ht := support_split i.castSucc i u g y hy
    rw [Fin.succAbove_castSucc_self] at ht
    exact hs _ ht)
  rw [reorder_split] at h
  exact h

/-- Hold every exterior variable in the forward tube while taking the
distributional edge in the single relative time variable. The two limits
are the same, including when the marked point is an endpoint of the word. -/
theorem common_edge (hJ : J.IsLocal) (hw : J.Represents W) (hW : JointSpectralSupport W)
    (l : Fin n → Label) (a : Label) (i : Fin n) (b : Bool)
    (hg : HasCompactSupport ⇑g) (hs : ∀ w ∈ tsupport ⇑g, Minkowski.Spacelike w)
    (hz : z ∈ forwardTube 2 n) :
    Tendsto (fun ε : ℝ => ∫ w : Point 2, point (branch W l a i b)
      (insertPoint b i z ε w) * g w) (𝓝[>] 0)
      (𝓝 (point (relative (branch W l a i true) true i g) z)) := by
  have hd := relative_limit (D := branch W l a i b)
    (joint_spectrum hW _ _) b i g hg hz
  cases b
  · rw [relative_eq hJ hw l a i hg hs] at hd
    exact hd
  exact hd

end StressTensor.IsingIII.WardCharge.Observable.Local.Separation
end
