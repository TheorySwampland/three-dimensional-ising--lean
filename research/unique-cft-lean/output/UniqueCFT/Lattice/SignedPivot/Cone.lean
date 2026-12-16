module

public import UniqueCFT.Field.Ordered.Tilt
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith

/-! Every smooth compactly supported real probe in an open region is a
difference of two nonnegative probes supported in the same region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

open Set

def Cone (U : Set (Point 2)) (f : RealTest) : Prop :=
  HasCompactSupport ⇑f ∧ (∀ x, 0 ≤ f x) ∧ tsupport ⇑f ⊆ U

variable {U : Set (Point 2)} {f g : RealTest}

lemma Cone.smul (hf : Cone U f) {t : ℝ} (ht : 0 ≤ t) : Cone U (t • f) := by
  have h : tsupport ⇑(t • f) ⊆ tsupport ⇑f :=
    tsupport_smul_subset_right (fun _ => t) (⇑f)
  exact ⟨hf.1.isCompact.of_isClosed_subset (isClosed_tsupport _) h,
    fun x => mul_nonneg ht (hf.2.1 x), h.trans hf.2.2⟩

lemma test_add_support : tsupport ⇑(f+g) ⊆ tsupport ⇑f ∪ tsupport ⇑g := by
  refine closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x hx
  by_cases h : f x = 0
  · refine Or.inr (subset_tsupport _ (show g x ≠ 0 from ?_))
    exact fun hg => hx (show f x + g x = 0 by rw [h,hg,zero_add])
  exact Or.inl (subset_tsupport _ h)

lemma Cone.add (hf : Cone U f) (hg : Cone U g) : Cone U (f+g) :=
  ⟨(hf.1.isCompact.union hg.1.isCompact).of_isClosed_subset (isClosed_tsupport _)
      test_add_support,
    fun x => add_nonneg (hf.2.1 x) (hg.2.1 x),
    test_add_support.trans (Set.union_subset hf.2.2 hg.2.2)⟩

lemma Cone.zero (U : Set (Point 2)) : Cone U 0 := by
  have hz : tsupport ⇑(0 : RealTest) = ∅ := by
    change tsupport (fun _ : Point 2 => (0 : ℝ)) = _
    simp [tsupport]
  refine ⟨?_, fun _ => le_rfl, hz.subset.trans (empty_subset _)⟩
  change IsCompact (tsupport ⇑(0 : RealTest))
  rw [hz]
  exact isCompact_empty

theorem cone_difference (ho : IsOpen U) (f : Cylinder.Test U) :
    ∃ x y : RealTest, Cone U x ∧ Cone U y ∧ x - y = f.val := by
  obtain ⟨V, hv, hv₁, hv₂, hc⟩ :=
    exists_open_between_and_isCompact_closure f.property.1.isCompact ho f.property.2
  obtain ⟨χ, hχ, hχn, hχs, hχe⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv (isClosed_tsupport _) hv₁
  have hs : tsupport χ = closure V := congrArg closure hχs
  have hχc : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rw [hs]
    exact hc
  let b : RealTest := hχc.toSchwartzMap hχ
  have hb : Cone U b := ⟨hχc, fun x => (hχn (mem_range_self x)).1, hs.subset.trans hv₂⟩
  obtain ⟨C, hC⟩ := f.property.1.exists_bound_of_continuous f.val.continuous
  have hp : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hy := hb.smul hp
  refine ⟨f.val + C • b, C • b, ?_, hy, add_sub_cancel_right _ _⟩
  exact ⟨(f.property.1.isCompact.union hy.1.isCompact).of_isClosed_subset
    (isClosed_tsupport _) test_add_support, fun x => by
      change 0 ≤ f.val x + C * χ x
      by_cases hx : f.val x = 0
      · rw [hx, zero_add]
        exact hy.2.1 x
      have h₁ := (hχe x).mp (subset_tsupport _ hx)
      have h₂ := hC x
      rw [Real.norm_eq_abs] at h₂
      rw [h₁, mul_one]
      linarith only [(abs_le.mp h₂).1],
    test_add_support.trans (Set.union_subset f.property.2 hy.2.2)⟩

end UniqueCFT.SignedPivot
end
