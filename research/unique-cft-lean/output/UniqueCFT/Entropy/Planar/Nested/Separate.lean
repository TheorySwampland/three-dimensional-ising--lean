module

public import UniqueCFT.Entropy.Planar.Nested.Commute
public import UniqueCFT.Entropy.Planar.Nested.System
public import UniqueCFT.Entropy.Planar.SeparateRatio

/-! Locality of two disjoint updates. A patch with union core supplies
the record for their common exterior. No disjointness of this larger
reference window is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set
variable {α ι : Type*} {m e v v' n n' r r' : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [Fact (m ≤ m₀)]
    {q q' : α → ℝ}

theorem separate_commute (c : Correction m n μ q) (d : Correction m n' μ q')
    (h : Reference μ v n r q) (h' : Reference μ v' n' r' q')
    (hj : JointEvents μ m n n') (ht : JointEvents μ n e v') (ht' : JointEvents μ n' e v)
    (hv : v ≤ n') (hv' : v' ≤ n) (hr : r ≤ e) (hr' : r' ≤ e)
    (he : e ≤ n) (he' : e ≤ n') :
    Commute c.op d.op :=
  c.commute_of_ratio d h' ht hv' hr' he he'
    (separate_ratio c d h h' hj ht ht' hv hv' hr hr' he he')

namespace System

variable (X : System m μ ι)

theorem commute_of_disjoint (hs : X.Split) (hr : ∀ i, X.Regular i)
    (hunion : ∀ i j, ∃ k, X.core k = X.core i ∪ X.core j)
    (i j : ι) (hd : Disjoint (X.window i) (X.window j)) :
    Commute (X.correction i).op (X.correction j).op := by
  obtain ⟨k,hk⟩ := hunion i j
  have hi : X.core i ⊆ X.core k := by rw [hk]; exact subset_union_left
  have hj : X.core j ⊆ X.core k := by rw [hk]; exact subset_union_right
  have h₁ : X.window i ⊆ (X.core j)ᶜ :=
    Set.disjoint_left.mp (hd.mono_right (X.inside j))
  have h₂ : X.window j ⊆ (X.core i)ᶜ :=
    Set.disjoint_left.mp (hd.symm.mono_right (X.inside i))
  have h₃ : X.core k \ X.core i ⊆ X.window j := by
    rw [hk]
    exact fun _ hx => X.inside j (Or.resolve_left hx.1 hx.2)
  have h₄ : X.core k \ X.core j ⊆ X.window i := by
    rw [hk]
    exact fun _ hx => X.inside i (Or.resolve_right hx.1 hx.2)
  have h₅ : X.window i \ X.core i ⊆ (X.core k)ᶜ := by
    rw [hk]
    exact fun _ hx h => h₁ hx.1 (Or.resolve_left h hx.2)
  have h₆ : X.window j \ X.core j ⊆ (X.core k)ᶜ := by
    rw [hk]
    exact fun _ hx h => h₂ hx.1 (Or.resolve_right h hx.2)
  exact separate_commute _ _ (hr i).reference (hr j).reference
    ((hs.plane i).mono le_rfl (X.mono ((X.inside i).trans h₁)))
    ((hs.outside k i hi).mono le_rfl (X.mono h₃))
    ((hs.outside k j hj).mono le_rfl (X.mono h₄))
    (X.mono h₁) (X.mono h₂) (X.mono h₅) (X.mono h₆)
    (X.mono (compl_subset_compl.mpr hi)) (X.mono (compl_subset_compl.mpr hj))

end System
end UniqueCFT.Entropy.Planar
end
