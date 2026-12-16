module

public import UniqueCFT.Lattice.Strip.Window.Mixed.Trial
public import UniqueCFT.Lattice.Strip.Window.Mixed.Rotation
public import UniqueCFT.Lattice.Strip.Window.Subselection
public import UniqueCFT.Lattice.PlaneRecordRecovery

/-! Inner comparison for two physical mixed samples at a common
angle. Every subsequence admits a cofinal chart with the same four
support requirements and a sufficiently large finite observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Planar Mutual Kosaki PulseWord.Algebra ContactTransfer Filter Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Coupling (globalGerm)
open Narrow (CurveCover)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A L B R : ℕ → Finset PlaneSite} {U W V Y : Set ℂ}

theorem inner_of_interior (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Records μ)
    (ha : ∀ n, Disjoint (A n) (L n)) (hb : ∀ n, Disjoint (B n) (R n))
    (hd : ∀ n, Disjoint (A n ∪ L n) (B n ∪ R n)) (θ : Circle)
    (hoW : IsOpen W) (hoY : IsOpen Y)
    (hcW : CurveCover (frontier W)) (hcY : CurveCover (frontier Y))
    (hdis : Disjoint (U ∪ W) (V ∪ Y))
    (hA : ContainsInterior a A θ U) (hL : ContainsInterior a (fun n => A n ∪ L n) θ W)
    (hB : ContainsInterior a B θ V) (hR : ContainsInterior a (fun n => B n ∪ R n) θ Y) :
    InnerComparison (fun n => mixedJoint (planeLaw ν) (ha n) (hb n) (hd n))
      (resolvent (vacuum globalGerm μ.toMeasure) (D.mixed U W) (D.mixed V Y)) := by
  let P := fun n => (⟨A n ∪ L n, B n ∪ R n, hd n⟩ : Pair)
  apply InnerComparison.of_subsequence
  intro φ hφ
  obtain ⟨b,hb'⟩ := align_plane_restrictions ν (P ∘ φ)
  obtain ⟨ψ,hψ,⟨r⟩⟩ := realization_in φ hφ hμ
  let k := φ ∘ ψ
  have hk : Tendsto k atTop atTop := (hφ.comp hψ).tendsto_atTop
  obtain ⟨F,hF,hf⟩ := Germ.exists_exhaustion r.limit.1
    (fun n => b (ψ n) ∪ ((P (k n)).first ∪ (P (k n)).second))
  have hl (n) : (P (k n)).first ⊆ F n :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans (hF n))
  have hr (n) : (P (k n)).second ⊆ F n :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans (hF n))
  have hm := bounded r D (fun n => ha (k n)) (fun n => hb (k n))
    (fun _ => rfl) (fun _ => rfl) (fun n => hd (k n)) hl hr hf
    (hoW.preimage (rotation θ).continuous) (hoY.preimage (rotation θ).continuous)
    (rotated_curve θ hcW) (rotated_curve θ hcY) (hdis.preimage (rotation θ))
    (single_contains hk r hA) (single_contains hk r hL)
    (single_contains hk r hB) (single_contains hk r hR)
  have hh := (hb' ψ hψ F (fun n => Finset.subset_union_left.trans (hF n))).readPair
    (fun n => split (ha (k n)) rfl) (fun n => split (hb (k n)) rfl)
  have hi := (hh.inner hm.measured).comparison (fun n =>
    mixedJoint_posSemidef _ (ha (k n)) (hb (k n)) (hd (k n)))
  refine ⟨ψ,hψ,?_⟩
  intro t ht η hη
  rw [← mixed_resolvent (ν := ν) hμ D θ U W V Y ht]
  exact hi t ht η hη

end UniqueCFT.StripWindow.Mixed
end
