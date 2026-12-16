module

public import UniqueCFT.Model.Loop.BridgeFee

/-! Bounding an inclusion whose larger algebra contains a full
unbounded wing. Each truncated probe is estimated at the same price.
The operator limit therefore retains a finite charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open Entropy.Sweep.Inner.Saturation
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real Metric Filter
open scoped ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α w : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P B U V : Set ℂ}

theorem GNS.mixed_open_limit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (P : Set ℂ) :
    Entropy.Isolated.OpenLimit (fun A => mixed hμ hR A P) := by
  intro A hm ho T ht
  exact PulseWord.Algebra.join_le.mpr
    ⟨Entropy.Isolated.planeNet_openLimit _ _ hm ho _ (fun n => (le_join_left _ _).trans (ht n)),
      (le_join_right _ _).trans (ht 0)⟩

theorem FixedArmLimit.bridge_outside (h : FixedArmLimit hμ hR α t)
    (hw : Curve.Windows B P U) (hc : Narrow.CurveCover (frontier P))
    (hv : IsOpen V) (hd : Disjoint V (B ∪ P ∪ U))
    (hu : Curve.MixedUpper (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) P B)
    (ht : Curve.Bridge (AtRadius ν t (GNS.unitContact hμ hR)) w P B U V) :
    chargeAt (GNS.vacuum R) (GNS.mixed hμ hR B P) (GNS.mixed hμ hR (B ∪ V) P)
      (planeNet (completedGround hμ hR).net U) ≠ ⊤ := by
  have hm := GNS.completed_local hμ hR
  let E (n : ℕ) := V ∩ ball (0:ℂ) n
  let A (n : ℕ) := B ∪ E n
  have hA : Monotone A := fun _ _ h => union_subset_union Subset.rfl
    (inter_subset_inter Subset.rfl (ball_subset_ball (Nat.cast_le.mpr h)))
  have hE (n : ℕ) : IsOpen (E n) := hv.inter isOpen_ball
  have ha : ⋃ n, A n = B ∪ V := by
    apply Subset.antisymm (iUnion_subset fun _ =>
      union_subset_union Subset.rfl inter_subset_left)
    rintro z (hz|hz)
    · exact mem_iUnion.mpr ⟨0,.inl hz⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (dist z 0)
    exact mem_iUnion.mpr ⟨n,.inr ⟨hz,hn⟩⟩
  have hi := (GNS.mixed_open_limit hμ hR P).inner
    (fun _ _ h => join_mono (hm.isotone h) le_rfl) hA
    (fun n => hw.base.union (hE n)) ha (GNS.vacuum R)
  obtain ⟨hl,hu'⟩ := disjoint_union_right.mp hd
  obtain ⟨hb,hp⟩ := disjoint_union_right.mp hl
  have hvu := hm.locality (disjoint_union_left.mpr ⟨hw.base_right,hu'⟩)
  have ha' := hvu.join_left ((hm.locality hw.gap).mono
    (GNS.diagonal_le hμ hR hw.left hc) le_rfl)
  obtain ⟨C,_,hk⟩ := ht.uniform_exterior hw.left_window hw.base_window hu'.symm
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := w*C))
  apply hi.charge_le (GNS.vacuum_information R).unit ha'
  intro n
  have he : E n ⊆ V := inter_subset_left
  have hh : Curve.Windows B (E n) U :=
    ⟨hw.base,hE n,hw.right,hw.base_bound,isBounded_ball.subset inter_subset_right,hw.right_bound,
      hb.symm.mono_right he,hw.base_right,hu'.mono_left he⟩
  have hP : Disjoint P (B ∪ E n ∪ U) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨hw.base_left.symm,hp.symm.mono_right he⟩,hw.gap⟩
  apply (h.pin_lower hh hw.left hw.left_bound hc hP hu).bound
  filter_upwards [hk] with k h₁
  rw [Curve.pinReading_symm]
  exact h₁ hw.right_window hh.left_window Subset.rfl he

end UniqueCFT
end
