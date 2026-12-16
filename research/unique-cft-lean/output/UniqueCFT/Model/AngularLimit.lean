module

public import UniqueCFT.Model.AngularParameter
public import UniqueCFT.Lattice.Loop.Anchor.Calibrated
public import UniqueCFT.Model.Existence
public import UniqueCFT.Model.Loop.Comparison

/-!
# From the same pair of radius readings to the field limit

The motion, endpoint and selection arguments use the same table and
the same reserve. All equality states have been tested at the original
field law. The local rigidity statement is used only on that set.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set MeasureTheory Filter Real Selection Selection.FiniteArm Selection.Loop
open Entropy.Sweep QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {P : AngularProfile}

namespace AngularParameter

variable (x : AngularParameter ν P)

include x in
theorem loop : LoopData P (planeEntropy ν) (log 2) := by
  obtain ⟨_,hf⟩ := x.force
  exact planeLoopData ν x.law x.balance hf

theorem input (p : NormalizationTest) :
    ∃ h : AngularInput ν P (planeForce ν) (fun i => pairWork ν (P.scale i)), h.reserve = x.C := by
  obtain ⟨χ,J,hχ,hu⟩ := exists_calibrated ν P x.first
    ((log_pos (by norm_num : (1:ℝ) < 3)).trans x.last)
  obtain ⟨δ,L,hδ,hL,hl⟩ := x.loss
  obtain ⟨_,hf⟩ := x.force
  have ht := x.mean.of_stages p P.kernel (by linarith only [x.time])
    (by linarith only [x.time]) x.bound.le (physical_stages ν p)
  exact AngularInput.with_reserve ht (physical_strip ν p) (by linarith only [x.time])
    x.reserve hδ hL.le hl x.mean x.bound.le x.budget x.error hf x.balance x.law
    x.far x.identity hχ hu

include x in
theorem unique_cft
    (hr : ∀ G ⊆ clusterSet (magneticOrbit ν p), StableOn (magneticOrbit ν p) G →
      LocalRigidity (magneticOrbit ν p) G)
    (ht : ∀ Q : AngularProbe P ℝ, Q.localRadii → Q.innerSupport → LoopTransfer ν p Q x.loop) :
    HasUniqueCFTLimit ν := by
  have hs := physical_stages ν p
  obtain ⟨h,he⟩ := x.input p
  have hv : Reserve P.p h.reserve P.η := he.symm ▸ x.reserve
  obtain ⟨δ,L,hδ,hL,hl⟩ := x.loss
  have hb : PolygonLoss ν P.α P.p h.reserve P.η δ L := he.symm ▸ hl
  have hA : AngularProbe.ArmBudget ν P h.reserve :=
    he.symm ▸ x.budget.arms x.far hl hδ hL.le
  have ha : P.α < 1/2 := by linarith only [x.time]
  obtain ⟨s,hp,hz⟩ := h.selection x.law x.density
  subst P
  have hf := h.fixed_on ha hv hδ hL.le hb hs s.T
  have hl₀ := hr _ equalitySet_subset_clusterSet (hf.stable equalitySet_subset_clusterSet)
  obtain ⟨Q,hq,hi⟩ := AngularProbe.exists_supported s.P x.first x.last
  apply s.unique_cft Q hf hl₀
  rw [hz]
  have hw := s.work
  rw [hz] at hw
  exact h.comparison hv x.budget.power hA hq hi hw hf
    (fun _ hm => (h.equality_fixed ha hv hδ hL.le hb hs hm).2) (ht Q hq hi)

end AngularParameter
end UniqueCFT
end
