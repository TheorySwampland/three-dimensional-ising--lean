module

public import UniqueCFT.Lattice.Report.Profile.Relabel
public import UniqueCFT.Lattice.Report.Profile.Drift
public import UniqueCFT.Analysis.Rigidity.Profile.CovariantSlots
import Mathlib.Tactic.Abel

/-! Each motion acts on the full two-mark coefficient. The input
section can fail to be equivariant by an invisible term at each
slot. Both errors disappear in the separated scaling limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Resampling
open Radial (Space Weight)
open Rigidity.Profile (Scheme coupling)
open scoped TensorProduct

variable {B H Y V W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {b : Null.Base B} {w : Weight} {a : Y} {q : B ⊗[ℝ] Space Y}
    {L : Local B Y →ₗ[B] Mark B H} {D : Mark B H →ₗ[ℝ] W}
    {J : V →ₗ[ℝ] Local B Y} {C : V ≃L[ℝ] V} {F : W ≃L[ℝ] W} {n : ℕ}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

theorem kernel_motion
    (h : Scheme n (Rigidity.Profile.radial (Fin 3)) (coupling C C F) (table L D J J))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ extended b w a q, L X = 0) (hq : RegularEnergy w a q)
    (r : Relabel Y) (R : Rigidity.Profile.Vector → Rigidity.Profile.Vector) (T : V →L[ℝ] V) (P : W →L[ℝ] W)
    (hs : ∀ k z, R (Rigidity.Profile.site n k z) = Rigidity.Profile.site n k (r.site z))
    (hR : Continuous R) (h₀ : ∀ x, x ≠ 0 → R x ≠ 0)
    (hT : ∀ v, T (C v) = C (T v)) (hP : ∀ v, P (F v) = F (P v))
    (hD : ∀ f, D (L (r.reading.baseChange B f)) = P (D (L f)))
    (hJ : ∀ v, r.reading.baseChange B (J v) - J (T v) ∈ extended b w a q)
    {x : Rigidity.Profile.Vector} (hx : x ≠ 0) (v u : V) :
    P (Rigidity.Profile.kernel n (coupling C C F) (table L D J J) (R x) v u) =
      Rigidity.Profile.kernel n (coupling C C F) (table L D J J) x (T v) (T u) := by
  refine h.covariant_slots r.site R T P r.site_nsmul hs hR h₀ hT hP ?_ hx v u
  intro v u l
  have hi := invisible_left hL hz hq (l.comp D) (hJ v) (r.reading.baseChange B (J u))
  have hj := invisible_right hL hz hq (l.comp D) (J (T v)) (hJ u)
  apply scalar_pair
  refine (hi.add hj).congr fun z => ?_
  rw [table_apply,table_apply,← hD,relabel_pair,Equiv.symm_apply_apply]
  simp only [sample,pairAt,LinearMap.comp_apply,map_sub,LinearMap.sub_apply]
  abel

end UniqueCFT.Report.Profile
end
