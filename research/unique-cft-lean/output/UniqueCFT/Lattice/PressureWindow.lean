module

public import UniqueCFT.Lattice.ContactTransfer.Represent
public import UniqueCFT.Lattice.ContactTransfer.Inner
public import UniqueCFT.Lattice.Strip.Window.Interior.Actual
public import UniqueCFT.Lattice.PlaneRectangle
public import UniqueCFT.Entropy.Pressure.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Separated square bound on the actual plane records

The lattice rectangle is chosen after fixing the physical windows.
The buffer in lattice units diverges, and the box threshold may depend
on the mesh. Interior recovery transfers the upper bound to each actual
matrix detector on the first window.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Entropy.Partition Entropy.Planar Entropy.Pressure
open Geometry.Pulse Geometry.Wedge Filter Set Likelihood
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Coupling (globalGerm)
open PulseWord.Algebra
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {w R L C d : ℝ} {W : Set ℂ}

private theorem inside_square {s : ℝ} (hs : 0 < s) {i : PlaneSite}
    (hi : planarPoint s i ∈ window w R L) :
    InRectangle ((R-L)/s) ((-w-L)/s) (L/s) (L/s) (Sweep.position (1,0) i) := by
  simp only [planarPoint, window, mem_ofPred_eq, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at hi
  rw [InRectangle, ← add_div, ← add_div, sub_add_cancel, sub_add_cancel,
    div_le_iff₀ hs, le_div_iff₀ hs, div_le_iff₀ hs, le_div_iff₀ hs]
  simpa only [mul_comm s] using And.intro hi.1.le
    (And.intro hi.2.1.le (And.intro hi.2.2.1.le hi.2.2.2.le))

private theorem outside_square {s : ℝ} (hs : 0 < s) {i : PlaneSite}
    (hi : planarPoint s i ∈ above (-(w/2))) :
    Outside ((R-L)/s) ((-w-L)/s) (L/s) (L/s) ((w/2)/s) (Sweep.position (1,0) i) := by
  refine Or.inr (Or.inr (Or.inr ?_))
  simp only [planarPoint, above, mem_ofPred_eq, Complex.smul_im, smul_eq_mul] at hi
  rw [← add_div, sub_add_cancel, ← add_div, div_le_iff₀ hs, mul_comm _ s]
  linarith

private theorem square_cost (ν : CriticalState) (ha : IsVanishingMesh a)
    (h : PlaneRectangleDomination C d) (hd : 0 < d) (hw : 0 < w) (hL : 0 < L)
    (P : ℕ → Pair)
    (h₁ : ∀ n, ∀ i ∈ (P n).first, planarPoint (a n) i ∈ window w R L)
    (h₂ : ∀ n, ∀ i ∈ (P n).second, planarPoint (a n) i ∈ above (-(w/2))) :
    ∀ᶠ n in atTop, (P n).cost ν ≤ C*(1+L/(w/2)) := by
  filter_upwards [ha.2.eventually_le_const (div_pos (half_pos hw) hd)] with n hn
  have hs := ha.1 n
  have hl := div_pos hL hs
  have hm : d ≤ (w/2)/(a n) := by
    rw [le_div_iff₀ hs, mul_comm]
    exact (le_div_iff₀ hd).mp hn
  have hk := h (1,0) ((R-L)/(a n)) ((-w-L)/(a n)) _ _ _ hl.le hl.le
    (hl.trans_le (le_max_left _ _)) (div_pos (half_pos hw) hs) hm
  have hu := planeCmi_rectangle_le ν hk (P n).disjoint
    (fun i hi => inside_square hs (h₁ n i hi)) (fun i hi => outside_square hs (h₂ n i hi))
  rwa [max_self, div_div_div_cancel_right₀ hs.ne'] at hu

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} (r : UniqueCFT.Transfer.Realization ν p a μ)
    (D : Records μ) (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)
    (he : e (Planar.vacuum globalGerm μ.toMeasure) = Ω)
    (hN : ∀ z : ℂ, ∀ t : ℝ, 0 < t →
      N.alg (develop (Metric.ball z t)) = represent e (D.net (Metric.ball z t)))

include r D e he hN

theorem square_upper (h : PlaneRectangleDomination C d) (hd : 0 < d) :
    SquareUpper Ω (Pulse.planeNet N) C := by
  intro w R L hw hL W ho hb hW F hf hx
  have hU := bounded_window w R L
  have ha := r.limit.1
  have hd' := (window_disjoint hw R L).mono_right hW
  let P (n : ℕ) : Pair :=
    ⟨regionSites ha hU n, regionSites ha hb n, Finset.disjoint_left.mpr fun {i} hi hj =>
      Set.disjoint_left.mp hd' ((mem_regionSites ha hU n i).mp hi) ((mem_regionSites ha hb n i).mp hj)⟩
  have hrec := Interior.recovers r D P hd'
    (Eventually.of_forall fun n i => (mem_regionSites ha hU n i).mpr)
    (Eventually.of_forall fun n i => (mem_regionSites ha hb n i).mpr)
  have htr : Recovers P Ω (Pulse.planeNet N (window w R L)) (Pulse.planeNet N W) := by
    rw [D.represent_planeNet_eq (ν := ν) r.limit e hN, Function.comp_apply, Function.comp_apply,
      D.openNet_eq (open_window _ _ _), D.openNet_eq ho, ← he]
    exact hrec.transport e
  have hΩ : ‖Ω‖ = 1 := by rw [← he, e.norm_map, norm_vacuum]
  have ha' := (D.plane_local (ν := ν) r.limit e hN).locality hd'
  have hu := square_cost ν ha h hd hw hL P
    (R := R) (fun n i hi => (mem_regionSites ha hU n i).mp hi)
    (fun n i hi => hW ((mem_regionSites ha hb n i).mp hi))
  by_contra! ht
  obtain ⟨n,h₁,h₂⟩ := (hu.and (htr.lower_matrix ν hΩ ha' hf hx ht)).exists
  exact (not_lt_of_ge h₁) h₂

theorem exists_square_upper :
    ∃ C : ℝ, 0 < C ∧ SquareUpper Ω (Pulse.planeNet N) C := by
  obtain ⟨C,d,hC,hd,h⟩ := exists_planeRectangleDomination ν
  exact ⟨C,hC,square_upper r D e he hN h hd⟩

end UniqueCFT.StripWindow
end
