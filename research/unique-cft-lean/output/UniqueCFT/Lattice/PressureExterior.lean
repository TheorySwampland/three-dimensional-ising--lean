module

public import UniqueCFT.Entropy.Pulse.Short.Box
public import UniqueCFT.Lattice.PressureWindow
import Mathlib.Tactic.Linarith

/-!
# Information between a rectangle and the full exterior

The same lattice domination constant works for every aspect ratio.
After recovery against a fixed bounded window, compact matrix tests
exhaust the unbounded exterior of the closed enlarged rectangle.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Entropy.Partition Entropy.Planar Entropy.Pulse.Short
open Geometry.Pulse Geometry.Wedge Filter Set Likelihood PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Coupling (globalGerm)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {x y ℓ t C d d₀ : ℝ}

private theorem inside_line {s : ℝ} (hs : 0 < s) {i : PlaneSite}
    (hi : planarPoint s i ∈ lineBox x y ℓ t) :
    InRectangle (x/s) (y/s) (ℓ/s) (t/s) (Sweep.position (1,0) i) := by
  simp only [planarPoint,lineBox,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,
    smul_eq_mul] at hi
  rw [InRectangle, ← add_div, ← add_div, div_le_iff₀ hs, le_div_iff₀ hs,
    div_le_iff₀ hs, le_div_iff₀ hs]
  simpa only [mul_comm s] using And.intro hi.1.le
    (And.intro hi.2.1.le (And.intro hi.2.2.1.le hi.2.2.2.le))

private theorem outside_line {s : ℝ} (hs : 0 < s) {i : PlaneSite}
    (hi : planarPoint s i ∈ (closure (lineBox (x-d) (y-d) (ℓ+2*d) (t+2*d)))ᶜ) :
    Outside (x/s) (y/s) (ℓ/s) (t/s) (d/s) (Sweep.position (1,0) i) := by
  by_contra hn
  apply hi
  apply subset_closure
  simp only [Outside, ← sub_div, ← add_div, div_le_iff₀ hs, le_div_iff₀ hs,
    not_or, not_le] at hn
  simp only [lineBox,mem_ofPred_eq,planarPoint,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hn
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃],by linarith only [h₄]⟩

theorem exterior_cost (ν : CriticalState) (ha : IsVanishingMesh a)
    (h : PlaneRectangleDomination C d₀) (hd₀ : 0 < d₀)
    (hℓ : 0 < ℓ) (ht : 0 < t) (hd : 0 < d) (P : ℕ → Pair)
    (h₁ : ∀ n, ∀ i ∈ (P n).first, planarPoint (a n) i ∈ lineBox x y ℓ t)
    (h₂ : ∀ n, ∀ i ∈ (P n).second, planarPoint (a n) i ∈
      (closure (lineBox (x-d) (y-d) (ℓ+2*d) (t+2*d)))ᶜ) :
    ∀ᶠ n in atTop, (P n).cost ν ≤ C * (1 + max ℓ t / d) := by
  filter_upwards [ha.2.eventually_le_const (div_pos hd hd₀)] with n hn
  have hs := ha.1 n
  have hm : d₀ ≤ d/(a n) := by
    rw [le_div_iff₀ hs, mul_comm]
    exact (le_div_iff₀ hd₀).mp hn
  have hl := div_pos hℓ hs
  have hk := h (1,0) (x/(a n)) (y/(a n)) _ _ _ hl.le (div_pos ht hs).le
    (hl.trans_le (le_max_left _ _)) (div_pos hd hs) hm
  have hu := planeCmi_rectangle_le ν hk (P n).disjoint
    (fun i hi => inside_line hs (h₁ n i hi)) (fun i hi => outside_line hs (h₂ n i hi))
  have he : max (ℓ/a n) (t/a n) = max ℓ t / a n := by
    rcases le_total ℓ t with hv | hv
    · rw [max_eq_right (div_le_div_of_nonneg_right hv hs.le),max_eq_right hv]
    rw [max_eq_left (div_le_div_of_nonneg_right hv hs.le),max_eq_left hv]
  rwa [he, div_div_div_cancel_right₀ hs.ne'] at hu

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    (D : Records μ) (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)
    (he : e (Planar.vacuum globalGerm μ.toMeasure) = Ω)
    (hN : ∀ z : ℂ, ∀ t : ℝ, 0 < t →
      N.alg (develop (Metric.ball z t)) = represent e (D.net (Metric.ball z t)))

include r D e he hN

theorem exterior_bound (h : PlaneRectangleDomination C d₀) (hd₀ : 0 < d₀) :
    ExteriorBound Ω (Pulse.planeNet N) C := by
  intro x y ℓ t d hℓ ht hd F hf hx
  have hΩ : ‖Ω‖ = 1 := by rw [← he,e.norm_map,norm_vacuum]
  have hl := D.plane_local (ν := ν) r.limit e hN
  apply mutual_le_of_bounded hΩ hl isClosed_closure.isOpen_compl
    (lineBox_disjoint x y ℓ t hd) hf hx
  intro W ho hb hW
  have hU := isBounded_lineBox x y ℓ t
  have ha := r.limit.1
  have hd' := (lineBox_disjoint x y ℓ t hd).mono_right hW
  let P (n : ℕ) : Pair :=
    ⟨regionSites ha hU n,regionSites ha hb n,Finset.disjoint_left.mpr fun {i} hi hj =>
      Set.disjoint_left.mp hd' ((mem_regionSites ha hU n i).mp hi)
        ((mem_regionSites ha hb n i).mp hj)⟩
  have hrec := Interior.recovers r D P hd'
    (Eventually.of_forall fun n i => (mem_regionSites ha hU n i).mpr)
    (Eventually.of_forall fun n i => (mem_regionSites ha hb n i).mpr)
  have htr : Recovers P Ω (Pulse.planeNet N (lineBox x y ℓ t)) (Pulse.planeNet N W) := by
    rw [D.represent_planeNet_eq (ν := ν) r.limit e hN,Function.comp_apply,Function.comp_apply,
      D.openNet_eq (isOpen_lineBox _ _ _ _),D.openNet_eq ho,← he]
    exact hrec.transport e
  have hu := exterior_cost ν ha h hd₀ hℓ ht hd P (x := x) (y := y)
    (fun n i hi => (mem_regionSites ha hU n i).mp hi)
    (fun n i hi => hW ((mem_regionSites ha hb n i).mp hi))
  by_contra! hlt
  obtain ⟨n,h₁,h₂⟩ := (hu.and (htr.lower_matrix ν hΩ (hl.locality hd') hf hx hlt)).exists
  exact (not_lt_of_ge h₁) h₂

theorem exists_exterior_bound :
    ∃ C : ℝ, 0 < C ∧ ExteriorBound Ω (Pulse.planeNet N) C := by
  obtain ⟨C,d,hC,hd,h⟩ := exists_planeRectangleDomination ν
  exact ⟨C,hC,exterior_bound r D e he hN h hd⟩

end UniqueCFT.StripWindow
end
