module

public import UniqueCFT.Lattice.Report.Arc.PosteriorRow
public import UniqueCFT.Lattice.Report.Polymer.AlignedEstimate
public import UniqueCFT.Lattice.Report.Null.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The residue of the finite algebra posterior is the actual
aligned Bayes rule. A common interior box controls all larger
observations with arbitrary, unrelated fine exterior letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Filter
open scoped Classical TensorProduct Topology

variable {A : Type} [CommRing A] [Algebra ℝ A] {B : Null.Base A} {n : ℕ}
    {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {q : A ⊗[ℝ] Space P.menu.A} {T : Reading B n P.menu.A}

theorem row_residue (ht : T.Matches D q) (j : ℕ) (x e : Site → P.menu.A)
    (f : (Site → P.menu.A) → ℝ) :
    row w a q T B.residue.toLinearMap j x e f =
      D.aligned j x e (Resampling.realPart B q) f := by
  let v := Resampling.realPart B q
  let p' := finite w e (fun _ : ↥(box (size n j)) => a) v
  let L := ((D.instrument v).compile (box (size n j)) a).probability (box j) x
  have he (z) : B.residue (weight w a q T j x e z) = p'.mass z * L z := by
    rw [weight,map_mul,Resampling.residue_mass,likelihood,map_prod]
    apply congrArg (p'.mass z * ·)
    exact Finset.prod_congr rfl fun k _ => ht _ _
  have hZ : B.residue (partition w a q T j x e) = p'.mean L := by
    rw [partition,map_sum,Law.mean]
    exact Finset.sum_congr rfl fun z _ => he z
  have hi : B.residue (normFactor w a q T j x e) = (p'.mean L)⁻¹ := by
    have hm := congrArg B.residue (normFactor_mul w a q T j x e)
    rw [map_mul,hZ,map_one] at hm
    exact eq_inv_of_mul_eq_one_left hm
  rw [row_apply,Step.aligned,Law.mean]
  refine Finset.sum_congr rfl ?_
  intro z _
  apply congrArg (· * f (Instrument.overwrite _ e z))
  change B.residue (mass w a q T j x e z) = p'.mass z * L z / p'.mean L
  rw [mass,map_mul,hi,he,div_eq_mul_inv _ (p'.mean L),mul_comm (p'.mean L)⁻¹]

theorem base_screen_tail (hu : Resampling.realPart B q ∈ D.inputs)
    (ht : T.Matches D q) (ho : Odd n) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j m : ℕ, 64*(m+1) ≤ j → ∀ k l : ℕ, j ≤ k → j ≤ l →
      ∀ (x e e' : Site → P.menu.A) (f : (Site → P.menu.A) → ℝ), Reads (box m) f →
      (∀ y, |f y| ≤ 1) → (1+(j:ℝ))^p *
        |row w a q T B.residue.toLinearMap k x e f -
          row w a q T B.residue.toLinearMap l x e' f| ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (far_budget p)
  refine ⟨max ((1+((N+3:ℕ):ℝ))^p*2) (2^p*6),by positivity,?_⟩
  intro j m hm k l hk hl x e e' f hf bf
  rw [row_residue D ht,row_residue D ht]
  let u := Resampling.realPart B q
  by_cases hj : j < N+3
  · have hb (d : ℕ) (y : Site → P.menu.A) : |D.aligned d x y u f| ≤ 1 :=
      Law.abs_mean_bound _ (fun _ => bf _)
    refine le_trans ?_ (le_max_left _ _)
    have hu : 1+(j:ℝ) ≤ 1+((N+3:ℕ):ℝ) := add_le_add le_rfl (Nat.cast_le.mpr hj.le)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu p)
      ((abs_sub _ _).trans ((add_le_add (hb k e) (hb l e')).trans_eq
      (by norm_num))) (abs_nonneg _) (by positivity)
  have hc (i) (hi : i ∈ box m) : Response.Block.owner n i ∈ box (m+1) :=
    owner_box D.positive (Step.box_sub (Nat.le_mul_of_pos_left m D.positive) hi)
  let d := j-3
  let b := Reach.budget (m+1+1) (box d) (box d)
  have hb : 0 ≤ b := Reach.budget_nonneg _ _ _
  have hg : (1+(d:ℝ))^p*b ≤ 1 := hN d (by unfold d; omega) _ (by unfold d; omega)
  have h₁ := D.aligned_core (x := x) hu ho (by unfold d; omega : m+1 ≤ d)
    (by unfold d; omega : d+2 ≤ k) hc hf zero_lt_one bf e
  have h₂ := D.aligned_core (x := x) hu ho (by unfold d; omega : m+1 ≤ d)
    (by unfold d; omega : d+2 ≤ l) hc hf zero_lt_one bf e'
  rw [Real.dist_eq,one_mul] at h₁ h₂
  rw [abs_sub_comm] at h₂
  have h₃ : |D.aligned k x e u f - D.aligned l x e' u f| ≤ 6*b :=
    ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)).trans_eq (by unfold b; ring)
  have hj' : 1+(j:ℝ) ≤ 2*(1+(d:ℝ)) := by
    exact_mod_cast (show 1+j ≤ 2*(1+d) by unfold d; omega)
  refine le_trans ?_ (le_max_right _ _)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hj' p) h₃
    (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (2:ℝ)^p)]

theorem base_screen (hu : Resampling.realPart B q ∈ D.inputs)
    (ht : T.Matches D q) (ho : Odd n) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j m : ℕ, 64*(m+1) ≤ j →
      ∀ (x e e' : Site → P.menu.A) (f : (Site → P.menu.A) → ℝ), Reads (box m) f →
      (∀ y, |f y| ≤ 1) → (1+(j:ℝ))^p *
        |row w a q T B.residue.toLinearMap j x e f -
          row w a q T B.residue.toLinearMap j x e' f| ≤ C := by
  obtain ⟨C,hC,h⟩ := base_screen_tail D hu ht ho p
  exact ⟨C,hC,fun j m hm => h j m hm j j le_rfl le_rfl⟩

end UniqueCFT.Report.Arc.Posterior
end
