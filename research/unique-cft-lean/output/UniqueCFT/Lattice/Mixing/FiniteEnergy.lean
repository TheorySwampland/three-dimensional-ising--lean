module

public import UniqueCFT.Lattice.Mixing.Background
public import UniqueCFT.Lattice.Mirror.Limit
public import UniqueCFT.Lattice.PlaneEnergy
import UniqueCFT.Lattice.Mixing.Minor
import UniqueCFT.Analysis.OddsExtreme
import UniqueCFT.Lattice.ExternalField.Pinning
import UniqueCFT.Lattice.Mixing.Flip
import Mathlib.Tactic.Linarith

/-!
# Uniform odds at bounded lattice scales

A zero-field spin reversal at one site has bounded cost, independently
of the volume. The extreme-minor comparison transfers this estimate to
arbitrary fields, including fields of unbounded size near a pinned record.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Record

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing

variable {n : ℕ}

lemma incidentOrigins_card_le (A : Finset Site) : (incidentOrigins A).card ≤ A.card * 4 := by
  unfold incidentOrigins
  apply (Finset.card_union_le _ _).trans
  have h : (Finset.univ.biUnion (fun j : Fin 3 => A.image (fun x => x - Pi.single j 1))).card ≤
      3 * A.card := by
    refine (Finset.card_biUnion_le).trans ?_
    exact (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq (by simp)
  exact (Nat.add_le_add_left h A.card).trans (by omega)

private theorem singleton_mass_le (i : ↥(box n)) (σ : BoxConfig n) :
    DSS.mass (boxJ n) 0 σ ≤
      Real.exp (24 * criticalBeta) * DSS.mass (boxJ n) 0 (reverseSpin {i} σ) := by
  rw [boxJ, mass_box_free, mass_box_free]
  have he (j : ↥(box n)) (hj : j.val ∉ ({i.val} : Finset Site)) :
      σ j = reverseSpin {i} σ j := by
    have hji : j ≠ i := fun e => hj (by rw [e]; exact Finset.mem_singleton_self _)
    simp [reverseSpin, hji]
  have hw := (DSS.mass_pos (boxJ n) 0 (reverseSpin {i} σ)).le
  rw [boxJ, mass_box_free] at hw
  refine (freeBoxWeight_le_of_eq_outside he).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hw)
  have hc : ((incidentOrigins {i.val}).card : ℝ) ≤ 4 := by
    exact_mod_cast (show (incidentOrigins {i.val}).card ≤ 4 by
      simpa using incidentOrigins_card_le {i.val})
  rw [mul_comm 24]
  exact mul_le_mul_of_nonneg_left (by linarith only [hc]) criticalBeta_nonneg

private theorem pattern_sum_comp {V : Type*} [Fintype V] (e : Equiv.Perm (V → Bool))
    (F : (V → Bool) → ℝ) : ∑ σ, F (e σ) = ∑ σ, F σ :=
  Equiv.sum_comp e F

private theorem singleton_compare (i : ↥(box n)) (T : Finset ↥(box n)) (hi : i ∉ T)
    (a b : Bool) :
    blockWeight (boxJ n) 0 {i} T (fun _ => a) (fun _ => b) ≤
      Real.exp (24 * criticalBeta) * blockWeight (boxJ n) 0 {i} T (fun _ => !a) (fun _ => b) := by
  let e := (reverseSpin_involutive {i}).toPerm (reverseSpin {i})
  unfold blockWeight
  conv_rhs => rw [← pattern_sum_comp e, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  split
  · next h =>
    have hf : (fun x : ↥({i} : Finset ↥(box n)) => e σ x.val) = (fun _ => !a) := by
      funext x
      change reverseSpin {i} σ x.val = _
      rw [reverseSpin, ite_eq_left x.property]
      exact congrArg Bool.not (congrFun h.1 x)
    have ht : (fun y : ↥T => e σ y.val) = (fun _ => b) := by
      funext y
      have hn : y.val ∉ ({i} : Finset ↥(box n)) := fun hy =>
        hi ((Finset.mem_singleton.mp hy) ▸ y.property)
      change reverseSpin {i} σ y.val = _
      rw [reverseSpin, ite_eq_right hn]
      exact congrFun h.2 y
    simp only [hf, ht, and_self, ite_true]
    exact singleton_mass_le i σ
  · apply mul_nonneg (Real.exp_pos _).le
    split
    · exact (DSS.mass_pos _ _ _).le
    · exact le_rfl

lemma singleton_background (i : ↥(box n)) (T : Finset ↥(box n)) (hi : i ∉ T) :
    BackgroundBound {i} T (Real.exp (48 * criticalBeta)) := by
  have hd : Disjoint ({i} : Finset ↥(box n)) T := Finset.disjoint_singleton_left.mpr hi
  have hJ := IsingI.Harnack.coupling_nonneg (Grid.graph (box n))
  refine ⟨Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) criticalBeta_nonneg), fun g => ?_⟩
  apply (blockWeight_orderedMinor _ hJ g {i} T).crossRatioBound (blockWeight_pos _ g _ _ hd)
  rw [mul_comm, mul_comm (blockWeight _ _ _ _ ⊥ ⊤)]
  refine (blockWeight_extreme_le_zero _ hJ g {i} T hd).trans ?_
  rw [div_le_iff₀ (mul_pos (blockWeight_pos _ _ _ _ hd _ _) (blockWeight_pos _ _ _ _ hd _ _))]
  have he := mul_le_mul (singleton_compare i T hi true true) (singleton_compare i T hi false false)
    (blockWeight_nonneg _ _ _ _ _ _) (mul_nonneg (Real.exp_pos _).le (blockWeight_nonneg _ _ _ _ _ _))
  refine he.trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, show 24 * criticalBeta + 24 * criticalBeta =
    48 * criticalBeta by ring, mul_comm (blockWeight _ _ _ _ (fun _ => !true) _)]
  rfl

/-- A volume-uniform fallback when the diameter of the observed patch
is too small to invoke a large-scale wiring estimate. -/
lemma cardinal_background (S T : Finset ↥(box n)) (hst : Disjoint S T) :
    BackgroundBound S T (Real.exp (S.card * (48 * criticalBeta))) := by
  have h := BackgroundBound.of_log_cover hst S (fun i => {i}) (fun _ => 48 * criticalBeta)
    (fun _ hi => Finset.singleton_subset_iff.mpr hi)
    (fun i hi => ⟨i, hi, Finset.mem_singleton_self _⟩)
    (fun i hi => singleton_background i T (Finset.disjoint_left.mp hst hi))
  simpa only [Finset.sum_const, nsmul_eq_mul] using h

end UniqueCFT.Record

end
