module

public import UniqueCFT.Lattice.Report.Arc.Posterior
public import UniqueCFT.Lattice.Report.Null.Resampling.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform exterior estimates with the observed coarse word
held fixed. The radius in the polynomial is the coarse radius,
while the exterior distance is measured from the fine boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Radial
open Null.Resampling (Word growth_add)
open scoped Classical TensorProduct

abbrev Grid (n : ℕ) (Y A : Type) :=
  ∀ k : ℕ, (Site → Y) → (Site → Y) → Word Y (size n k) → A

def Uniform {n : ℕ} {Y : Type} (w : Weight) (f : Grid n Y ℝ) : Prop :=
  ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) b,
    (∀ x z, |f k b x z| ≤ C*(1+(k:ℝ))^d) ∧
      ∀ h : ℕ, size n k ≤ h → ∀ x y : Site → Y, (∀ i ∈ box h, x i = y i) →
        ∀ z, |f k b x z - f k b y z| ≤ C*(1+(k:ℝ))^d*w.value⁻¹^(h-size n k)

variable {n : ℕ} {Y : Type} {w : Weight} {f g : Grid n Y ℝ}

namespace Uniform

theorem constant (w : Weight) (c : ℝ) : Uniform (Y := Y) (n := n) w (fun _ _ _ _ => c) := by
  have hp := w.pos
  refine ⟨0,|c|,abs_nonneg _,fun k b => ⟨fun _ _ => by simp,?_⟩⟩
  intro h _ _ _ _ _
  rw [sub_self,abs_zero]
  positivity

theorem add (hf : Uniform w f) (hg : Uniform w g) :
    Uniform w (fun k b x z => f k b x z + g k b x z) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hg⟩ := hg
  refine ⟨d+e,C+D,add_nonneg hC hD,fun k b => ⟨fun x z => ?_,?_⟩⟩
  · exact (abs_add_le _ _).trans ((add_le_add ((hf k b).1 x z) ((hg k b).1 x z)).trans
      (growth_add hC hD k))
  intro h hk x y hxy z
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((hf k b).2 h hk x y hxy z) ((hg k b).2 h hk x y hxy z)).trans
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (growth_add hC hD k) (pow_nonneg (inv_nonneg.mpr w.pos.le) _)

theorem neg (hf : Uniform w f) : Uniform w (fun k b x z => -f k b x z) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  refine ⟨d,C,hC,fun k b => ⟨fun x z => ?_,?_⟩⟩
  · rw [abs_neg]
    exact (hf k b).1 x z
  intro h hk x y hxy z
  rw [neg_sub_neg]
  exact (hf k b).2 h hk y x (fun i hi => (hxy i hi).symm) z

theorem sub (hf : Uniform w f) (hg : Uniform w g) :
    Uniform w (fun k b x z => f k b x z - g k b x z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : Uniform w f) (hg : Uniform w g) :
    Uniform w (fun k b x z => f k b x z * g k b x z) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hg⟩ := hg
  refine ⟨d+e,2*(C*D),by positivity,fun k b => ⟨fun x z => ?_,?_⟩⟩
  · rw [abs_mul,pow_add]
    apply (mul_le_mul ((hf k b).1 x z) ((hg k b).1 x z) (abs_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm, mul_assoc 2]
    exact le_mul_of_one_le_left (by positivity) one_le_two
  intro h hk x y hxy z
  have hp := w.pos
  rw [show f k b x z * g k b x z - f k b y z * g k b y z =
    (f k b x z - f k b y z) * g k b x z + f k b y z * (g k b x z - g k b y z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,pow_add]
  refine (add_le_add
    (mul_le_mul ((hf k b).2 h hk x y hxy z) ((hg k b).1 x z) (abs_nonneg _) (by positivity))
    (mul_le_mul ((hf k b).1 y z) ((hg k b).2 h hk x y hxy z) (abs_nonneg _)
      (by positivity))).trans_eq ?_
  ring

theorem sum {ι : Type} (s : Finset ι) {F : ι → Grid n Y ℝ}
    (hf : ∀ i, Uniform w (F i)) :
    Uniform w (fun k b x z => ∑ i ∈ s, F i k b x z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact constant w 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

end Uniform
end UniqueCFT.Report.Arc.Posterior
end
