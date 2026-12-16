module

public import UniqueCFT.Lattice.Report.Null.Resampling.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial bounds in the box radius, with an exponential
modulus in the distance beyond the box. These estimates are closed
under the finite arithmetic used by the resampling kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial
open scoped Classical

abbrev Family (Y A : Type) := ∀ k : ℕ, (Site → Y) → Word Y k → A

def Controlled {Y : Type} (w : Weight) (f : Family Y ℝ) : Prop :=
  ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
    (∀ x z, |f k x z| ≤ C*(1+(k:ℝ))^d) ∧
      ∀ h : ℕ, k ≤ h → ∀ x y : Site → Y, (∀ i ∈ box h, x i = y i) →
        ∀ z, |f k x z - f k y z| ≤ C*(1+(k:ℝ))^d*w.value⁻¹^(h-k)

variable {Y : Type} {w : Weight} {f g : Family Y ℝ}

theorem growth_mono {d e : ℕ} {C D : ℝ} (hc : 0 ≤ C) (hle : C ≤ D)
    (hde : d ≤ e) (k : ℕ) : C*(1+(k:ℝ))^d ≤ D*(1+(k:ℝ))^e :=
  mul_le_mul hle (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg k)) hde)
    (by positivity) (hc.trans hle)

theorem growth_add {d e : ℕ} {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (k : ℕ) :
    C*(1+(k:ℝ))^d + D*(1+(k:ℝ))^e ≤ (C+D)*(1+(k:ℝ))^(d+e) := by
  rw [add_mul]
  exact add_le_add (growth_mono hc le_rfl (Nat.le_add_right _ _) k)
    (growth_mono hd le_rfl (Nat.le_add_left _ _) k)

namespace Controlled

theorem constant (w : Weight) (c : ℝ) : Controlled (Y := Y) w (fun _ _ _ => c) := by
  have hp := w.pos
  refine ⟨0,|c|,abs_nonneg _,fun k => ⟨fun _ _ => by simp,?_⟩⟩
  intro h _ _ _ _ _
  rw [sub_self,abs_zero]
  positivity

theorem add (hf : Controlled w f) (hg : Controlled w g) :
    Controlled w (fun k x z => f k x z + g k x z) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hg⟩ := hg
  refine ⟨d+e,C+D,add_nonneg hC hD,fun k => ⟨fun x z => ?_,?_⟩⟩
  · exact (abs_add_le _ _).trans ((add_le_add ((hf k).1 x z) ((hg k).1 x z)).trans
      (growth_add hC hD k))
  intro h hk x y hxy z
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((hf k).2 h hk x y hxy z) ((hg k).2 h hk x y hxy z)).trans
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (growth_add hC hD k) (pow_nonneg (inv_nonneg.mpr w.pos.le) _)

theorem neg (hf : Controlled w f) : Controlled w (fun k x z => -f k x z) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  refine ⟨d,C,hC,fun k => ⟨fun x z => ?_,?_⟩⟩
  · rw [abs_neg]
    exact (hf k).1 x z
  intro h hk x y hxy z
  rw [neg_sub_neg]
  exact (hf k).2 h hk y x (fun i hi => (hxy i hi).symm) z

theorem sub (hf : Controlled w f) (hg : Controlled w g) :
    Controlled w (fun k x z => f k x z - g k x z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : Controlled w f) (hg : Controlled w g) :
    Controlled w (fun k x z => f k x z * g k x z) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hg⟩ := hg
  refine ⟨d+e,2*(C*D),by positivity,fun k => ⟨fun x z => ?_,?_⟩⟩
  · rw [abs_mul,pow_add]
    apply (mul_le_mul ((hf k).1 x z) ((hg k).1 x z) (abs_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm, mul_assoc 2]
    exact le_mul_of_one_le_left (by positivity) one_le_two
  intro h hk x y hxy z
  have hp := w.pos
  rw [show f k x z * g k x z - f k y z * g k y z =
    (f k x z - f k y z) * g k x z + f k y z * (g k x z - g k y z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,pow_add]
  refine (add_le_add
    (mul_le_mul ((hf k).2 h hk x y hxy z) ((hg k).1 x z) (abs_nonneg _) (by positivity))
    (mul_le_mul ((hf k).1 y z) ((hg k).2 h hk x y hxy z) (abs_nonneg _)
      (by positivity))).trans_eq ?_
  ring

theorem sum {ι : Type} (s : Finset ι) {F : ι → Family Y ℝ}
    (hf : ∀ i, Controlled w (F i)) :
    Controlled w (fun k x z => ∑ i ∈ s, F i k x z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact constant w 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

end Controlled
end UniqueCFT.Report.Null.Resampling
end
