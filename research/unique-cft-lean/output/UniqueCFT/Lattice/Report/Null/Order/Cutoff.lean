module

public import UniqueCFT.Lattice.Report.Null.Order.Radius

/-! A requested polynomial bound may require annihilating more
low modes. A finite collection of such bounds has a common cutoff.
The cutoff is chosen before the input reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open scoped Classical

variable {Y X : Type} {ι : Type*} {d p : ℕ}

def Bound (d p : ℕ) (u : ℕ → ↥(localized Y)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j, cost j ^ d * gauge p (u j) ≤ C

namespace Bound

variable {u v : ℕ → ↥(localized Y)}

theorem zero (Y : Type) (d p : ℕ) : Bound (Y := Y) d p (fun _ => 0) :=
  ⟨0,le_rfl,fun _ => by simp⟩

theorem add (hu : Bound d p u) (hv : Bound d p v) :
    Bound d p (fun j => u j + v j) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨D,hD,h'⟩ := hv
  refine ⟨C+D,add_nonneg hC hD,fun j => ?_⟩
  have hp := cost_pos j
  refine (mul_le_mul_of_nonneg_left (map_add_le_add _ _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (h _) (h' _)

theorem smul (hu : Bound d p u) (c : ℝ) : Bound d p (fun j => c • u j) := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨‖c‖ * C,mul_nonneg (norm_nonneg _) hC,fun j => ?_⟩
  rw [map_smul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem sum (s : Finset ι) (u : ι → ℕ → ↥(localized Y)) (h : ∀ i, Bound d p (u i)) :
    Bound d p (fun j => ∑ i ∈ s, u i j) := by
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero Y d p
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Bound

def Cuts (S : ℕ → Set X) (F : X → ℕ → ↥(localized Y)) : Prop :=
  ∀ d p : ℕ, ∃ D : ℕ, ∀ x ∈ S D, Bound d p (F x)

namespace Cuts

variable {S : ℕ → Set X} {F G : X → ℕ → ↥(localized Y)}

theorem add (hf : Cuts S F) (hg : Cuts S G) (ha : Antitone S) :
    Cuts S (fun x j => F x j + G x j) := by
  intro d p
  obtain ⟨K,hK⟩ := hf d p
  obtain ⟨D,hD⟩ := hg d p
  refine ⟨max K D,fun x hx => ?_⟩
  exact (hK _ (ha (le_max_left _ _) hx)).add (hD _ (ha (le_max_right _ _) hx))

theorem sum (ha : Antitone S) (s : Finset ι) (F : ι → X → ℕ → ↥(localized Y))
    (h : ∀ i, Cuts S (F i)) : Cuts S (fun x j => ∑ i ∈ s, F i x j) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun d p => ⟨0,fun _ _ => Bound.zero Y d p⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih ha

theorem inner_map (hf : Cuts S F) {U : ℕ → Module.End ℝ ↥(localized Y)}
    (hu : Control U) (L : ℕ) :
    Cuts S (fun x j => U j (F x (inner L j))) := by
  intro d p
  obtain ⟨t,C,hC,hb⟩ := hu p
  obtain ⟨K,hK⟩ := hf ((L+1)*(d+t)) t
  refine ⟨K,fun x hx => ?_⟩
  obtain ⟨D,hD,he⟩ := hK x hx
  exact ⟨C * (2:ℝ)^((L+1)*(d+t)) * D,by positivity,fun j =>
    pay_outer L j d t hC (apply_nonneg _ _) (hb j _) (he _)⟩

end Cuts

end UniqueCFT.Report.Null.Truncation
end
